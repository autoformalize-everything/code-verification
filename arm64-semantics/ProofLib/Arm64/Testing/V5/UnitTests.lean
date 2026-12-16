/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import ProofLib.Sep.Tactics

/-!
# ProofLib V5 Unit & Cross-Tier Interoperability Tests (`ProofLib.Arm64.Testing.V5.UnitTests`)

Compact regression suite covering both ProofLib V5 tiers, end-to-end cross-tier interop,
and `#guard_msgs` negative diagnostics:
1. **Tier 0 `MidProg`**: multi-fn linking + `prog_steps` + `prog_inline` + `prog_call!` + `prog_reclaim`.
2. **Tier 1 `Mem2Reg` & `BufReaches`**: pure list-recursive `inferEntryAbs`, `liftedCall`, `BufReaches`, `buf_pure 2`.
3. **Cross-Tier Interop**: one `MidProg` calling Tier-1 `Mem2Reg`/`BufReaches` and a raw `AbiCallOk` seam leaf.
4. **Termination & Exports**: `prog_steps` cycle/fuel guards and 1-line `FnSpecAt`/`AbiCallOk` export helpers.
5. **Extended Tactic Coverage & `#guard_msgs` Negative Tests**: `prog_alloca_split`, `prog_ext_call!`,
   `buf_load`/`buf_store`, `funcm_load`/`funcm_store`/`funcm_branch`, invalid `Mem2RegPlan`, and
   tactic error diagnostics.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.UnitTests

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5

/-! ## Shared Fixtures -/

private def cc11 : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
private def cc21 : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
private def testConvs : CallConvTable Arm64Loc := arm64CallConvTableOf [(0, cc11), (1, cc21)]

private def fnInc : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]]
               term := .ret [0] }]

private def fnScratch : V4Fn where
  cc := 0; allocas := [{ size := 8, align := 8 }]; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.pure (.allocaAddr 0 0) [], .call 1 0 [1], .store .w64 1 0, .load .w64 1, .call 1 0 [0]]
               term := .ret [0] }]

private def fnTop0 : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{ params := [.int .w64], ops := [.call 2 0 [0]], term := .ret [0] }]

/-! ## Test 1 — Tier 0 `MidProg`: `prog_steps`, `prog_inline`, `prog_call!`, `prog_reclaim` -/

private def progT0 : MidProg :=
  MidProg.ofList [(1, { fn := fnInc, cc := 0 }), (2, { fn := fnScratch, cc := 0 }), (0, { fn := fnTop0, cc := 0 })]

private theorem test1_fnScratch_wp {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {tp x : BitVec 64} :
    emp ⊢ wpProgCall arm64V4Arch .erased progT0 ext { tlsBase := tp } (fun o _ => onExit o)
      2 0 [.int .w64 x] (fun rets => ⌜rets = [.int .w64 (x + 2#64)]⌝) := by
  refine wpProgCall_enter (A := arm64V4Arch) (P := progT0) (sym := 2) (mf := { fn := fnScratch, cc := 0 }) rfl rfl fun ab _ => ?_
  prog_enter; prog_steps
  prog_inline; intro _ _; prog_enter; prog_steps
  conv => lhs; dsimp only [midAllocaRes, midAllocaResAux, fnScratch]
  prog_store; prog_load
  prog_inline; intro _ _; prog_enter; prog_steps
  prog_reclaim
  exact pure_intro rfl

private theorem test1_top0_abiCallOk {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat}
    (hConvs : ext.callConvs = testConvs) (hLinked : Arm64ProgLinked onExit ctx progT0 ext stackOf .sysv) :
    AbiCallOk onExit (ext.symAddr 0) ctx
      { stackNeed := stackOf 0, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 2#64⌝ } .sysv := by
  refine abiCallOk_of_wpProgCall_gpr (P := progT0) (ccId := 0) (tp := tp) (nArgs := 1) (nRets := 1)
    hLinked (by rw [hConvs]; rfl) (Nat.le_refl _)
    (fun _ => emp) (fun xs rs => match xs, rs with | [x], [r] => ⌜r = x + 2#64⌝ | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (fun xs hLen => ?_)
  rcases xs with _ | ⟨x, _ | _⟩ <;> try (simp at hLen; done)
  refine Entails.trans (sepConj_elim_right ctx emp) ?_
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := progT0) (sym := 0) (mf := { fn := fnTop0, cc := 0 }) rfl rfl rfl fun ab _ => ?_
  prog_enter; prog_enter
  have hSpec := test1_fnScratch_wp (onExit := onExit) (ext := ext) (tp := tp) (x := x)
  prog_call! hSpec; intro rets
  refine pure_sepConj_elim_left fun hR => ?_; subst hR; prog_steps; exact pure_intro rfl

/-! ## Test 2 — Tier 1 `Mem2Reg`: `inferEntryAbs`, `liftedCall`, `BufReaches`, `buf_pure 2` -/

private def fnMem2Reg : V4Fn where
  cc := 0; allocas := [{ size := 8, align := 8 }]; entry := 0
  blocks := [
    { params := [.int .w64], ops := [.pure (.allocaAddr 0 0) [], .store .w64 0 1], term := .br 1 [0] },
    { params := [.int .w64]
      ops := [.load .w64 0, .pure (.const .w64 3#64) [], .pure (.bin .add .w64) [1, 0]]
      term := .ret [0] }
  ]

private theorem test2_inferEntryAbs :
    inferEntryAbs fnMem2Reg [] = [[.unknown], [.alloca 0 0#64]] := rfl

private def planMem2Reg : Mem2RegPlan where
  fields := [{ slot := 0, off := 0, w := .w64 }]; kept := []
  entryAbs := inferEntryAbs fnMem2Reg []; retArities := []

private theorem test2_checkMem2Reg : checkMem2Reg fnMem2Reg planMem2Reg = true := by decide

private theorem test2_bufReaches (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tp x : BitVec 64) :
    BufReaches (promoteFn fnMem2Reg planMem2Reg) symAddr ab tp
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (x + 3#64)] nrs) ∧ m' = [])
      0 [.int .w64 x] (initRegs planMem2Reg) [] := by
  buf_enter; buf_pure 2; buf_br; buf_enter; buf_pure 2; buf_steps; exact ⟨⟨_, rfl⟩, rfl⟩

private def fnOutParam : V4Fn where
  cc := 0; allocas := [{ size := 8, align := 8 }]; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.pure (.allocaAddr 0 0) [], .call 1 0 [0], .load .w64 1]
               term := .ret [0] }]

private def planOutParam : Mem2RegPlan where
  fields := [{ slot := 0, off := 0, w := .w64 }]; kept := []
  entryAbs := []; retArities := [(0, 1)]

private theorem test2_checkOutParam : checkMem2Reg fnOutParam planOutParam = true := by decide

private theorem test2_liftedCall_ok {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {tp x : BitVec 64} {ab : AllocaId → BitVec 64}
    (hWriteSpec : ∀ addr : BitVec 64, envCtx.calls 1 0
      { cc := 0, pre := fun args => ⌜args = [.int .w64 addr]⌝ ∗ ptsToUninit addr 8
        post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo addr .full (Val.encodeLE .w64 (.int .w64 42#64)) }) :
    emp ⊢ arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fnOutParam planOutParam
      (fun rets => ⌜rets = [.int .w64 42#64]⌝) (fun rets => ⌜rets = [.int .w64 42#64]⌝)
      0 [.int .w64 x] (initRegs planOutParam) := by
  dsimp only [arm64WpPromotedBlock]
  funcm_enter
  funcm_pure 1
  refine arm64WpFuncM_liftedCall_1_some _ (hWriteSpec (ab 0)) (by sep_perm : emp ⊢ emp ∗ emp)
    (by rw [emp_sepConj]; exact pure_sepConj_intro_left rfl (by simp only [outCellRes, BitVec.add_zero]; exact Entails.refl _)) fun rets => ?_
  rw [emp_sepConj]; refine pure_sepConj_elim_left fun hRets => ?_; subst hRets
  refine Entails.trans ?_ (sepExists_intro _ (.int .w64 42#64))
  refine pure_sepConj_intro_left rfl (Entails.trans (by rw [sepConj_emp]; exact Entails.refl _)
    (sepConj_mono (by simp only [BitVec.add_zero]; exact Entails.refl _) ?_))
  dsimp only [arm64WpFuncM]
  change emp ⊢ wpFuncM _ _ _ _ _ _ (evalPromotedOps _ _ _ _ _ [some (Val.int .w64 42#64)] _)
  funcm_steps; change emp ⊢ |==> _; exact Entails.trans (pure_intro rfl) (AtomSep.bupd_intro _)

/-! ## Test 3 — Cross-Tier Interop: `MidProg` Calling Tier 1 + Raw `AbiCallOk` Seam -/

private def fnInterop : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{
    params := [.int .w64]
    ops := [
      .pure (.const .w64 10#64) [], -- v1 = 10
      .call 1 0 [0],                -- v2 = fnMem2Reg(10) = 13         [Tier 1]
      .call 3 1 [0, 2]              -- v3 = add_ext(v2, arg0)          [Raw AbiCallOk Seam]
    ]
    term := .ret [0]
  }]

private def progInterop : MidProg :=
  MidProg.ofList [(0, { fn := fnInterop, cc := 0 }), (1, { fn := fnMem2Reg, cc := 0 })]

private theorem test3_cross_tier_interop {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} (hConvs : ext.callConvs = testConvs)
    (hExtAdd : AbiCallOk onExit (ext.symAddr 3) ctx
      { stackNeed := stackOf 3, pre := fun _ => emp, post := fun rb rb' => ⌜rb'.x0 = rb.x0 + rb.x1⌝ } .sysv)
    (hExtCalls : ext.calls = fun sym ccId spec =>
      sym = 3 ∧ ccId = 1 ∧ spec = mkV4GprSpec 1 2 1 (fun _ => emp)
        (fun xs rs => match rs with | [r0] => (match xs with | [a, b] => ⌜r0 = a + b⌝ | _ => ⌜False⌝) | _ => ⌜False⌝))
    (hFnLower : ∀ (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx),
      progInterop.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ s cId c sig spec, ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) .sysv = some sig →
        envCtx.calls s cId spec → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) .sysv mf.abPred mf.fn) :
    AbiCallOk onExit (ext.symAddr 0) ctx
      { stackNeed := stackOf 0
        pre := fun _ => emp
        post := fun rb rb' => ⌜rb'.x0 = 13#64 + rb.x0⌝ } .sysv := by
  have hLinked : Arm64ProgLinked onExit ctx progInterop ext stackOf .sysv := {
    extSound := fun sym ccId cc sig spec _ hCall hL hS => by
      rw [hExtCalls] at hCall; rcases hCall with ⟨rfl, rfl, rfl⟩
      rw [hConvs] at hL; cases Option.some.inj hL
      have hSigEq : sig = CallSig.c 2 1 (stackOf 3) .sysv :=
        Option.some.inj (hS.symm.trans (callConvToCallSig?_aapcs64C 2 1 (stackOf 3) .sysv (by omega) (by omega)))
      subst hSigEq
      exact fnSpecAt_v4CallSpecRet1_seam (ccId := 1) (nArgs := 2) (stackNeed := stackOf 3)
        (pre := fun _ => emp) (post := fun xs r0 => match xs with | [a, b] => ⌜r0 = a + b⌝ | _ => ⌜False⌝)
        (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hExtAdd
    fnLower := hFnLower
  }
  have hTier1 : emp ⊢ wpProgCall arm64V4Arch .erased progInterop ext { tlsBase := 0#64 } (fun o _ => onExit o)
      1 0 [.int .w64 10#64] (fun rets => ⌜rets = [.int .w64 13#64]⌝) :=
    wpProgCall_of_pureReaches (A := arm64V4Arch) (P := progInterop) (mf := { fn := fnMem2Reg, cc := 0 })
      planMem2Reg rfl rfl test2_checkMem2Reg rfl
      (fun ab _ => by simpa [arm64V4Arch, fnMem2Reg] using test2_bufReaches ext.symAddr ab 0#64 10#64) (pure_intro rfl)
  refine abiCallOk_of_wpProgCall_gpr (P := progInterop) (ccId := 0) (tp := 0#64) (nArgs := 1) (nRets := 1)
    hLinked (by rw [hConvs]; rfl) (Nat.le_refl _)
    (fun _ => emp)
    (fun xs rs => match xs, rs with | [x], [r] => ⌜r = 13#64 + x⌝ | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (fun xs hLen => ?_)
  rcases xs with _ | ⟨x, _ | _⟩ <;> try (simp at hLen; done)
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := progInterop) (sym := 0) (mf := { fn := fnInterop, cc := 0 }) rfl rfl rfl fun ab _ => ?_
  prog_enter; prog_steps
  prog_call! hTier1; intro rets1; rw [sepConj_emp]; refine pure_elim fun hR1 => ?_; subst hR1
  refine wpProgOps_call_ext_gpr1
    (preFn := fun _ => emp)
    (postFn := fun xs rs => match rs with | [r0] => (match xs with | [a, b] => ⌜r0 = a + b⌝ | _ => ⌜False⌝) | _ => ⌜False⌝)
    (xs := [13#64, x])
    rfl (by rw [hExtCalls]; exact ⟨rfl, rfl, rfl⟩) rfl rfl
    (by rw [emp_sepConj]; exact Entails.refl _) fun r0 => ?_
  rw [sepConj_emp]; refine pure_elim fun hr0 => ?_; subst hr0
  prog_steps; exact pure_intro rfl

/-! ## Test 5: `prog_steps` Cycle-Guard & Fuel Termination Regression -/

private def fnSelfLoop : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]]
               term := .br 0 [0] }]

private theorem test5_prog_steps_cycle_terminates
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (post tailPost : List Val → SepProp) (x : BitVec 64)
    (hLoop : emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fnSelfLoop ab post tailPost onExit 0 [.int .w64 (x + 1#64)]) :
    emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fnSelfLoop ab post tailPost onExit 0 [.int .w64 x] := by
  prog_steps
  exact hLoop

private theorem test5_prog_steps_fuel_bounded
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (post tailPost : List Val → SepProp) (x : BitVec 64)
    (hLoop : emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fnSelfLoop ab post tailPost onExit 0 [.int .w64 (x + 1#64)]) :
    emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fnSelfLoop ab post tailPost onExit 0 [.int .w64 x] := by
  prog_steps 4
  exact hLoop

/-! ## Test 6: Single-Function `FnSpecAt` / `AbiCallOk` Export Helpers + `withCall` -/

private def fnCallExt : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.call 1 0 [0]]
               term := .ret [0] }]

private def callSpecId (flavor : AbiFlavor) (sn : Nat) : CallSpec where
  sig := CallSig.c 1 1 sn flavor
  pre xs := match xs with | [.gpr _] => emp | _ => ⌜False⌝
  post xs rs := match xs, rs with | [.gpr x], [.gpr r] => ⌜r = x⌝ | _, _ => ⌜False⌝

private instance sepNoTpidr_callSpecId_pre (flavor : AbiFlavor) (sn : Nat) (xs : List AbiVal) :
    SepNoTpidr ((callSpecId flavor sn).pre xs) := by
  cases xs with
  | nil => exact inferInstanceAs (SepNoTpidr ⌜False⌝)
  | cons a tl => cases a <;> cases tl <;> dsimp [callSpecId] <;> infer_instance

private instance sepNoTpidr_callSpecId_post (flavor : AbiFlavor) (sn : Nat) (xs rs : List AbiVal) :
    SepNoTpidr ((callSpecId flavor sn).post xs rs) := by
  cases xs with
  | nil => exact inferInstanceAs (SepNoTpidr ⌜False⌝)
  | cons a tl => cases a <;> cases tl <;> cases rs <;> dsimp [callSpecId] <;> try infer_instance
                 case gpr.nil.cons b tl' => cases b <;> cases tl' <;> dsimp [callSpecId] <;> infer_instance

private theorem test6_single_fn_exports {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {baseEnv : Arm64EnvCtx} {flavor : AbiFlavor}
    (hConvs : baseEnv.callConvs.lookup 0 = some (aapcs64CallConv 1 1 0 0 false))
    (hEmpty : ∀ s c sp, ¬ baseEnv.calls s c sp)
    (hExtCallee : ctx ⊢ FnSpecAt onExit (baseEnv.symAddr 1) (callSpecId flavor 0))
    (hLowerMid : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = baseEnv.symAddr → envCtx.callsInd = baseEnv.callsInd →
      envCtx.callConvs = baseEnv.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        baseEnv.callConvs.lookup cId = some c → callConvToCallSig? c 0 flavor = some sig →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (baseEnv.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (baseEnv.symAddr 0) ctx' envCtx (aapcs64CallConv 1 1 0 0 false) 0 flavor fnCallExt)
    (hLowerBuf : Arm64AbiLowerSoundTermTpidr onExit (baseEnv.symAddr 2) ctx baseEnv (aapcs64CallConv 1 1 0 0 false) 0 flavor
      { cc := 0, allocas := [], entry := 0, blocks := [{ params := [.int .w64], ops := [], term := .ret [0] }] }) :
    (ctx ⊢ FnSpecAt onExit (baseEnv.symAddr 0) (callSpecId flavor 0)) ∧
    AbiCallOk onExit (baseEnv.symAddr 0) ctx (callSpecId flavor 0).toAbiSpec flavor ∧
    (ctx ⊢ FnSpecAt onExit (baseEnv.symAddr 2) (callSpecId flavor 0)) := by
  let extSpec := V4CallSpec.ofCallSpecExact 0 1 1 (callSpecId flavor 0)
  let ext := baseEnv.withCall 1 0 extSpec
  have hExt : ∀ s cId c sig sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c 0 flavor = some sig → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp) := by
    intro s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | hPrev
    · rw [show ext.callConvs = baseEnv.callConvs from rfl, hConvs] at hLk
      have hC : c = aapcs64CallConv 1 1 0 0 false := Option.some.inj hLk.symm
      subst hC
      have hS : sig = CallSig.c 1 1 0 flavor := (by simpa [callConvToCallSig?_aapcs64C] using hSig : CallSig.c 1 1 0 flavor = sig).symm
      subst hS
      exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl 0) hExtCallee
    · exact absurd hPrev (hEmpty s cId sp)
  have hBufFn : ctx ⊢ FnSpecAt onExit (baseEnv.symAddr 2) (callSpecId flavor 0) := by
    refine fnSpecAt_of_callSpec_funcIR_buf_tpidr (ccId := 0) (plan := {}) rfl rfl rfl (Nat.le_refl 0) hLowerBuf fun tp args ab => ?_
    rcases args with _ | ⟨v0, _ | _⟩
    · exact pure_elim False.elim
    · cases v0 with
      | int w x =>
          cases w <;> try exact pure_elim False.elim
          exact bufWitness_intro (m₀ := []) (m₁ := []) (F := emp) (rets := [.int .w64 x])
            (by buf_enter; buf_steps; exact ⟨⟨_, rfl⟩, rfl⟩)
            (by simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, callSpecId, matchGprList, interpBufMem_arm64_nil, sepConj_emp]; exact Entails.refl _)
            (by simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, callSpecId, matchGprList, interpBufMem_arm64_nil, sepConj_emp]; exact pure_intro rfl)
      | v128 _ | bool _ => exact pure_elim False.elim
    · cases v0 with
      | int w _ => cases w <;> exact pure_elim False.elim
      | v128 _ | bool _ => exact pure_elim False.elim
  have hMidAbi : AbiCallOk onExit (baseEnv.symAddr 0) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 1 1 0 0 false) 0 extSpec) flavor := by
    refine abiCallOk_of_singleMidFn_tpidr (ext := ext) (stackOf := fun _ => 0) (sym := 0) (ccId := 0)
      hExt hConvs (callConvToCallSig?_aapcs64C 1 1 0 flavor (by omega) (by omega)) hLowerMid fun tp args => ?_
    rcases args with _ | ⟨v0, _ | _⟩
    · exact pure_elim False.elim
    · cases v0 with
      | int w x =>
          cases w <;> try exact pure_elim False.elim
          refine wpProgCall_enter_noAllocas (A := arm64V4Arch)
            (P := MidProg.add MidProg.empty 0 { fn := fnCallExt, cc := 0 })
            (sym := 0) (mf := { fn := fnCallExt, cc := 0 }) rfl rfl rfl fun ab _ => ?_
          prog_enter; prog_steps
          refine wpProgOps_call_ext_gpr1 (P := MidProg.add MidProg.empty 0 { fn := fnCallExt, cc := 0 })
            (ext := ext) (sym := 1) (cc := 0) (xs := [x]) (F := emp)
            (preFn := fun xs => (callSpecId flavor 0).pre (xs.map AbiVal.gpr))
            (postFn := fun xs rs => (callSpecId flavor 0).post (xs.map AbiVal.gpr) (rs.map AbiVal.gpr))
            rfl (Arm64EnvCtx.withCall_self baseEnv 1 0 extSpec) rfl rfl
            (by simp only [callSpecId, List.map_cons, List.map_nil, sepConj_emp]; exact Entails.refl _) fun r0 => ?_
          prog_steps
          simp only [extSpec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, callSpecId, matchGprList, List.map_cons, List.map_nil, sepConj_emp]
          exact pure_elim fun hr => by subst hr; exact pure_intro rfl
      | v128 _ | bool _ => exact pure_elim False.elim
    · cases v0 with
      | int w _ => cases w <;> exact pure_elim False.elim
      | v128 _ | bool _ => exact pure_elim False.elim
  have hMidFn : ctx ⊢ FnSpecAt onExit (baseEnv.symAddr 0) (callSpecId flavor 0) :=
    fnSpecAt_of_abiCallOk_ofCallSpecExact rfl (Nat.le_refl 0) hMidAbi
  exact ⟨hMidFn, abiCallOk_of_fnSpecAt_exact rfl hMidFn, hBufFn⟩

/-! ## Test 7: Tier 0 `prog_alloca_split` & `prog_ext_call!` -/

private def fnSplitAndExt : V4Fn where
  cc := 0; allocas := [{ size := 16, align := 8 }]; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.call 9 0 [0]]
               term := .ret [0] }]

private def progSplitExt : MidProg :=
  MidProg.ofList [(0, { fn := fnSplitAndExt, cc := 0 })]

private theorem test7_prog_alloca_split_and_ext_call_bang
    {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx} {tp x : BitVec 64} {F : SepProp}
    (hExt : arm64V4Arch.hasCall ext 9 0
      { cc := 0, pre := fun _ => F, post := fun _ rs => ⌜rs = [.int .w64 (x + 1#64)]⌝ ∗ F }) :
    F ⊢ wpProgCall arm64V4Arch .erased progSplitExt ext { tlsBase := tp } (fun o _ => onExit o)
      0 0 [.int .w64 x] (fun rets => ⌜rets = [.int .w64 (x + 1#64)]⌝ ∗ F) := by
  refine wpProgCall_enter (A := arm64V4Arch) (P := progSplitExt) (sym := 0)
    (mf := { fn := fnSplitAndExt, cc := 0 }) rfl rfl fun ab _ => ?_
  prog_enter
  prog_alloca_split (ab 0) into [8, 8]
  prog_enter
  prog_ext_call! hExt
  intro rets
  dsimp only
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hR => ?_; subst hR
  prog_steps
  prog_reclaim
  sep_perm

/-! ## Test 8: Tier 1 `buf_load`/`buf_store` & `funcm_load`/`funcm_store`/`funcm_branch` -/

private def fnBufReadWrite : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [{ params := [.int .w64]
               ops := [.load .w64 0, .pure (.const .w64 5#64) [], .pure (.bin .add .w64) [1, 0], .store .w64 3 0]
               term := .ret [0] }]

private theorem test8_buf_load_store (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tp base x : BitVec 64) :
    BufReaches (promoteFn fnBufReadWrite {}) symAddr ab tp
      (fun out m' => (∃ nrs, out = .ret [.int .w64 (x + 5#64)] nrs) ∧ m' = [.init base .full (leBytes64 (x + 5#64))])
      0 [.int .w64 base] [] [.init base .full (leBytes64 x)] := by
  buf_enter
  buf_load 0
  · exact BufCell.read_init_zero base .full (leBytes64 x) .w64 (by simp) (by simp [MemW.bytes])
  simp only [Val.decodeLE, List.take_of_length_le (by simp : (leBytes64 x).length ≤ 8),
    word64OfBytesLE_leBytes64]
  buf_pure 2
  buf_store 0
  · exact BufCell.write_init_zero base (leBytes64 x) .w64 (.int .w64 (x + 5#64)) (by simp) (by simp [MemW.bytes])
  buf_steps
  simp [Val.encodeLE, Val.as64, updateBytes]

private def fnFuncmMemBranch : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks := [
    { params := [.int .w64]
      ops := [.load .w64 0, .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]]
      term := .condBr 0 1 [3] 2 [3] },
    { params := [.int .w64]
      ops := [.pure (.const .w64 7#64) [], .store .w64 1 0]
      term := .ret [0] },
    { params := [.int .w64]
      ops := []
      term := .ret [0] }
  ]

private theorem test8_funcm_load_store_branch
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {base x : BitVec 64} :
    arm64V4Arch.logic.ptsTo base .full (leBytes64 x) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit fnFuncmMemBranch {}
        (fun rets => if x = 0#64 then ⌜rets = [.int .w64 7#64]⌝ ∗ ptsTo base .full (leBytes64 7#64)
                     else ⌜rets = [.int .w64 base]⌝ ∗ ptsTo base .full (leBytes64 x))
        (fun _ => ⌜False⌝) 0 [.int .w64 base] [] := by
  dsimp only [arm64WpPromotedBlock]
  funcm_enter
  funcm_load
  simp only [Val.decodeLE, word64OfBytesLE_leBytes64]
  funcm_pure 2
  funcm_branch
  · rename_i hEq
    have hx : x = 0#64 := by simpa using hEq
    subst hx
    funcm_enter; funcm_pure 1; funcm_store; funcm_steps
    simp only [↓reduceIte, Val.encodeLE, Val.as64]
    change emp ∗ ptsTo base .full (leBytes64 7#64) ⊢ |==> (⌜True⌝ ∗ ptsTo base .full (leBytes64 7#64))
    exact Entails.trans (by rw [emp_sepConj]; exact pure_sepConj_intro_left trivial (Entails.refl _)) (AtomSep.bupd_intro _)
  · rename_i hNe
    have hx : x ≠ 0#64 := by simpa using hNe
    funcm_enter; funcm_steps
    simp only [hx, ↓reduceIte]
    change emp ∗ ptsTo base .full (leBytes64 x) ⊢ |==> (⌜True⌝ ∗ ptsTo base .full (leBytes64 x))
    exact Entails.trans (by rw [emp_sepConj]; exact pure_sepConj_intro_left trivial (Entails.refl _)) (AtomSep.bupd_intro _)

/-! ## Test 10: `#guard_msgs` Negative Diagnostics & Invalid `Mem2RegPlan` -/

private def badPlanOob : Mem2RegPlan where
  fields := [{ slot := 0, off := 8, w := .w64 }]
  kept := []
  entryAbs := inferEntryAbs fnMem2Reg []
  retArities := []

private theorem test10_invalid_mem2reg_plan : checkMem2Reg fnMem2Reg badPlanOob = false := by decide

/-- error: prog_ext_call!: goal must be an entailment `P ⊢ Q` -/
#guard_msgs in
private example : True := by
  prog_ext_call! True.intro

/-- error: prog_call!: goal must be an entailment `P ⊢ Q` -/
#guard_msgs in
private example : True := by
  prog_call! True.intro

/-- error: prog_ext_call!: could not automatically pull callee precondition
  { cc := 0, pre := fun x => F, post := fun x x_1 => emp }.pre [Val.int W.w64 x]
from LHS
  emp
(pass explicit `with F` for `hExt` instead) -/
#guard_msgs in
private example (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp x : BitVec 64) (F : SepProp)
    (hExt : arm64V4Arch.hasCall ext 9 0
      { cc := 0, pre := fun _ => F, post := fun _ _ => emp }) :
    emp ⊢ wpOps (progArch arm64V4Arch .erased progSplitExt ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o) [.call 9 0 [0]] [.int .w64 x]
      (fun _ => emp) := by
  prog_ext_call! hExt

/-- error: buf_load: goal is not `BufFuncMReaches` -/
#guard_msgs in
private example : True := by
  buf_load 0

/-- error: funcm_enter: not entailment -/
#guard_msgs in
private example : True := by
  funcm_enter

/-- error: funcm_load: not an entailment -/
#guard_msgs in
private example : True := by
  funcm_load

/-- Verify `prog_ext_call!` rejects non-`hasCall` witnesses. -/
private theorem test10_fail_if_success_checks
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp x : BitVec 64)
    (hGoal : emp ⊢ wpOps (progArch arm64V4Arch .erased progSplitExt ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o) [.call 9 0 [0]] [.int .w64 x]
      (fun _ => emp)) :
    emp ⊢ wpOps (progArch arm64V4Arch .erased progSplitExt ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o) [.call 9 0 [0]] [.int .w64 x]
      (fun _ => emp) := by
  fail_if_success prog_ext_call! True.intro
  exact hGoal

/-! ## Test 11 — V5 Exported Pure/SL Helpers (`ProofLib.Core.V5.Helpers` & `AtomSep` Aliases) -/

/-- All 12 canonical helpers resolve cleanly without ambiguity under `open AtomSep AtomSep.IPM
    ProofLib.Core.V5 ProofLib.Arm64.V5`, alongside `ProofLib.Core.V5.*` polymorphic forms. -/
private theorem test11_v5_helpers_unambiguous
    (w32 : BitVec 32) (a q1 q0 : BitVec 64) (m n : Nat) (hle : n ≤ m)
    (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64)
    {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (w32.zeroExtend 64).truncate 32 = w32 ∧
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) ∧
    BitVec.ofNat 64 m - BitVec.ofNat 64 n = BitVec.ofNat 64 (m - n) ∧
    (AsmCore.leBytes64 q0).length = 8 ∧
    (AsmCore.leBytes32 w32).length = 4 ∧
    AsmCore.leBytes128 (q1 ++ q0) = AsmCore.leBytes64 q0 ++ AsmCore.leBytes64 q1 ∧
    (ptsToU64 addr .full q0 ⊢ |==> ptsToUninit addr 8) ∧
    (ptsToU32 addr .full w32 ⊢ |==> ptsToUninit addr 4) ∧
    ((P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2)) ∧
    ((P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2)) ∧
    ptsTo addr dq bs = (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) ∧
    ptsTo addr dq bs = (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) :=
  ⟨trunc32_zext64 w32, bv64_add_ofNat a m n, bv64_sub_ofNat hle,
   leBytes64_len q0, leBytes32_len w32, leBytes128_append64 q1 q0,
   ptsToU64_to_uninit addr q0, ptsToU32_to_uninit addr w32,
   bupd_pair h1 h2, bupd_sep_pair h1 h2,
   ptsTo_split_prefix hk hbs, ptsTo_split_at hk hbs⟩

/-- Qualified `AtomSep.{ptsToU64_to_uninit, ptsToU32_to_uninit, ptsTo_split_at}` concrete aliases. -/
private theorem test11_atomsep_concrete_aliases
    (addr : BitVec 64) (q0 : BitVec 64) (w32 : BitVec 32)
    (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    (ptsToU64 addr .full q0 ⊢ |==> ptsToUninit addr 8) ∧
    (ptsToU32 addr .full w32 ⊢ |==> ptsToUninit addr 4) ∧
    ptsTo addr dq bs = (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) :=
  ⟨AtomSep.ptsToU64_to_uninit addr q0, AtomSep.ptsToU32_to_uninit addr w32,
   AtomSep.ptsTo_split_at hk hbs⟩

/-- Polymorphic `IpmLogic` helpers in `ProofLib.Core.V5` work over any abstract `IpmLogic Prop_`. -/
private theorem test11_v5_helpers_polymorphic {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (v64 : BitVec 64) (v32 : BitVec 32)
    (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat) (hk : k ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64)
    {P1 Q1 P2 Q2 : Prop_} (h1 : L.Entails P1 (L.bupd Q1)) (h2 : L.Entails P2 (L.bupd Q2)) :
    L.Entails (ptsToU64G (L := L) addr .full v64) (L.bupd (L.ptsToUninit addr 8)) ∧
    L.Entails (ptsToU32G (L := L) addr .full v32) (L.bupd (L.ptsToUninit addr 4)) ∧
    L.Entails (L.sepConj P1 P2) (L.bupd (L.sepConj Q1 Q2)) ∧
    L.Entails (L.sepConj P1 P2) (L.bupd (L.sepConj Q1 Q2)) ∧
    L.ptsTo addr dq bs = L.sepConj (L.ptsTo addr dq (bs.take k)) (L.ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) ∧
    L.ptsTo addr dq bs = L.sepConj (L.ptsTo addr dq (bs.take k)) (L.ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) :=
  ⟨ProofLib.Core.V5.ptsToU64_to_uninit addr v64,
   ProofLib.Core.V5.ptsToU32_to_uninit addr v32,
   ProofLib.Core.V5.bupd_pair h1 h2,
   ProofLib.Core.V5.bupd_sep_pair h1 h2,
   ProofLib.Core.V5.ptsTo_split_prefix hk hbs,
   ProofLib.Core.V5.ptsTo_split_at hk hbs⟩

/-! ## Test 12 — `FCVTAS`/`FCVTAU`, `CMGE` (`#0` & 3-Register), & `DMB` Steppers -/

private theorem test12_fcvtas_fcvtau_steppers
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp : BitVec 64) (vn : BitVec 128) :
    emp ⊢ wpOps arm64V4Arch .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o)
      [.isaRaw 0x188 [0], .isaRaw 0x18f [1]] [.v128 vn]
      (fun env => ⌜env = [
        .int .w64 (evalFpToIntRound64_64 true .RNA 0 (vn.truncate 64)),
        .int .w64 ((evalFpToIntRound32_32 false .RNA 0 (vn.truncate 32)).zeroExtend 64),
        .v128 vn]⌝) := by
  prog_steps
  exact pure_intro rfl

private theorem test12_cmge_zero_and_threeSame_steppers
    (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx) (tp : BitVec 64) (vn vm : BitVec 128) :
    emp ⊢ wpOps arm64V4Arch .erased ext { tlsBase := tp } (fun _ => 0#64) (fun o _ => onExit o)
      [.isaRaw 0x588 [0], .isaRaw 0x5c8 [1], .isaRaw 0x5e8 [2], .isaRaw 0x307 [3, 4], .isaRaw 0x347 [4, 5], .isaRaw 0x367 [5, 6]]
      [.v128 vn, .v128 vm]
      (fun env => ⌜env.length = 8⌝) := by
  prog_steps
  exact pure_intro rfl

private theorem test12_dmb_barrier_noop (crm : BitVec 4) (s : _root_.Arm64.State) :
    _root_.Arm64.execInstPure (.barrier crm 5#3) s = s.advancePC :=
  execInstPure_dmb crm s

end ProofLib.Arm64.Testing.V5.UnitTests
