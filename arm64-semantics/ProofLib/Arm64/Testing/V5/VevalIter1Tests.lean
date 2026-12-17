/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import ProofLib.Sep.Tactics
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V5 Regression Tests: L2 Block Entry, `prog_ext_call!`, NEON `Op.isaRaw`, & Tier-1 Ergonomics

Fast regression suite covering:
1. Large `L2.raiseFn` block stepped cleanly by `prog_steps_block` (plus local `abbrev` `whnfR`
   handling and `CorePureEval` 64-bit `bvInsertBits` / `0#64 ||| 0#64` / `BitVec.ofInt 64 0` /
   `W.w64.bits` folding).
2. `prog_ext_call!` discharging a `V4CallSpec` with leading `⌜...⌝` pure guards, concrete
   `AtomSep` frame, and `bupd` (`ptsTo` → `|==> ptsToUninit`) reclamation, plus concrete-`AtomSep`
   `arm64WpProgOps_call_ext*` and `wpProgOps_call_ext_gpr{0,1}_bupd`.
3. `prog_steps` / `prog_isa_raw` automatically stepping a NEON `dupGpr8b` → `scalarToV128` →
   `cmeq8b` → `fmovXFromD` sequence (and `umaxv8b`, scalar FP, `smulh`) under `progArch`.
4. Tier 1 `Mem2RegPlan.empty` (`checkMem2Reg_empty`), `L2.raiseFn` `buf_enter`/`funcm_enter`,
   `funcm_load`/`funcm_store` on concrete `AtomSep`, `BufCell.write_init_w8` + literal-index
   `BufMem.replaceAt` reduction, eta-reduced `evalPromotedTerm`, and `wpFuncM_call_bupd`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.VevalIter1Tests

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5

/-! ## 1. Large `L2.raiseFn` Block + `CorePureEval` 64-Bit Folding + `whnfR` Local Abbrev -/

private def mkAddChain : Nat → List Op
  | 0 => []
  | n + 1 =>
      .pure (.const .w64 1#64) [] ::
      .pure (.bin .add .w64) [1, 0] ::
      mkAddChain n

/-- 60+ op L1 function exercising `symAddr _ 0`, `0#64 ||| 0#64`, 64-bit `bvInsertBits` constant
    assembly, and a long arithmetic chain, raised through `L2.raiseFn`. -/
private def fnLargeL1 : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64]
       ops :=
         [ .pure (.const .w64 0#64) [],
           .pure (.const .w64 0#64) [],
           .pure (.bin .or .w64) [1, 0],
           .pure (.const .w64 0x1234#64) [],
           .pure (.insertBits .w64 16 16) [1, 0],
           .pure (.const .w64 0x5678#64) [],
           .pure (.insertBits .w64 48 16) [1, 0],
           .pure (.bin .add .w64) [7, 0] ] ++ mkAddChain 26
       term := .br 1 [0] },
     { params := [.int .w64], ops := [], term := .ret [0] }]

private def fnLargeL2 : V4Fn := raiseFn .erased fnLargeL1 L2Hints.default

private def progLarge : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnLargeL2, cc := 0 }

private def emptyEnv : Arm64EnvCtx where
  symAddr _ := 0x1000#64
  calls _ _ _ := False
  callsInd _ _ _ := False
  callConvs := arm64CallConvTableOf [(0, aapcs64CallConv 1 1 0 0 false)]

/-- Local `abbrev` wrapping `wpBlockTerm` to verify `whnfR` in `runProgFastStep`. -/
private abbrev LargeBlkWp (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased progLarge emptyEnv { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased emptyEnv { tlsBase := 0#64 } fnLargeL2 ab post post (fun o _ => onExit o) bid args

theorem test_large_l2_prog_steps_block (onExit : ProcessOutcome → Prop) (x : BitVec 64) :
    emp ⊢ wpProgCall arm64V4Arch .erased progLarge emptyEnv { tlsBase := 0#64 } (fun o _ => onExit o)
      0 0 [.int .w64 x]
      (fun rets => ⌜rets = [.int .w64 (x + 0x5678000012340000#64 + 26#64)]⌝) := by
  prog_inline
  intro _ _
  prog_steps_block
  prog_steps_block
  exact pure_intro (by congr 2)

theorem test_local_abbrev_whnfR_block (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (x : BitVec 64) :
    emp ⊢ LargeBlkWp onExit ab
      (fun rets => ⌜rets = [.int .w64 x]⌝) 1 [.int .w64 x] := by
  prog_steps_block
  exact pure_intro rfl

/-- Direct check that `CorePureEval` folds `symAddr 0 0`, `0#64 ||| 0#64`, `x + BitVec.ofInt 64 0`,
    and 64-bit `bvInsertBits` constants with concrete `BitVec 64` (no `W.w64.bits`). -/
private def fnFoldL1 : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64]
       ops :=
         [ .pure (.symAddr 0 0) [],
           .pure (.const .w64 0#64) [],
           .pure (.bin .or .w64) [0, 0],
           .pure (.bin .add .w64) [2, 0],
           .pure (.const .w64 0xabcd#64) [],
           .pure (.insertBits .w64 32 16) [2, 0],
           .pure (.bin .add .w64) [2, 0] ]
       term := .ret [0] }]

theorem test_corePureEval_64bit_folds (onExit : ProcessOutcome → Prop) (ab : AllocaId → BitVec 64)
    (x : BitVec 64) :
    emp ⊢ wpBlockTerm arm64V4Arch .erased emptyEnv { tlsBase := 0#64 } fnFoldL1 ab
      (fun rets => ⌜rets = [.int .w64 (emptyEnv.symAddr 0 + 0x0000abcd00000000#64)]⌝)
      (fun _ => emp) (fun o _ => onExit o) 0 [.int .w64 x] := by
  prog_steps_block
  exact pure_intro rfl

/-! ## 2. `prog_ext_call!` with Pure Guards, Concrete `AtomSep` Frame, & `bupd` -/

private def extClearSpec : V4CallSpec SepProp where
  cc := 0
  pre args :=
    match args with
    | [.int .w64 p, .int .w64 n] => ⌜n = 8#64⌝ ∗ ⌜p ≠ 0#64⌝ ∗ ptsToUninit p 8
    | _ => ⌜False⌝
  post args rets :=
    match args with
    | [.int .w64 p, _] => ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo p .full (List.replicate 8 0#8)
    | _ => ⌜False⌝

private def fnCallExt : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64, .int .w64]
       ops := [.call 1 0 [1, 0]]
       term := .ret [0] }]

private def progExt : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnCallExt, cc := 0 }

private def extEnv : Arm64EnvCtx :=
  emptyEnv.withCall 1 0 extClearSpec

theorem test_prog_ext_call_pure_guards_and_bupd (onExit : ProcessOutcome → Prop)
    (p : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 8) (hNe : p ≠ 0#64) (F : SepProp) :
    (ptsTo p .full bs ∗ F) ⊢
      wpProgCall arm64V4Arch .erased progExt extEnv { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 [.int .w64 p, .int .w64 8#64]
        (fun rets => ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo p .full (List.replicate 8 0#8) ∗ F) := by
  have hExt : extEnv.calls 1 0 extClearSpec := Arm64EnvCtx.withCall_hasCall_self emptyEnv 1 0 extClearSpec
  prog_inline
  intro _ _
  prog_enter; prog_enter
  prog_ext_call! hExt
  intro rets
  dsimp only [extClearSpec]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hEq => ?_
  subst hEq
  prog_steps
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Verify `prog_ext_call!` splits a non-trivial leading pure guard into an explicit `Prop` subgoal
    alongside the continuation while automatically framing spatial ownership. -/
private def extGuardedSpec (guard : BitVec 64 → Prop) : V4CallSpec SepProp where
  cc := 0
  pre args :=
    match args with
    | [.int .w64 p, .int .w64 n] => ⌜guard n⌝ ∗ ptsToUninit p 8
    | _ => ⌜False⌝
  post args rets :=
    match args with
    | [.int .w64 p, _] => ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo p .full (List.replicate 8 0#8)
    | _ => ⌜False⌝

private def extGuardedEnv (guard : BitVec 64 → Prop) : Arm64EnvCtx :=
  emptyEnv.withCall 1 0 (extGuardedSpec guard)

theorem test_prog_ext_call_splits_pure_guard_subgoal (onExit : ProcessOutcome → Prop)
    (guard hyp : BitVec 64 → Prop) (hImp : ∀ v, hyp v → guard v)
    (p n : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 8)
    (hHyp : hyp n) (F : SepProp) :
    (ptsTo p .full bs ∗ F) ⊢
      wpProgCall arm64V4Arch .erased progExt (extGuardedEnv guard) { tlsBase := 0#64 } (fun o _ => onExit o)
        0 0 [.int .w64 p, .int .w64 n]
        (fun rets => ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo p .full (List.replicate 8 0#8) ∗ F) := by
  have hExt : (extGuardedEnv guard).calls 1 0 (extGuardedSpec guard) :=
    Arm64EnvCtx.withCall_hasCall_self emptyEnv 1 0 (extGuardedSpec guard)
  prog_inline
  intro _ _
  prog_enter; prog_enter
  prog_ext_call! hExt
  · exact hImp n hHyp
  · intro rets
    dsimp only [extGuardedSpec]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hEq => ?_
    subst hEq
    prog_steps
    exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Verify concrete-`AtomSep` `arm64WpProgOps_call_ext_bupd` has zero `IpmLogic.Entails` leakage. -/
theorem test_arm64WpProgOps_call_ext_bupd (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (p : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 8)
    (hNe : p ≠ 0#64) (F : SepProp) :
    (ptsTo p .full bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased progExt extEnv { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased extEnv { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 1 0 [1, 0]] [.int .w64 8#64, .int .w64 p]
        (fun env' => ⌜envGetList env' [0] = [.int .w64 0#64]⌝ ∗ ptsTo p .full (List.replicate 8 0#8) ∗ F) := by
  have hExt : extEnv.calls 1 0 extClearSpec := Arm64EnvCtx.withCall_hasCall_self emptyEnv 1 0 extClearSpec
  refine arm64WpProgOps_call_ext_bupd (F := F) rfl hExt ?_ ?_
  · dsimp only [envGetList, List.map, envGet, extClearSpec]
    refine Entails.trans (sepConj_mono_left F (AtomSep.ptsTo_uninit_of_full p bs)) ?_
    rw [hLen]
    refine Entails.trans (AtomSep.bupd_frame_r _ F) (AtomSep.bupd_mono ?_)
    exact sepConj_mono_left F (pure_sepConj_intro_left rfl (pure_sepConj_intro_left hNe (Entails.refl _)))
  · intro rets
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, extClearSpec]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hEq => ?_
    subst hEq
    prog_steps
    exact pure_sepConj_intro_left rfl (Entails.refl _)

/-- Export-surface checks for `wpProgOps_call_ext_gpr{0,1}_bupd` and single-fn NoTpidr bridges. -/
example := @wpProgOps_call_ext_gpr1_bupd
example := @wpProgOps_call_ext_gpr0_bupd
example := @abiCallOk_of_singleMidFn_noTpidr
example := @abiCallOk_of_singleMidFn_noTpidr_ctx
example := @abiCallOk_of_funcIR_buf_noTpidr_conseq

/-! ## 3. NEON SIMD & Scalar FP `Op.isaRaw` Automatic Stepping (`prog_steps` / `prog_isa_raw`) -/

/-- Probe sequence: `dupGpr8b` (`0x1011`) → `scalarToV128 .w64` (`0x103`) → `cmeq8b` (`0x291`) →
    `fmovXFromD` (`0x111`), stepped automatically inside `prog_steps` under `progArch`. -/
private def fnNeonProbe : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64, .int .w64]
       ops :=
         [ .isaRaw 0x1011 [1],      -- dupGpr8b(tag)
           .isaRaw 0x103  [1],      -- scalarToV128 .w64 (groupWord)
           .isaRaw 0x291  [0, 1],   -- cmeq8b(groupVec, tagVec)
           .isaRaw 0x111  [0] ]     -- fmovXFromD(cmpVec)
       term := .ret [0] }]

private def progNeon : MidProg :=
  MidProg.add MidProg.empty 0 { fn := fnNeonProbe, cc := 0 }

theorem test_neon_probe_auto_prog_steps (onExit : ProcessOutcome → Prop)
    (tag groupWord : BitVec 64) :
    emp ⊢ wpProgCall arm64V4Arch .erased progNeon emptyEnv { tlsBase := 0#64 } (fun o _ => onExit o)
      0 0 [.int .w64 tag, .int .w64 groupWord]
      (fun rets =>
        let tagVec := mapSimdLanes false 8 0#128 (fun _ => tag.zeroExtend 128 &&& 0xff#128)
        let grpVec := groupWord.zeroExtend 128
        let cmpVec := zipSimdLanes false 8 grpVec tagVec (fun a b => if a == b then 0xff#128 else 0#128)
        ⌜rets = [.int .w64 (cmpVec.truncate 64)]⌝) := by
  prog_inline
  intro _ _
  prog_steps
  exact pure_intro rfl

/-- Explicit `prog_isa_raw` check for `umaxv8b` (`0x68a`), `fmovDFromX` (`0x114`), `faddF64`
    (`0x123`), `fmovXFromD` (`0x111`), and `smulh` (`9`) under `progArch`. -/
theorem test_prog_isa_raw_fp_and_umaxv (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (a b : BitVec 64) :
    emp ⊢ wpOps (progArch arm64V4Arch .erased progNeon emptyEnv { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased emptyEnv { tlsBase := 0#64 } ab (fun o _ => onExit o)
      [ .isaRaw 0x114 [1],       -- fmovDFromX a
        .isaRaw 0x114 [1],       -- fmovDFromX b
        .isaRaw 0x123 [1, 0],    -- faddF64
        .isaRaw 0x68a [0],       -- umaxv8b
        .isaRaw 0x111 [0],       -- fmovXFromD
        .isaRaw 9 [0, 6] ]       -- smulh
      [.int .w64 b, .int .w64 a]
      (fun env' => ⌜(envGet env' 0).ty = .int .w64⌝) := by
  prog_isa_raw
  prog_isa_raw
  prog_isa_raw
  prog_isa_raw
  prog_isa_raw
  prog_isa_raw
  prog_steps
  exact pure_intro rfl

/-- Generic `@[prog_isa_raw]` fallback test (`addv8b` `0x61b`, stepped via `arm64RawSimdEval`). -/
theorem test_prog_isa_raw_generic_fallback (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (vn : BitVec 128) :
    emp ⊢ wpOps (progArch arm64V4Arch .erased progNeon emptyEnv { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased emptyEnv { tlsBase := 0#64 } ab (fun o _ => onExit o)
      [.isaRaw 0x61b [0]] [.v128 vn]
      (fun env' => ⌜(envGet env' 0).ty = .v128⌝) := by
  prog_steps
  exact pure_intro rfl

/-! ## 4. Tier 1: `Mem2RegPlan.empty`, L2 Entry, Concrete `AtomSep` `funcm_load`/`funcm_store`,
         `BufCell.write_init_w8`, Literal `BufMem.replaceAt`, Eta-Reduced `evalPromotedTerm`,
         & `wpFuncM_call_bupd` -/

theorem test_checkMem2Reg_empty_l2 : checkMem2Reg fnLargeL2 Mem2RegPlan.empty = true :=
  checkMem2Reg_empty fnLargeL2

private def fnCopyByteL1 : V4Fn where
  cc := 0; allocas := []; entry := 0
  blocks :=
    [{ params := [.int .w64, .int .w64]
       ops :=
         [ .load .w8 1,          -- v2 = *(u8*)src
           .store .w8 1 0 ]      -- *(u8*)dst = v2
       term := .ret [0] }]

private def fnCopyByteL2 : V4Fn := raiseFn .erased fnCopyByteL1 L2Hints.default

theorem test_tier1_buf_empty_l2_write_w8 (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (src dst : BitVec 64) (b0 b1 : BitVec 8) :
    BufReaches (promoteFn fnCopyByteL2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        out = .ret [.int .w8 b0] [] ∧
        m' = [.init src .full [b0], .init dst .full [b0]])
      0 [.int .w64 src, .int .w64 dst] (initRegs Mem2RegPlan.empty)
      [.init src .full [b0], .init dst .full [b1]] := by
  buf_enter
  buf_load 0
  · simpa only [BitVec.add_zero] using BufCell.read_init_w8 src .full [b0] 0 (by simp) (by simp)
  buf_store 1
  · exact BufCell.write_init_w8_zero dst [b1] b0 (by simp) (by simp)
  buf_ret
  exact ⟨rfl, rfl⟩

/-- Concrete `AtomSep` (`ptsTo` / `∗`) matching in Tier-1 `funcm_load` and `funcm_store`. -/
theorem test_tier1_funcm_concrete_atomsep (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (src dst : BitVec 64) (b0 b1 : BitVec 8) (F : SepProp) :
    (ptsTo src .full [b0] ∗ F ∗ ptsTo dst .full [b1]) ⊢
      arm64WpPromotedBlock emptyEnv { tlsBase := 0#64 } ab onExit fnCopyByteL2 Mem2RegPlan.empty
        (fun rets => ⌜rets = [.int .w8 b0]⌝ ∗ ptsTo src .full [b0] ∗ ptsTo dst .full [b0] ∗ F)
        (fun _ => emp) 0 [.int .w64 src, .int .w64 dst] (initRegs Mem2RegPlan.empty) := by
  funcm_enter
  funcm_load
  funcm_store
  funcm_ret
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine pure_sepConj_intro_left rfl ?_
  simp only [Val.decodeLE, List.getD_cons_zero, Val.encodeLE, Val.asInt, ↓reduceDIte]
  sep_perm

/-- Verify `extractTermFromCont?` accepts eta-reduced `evalPromotedTerm (.ret [0])`. -/
theorem test_tier1_eta_reduced_evalPromotedTerm (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (x : BitVec 64) :
    BufFuncMReaches []
      (evalPromotedOps symAddr ab 0#64 [] [.int .w64 x] [] (evalPromotedTerm (.ret [0])))
      (fun out _ => out = .ret [.int .w64 x] []) := by
  buf_ret
  rfl

/-- Verify Tier-1 `wpFuncM_call_bupd` discharges a `bupd`-precondition external call under `progArch`. -/
theorem test_tier1_wpFuncM_call_bupd (onExit : ProcessOutcome → Prop)
    (p : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 8) (hNe : p ≠ 0#64) (F : SepProp) :
    (ptsTo p .full bs ∗ F) ⊢
      wpFuncM (progArch arm64V4Arch .erased progExt extEnv { tlsBase := 0#64 } (fun o _ => onExit o))
        extEnv { tlsBase := 0#64 } (fun o _ => onExit o)
        (fun rets => ⌜rets = [.int .w64 0#64]⌝ ∗ ptsTo p .full (List.replicate 8 0#8) ∗ F)
        (fun _ => emp)
        (.call 1 0 [.int .w64 p, .int .w64 8#64] FuncM.ret) := by
  have hExt : extEnv.calls 1 0 extClearSpec := Arm64EnvCtx.withCall_hasCall_self emptyEnv 1 0 extClearSpec
  refine arm64WpFuncM_call_bupd (P_prog := progExt) (F := F) rfl hExt ?_ ?_
  · dsimp only [extClearSpec]
    refine Entails.trans (sepConj_mono_left F (AtomSep.ptsTo_uninit_of_full p bs)) ?_
    rw [hLen]
    refine Entails.trans (AtomSep.bupd_frame_r _ F) (AtomSep.bupd_mono ?_)
    exact sepConj_mono_left F (pure_sepConj_intro_left rfl (pure_sepConj_intro_left hNe (Entails.refl _)))
  · intro rets
    dsimp only [wpFuncM, extClearSpec]
    sep_perm

end ProofLib.Arm64.Testing.V5.VevalIter1Tests
