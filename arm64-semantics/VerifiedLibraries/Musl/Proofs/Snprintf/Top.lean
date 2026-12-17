/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Snprintf.Atoms
public import VerifiedLibraries.Musl.Proofs.Snprintf.Defs

import ProofLib.Sep.Tactics
import ProofLib.BV.Solve
import ProofLib.Pure.Bytes
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.Musl.Proofs.Snprintf.WpFast
import VerifiedLibraries.Musl.Generated.SnprintfTopV4Certs
import VerifiedLibraries.Musl.Proofs.Snprintf.Vfprintf

/-!
# ProofLib V4 Top-Level `snprintf(buf, 9, "<U+%.4X>", c)` Proof
(`VerifiedLibraries.Musl.Proofs.Snprintf.Top`)

- **Role:** Untrusted proof (`Role::Proof`, `0` TCB).
- **Scope:** Placement-generic ProofLib V4 certificate (`checkArm64Atom` + `checkRaise`) and
  symbolic-execution-free WP proof for musl's 28-instruction variadic wrapper `snprintfAtom`,
  delegating to `vsnprintf_u04X_abi_ok` from `Vfprintf`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace VerifiedLibraries.Musl.Snprintf

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.SnprintfTopV4Certs

/-! ## 1. Variadic `snprintf` Calling Convention & Certified V4 L1/L2 IR -/

private def snprintfCcId : CallConvId := 99

private def snprintfCc : CallConv Arm64Loc := aapcs64CallConv 8 1 8 0 false

private def snprintfTopCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(snprintfCcId, snprintfCc), (ccIdC4_1, snprintfCcC 4 1)]

private theorem snprintf_lower
    {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded snprintfAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded snprintfAtom pl)
    (hStackLe : ∀ d ∈ snprintf_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ snprintf_hints.callees →
      snprintfTopCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ snprintf_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr snprintfAtom.id) ctx envCtx
      snprintfCc
      (snprintf_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout snprintf_hints.frameSize snprintf_hints.chunks) snprintf_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers snprintf_l2 snprintf_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx hPers
      snprintf_l1 snprintf_l2 (L2Hints.canonical .erased)
      (fun _ _ h => by cases h)
      (by intro _ _ h; simp [rawTableLookup, L2Hints.canonical] at h) snprintf_cert2
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := snprintf_l1) rfl Entails.rfl hRef
    (arm64AtomBridge_abiLowerSoundTermTpidrWith onExit snprintfAtom pl ctx snprintfTopCcTable
      snprintfCc
      snprintf_hints snprintf_l1 envCtx maxCalleeStack calleeStack
      rfl (fun _ hl => hl) hCode hVen snprintf_cert1
      hStackLe hCalls hDataRefs)

/-! ## 2. Local WP Helpers & Frame Splitting -/

local macro "wp_blk" : tactic =>
  `(tactic| (apply wpBlockTerm_step_erased rfl; simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, List.reverse, List.reverseAux]))

local macro "wp_pure_run" : tactic =>
  `(tactic| repeat wp_pure_fast_step)

local macro "wp_arg_clean" : tactic =>
  `(tactic| simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Val.as64, Val.asInt, Val.asBool, W.bits, ↓reduceDIte])

private theorem emp_to_ven_none {pl : LinkPlacement} {ctx : SepProp} {atom : CodeAtom}
    (hpl : SnprintfPlacement pl) : ctx ⊢ AtomVeneersLoaded atom pl := by
  have h1 : ctx ⊢ emp := by
    have := sepConj_elim_right ctx emp
    rwa [sepConj_emp] at this
  exact Entails.trans h1 (atomVeneersLoaded_of_noVeneers (hpl.veneer_none atom.id))

private theorem pure_sep_intro' {φ : Prop} {P Q : SepProp} (h : φ) (hPQ : P ⊢ Q) :
    P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (Entails.of_eq (emp_sepConj P).symm) (sepConj_mono (pure_intro h) hPQ)

private theorem bupd_sepConj_both {P1 Q1 P2 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))

private theorem ptsToU64_to_uninit (a v : BitVec 64) :
    ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := by
  unfold ptsToU64
  simpa [Arm64.leBytes64] using ptsTo_uninit_of_full a (Arm64.leBytes64 v)

private theorem ptsToU32_to_uninit (a : BitVec 64) (v : BitVec 32) :
    ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 := by
  unfold ptsToU32
  simpa [Arm64.leBytes32] using ptsTo_uninit_of_full a (Arm64.leBytes32 v)

private theorem ptsToV128_to_uninit (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (Val.encodeLE .w128 (.v128 v)) ⊢ |==> ptsToUninit a 16 := by
  have hlen : (Val.encodeLE .w128 (.v128 v)).length = 16 := Val.encodeLE_length .w128 (.v128 v)
  simpa [hlen] using ptsTo_uninit_of_full a (Val.encodeLE .w128 (.v128 v))

private theorem wpOps_storeV128_uninit
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    {addrVar valVar : VarId} {addr : BitVec 64} {v : BitVec 128}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .v128 v)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE .w128 (.v128 v))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 16 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store .w128 addrVar valVar :: rest) env k := by
  refine wpOps_cons_store_uninit_erased (w := .w128) hAddr ?_
  rw [hVal]; exact hRest

private theorem ptsToU64_concat_u32 (a : BitVec 64) (hi lo : BitVec 32) :
    ptsToU64 a .full (hi ++ lo) =
      (ptsToU32 a .full lo ∗ ptsToU32 (a + 4#64) .full hi) := by
  have hle : Arm64.leBytes64 (hi ++ lo) = Arm64.leBytes32 lo ++ Arm64.leBytes32 hi := by
    simp only [Arm64.leBytes64, Arm64.leBytes32, List.cons_append, List.nil_append,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro i hi8;
       simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi8, decide_true, Bool.true_and];
       split <;> first | omega | (congr 1; try omega))
  unfold ptsToU64 ptsToU32
  rw [hle, ptsTo_append (by simp [Arm64.leBytes32])]
  simp [Arm64.leBytes32]

private theorem ptsToU64_split32_lo_hi (a v : BitVec 64) :
    ptsToU64 a .full v =
      (ptsToU32 a .full (v.truncate 32) ∗ ptsToU32 (a + 4#64) .full (v.extractLsb' 32 32)) := by
  have hv : v.extractLsb' 32 32 ++ v.truncate 32 = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    simp only [BitVec.getLsbD_append, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h32 : i < 32
    · simp [h32]
    · have hsub : i - 32 < 32 := by omega
      have hadd : 32 + (i - 32) = i := by omega
      simp [h32, hsub, hadd]
  conv => lhs; rw [← hv]
  exact ptsToU64_concat_u32 a (v.extractLsb' 32 32) (v.truncate 32)

private theorem alloca_split_240 (base : BitVec 64) :
    ptsToUninit base 240 =
      (ptsToUninit base 8 ∗
       ptsToUninit (base + 8#64) 8 ∗
       ptsToUninit (base + 16#64) 8 ∗
       ptsToUninit (base + 24#64) 8 ∗
       ptsToUninit (base + 32#64) 8 ∗
       ptsToUninit (base + 40#64) 8 ∗
       ptsToUninit (base + 48#64) 8 ∗
       ptsToUninit (base + 56#64) 4 ∗
       ptsToUninit (base + 60#64) 4 ∗
       ptsToUninit (base + 64#64) 16 ∗
       ptsToUninit (base + 80#64) 16 ∗
       ptsToUninit (base + 96#64) 16 ∗
       ptsToUninit (base + 112#64) 16 ∗
       ptsToUninit (base + 128#64) 16 ∗
       ptsToUninit (base + 144#64) 16 ∗
       ptsToUninit (base + 160#64) 16 ∗
       ptsToUninit (base + 176#64) 16 ∗
       ptsToUninit (base + 192#64) 8 ∗
       ptsToUninit (base + 200#64) 8 ∗
       ptsToUninit (base + 208#64) 8 ∗
       ptsToUninit (base + 216#64) 8 ∗
       ptsToUninit (base + 224#64) 8 ∗
       ptsToUninit (base + 232#64) 8) := by
  have step : ∀ (p : BitVec 64) (a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit p (a + b) = (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) :=
    fun _ _ _ h => ptsToUninit_add h
  have ha : ∀ a b : Nat, (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b =
      base + BitVec.ofNat 64 (a + b) := fun a b => by bv_omega
  have splitAt : ∀ (off a b : Nat), a + b ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 off) (a + b) =
        (ptsToUninit (base + BitVec.ofNat 64 off) a ∗
         ptsToUninit (base + BitVec.ofNat 64 (off + a)) b) := fun off a b h => by
    rw [step _ a b h, ha]
  rw [show (240 : Nat) = 8 + 232 from rfl, step base 8 232 (by decide),
      splitAt 8 8 224 (by decide),
      splitAt 16 8 216 (by decide),
      splitAt 24 8 208 (by decide),
      splitAt 32 8 200 (by decide),
      splitAt 40 8 192 (by decide),
      splitAt 48 8 184 (by decide),
      splitAt 56 4 180 (by decide),
      splitAt 60 4 176 (by decide),
      splitAt 64 16 160 (by decide),
      splitAt 80 16 144 (by decide),
      splitAt 96 16 128 (by decide),
      splitAt 112 16 112 (by decide),
      splitAt 128 16 96 (by decide),
      splitAt 144 16 80 (by decide),
      splitAt 160 16 64 (by decide),
      splitAt 176 16 48 (by decide),
      splitAt 192 8 40 (by decide),
      splitAt 200 8 32 (by decide),
      splitAt 208 8 24 (by decide),
      splitAt 216 8 16 (by decide),
      splitAt 224 8 8 (by decide)]

private theorem uninit_split_8_as_4_4 (a : BitVec 64) :
    ptsToUninit a 8 = (ptsToUninit a 4 ∗ ptsToUninit (a + 4#64) 4) :=
  ptsToUninit_add (m := 4) (n := 4) (by decide)

/-! ## 3. V4 Specs & End-to-End `snprintf` Proof -/

private def vsnprintfV4Spec (dstPtr fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) : V4CallSpec SepProp where
  cc := ccIdC4_1
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3] =>
        ⌜x0 = dstPtr ∧ x1 = 9#64 ∧ x2 = fmtPtr ∧ x3 = apPtr ∧
          c.toNat ≤ 0x1F ∧ fmtPtr.toNat + 9 ≤ 2 ^ 64 ∧ dstPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        VaListOwn apPtr stackPtr grTop vrTop 0xffffffd8#32 vrOffs ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsToUninit dstPtr 9
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _], [.int .w64 rv] =>
        ⌜rv.truncate 32 = 8#32⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        VaListOwn apPtr stackPtr grTop vrTop 0xffffffd8#32 vrOffs ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsTo dstPtr .full (u04XBytes c)
    | _, _ => ⌜False⌝

private def snprintfV4Spec (dqFmt : Dfrac) (c : BitVec 32) : V4CallSpec SepProp where
  cc := snprintfCcId
  pre := fun args =>
    match args with
    | [.int .w64 bufPtr, .int .w64 size, .int .w64 fmtPtr, .int .w64 arg,
       .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _,
       .v128 _, .v128 _, .v128 _, .v128 _, .v128 _, .v128 _, .v128 _, .v128 _] =>
        ⌜size = 9#64 ∧
          arg.truncate 32 = c ∧
          c.toNat ≤ 0x1F ∧
          fmtPtr.toNat + 9 ≤ 2 ^ 64 ∧
          bufPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        ptsToUninit bufPtr 9
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 bufPtr, .int .w64 _, .int .w64 fmtPtr, .int .w64 _,
       .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _,
       .v128 _, .v128 _, .v128 _, .v128 _, .v128 _, .v128 _, .v128 _, .v128 _],
      [.int .w64 ret] =>
        ⌜ret.truncate 32 = 8#32⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        ptsTo bufPtr .full (u04XBytes c)
    | _, _ => ⌜False⌝

private instance sepNoTpidr_snprintfV4Spec_pre (dqFmt : Dfrac) (c : BitVec 32) (args : List Val) :
    SepNoTpidr ((snprintfV4Spec dqFmt c).pre args) := by
  dsimp only [snprintfV4Spec]
  split <;> infer_instance

private instance sepNoTpidr_snprintfV4Spec_post (dqFmt : Dfrac) (c : BitVec 32) (args rets : List Val) :
    SepNoTpidr ((snprintfV4Spec dqFmt c).post args rets) := by
  dsimp only [snprintfV4Spec]
  split <;> infer_instance

/-- `AbiCallOk` contract for `snprintf(buf, 9, "<U+%.4X>", c)` (`snprintfAtom`, `stackNeed := 1616`). -/
public theorem snprintf_u04X_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hctx : ctx ⊢ SnprintfCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx snprintfMemsetUninitSpec)
    (dqFmt : Dfrac) (c : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr snprintfAtom.id) ctx (snprintfU04XSpec dqFmt c).toAbiSpec := by
  have hsnp : ctx ⊢ CodeAtomLoaded snprintfAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hvsn : ctx ⊢ CodeAtomLoaded vsnprintfAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hsnw : ctx ⊢ CodeAtomLoaded sn_writeAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hvf : ctx ⊢ CodeAtomLoaded vfprintfAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hpc : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hpop : ctx ⊢ CodeAtomLoaded pop_argAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hpad : ctx ⊢ CodeAtomLoaded pad_part_0Atom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hfw : ctx ⊢ CodeAtomLoaded fwritexAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have htw : ctx ⊢ CodeAtomLoaded towriteAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hstates : ctx ⊢ RODataAtomLoaded statesAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded vfprintf_printf_coreAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hpopjt : ctx ⊢ RODataAtomLoaded vfprintf_pop_argAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  have hxdigits : ctx ⊢ RODataAtomLoaded xdigitsAtom pl :=
    Entails.trans hctx (by unfold SnprintfCtx; sep_cancel)
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym cc spec =>
        sym = 0 ∧ cc = ccIdC4_1 ∧
        ∃ dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs,
          spec = vsnprintfV4Spec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt .full c
      callsInd := fun _ _ _ => False
      symAddr := fun _ => 0#64 }
  have hLower := snprintf_lower (onExit := onExit) pl ctx envCtx 1360 (fun d => d.stackNeed)
    hsnp (emp_to_ven_none hpl)
    (by
      intro d hd
      simp only [snprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; decide)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [snprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      have hccEq : calleeCc = snprintfCcC 4 1 := by
        dsimp only [snprintfTopCcTable, arm64CallConvTableOf, CallConvTable.lookup, List.find?] at hcc
        injection hcc with h; exact h.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 4 1 1360 := by
        simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig; exact hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      change ctx ⊢ FnSpecAt onExit (pl.symAddr "vsnprintf") (V4CallSpec.toCallSpec (CallSig.c 4 1 1360) spec)
      rcases hcall with ⟨_, _, dstPtr, fmtPtr, apPtr, stackPtr, grTop, vrTop, vrOffs, rfl⟩
      refine fnSpecAt_v4_of_abiCallOk_bupd_pre
        (abi := vsnprintfU04XSpec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt .full c)
        (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_)
        (sn_abiCallOk_sym hpl.sym_vsnprintf
          (vsnprintf_u04X_abi_ok hpl hvsn hvf hpc hfw hpop hpad htw hsnw hstates hjt hpopjt hxdigits
            hmemcpy hmemset dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt .full c))
      · change (vsnprintfV4Spec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt .full c).pre
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] ⊢
          |==> (vsnprintfU04XSpec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt .full c).pre rb
        dsimp only [vsnprintfV4Spec, vsnprintfU04XSpec]; exact bupd_intro _
      · change (vsnprintfU04XSpec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt .full c).post rb rb' ⊢
          (vsnprintfV4Spec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt .full c).post
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] [.int .w64 rb'.x0]
        dsimp only [vsnprintfV4Spec, vsnprintfU04XSpec]; exact Entails.rfl)
  refine abiCallOk_of_v4_noTpidr
    (spec := snprintfV4Spec dqFmt c)
    (target := (snprintfU04XSpec dqFmt c).toAbiSpec)
    (by simp [snprintf_hints, snprintfU04XSpec, snprintfU04XStackNeed, CallSpec.toAbiSpec, CallSpec.fn4, CallSig.c])
    (fun rb => ?_) (fun rb rb' => ?_) hLower (fun _ args ab _ => ?_)
  · dsimp only [snprintfU04XSpec, CallSpec.toAbiSpec, CallSpec.fn4, CallSig.c,
      CallSig.readArgs, RegLoc.gprs, RegLoc.read, List.map,
      readCallConvArgs, snprintfCc, aapcs64CallConv, aapcs64GprLocs, aapcs64VecLocs,
      mkArm64CallConv, Arm64Loc.readMachineRegs, snprintfV4Spec]
    exact Entails.rfl
  · dsimp only [snprintfU04XSpec, CallSpec.toAbiSpec, CallSpec.fn4, CallSig.c,
      CallSig.readArgs, CallSig.readRets, RegLoc.gprs, RegLoc.read, List.map,
      readCallConvArgs, readCallConvRets, snprintfCc, aapcs64CallConv, aapcs64GprLocs,
      aapcs64VecLocs, mkArm64CallConv, Arm64Loc.readMachineRegs, snprintfV4Spec]
    exact Entails.rfl
  · dsimp only [snprintfV4Spec]
    split
    · rename_i bufPtr sz fmtPtr x3 x4 x5 x6 x7 q0 q1 q2 q3 q4 q5 q6 q7
      conv => lhs; simp only [snprintf_l2, allocaRes, allocaResAux, sepConj_emp, sepConj_assoc]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜sz = 9#64 ∧ x3.truncate 32 = c ∧ c.toNat ≤ 0x1F ∧
          fmtPtr.toNat + 9 ≤ 2 ^ 64 ∧ bufPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗ _)
        (pure_sepConj_elim_left fun ⟨hsz, hx3, hc_le, hfmt_va, hbuf_va⟩ => ?_)
      subst sz
      rw [alloca_split_240 (ab 0)]
      -- Block 0: single basic block
      wp_blk; wp_pure_run
      -- Store staging va_list at ab 0 + 32..64
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 32#64) (v := ab 0 + 240#64)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 40#64) (v := ab 0 + 240#64)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 48#64) (v := ab 0 + 192#64)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU32_uninit (addr := ab 0 + 56#64) (v := 0xffffffd8#32)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU32_uninit (addr := ab 0 + 60#64) (v := 0xffffff80#32)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      -- Copy staging va_list [ab 0 + 32..64) -> active va_list [ab 0 + 0..32)
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := ab 0 + 32#64) (dq := .full) (v := ab 0 + 240#64)
        (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := ab 0 + 40#64) (dq := .full) (v := ab 0 + 240#64)
        (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0) (v := ab 0 + 240#64)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 8#64) (v := ab 0 + 240#64)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := ab 0 + 48#64) (dq := .full) (v := ab 0 + 192#64)
        (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      -- Combine the two 32-bit offsets at ab 0 + 56 and ab 0 + 60 into one 64-bit word before ldp
      have hcomb56 :
          (ptsToU32 (ab 0 + 56#64) .full 0xffffffd8#32 ∗ ptsToU32 (ab 0 + 60#64) .full 0xffffff80#32) =
          ptsToU64 (ab 0 + 56#64) .full (0xffffff80#32 ++ 0xffffffd8#32) := by
        rw [ptsToU64_concat_u32 (ab 0 + 56#64) 0xffffff80#32 0xffffffd8#32,
            show ab 0 + 56#64 + 4#64 = ab 0 + 60#64 by bv_omega]
      refine Entails.trans (Q := (ptsToU32 (ab 0 + 56#64) .full 0xffffffd8#32 ∗
          ptsToU32 (ab 0 + 60#64) .full 0xffffff80#32) ∗ _) (by sep_perm) ?_
      rw [hcomb56]
      refine wpOps_loadU64 (addr := ab 0 + 56#64) (dq := .full) (v := 0xffffff80#32 ++ 0xffffffd8#32)
        (by wp_arg_clean; bv_omega) ?_
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 16#64) (v := ab 0 + 192#64)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 24#64) (v := 0xffffff80#32 ++ 0xffffffd8#32)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      -- Save q0..q7 at ab 0 + 64..192
      refine Entails.trans (by sep_perm) (wpOps_storeV128_uninit (addr := ab 0 + 64#64) (v := q0)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeV128_uninit (addr := ab 0 + 80#64) (v := q1)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeV128_uninit (addr := ab 0 + 96#64) (v := q2)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeV128_uninit (addr := ab 0 + 112#64) (v := q3)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeV128_uninit (addr := ab 0 + 128#64) (v := q4)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeV128_uninit (addr := ab 0 + 144#64) (v := q5)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeV128_uninit (addr := ab 0 + 160#64) (v := q6)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeV128_uninit (addr := ab 0 + 176#64) (v := q7)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      -- Save x3..x7 at ab 0 + 200..240
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 200#64) (v := x3)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 208#64) (v := x4)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 216#64) (v := x5)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 224#64) (v := x6)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 232#64) (v := x7)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      -- Split x3 at ab 0 + 200 into low 32 bits (`c`) and high 32 bits
      have hx3_split : ptsToU64 (ab 0 + 200#64) .full x3 =
          (ptsToU32 (ab 0 + 200#64) .full c ∗ ptsToU32 (ab 0 + 204#64) .full (x3.extractLsb' 32 32)) := by
        rw [ptsToU64_split32_lo_hi, hx3, show ab 0 + 200#64 + 4#64 = ab 0 + 204#64 by bv_omega]
      rw [hx3_split]
      -- Call vsnprintf(bufPtr, 9, fmtPtr, ab 0)
      refine Entails.trans ?_
        (wpOps_cons_call_erased
          (spec := vsnprintfV4Spec bufPtr fmtPtr (ab 0) (ab 0 + 240#64) (ab 0 + 240#64) (ab 0 + 192#64) 0xffffff80#32 dqFmt .full c)
          ⟨rfl, rfl, bufPtr, fmtPtr, ab 0, ab 0 + 240#64, ab 0 + 240#64, ab 0 + 192#64, 0xffffff80#32, rfl⟩
          (P := ptsToU64 (ab 0 + 32#64) .full (ab 0 + 240#64) ∗
            ptsToU64 (ab 0 + 40#64) .full (ab 0 + 240#64) ∗
            ptsToU64 (ab 0 + 48#64) .full (ab 0 + 192#64) ∗
            ptsToU64 (ab 0 + 56#64) .full (0xffffff80#32 ++ 0xffffffd8#32) ∗
            ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 q0)) ∗
            ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (.v128 q1)) ∗
            ptsTo (ab 0 + 96#64) .full (Val.encodeLE .w128 (.v128 q2)) ∗
            ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (.v128 q3)) ∗
            ptsTo (ab 0 + 128#64) .full (Val.encodeLE .w128 (.v128 q4)) ∗
            ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w128 (.v128 q5)) ∗
            ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w128 (.v128 q6)) ∗
            ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 q7)) ∗
            ptsToUninit (ab 0 + 192#64) 8 ∗
            ptsToU32 (ab 0 + 204#64) .full (x3.extractLsb' 32 32) ∗
            ptsToU64 (ab 0 + 208#64) .full x4 ∗
            ptsToU64 (ab 0 + 216#64) .full x5 ∗
            ptsToU64 (ab 0 + 224#64) .full x6 ∗
            ptsToU64 (ab 0 + 232#64) .full x7 ∗
            ⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝)
          fun rets => ?_)
      · dsimp only [vsnprintfV4Spec]; wp_arg_clean
        rw [vaList_as_words (apPtr := ab 0),
            show ab 0 + 240#64 - 40#64 = ab 0 + 200#64 by bv_omega]
        refine Entails.trans ?_ (sepConj_mono (pure_sep_intro'
          ⟨trivial, trivial, trivial, by bv_omega, hc_le, hfmt_va, hbuf_va⟩ Entails.rfl) Entails.rfl)
        sep_perm
      · dsimp only [vsnprintfV4Spec]; wp_arg_clean
        split
        · rename_i rv_vsn
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          apply wpOps_nil_erased
          apply wpTerm_ret_erased
          simp only [snprintf_l2, allocaRes, allocaResAux, sepConj_emp,
            envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero]
          rw [vaList_as_words (apPtr := ab 0),
              show ab 0 + 240#64 - 40#64 = ab 0 + 200#64 by bv_omega]
          -- Reclaim all modified stack slots back into `ptsToUninit (ab 0) 240`
          refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 (ab 0) .full (ab 0 + 240#64) ∗
            ptsToU64 (ab 0 + 8#64) .full (ab 0 + 240#64) ∗
            ptsToU64 (ab 0 + 16#64) .full (ab 0 + 192#64) ∗
            ptsToU64 (ab 0 + 24#64) .full (0xffffff80#32 ++ 0xffffffd8#32) ∗
            ptsToU64 (ab 0 + 32#64) .full (ab 0 + 240#64) ∗
            ptsToU64 (ab 0 + 40#64) .full (ab 0 + 240#64) ∗
            ptsToU64 (ab 0 + 48#64) .full (ab 0 + 192#64) ∗
            ptsToU64 (ab 0 + 56#64) .full (0xffffff80#32 ++ 0xffffffd8#32) ∗
            ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 q0)) ∗
            ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (.v128 q1)) ∗
            ptsTo (ab 0 + 96#64) .full (Val.encodeLE .w128 (.v128 q2)) ∗
            ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (.v128 q3)) ∗
            ptsTo (ab 0 + 128#64) .full (Val.encodeLE .w128 (.v128 q4)) ∗
            ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w128 (.v128 q5)) ∗
            ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w128 (.v128 q6)) ∗
            ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 q7)) ∗
            ptsToU32 (ab 0 + 200#64) .full c ∗
            ptsToU32 (ab 0 + 204#64) .full (x3.extractLsb' 32 32) ∗
            ptsToU64 (ab 0 + 208#64) .full x4 ∗
            ptsToU64 (ab 0 + 216#64) .full x5 ∗
            ptsToU64 (ab 0 + 224#64) .full x6 ∗
            ptsToU64 (ab 0 + 232#64) .full x7 ∗ _) ?_
          refine Entails.trans
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0) _)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 8#64) _)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 16#64) _)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 24#64) _)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 32#64) _)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 40#64) _)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 48#64) _)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 56#64) _)
            (bupd_sepConj_both (ptsToV128_to_uninit (ab 0 + 64#64) q0)
            (bupd_sepConj_both (ptsToV128_to_uninit (ab 0 + 80#64) q1)
            (bupd_sepConj_both (ptsToV128_to_uninit (ab 0 + 96#64) q2)
            (bupd_sepConj_both (ptsToV128_to_uninit (ab 0 + 112#64) q3)
            (bupd_sepConj_both (ptsToV128_to_uninit (ab 0 + 128#64) q4)
            (bupd_sepConj_both (ptsToV128_to_uninit (ab 0 + 144#64) q5)
            (bupd_sepConj_both (ptsToV128_to_uninit (ab 0 + 160#64) q6)
            (bupd_sepConj_both (ptsToV128_to_uninit (ab 0 + 176#64) q7)
            (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 200#64) c)
            (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 204#64) _)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 208#64) x4)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 216#64) x5)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 224#64) x6)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 232#64) x7)
              (bupd_intro _))))))))))))))))))))))) (bupd_mono ?_)
          rw [alloca_split_240 (ab 0),
              uninit_split_8_as_4_4 (ab 0 + 56#64),
              show ab 0 + 56#64 + 4#64 = ab 0 + 60#64 by bv_omega,
              uninit_split_8_as_4_4 (ab 0 + 200#64),
              show ab 0 + 200#64 + 4#64 = ab 0 + 204#64 by bv_omega]
          sep_perm
        · refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
          exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim

/-- V2 `FnSpecAt` contract for `snprintf(buf, 9, "<U+%.4X>", c)` (`snprintfAtom`,
    `stackNeed := snprintfU04XStackNeed = 1616`). -/
public theorem snprintf_u04X_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hctx : ctx ⊢ SnprintfCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx snprintfMemsetUninitSpec)
    (dqFmt : Dfrac) (c : BitVec 32) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr snprintfAtom.id) (snprintfU04XSpec dqFmt c) :=
  fnSpecAt_of_abiCallOk (snprintf_u04X_abi_ok hpl hctx hmemcpy hmemset dqFmt c)


/-! ## 4. Arbitrary-Atom Bundle Transport (`snprintf_u04X_bundle_abi_ok` / `_ok`) -/

/-- Arbitrary-`CodeAtom`/`ObjDataAtom` bundle `AbiCallOk` contract for musl 1.2.5
    `snprintf(buf, 9, "<U+%.4X>", c)` (`c.toNat ≤ 0x1F`), transporting any byte/relocation-matched
    caller `SnprintfAtomBundle` via `AtomTemplate`. -/
public theorem snprintf_u04X_bundle_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {b : SnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : SnprintfBundlePlacement b pl)
    (hctx : ctx ⊢ SnprintfBundleCtx b pl)
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx snprintfMemsetUninitSpec)
    (dqFmt : Dfrac) (c : BitVec 32) :
    AbiCallOk onExit (pl.symAddr "snprintf") ctx (snprintfU04XSpec dqFmt c).toAbiSpec := by
  have hplC : SnprintfPlacement (remapAtomPlacement b.idMap pl) := hpl.toCanonical
  have hctxC : ctx ⊢ SnprintfCtx (remapAtomPlacement b.idMap pl) :=
    Entails.trans hctx (snprintfCtx_of_bundle hMatch)
  have hId : b.idMap snprintfAtom.id = b.snprintf.id := by
    unfold SnprintfAtomBundle.idMap snprintfAtom snprintfAtomId; rfl
  have hsym : pl.symAddr "snprintf" = (remapAtomPlacement b.idMap pl).atomAddr snprintfAtom.id := by
    simpa [remapAtomPlacement, hId] using hpl.sym_snprintf
  rw [hsym]
  exact snprintf_u04X_abi_ok hplC hctxC hmemcpy hmemset dqFmt c

/-- Arbitrary-`CodeAtom`/`ObjDataAtom` bundle `FnSpecAt` contract for musl 1.2.5
    `snprintf(buf, 9, "<U+%.4X>", c)` (`c.toNat ≤ 0x1F`). -/
public theorem snprintf_u04X_bundle_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {b : SnprintfAtomBundle}
    (hMatch : b.matches = true := by decide)
    (hpl : SnprintfBundlePlacement b pl)
    (hctx : ctx ⊢ SnprintfBundleCtx b pl)
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx snprintfMemsetUninitSpec)
    (dqFmt : Dfrac) (c : BitVec 32) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "snprintf") (snprintfU04XSpec dqFmt c) :=
  fnSpecAt_of_abiCallOk (snprintf_u04X_bundle_abi_ok hMatch hpl hctx hmemcpy hmemset dqFmt c)

end VerifiedLibraries.Musl.Snprintf
