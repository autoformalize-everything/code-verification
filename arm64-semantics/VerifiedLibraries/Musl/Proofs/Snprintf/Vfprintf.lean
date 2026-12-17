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
import VerifiedLibraries.Musl.Generated.SnprintfV4Certs
import VerifiedLibraries.Musl.Proofs.Snprintf.Leaf
import VerifiedLibraries.Musl.Proofs.Snprintf.PrintfCore

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.SnprintfV4Certs

private theorem vfprintf_lower
    {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCalleeDesc → Nat := fun d => d.stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded vfprintfAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded vfprintfAtom pl)
    (hStackLe : ∀ d ∈ vfprintf_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hIndStackLe : ∀ d ∈ vfprintf_hints.indCalleesExt, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ vfprintf_hints.callees →
      snprintfCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (tgt : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ vfprintf_hints.indCalleesExt →
      snprintfCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd tgt desc.ccId spec →
      ctx ⊢ FnSpecAt onExit tgt (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ vfprintf_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hJumpTables : ∀ (d : Arm64JumpTableDesc), d ∈ vfprintf_hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr vfprintfAtom.id) ctx envCtx
      (snprintfCcC 3 1)
      (vfprintf_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout vfprintf_hints.frameSize vfprintf_hints.chunks) vfprintf_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers vfprintf_l2 vfprintf_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx hPers
      vfprintf_l1 vfprintf_l2 (L2Hints.canonical .erased)
      (fun _ _ h => by cases h)
      (by intro _ _ h; simp [rawTableLookup, L2Hints.canonical] at h) vfprintf_cert2
  have hLow : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr vfprintfAtom.id) ctx envCtx
      (snprintfCcC 3 1)
      (vfprintf_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout vfprintf_hints.frameSize vfprintf_hints.chunks) vfprintf_l1 :=
    Arm64AbiLowerSoundTermTpidrWithEnv.to_with
      (arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc onExit vfprintfAtom pl ctx snprintfCcTable
        (snprintfCcC 3 1)
        vfprintf_hints vfprintf_l1 (fun _ => envCtx) maxCalleeStack calleeStack
        (indCalleeStack := indCalleeStack)
        (hcc := rfl) (hPres := fun _ hl => hl) (hCode := hCode) (hVen := hVen) (hChk := vfprintf_cert1)
        (hStackLe := hStackLe) (hIndStackLe := hIndStackLe)
        (hCalls := fun _ d cc s sp _ hd hcc hsig hc => hCalls d cc s sp hd hcc hsig hc)
        (hCallsInd := fun _ d cc s t sp _ hd hcc hsig hc => hCallsInd d cc s t sp hd hcc hsig hc)
        (hDataRefs := fun _ d _ hd => hDataRefs d hd)
        (hJumpTables := fun _ d _ hd => hJumpTables d hd))
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := vfprintf_l1) rfl Entails.rfl hRef hLow

private theorem vsnprintf_lower
    {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded vsnprintfAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded vsnprintfAtom pl)
    (hStackLe : ∀ d ∈ vsnprintf_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ vsnprintf_hints.callees →
      snprintfCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ vsnprintf_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr vsnprintfAtom.id) ctx envCtx
      (snprintfCcC 4 1)
      (vsnprintf_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout vsnprintf_hints.frameSize vsnprintf_hints.chunks) vsnprintf_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers vsnprintf_l2 vsnprintf_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx hPers
      vsnprintf_l1 vsnprintf_l2 (L2Hints.canonical .erased)
      (fun _ _ h => by cases h)
      (by intro _ _ h; simp [rawTableLookup, L2Hints.canonical] at h) vsnprintf_cert2
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := vsnprintf_l1) rfl Entails.rfl hRef
    (arm64AtomBridge_abiLowerSoundTermTpidrWith onExit vsnprintfAtom pl ctx snprintfCcTable
      (snprintfCcC 4 1)
      vsnprintf_hints vsnprintf_l1 envCtx maxCalleeStack calleeStack
      rfl (fun _ hl => hl) hCode hVen vsnprintf_cert1
      hStackLe hCalls hDataRefs)

/-! ## Local WP Macros & Helpers -/

private theorem bv64_add_add (x a b c : BitVec 64) (h : a + b = c) :
    x + a + b = x + c := by
  rw [BitVec.add_assoc, h]

local macro "wp_blk" : tactic =>
  `(tactic| (apply wpBlockTerm_step_erased rfl; simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, List.reverse, List.reverseAux]))

local macro "wp_pure_run" : tactic =>
  `(tactic| repeat wp_pure_fast_step)

local macro "wp_arg_clean" : tactic =>
  `(tactic| simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Val.as64, Val.asInt, Val.asBool, evalCmpPred, W.bits, ↓reduceDIte, BitVec.zero_or])

local macro "wp_br" : tactic =>
  `(tactic| (apply wpOps_nil_erased; apply wpTerm_br_erased))

local macro "wp_cond_t" : tactic =>
  `(tactic| (apply wpOps_nil_erased; refine wpTerm_condBr_true_erased (by wp_arg_clean; decide) ?_))

local macro "wp_cond_f" : tactic =>
  `(tactic| (apply wpOps_nil_erased; refine wpTerm_condBr_false_erased (by wp_arg_clean; decide) ?_))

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

private theorem ptsToU8_to_uninit (a : BitVec 64) (v : BitVec 8) :
    ptsToU8 a .full v ⊢ |==> ptsToUninit a 1 := by
  unfold ptsToU8
  simpa using ptsTo_uninit_of_full a [v]

private theorem encodeLE_w128_zero :
    Val.encodeLE .w128 (.v128 0#128) = Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64 := by
  decide

private theorem ptsTo_pair64_split (addr v1 v2 : BitVec 64) :
    ptsTo addr .full (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) =
      (ptsToU64 addr .full v1 ∗ ptsToU64 (addr + 8#64) .full v2) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp [Arm64.leBytes64])]
  simp [Arm64.leBytes64]

private theorem ptsTo_rep16_zero_as_pair64 (addr : BitVec 64) :
    ptsTo addr .full (List.replicate 16 0#8) =
      (ptsToU64 addr .full 0#64 ∗ ptsToU64 (addr + 8#64) .full 0#64) := by
  have h : List.replicate 16 (0#8 : BitVec 8) = Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64 := by
    decide
  rw [h, ptsTo_pair64_split]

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

private theorem trunc32_zero_and_sign {rv : BitVec 64} (h : rv.truncate 32 = 0#32) :
    (rv &&& 0x80000000#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hi : i < 32
  · have hbit : rv.getLsbD i = false := by
      have := congrArg (fun x => x.getLsbD i) h
      simpa [BitVec.truncate, hi] using this
    simp [hbit]
  · have hmask : (0x80000000#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      have : (0x80000000 : Nat) < 2 ^ i := by
        have h32 : (2 : Nat) ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp [Nat.testBit_lt_two_pow this]
    simp [hmask]

private theorem alloca_split_32 (base : BitVec 64) :
    ptsToUninit base 32 =
      (ptsToUninit base 8 ∗
       ptsToUninit (base + 8#64) 8 ∗
       ptsToUninit (base + 16#64) 8 ∗
       ptsToUninit (base + 24#64) 8) := by
  have h0 : ptsToUninit base 32 = (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 24) :=
    ptsToUninit_add (m := 8) (n := 24) (by decide)
  have h1 : ptsToUninit (base + 8#64) 24 = (ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 16) := by
    rw [show base + 16#64 = (base + 8#64) + 8#64 by bv_omega]
    exact ptsToUninit_add (m := 8) (n := 16) (by decide)
  have h2 : ptsToUninit (base + 16#64) 16 = (ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8) := by
    rw [show base + 24#64 = (base + 16#64) + 8#64 by bv_omega]
    exact ptsToUninit_add (m := 8) (n := 8) (by decide)
  rw [h0, h1, h2]

private theorem alloca_split_40 (base : BitVec 64) :
    ptsToUninit base 40 =
      (ptsToUninit base 8 ∗
       ptsToUninit (base + 8#64) 8 ∗
       ptsToUninit (base + 16#64) 8 ∗
       ptsToUninit (base + 24#64) 8 ∗
       ptsToUninit (base + 32#64) 8) := by
  have h0 : ptsToUninit base 40 = (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 32) :=
    ptsToUninit_add (m := 8) (n := 32) (by decide)
  rw [h0, alloca_split_32 (base + 8#64)]
  simp only [show base + 8#64 + 8#64 = base + 16#64 by bv_omega,
    show base + 8#64 + 16#64 = base + 24#64 by bv_omega,
    show base + 8#64 + 24#64 = base + 32#64 by bv_omega]

private theorem vfprintf_ab_rel {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout vfprintf_hints.frameSize vfprintf_hints.chunks ab) :
    ab 1 = ab 0 + 32#64 ∧ ab 2 = ab 0 + 72#64 ∧ ab 3 = ab 0 + 152#64 := by
  rcases hab with ⟨sp0, _, rfl⟩
  have h0 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑vfprintf_hints.frameSize) 0 vfprintf_hints.chunks).getD
      (-↑vfprintf_hints.frameSize)) = BitVec.ofInt 64 (-312) := by decide
  have h1 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑vfprintf_hints.frameSize) 1 vfprintf_hints.chunks).getD
      (-↑vfprintf_hints.frameSize)) = BitVec.ofInt 64 (-280) := by decide
  have h2 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑vfprintf_hints.frameSize) 2 vfprintf_hints.chunks).getD
      (-↑vfprintf_hints.frameSize)) = BitVec.ofInt 64 (-240) := by decide
  have h3 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑vfprintf_hints.frameSize) 3 vfprintf_hints.chunks).getD
      (-↑vfprintf_hints.frameSize)) = BitVec.ofInt 64 (-160) := by decide
  dsimp only [frameChunksAb]
  rw [h0, h1, h2, h3]
  refine ⟨by bv_omega, by bv_omega, by bv_omega⟩

private theorem vsnprintf_ab_rel {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout vsnprintf_hints.frameSize vsnprintf_hints.chunks ab) :
    ab 1 = ab 0 + 32#64 ∧ ab 2 = ab 0 + 56#64 ∧ ab 3 = ab 0 + 72#64 := by
  rcases hab with ⟨sp0, _, rfl⟩
  have h0 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑vsnprintf_hints.frameSize) 0 vsnprintf_hints.chunks).getD
      (-↑vsnprintf_hints.frameSize)) = BitVec.ofInt 64 (-304) := by decide
  have h1 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑vsnprintf_hints.frameSize) 1 vsnprintf_hints.chunks).getD
      (-↑vsnprintf_hints.frameSize)) = BitVec.ofInt 64 (-272) := by decide
  have h2 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑vsnprintf_hints.frameSize) 2 vsnprintf_hints.chunks).getD
      (-↑vsnprintf_hints.frameSize)) = BitVec.ofInt 64 (-248) := by decide
  have h3 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑vsnprintf_hints.frameSize) 3 vsnprintf_hints.chunks).getD
      (-↑vsnprintf_hints.frameSize)) = BitVec.ofInt 64 (-232) := by decide
  dsimp only [frameChunksAb]
  rw [h0, h1, h2, h3]
  refine ⟨by bv_omega, by bv_omega, by bv_omega⟩

/-! ## Callee V4 Spec Adapters -/

private def vfPrintfCoreDryV4Spec (fmtPtr : BitVec 64) (dqFmt : Dfrac) : V4CallSpec SepProp where
  cc := ccIdC5_1
  pre := fun args =>
    match args with
    | [a0, a1, a2, a3, a4] =>
      match a0, a1, a2, a3, a4 with
      | .int .w64 x0, .int .w64 x1, .int .w64 _, .int .w64 _, .int .w64 _ =>
        ⌜x0 = 0#64 ∧ x1 = fmtPtr⌝ ∗ ptsTo fmtPtr dqFmt u04XFmtBytes
      | _, _, _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret => ⌜ret.truncate 32 = 0#32⌝ ∗ ptsTo fmtPtr dqFmt u04XFmtBytes
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private def vfPrintfCoreEmitV4Spec (fPtr bufPtr fmtPtr apPtr stackPtr grTop : BitVec 64)
    (dqFmt dqArg : Dfrac) (c : BitVec 32) : V4CallSpec SepProp where
  cc := ccIdC5_1
  pre := fun args =>
    match args with
    | [a0, a1, a2, a3, a4] =>
      match a0, a1, a2, a3, a4 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 _, .int .w64 _ =>
        ⌜x0 = fPtr ∧ x1 = fmtPtr ∧ x2 = apPtr ∧
          fPtr ≠ 0#64 ∧ c.toNat ≤ 0x1F ∧ fmtPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        SnBufFileOwn fPtr bufPtr [] ∗
        ptsToU64 apPtr .full stackPtr ∗
        ptsToU64 (apPtr + 8#64) .full grTop ∗
        ptsToU32 (apPtr + 24#64) .full 0xffffffd8#32 ∗
        ptsToU32 (grTop - 40#64) dqArg c
      | _, _, _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret =>
        ⌜ret.truncate 32 = 8#32⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        SnBufFileOwn fPtr bufPtr (u04XBodyBytes c) ∗
        ptsToU64 apPtr .full stackPtr ∗
        ptsToU64 (apPtr + 8#64) .full grTop ∗
        ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
        ptsToU32 (grTop - 40#64) dqArg c
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private def vfTowriteV4Spec (fPtr bufPtr : BitVec 64) : V4CallSpec SepProp where
  cc := ccIdC1_1
  pre := fun args =>
    match args with
    | [a0] =>
      match a0 with
      | .int .w64 x0 =>
        ⌜x0 = fPtr⌝ ∗
        ptsToU32 fPtr .full 0#32 ∗
        ptsTo (fPtr + 8#64) .full (List.replicate 16 0#8) ∗
        ptsTo (fPtr + 32#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
        ptsToU64 (fPtr + 56#64) .full 0#64 ∗
        ptsToU64 (fPtr + 88#64) .full bufPtr ∗
        ptsToU64 (fPtr + 96#64) .full 80#64 ∗
        ptsToU32 (fPtr + 136#64) .full 0#32
      | _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret =>
        ⌜ret = 0#64⌝ ∗
        ptsToU32 fPtr .full 0#32 ∗
        ptsTo (fPtr + 8#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
        ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
        ptsToU64 (fPtr + 40#64) .full bufPtr ∗
        ptsToU64 (fPtr + 56#64) .full bufPtr ∗
        ptsToU64 (fPtr + 88#64) .full bufPtr ∗
        ptsToU64 (fPtr + 96#64) .full 80#64 ∗
        ptsToU32 (fPtr + 136#64) .full 0xffffffff#32
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private def vfSnWriteFlushV4Spec (fPtr cPtr bufPtr dstPtr : BitVec 64)
    (written : List (BitVec 8)) (remCap : Nat) : V4CallSpec SepProp where
  cc := ccIdC3_1
  pre := fun args =>
    match args with
    | [a0, a1, a2] =>
      match a0, a1, a2 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2 =>
        ⌜x0 = fPtr ∧ x1 = 0#64 ∧ x2 = 0#64 ∧
          1 ≤ written.length ∧ written.length ≤ remCap ∧
          remCap < 2 ^ 64 ∧
          bufPtr.toNat + written.length ≤ 2 ^ 64 ∧
          dstPtr.toNat + (written.length + 1) ≤ 2 ^ 64⌝ ∗
        ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 written.length) ∗
        ptsToU64 (fPtr + 56#64) .full bufPtr ∗
        ptsToU64 (fPtr + 88#64) .full bufPtr ∗
        ptsToU64 (fPtr + 152#64) .full cPtr ∗
        ptsToU64 cPtr .full dstPtr ∗
        ptsToU64 (cPtr + 8#64) .full (BitVec.ofNat 64 remCap) ∗
        ptsTo bufPtr .full written ∗
        ptsToUninit dstPtr (written.length + 1)
      | _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret =>
        ⌜ret = 0#64⌝ ∗
        ptsToU64 (fPtr + 40#64) .full bufPtr ∗
        ptsToU64 (fPtr + 56#64) .full bufPtr ∗
        ptsToU64 (fPtr + 88#64) .full bufPtr ∗
        ptsToU64 (fPtr + 152#64) .full cPtr ∗
        ptsToU64 cPtr .full (dstPtr + BitVec.ofNat 64 written.length) ∗
        ptsToU64 (cPtr + 8#64) .full (BitVec.ofNat 64 (remCap - written.length)) ∗
        ptsTo bufPtr .full written ∗
        ptsTo dstPtr .full (written ++ [0#8])
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private def vfprintfV4Spec (pl : LinkPlacement)
    (fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) : V4CallSpec SepProp where
  cc := ccIdC3_1
  pre := fun args =>
    match args with
    | [a0, a1, a2] =>
      match a0, a1, a2 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2 =>
        ⌜x0 = fPtr ∧ x1 = fmtPtr ∧ x2 = apPtr ∧
          fPtr ≠ 0#64 ∧ savedBuf ≠ 0#64 ∧ c.toNat ≤ 0x1F ∧
          fmtPtr.toNat + 9 ≤ 2 ^ 64 ∧ dstPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        ptsToU32 fPtr .full 0#32 ∗
        ptsTo (fPtr + 8#64) .full (List.replicate 16 0#8) ∗
        ptsTo (fPtr + 32#64) .full (List.replicate 16 0#8) ∗
        ptsToU64 (fPtr + 56#64) .full 0#64 ∗
        ptsToU64 (fPtr + 72#64) .full (pl.atomAddr sn_writeAtom.id) ∗
        ptsToU64 (fPtr + 88#64) .full savedBuf ∗
        ptsToU64 (fPtr + 96#64) .full 0#64 ∗
        ptsToU32 (fPtr + 136#64) .full 0#32 ∗
        ptsToU32 (fPtr + 140#64) .full 0xffffffff#32 ∗
        ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
        ptsToU64 (fPtr + 152#64) .full cPtr ∗
        ptsToU64 cPtr .full dstPtr ∗
        ptsToU64 (cPtr + 8#64) .full 8#64 ∗
        VaListOwn apPtr stackPtr grTop vrTop 0xffffffd8#32 vrOffs ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsToUninit dstPtr 9
      | _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret =>
        ⌜ret.truncate 32 = 8#32⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        ptsToU32 fPtr .full 0#32 ∗
        ptsTo (fPtr + 8#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
        ptsTo (fPtr + 32#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
        ptsToU64 (fPtr + 56#64) .full 0#64 ∗
        ptsToU64 (fPtr + 72#64) .full (pl.atomAddr sn_writeAtom.id) ∗
        ptsTo (fPtr + 88#64) .full (Arm64.leBytes64 savedBuf ++ Arm64.leBytes64 0#64) ∗
        ptsToU32 (fPtr + 136#64) .full 0xffffffff#32 ∗
        ptsToU32 (fPtr + 140#64) .full 0xffffffff#32 ∗
        ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
        ptsToU64 (fPtr + 152#64) .full cPtr ∗
        ptsToU64 cPtr .full (dstPtr + 8#64) ∗
        ptsToU64 (cPtr + 8#64) .full 0#64 ∗
        VaListOwn apPtr stackPtr grTop vrTop 0xffffffd8#32 vrOffs ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsTo dstPtr .full (u04XBytes c)
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private instance sepNoTpidr_vfprintfV4Spec_pre (pl : LinkPlacement)
    (fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) (args : List Val) :
    SepNoTpidr ((vfprintfV4Spec pl fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).pre args) := by
  dsimp only [vfprintfV4Spec]
  rcases args with _ | ⟨a0, args1⟩; · infer_instance
  rcases args1 with _ | ⟨a1, args2⟩; · infer_instance
  rcases args2 with _ | ⟨a2, args3⟩; · infer_instance
  rcases args3 with _ | ⟨_, _⟩
  · cases a0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try infer_instance
    cases a1 <;> try infer_instance
    rename_i w1 _; cases w1 <;> try infer_instance
    cases a2 <;> try infer_instance
    rename_i w2 _; cases w2 <;> try (unfold ptsToU64 ptsToU32; infer_instance)
  · infer_instance

private instance sepNoTpidr_vfprintfV4Spec_post (pl : LinkPlacement)
    (fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) (args rets : List Val) :
    SepNoTpidr ((vfprintfV4Spec pl fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).post args rets) := by
  dsimp only [vfprintfV4Spec]
  rcases rets with _ | ⟨r0, rets1⟩; · infer_instance
  rcases rets1 with _ | ⟨_, _⟩
  · cases r0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try (unfold ptsToU64 ptsToU32; infer_instance)
  · infer_instance

/-! ## 1. `vfprintf` (`vfprintfAtom`) -/

public theorem vfprintf_u04X_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hvf : ctx ⊢ CodeAtomLoaded vfprintfAtom pl)
    (hpc : ctx ⊢ CodeAtomLoaded printf_coreAtom pl)
    (hfw : ctx ⊢ CodeAtomLoaded fwritexAtom pl)
    (hpop : ctx ⊢ CodeAtomLoaded pop_argAtom pl)
    (hpad : ctx ⊢ CodeAtomLoaded pad_part_0Atom pl)
    (htw : ctx ⊢ CodeAtomLoaded towriteAtom pl)
    (hsnw : ctx ⊢ CodeAtomLoaded sn_writeAtom pl)
    (hstates : ctx ⊢ RODataAtomLoaded statesAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded vfprintf_printf_coreAtom pl)
    (hpopjt : ctx ⊢ RODataAtomLoaded vfprintf_pop_argAtom pl)
    (hxdigits : ctx ⊢ RODataAtomLoaded xdigitsAtom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx snprintfMemsetUninitSpec)
    (fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr vfprintfAtom.id) ctx
      (vfprintfU04XSpec pl fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccIdC5_1 ∧
          (spec = vfPrintfCoreDryV4Spec fmtPtr dqFmt ∨
           ∃ bufPtr' apPtr',
             spec = vfPrintfCoreEmitV4Spec fPtr bufPtr' fmtPtr apPtr' stackPtr grTop dqFmt dqArg c)) ∨
        (sym = 1 ∧ cc = ccIdC1_1 ∧ ∃ bufPtr', spec = vfTowriteV4Spec fPtr bufPtr')
      callsInd := fun tgt cc spec =>
        tgt = pl.atomAddr sn_writeAtom.id ∧ cc = ccIdC3_1 ∧
        ∃ bufPtr', spec = vfSnWriteFlushV4Spec fPtr cPtr bufPtr' dstPtr (u04XBodyBytes c) 8
      symAddr := fun _ => 0#64 }
  have hLower := vfprintf_lower (onExit := onExit) pl ctx envCtx 592 (fun d => d.stackNeed)
    (indCalleeStack := fun d => d.stackNeed)
    hvf (emp_to_ven_none hpl)
    (by
      intro d hd
      simp only [vfprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide)
    (by
      intro d hd
      simp only [vfprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; decide)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [vfprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · -- sym 0: printf_coreAtom (ccId 15, stackNeed 592)
        have hccEq : calleeCc = snprintfCcC 5 1 := by
          dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
          injection hcc with h; exact h.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 5 1 592 := by
          simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig; exact hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        change ctx ⊢ FnSpecAt onExit (pl.atomAddr printf_coreAtom.id) (V4CallSpec.toCallSpec (CallSig.c 5 1 592) spec)
        rcases hcall with ⟨_, _, rfl | ⟨bufPtr', apPtr', rfl⟩⟩ | ⟨h0, _⟩
        · refine fnSpecAt_v4_of_abiCallOk_bupd_pre (abi := printfCoreU04XDrySpec fmtPtr dqFmt)
            (by simp [printfCoreU04XDrySpec, CallSig.c]) (fun rb => ?_) (fun rb rb' _ => ?_)
            (printf_core_u04X_dry_abi_ok hpl hpc hstates hjt fmtPtr dqFmt)
          · change (vfPrintfCoreDryV4Spec fmtPtr dqFmt).pre
                [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] ⊢
              |==> (printfCoreU04XDrySpec fmtPtr dqFmt).pre rb
            dsimp only [vfPrintfCoreDryV4Spec, printfCoreU04XDrySpec]; exact bupd_intro _
          · change (printfCoreU04XDrySpec fmtPtr dqFmt).post rb rb' ⊢
              (vfPrintfCoreDryV4Spec fmtPtr dqFmt).post
                [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] [.int .w64 rb'.x0]
            dsimp only [vfPrintfCoreDryV4Spec, printfCoreU04XDrySpec]; exact Entails.rfl
        · refine fnSpecAt_v4_of_abiCallOk_bupd_pre
            (abi := printfCoreU04XEmitSpec fPtr bufPtr' fmtPtr apPtr' stackPtr grTop dqFmt dqArg c)
            (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_)
            (printf_core_u04X_emit_abi_ok hpl hpc hfw hpop hpad hstates hjt hpopjt hxdigits
              hmemcpy hmemset fPtr bufPtr' fmtPtr apPtr' stackPtr grTop dqFmt dqArg c)
          · change (vfPrintfCoreEmitV4Spec fPtr bufPtr' fmtPtr apPtr' stackPtr grTop dqFmt dqArg c).pre
                [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] ⊢
              |==> (printfCoreU04XEmitSpec fPtr bufPtr' fmtPtr apPtr' stackPtr grTop dqFmt dqArg c).pre rb
            dsimp only [vfPrintfCoreEmitV4Spec, printfCoreU04XEmitSpec]; exact bupd_intro _
          · change (printfCoreU04XEmitSpec fPtr bufPtr' fmtPtr apPtr' stackPtr grTop dqFmt dqArg c).post rb rb' ⊢
              (vfPrintfCoreEmitV4Spec fPtr bufPtr' fmtPtr apPtr' stackPtr grTop dqFmt dqArg c).post
                [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] [.int .w64 rb'.x0]
            dsimp only [vfPrintfCoreEmitV4Spec, printfCoreU04XEmitSpec]; exact Entails.rfl
        · cases h0
      · -- sym 1: __towrite (ccId 11, stackNeed 0)
        have hccEq : calleeCc = snprintfCcC 1 1 := by
          dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
          injection hcc with h; exact h.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 1 1 0 := by
          simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig; exact hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        change ctx ⊢ FnSpecAt onExit (pl.symAddr "__towrite") (V4CallSpec.toCallSpec (CallSig.c 1 1 0) spec)
        rcases hcall with ⟨h0, _⟩ | ⟨_, _, bufPtr', rfl⟩
        · cases h0
        · refine fnSpecAt_v4_of_abiCallOk_bupd_pre (abi := towriteSpec fPtr bufPtr')
            (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_)
            (sn_abiCallOk_sym hpl.sym_towrite (towrite_abi_ok hpl htw fPtr bufPtr'))
          · change (vfTowriteV4Spec fPtr bufPtr').pre [.int .w64 rb.x0] ⊢
              |==> (towriteSpec fPtr bufPtr').pre rb
            dsimp only [vfTowriteV4Spec, towriteSpec]; exact bupd_intro _
          · change (towriteSpec fPtr bufPtr').post rb rb' ⊢
              (vfTowriteV4Spec fPtr bufPtr').post [.int .w64 rb.x0] [.int .w64 rb'.x0]
            dsimp only [vfTowriteV4Spec, towriteSpec]; exact Entails.rfl)
    (hCallsInd := by
      intro desc calleeCc sig tgt spec hmem hcc hsig hcall
      simp only [vfprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      have hccEq : calleeCc = snprintfCcC 3 1 := by
        dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
        injection hcc with h; exact h.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 3 1 64 := by
        simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig; exact hsig.symm
      subst hsigEq
      rcases hcall with ⟨rfl, _, bufPtr', rfl⟩
      refine fnSpecAt_v4_of_abiCallOk_bupd_pre
        (abi := snWriteFlushSpec fPtr cPtr bufPtr' dstPtr (u04XBodyBytes c) 8)
        (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_)
        (sn_write_flush_abi_ok hpl hsnw hmemcpy fPtr cPtr bufPtr' dstPtr (u04XBodyBytes c) 8)
      · change (vfSnWriteFlushV4Spec fPtr cPtr bufPtr' dstPtr (u04XBodyBytes c) 8).pre
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
          |==> (snWriteFlushSpec fPtr cPtr bufPtr' dstPtr (u04XBodyBytes c) 8).pre rb
        dsimp only [vfSnWriteFlushV4Spec, snWriteFlushSpec]; exact bupd_intro _
      · change (snWriteFlushSpec fPtr cPtr bufPtr' dstPtr (u04XBodyBytes c) 8).post rb rb' ⊢
          (vfSnWriteFlushV4Spec fPtr cPtr bufPtr' dstPtr (u04XBodyBytes c) 8).post
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
        dsimp only [vfSnWriteFlushV4Spec, snWriteFlushSpec]; exact Entails.rfl)
  refine abiCallOk_of_v4_noTpidr
    (spec := vfprintfV4Spec pl fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c)
    (target := vfprintfU04XSpec pl fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c)
    (by simp [vfprintf_hints, vfprintfU04XSpec]) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun _ args ab hab => ?_)
  · change (vfprintfU04XSpec pl fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).pre rb ⊢
      (vfprintfV4Spec pl fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).pre
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
    dsimp only [vfprintfU04XSpec, vfprintfV4Spec]; exact Entails.rfl
  · change (vfprintfV4Spec pl fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).post
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0] ⊢
      (vfprintfU04XSpec pl fPtr cPtr dstPtr savedBuf fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).post rb rb'
    dsimp only [vfprintfU04XSpec, vfprintfV4Spec]; exact Entails.rfl
  · obtain ⟨hab1, hab2, hab3⟩ := vfprintf_ab_rel hab
    have hab1_show : ab (0 + 1) = ab 0 + 32#64 := hab1
    have hab2_show : ab (0 + 1 + 1) = ab 0 + 72#64 := hab2
    have hab3_show : ab (0 + 1 + 1 + 1) = ab 0 + 152#64 := hab3
    rcases args with _ | ⟨a0, args1⟩
    · dsimp only [vfprintfV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args1 with _ | ⟨a1, args2⟩
    · dsimp only [vfprintfV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args2 with _ | ⟨a2, args3⟩
    · dsimp only [vfprintfV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args3 with _ | ⟨_, _⟩
    rotate_left
    · dsimp only [vfprintfV4Spec]; exact pure_sepConj_elim_left False.elim
    cases a0 <;> try (dsimp only [vfprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w0 x0
    cases w0 <;> try (dsimp only [vfprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a1 <;> try (dsimp only [vfprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w1 x1
    cases w1 <;> try (dsimp only [vfprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a2 <;> try (dsimp only [vfprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w2 x2
    cases w2 <;> try (dsimp only [vfprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    dsimp only [vfprintfV4Spec]
    conv => lhs; simp only [vfprintf_l2, allocaRes, allocaResAux, sepConj_emp, sepConj_assoc]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜x0 = fPtr ∧ x1 = fmtPtr ∧ x2 = apPtr ∧
        fPtr ≠ 0#64 ∧ savedBuf ≠ 0#64 ∧ c.toNat ≤ 0x1F ∧
        fmtPtr.toNat + 9 ≤ 2 ^ 64 ∧ dstPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hf_ne, hsb_ne, hc_le, hfmt_va, hdst_va⟩ => ?_)
    subst x0; subst x1; subst x2
    -- Extract USER_VA bounds for ab 0 (gives ab 2 ≠ 0) and ab 2 (gives (ab 2).toNat + 80 < 2^64)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 32 ∗ _)
      (Entails.trans (sepConj_mono (assert_pure_left (ptsToUninit_va_bound (by decide : 0 < 32))) Entails.rfl)
        (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hab0_uva => ?_)))
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab (0 + 1 + 1)) 80 ∗ _)
      (Entails.trans (sepConj_mono (assert_pure_left (ptsToUninit_va_bound (by decide : 0 < 80))) Entails.rfl)
        (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hab2_uva => ?_)))
    have hab2_va : (ab 0 + 72#64).toNat + 80 < 2 ^ 64 := by
      rw [← hab2_show]
      unfold USER_VA_LIMIT at hab2_uva; omega
    have hab2_ne : ab 0 + 72#64 ≠ 0#64 := by
      intro h0
      have hnat : (ab 0 + 72#64).toNat = 0 := by rw [h0]; rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      unfold USER_VA_LIMIT at hab0_uva
      omega
    rw [hab1_show, hab2_show, hab3_show,
      alloca_split_32 (ab 0), alloca_split_40 (ab 0 + 32#64),
      vaList_as_words (apPtr := apPtr)]
    simp only [show ab 0 + 32#64 + 8#64 = ab 0 + 40#64 by bv_omega,
      show ab 0 + 32#64 + 16#64 = ab 0 + 48#64 by bv_omega,
      show ab 0 + 32#64 + 24#64 = ab 0 + 56#64 by bv_omega,
      show ab 0 + 32#64 + 32#64 = ab 0 + 64#64 by bv_omega]
    -- Block 0: copy apPtr -> ab 0, zero nl_type (ab 0 + 32..64), call printf_core dry-run
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := apPtr) (dq := .full) (v := stackPtr)
      (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := apPtr + 8#64) (dq := .full) (v := grTop)
      (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0) (v := stackPtr)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 8#64) (v := grTop)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := apPtr + 16#64) (dq := .full) (v := vrTop)
      (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := apPtr + 24#64) (dq := .full)
      (v := vrOffs ++ 0xffffffd8#32) (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 16#64) (v := vrTop)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 24#64)
      (v := vrOffs ++ 0xffffffd8#32) (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 32#64) (v := 0#64)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 40#64) (v := 0#64)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 48#64) (v := 0#64)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 56#64) (v := 0#64)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 64#64) (v := 0#64)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    -- Call sym 0: printf_core dry-run
    refine Entails.trans ?_
      (wpOps_cons_call_erased (spec := vfPrintfCoreDryV4Spec fmtPtr dqFmt)
        (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
        (P := ptsToU64 (ab 0 + 64#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 56#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 40#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 32#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 24#64) .full (vrOffs ++ 0xffffffd8#32) ∗
          ptsToU64 (ab 0 + 16#64) .full vrTop ∗
          ptsToU64 (ab 0 + 8#64) .full grTop ∗
          ptsToU64 (ab 0) .full stackPtr ∗
          ptsToU64 apPtr .full stackPtr ∗
          ptsToU64 (apPtr + 8#64) .full grTop ∗
          ptsToU64 (apPtr + 16#64) .full vrTop ∗
          ptsToU64 (apPtr + 24#64) .full (vrOffs ++ 0xffffffd8#32) ∗
          ptsToUninit (ab 0 + 72#64) 80 ∗
          ptsToUninit (ab 0 + 152#64) 160 ∗
          ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ⌜(ab 0 + 32#64).toNat + 40 ≤ 2 ^ 64⌝ ∗
          ⌜(ab 0 + 72#64).toNat + 80 ≤ 2 ^ 64⌝ ∗
          ⌜(ab 0 + 152#64).toNat + 160 ≤ 2 ^ 64⌝ ∗
          ptsToU32 fPtr .full 0#32 ∗
          ptsTo (fPtr + 8#64) .full (List.replicate 16 0#8) ∗
          ptsTo (fPtr + 32#64) .full (List.replicate 16 0#8) ∗
          ptsToU64 (fPtr + 56#64) .full 0#64 ∗
          ptsToU64 (fPtr + 72#64) .full (pl.atomAddr sn_writeAtom.id) ∗
          ptsToU64 (fPtr + 88#64) .full savedBuf ∗
          ptsToU64 (fPtr + 96#64) .full 0#64 ∗
          ptsToU32 (fPtr + 136#64) .full 0#32 ∗
          ptsToU32 (fPtr + 140#64) .full 0xffffffff#32 ∗
          ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
          ptsToU64 (fPtr + 152#64) .full cPtr ∗
          ptsToU64 cPtr .full dstPtr ∗
          ptsToU64 (cPtr + 8#64) .full 8#64 ∗
          ptsToU32 (grTop - 40#64) dqArg c ∗
          ptsToUninit dstPtr 9)
        fun rets => ?_)
    · dsimp only [vfPrintfCoreDryV4Spec]; wp_arg_clean
      refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' ⟨trivial, trivial⟩ Entails.rfl) Entails.rfl)
      sep_perm
    · rcases rets with _ | ⟨r0, rets1⟩
      · dsimp only [vfPrintfCoreDryV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      rcases rets1 with _ | ⟨_, _⟩
      rotate_left
      · dsimp only [vfPrintfCoreDryV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      cases r0 <;> try (dsimp only [vfPrintfCoreDryV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      rename_i wr rv_dry
      cases wr <;> try (dsimp only [vfPrintfCoreDryV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      dsimp only [vfPrintfCoreDryV4Spec]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rv_dry.truncate 32 = 0#32⌝ ∗ _)
        (pure_sepConj_elim_left fun hdry0 => ?_)
      wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased (by wp_arg_clean; simp [trunc32_zero_and_sign hdry0]) ?_
      -- Block 1: load lock at fPtr + 140 = 0xffffffff -> b2
      wp_blk; wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr + 140#64) (dq := .full)
        (v := 0xffffffff#32) (by wp_arg_clean) ?_)
      wp_pure_run; wp_cond_f
      -- Block 2: load flags (0) and buf_size (0), store flags & ~0x20 (0), buf_size == 0 -> b3
      wp_blk
      refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr) (dq := .full) (v := 0#32)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 96#64) (dq := .full) (v := 0#64)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU32_full (addr := fPtr) (old := 0#32) (v := 0#32)
        (by wp_arg_clean) (by wp_arg_clean; decide) ?_)
      wp_pure_run; wp_cond_f
      -- Block 3: install internal_buf (ab 0 + 72, size 80), call __towrite(fPtr) -> b4
      rw [ptsTo_rep16_zero_as_pair64 (fPtr + 32#64),
          show fPtr + 32#64 + 8#64 = fPtr + 40#64 by bv_omega]
      wp_blk; wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 32#64) (old := 0#64) (v := 0#64)
        (by wp_arg_clean) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 40#64) (old := 0#64) (v := 0#64)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 56#64) (old := 0#64) (v := 0#64)
        (by wp_arg_clean) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 88#64) (dq := .full) (v := savedBuf)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 88#64) (old := savedBuf)
        (v := ab 0 + 72#64) (by wp_arg_clean) (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 96#64) (old := 0#64)
        (v := 80#64) (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      -- Call sym 1: __towrite(fPtr) with bufPtr := ab 0 + 72#64
      refine Entails.trans ?_
        (wpOps_cons_call_erased (spec := vfTowriteV4Spec fPtr (ab 0 + 72#64))
          (Or.inr ⟨rfl, rfl, ab 0 + 72#64, rfl⟩)
          (P := ptsTo fmtPtr dqFmt u04XFmtBytes ∗
            ptsToU64 (ab 0 + 64#64) .full 0#64 ∗
            ptsToU64 (ab 0 + 56#64) .full 0#64 ∗
            ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
            ptsToU64 (ab 0 + 40#64) .full 0#64 ∗
            ptsToU64 (ab 0 + 32#64) .full 0#64 ∗
            ptsToU64 (ab 0 + 24#64) .full (vrOffs ++ 0xffffffd8#32) ∗
            ptsToU64 (ab 0 + 16#64) .full vrTop ∗
            ptsToU64 (ab 0 + 8#64) .full grTop ∗
            ptsToU64 (ab 0) .full stackPtr ∗
            ptsToU64 apPtr .full stackPtr ∗
            ptsToU64 (apPtr + 8#64) .full grTop ∗
            ptsToU64 (apPtr + 16#64) .full vrTop ∗
            ptsToU64 (apPtr + 24#64) .full (vrOffs ++ 0xffffffd8#32) ∗
            ptsToUninit (ab 0 + 72#64) 80 ∗
            ptsToUninit (ab 0 + 152#64) 160 ∗
            ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
            ⌜(ab 0 + 32#64).toNat + 40 ≤ 2 ^ 64⌝ ∗
            ⌜(ab 0 + 72#64).toNat + 80 ≤ 2 ^ 64⌝ ∗
            ⌜(ab 0 + 152#64).toNat + 160 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (fPtr + 72#64) .full (pl.atomAddr sn_writeAtom.id) ∗
            ptsToU32 (fPtr + 140#64) .full 0xffffffff#32 ∗
            ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
            ptsToU64 (fPtr + 152#64) .full cPtr ∗
            ptsToU64 cPtr .full dstPtr ∗
            ptsToU64 (cPtr + 8#64) .full 8#64 ∗
            ptsToU32 (grTop - 40#64) dqArg c ∗
            ptsToUninit dstPtr 9)
          fun rets => ?_)
      · dsimp only [vfTowriteV4Spec]; wp_arg_clean
        rw [ptsTo_pair64_split (fPtr + 32#64) 0#64 0#64,
            show fPtr + 32#64 + 8#64 = fPtr + 40#64 by bv_omega]
        refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' trivial Entails.rfl) Entails.rfl)
        sep_perm
      · rcases rets with _ | ⟨r0, rets1⟩
        · dsimp only [vfTowriteV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
        rcases rets1 with _ | ⟨_, _⟩
        rotate_left
        · dsimp only [vfTowriteV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
        cases r0 <;> try (dsimp only [vfTowriteV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
        rename_i wr rv_tw
        cases wr <;> try (dsimp only [vfTowriteV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
        dsimp only [vfTowriteV4Spec]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜rv_tw = 0#64⌝ ∗ _)
          (pure_sepConj_elim_left fun htw0 => ?_)
        subst rv_tw
        wp_pure_run; wp_cond_f
        -- Block 4 -> Block 7: call printf_core emit pass
        wp_blk; wp_br
        wp_blk; wp_pure_run
        rw [ptsToU64_concat_u32 (ab 0 + 24#64) vrOffs 0xffffffd8#32,
            show ab 0 + 24#64 + 4#64 = ab 0 + 28#64 by bv_omega]
        refine Entails.trans ?_
          (wpOps_cons_call_erased
            (spec := vfPrintfCoreEmitV4Spec fPtr (ab 0 + 72#64) fmtPtr (ab 0) stackPtr grTop dqFmt dqArg c)
            (Or.inl ⟨rfl, rfl, Or.inr ⟨ab 0 + 72#64, ab 0, rfl⟩⟩)
            (P := ptsToU32 (ab 0 + 28#64) .full vrOffs ∗
              ptsToU64 (ab 0 + 64#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 56#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 40#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 32#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 16#64) .full vrTop ∗
              ptsToU64 apPtr .full stackPtr ∗
              ptsToU64 (apPtr + 8#64) .full grTop ∗
              ptsToU64 (apPtr + 16#64) .full vrTop ∗
              ptsToU64 (apPtr + 24#64) .full (vrOffs ++ 0xffffffd8#32) ∗
              ptsToUninit (ab 0 + 152#64) 160 ∗
              ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
              ⌜(ab 0 + 32#64).toNat + 40 ≤ 2 ^ 64⌝ ∗
              ⌜(ab 0 + 72#64).toNat + 80 ≤ 2 ^ 64⌝ ∗
              ⌜(ab 0 + 152#64).toNat + 160 ≤ 2 ^ 64⌝ ∗
              ptsTo (fPtr + 8#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
              ptsToU64 (fPtr + 56#64) .full (ab 0 + 72#64) ∗
              ptsToU64 (fPtr + 72#64) .full (pl.atomAddr sn_writeAtom.id) ∗
              ptsToU64 (fPtr + 88#64) .full (ab 0 + 72#64) ∗
              ptsToU64 (fPtr + 96#64) .full 80#64 ∗
              ptsToU32 (fPtr + 136#64) .full 0xffffffff#32 ∗
              ptsToU32 (fPtr + 140#64) .full 0xffffffff#32 ∗
              ptsToU64 (fPtr + 152#64) .full cPtr ∗
              ptsToU64 cPtr .full dstPtr ∗
              ptsToU64 (cPtr + 8#64) .full 8#64 ∗
              ptsToUninit dstPtr 9)
            fun rets => ?_)
        · dsimp only [vfPrintfCoreEmitV4Spec]; wp_arg_clean
          rw [sn_bufFile_nil_eq hab2_va]
          refine Entails.trans ?_ (sepConj_mono (pure_sep_intro'
            ⟨trivial, trivial, by bv_omega, hf_ne, hc_le, hfmt_va⟩ Entails.rfl) Entails.rfl)
          sep_perm
        · rcases rets with _ | ⟨r0, rets1⟩
          · dsimp only [vfPrintfCoreEmitV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
          rcases rets1 with _ | ⟨_, _⟩
          rotate_left
          · dsimp only [vfPrintfCoreEmitV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
          cases r0 <;> try (dsimp only [vfPrintfCoreEmitV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
          rename_i wr rv_emit
          cases wr <;> try (dsimp only [vfPrintfCoreEmitV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
          dsimp only [vfPrintfCoreEmitV4Spec]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜rv_emit.truncate 32 = 8#32⌝ ∗ _)
            (pure_sepConj_elim_left fun hemit8 => ?_)
          wp_pure_run; wp_br
          -- Block 8: savedBuf != 0 -> b9
          wp_blk; wp_pure_run
          apply wpOps_nil_erased
          refine wpTerm_condBr_false_erased (by wp_arg_clean; simp [hsb_ne]) ?_
          -- Block 9: load f->write = pl.atomAddr sn_writeAtom.id, indirect call sn_write(fPtr, 0, 0)
          wp_blk; wp_pure_run
          refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 72#64) (dq := .full)
            (v := pl.atomAddr sn_writeAtom.id) (by wp_arg_clean) ?_)
          wp_pure_run
          rw [sn_bufFile_eq (written := u04XBodyBytes c) (by rw [u04XBodyBytes_length]; omega) hab2_va, u04XBodyBytes_length]
          refine Entails.trans ?_
            (wpOps_cons_callInd_erased (tgt := pl.atomAddr sn_writeAtom.id)
              (spec := vfSnWriteFlushV4Spec fPtr cPtr (ab 0 + 72#64) dstPtr (u04XBodyBytes c) 8)
              (by wp_arg_clean)
              ⟨rfl, rfl, ab 0 + 72#64, rfl⟩
              (P := ptsToU32 fPtr .full 0#32 ∗
                ptsToU64 (fPtr + 32#64) .full (ab 0 + 72#64 + 80#64) ∗
                ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
                ptsToUninit (ab 0 + 72#64 + 8#64) (80 - 8) ∗
                ptsTo fmtPtr dqFmt u04XFmtBytes ∗
                ptsToU64 (ab 0) .full stackPtr ∗
                ptsToU64 (ab 0 + 8#64) .full grTop ∗
                ptsToU32 (ab 0 + 24#64) .full 0xffffffe0#32 ∗
                ptsToU32 (grTop - 40#64) dqArg c ∗
                ptsToU32 (ab 0 + 28#64) .full vrOffs ∗
                ptsToU64 (ab 0 + 64#64) .full 0#64 ∗
                ptsToU64 (ab 0 + 56#64) .full 0#64 ∗
                ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
                ptsToU64 (ab 0 + 40#64) .full 0#64 ∗
                ptsToU64 (ab 0 + 32#64) .full 0#64 ∗
                ptsToU64 (ab 0 + 16#64) .full vrTop ∗
                ptsToU64 apPtr .full stackPtr ∗
                ptsToU64 (apPtr + 8#64) .full grTop ∗
                ptsToU64 (apPtr + 16#64) .full vrTop ∗
                ptsToU64 (apPtr + 24#64) .full (vrOffs ++ 0xffffffd8#32) ∗
                ptsToUninit (ab 0 + 152#64) 160 ∗
                ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
                ⌜(ab 0 + 32#64).toNat + 40 ≤ 2 ^ 64⌝ ∗
                ⌜(ab 0 + 72#64).toNat + 80 ≤ 2 ^ 64⌝ ∗
                ⌜(ab 0 + 152#64).toNat + 160 ≤ 2 ^ 64⌝ ∗
                ptsTo (fPtr + 8#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
                ptsToU64 (fPtr + 72#64) .full (pl.atomAddr sn_writeAtom.id) ∗
                ptsToU64 (fPtr + 96#64) .full 80#64 ∗
                ptsToU32 (fPtr + 136#64) .full 0xffffffff#32 ∗
                ptsToU32 (fPtr + 140#64) .full 0xffffffff#32)
              fun rets => ?_)
          · dsimp only [vfSnWriteFlushV4Spec]; wp_arg_clean
            rw [u04XBodyBytes_length]
            refine Entails.trans ?_ (sepConj_mono (pure_sep_intro'
              ⟨trivial, trivial, trivial, by decide, by decide, by decide, by omega, hdst_va⟩ Entails.rfl) Entails.rfl)
            sep_perm
          · rcases rets with _ | ⟨r0, rets1⟩
            · dsimp only [vfSnWriteFlushV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
            rcases rets1 with _ | ⟨_, _⟩
            rotate_left
            · dsimp only [vfSnWriteFlushV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
            cases r0 <;> try (dsimp only [vfSnWriteFlushV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
            rename_i wr rv_snw
            cases wr <;> try (dsimp only [vfSnWriteFlushV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
            dsimp only [vfSnWriteFlushV4Spec]
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, u04XBodyBytes_length]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜rv_snw = 0#64⌝ ∗ _)
              (pure_sepConj_elim_left fun hsnw0 => ?_)
            subst rv_snw
            wp_pure_run
            refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 56#64)
              (old := ab 0 + 72#64) (v := 0#64) (by wp_arg_clean) (by wp_arg_clean) ?_)
            refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 40#64) (dq := .full)
              (v := ab 0 + 72#64) (by wp_arg_clean) ?_)
            wp_pure_run
            -- Combine fPtr + 32 and fPtr + 40 into 16 bytes for w128 store
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (fPtr + 32#64) .full (ab 0 + 72#64 + 80#64) ∗
               ptsToU64 (fPtr + 40#64) .full (ab 0 + 72#64)) ∗ _) ?_
            rw [show fPtr + 40#64 = (fPtr + 32#64) + 8#64 by bv_omega,
                ← ptsTo_pair64_split (fPtr + 32#64)]
            refine Entails.trans (by sep_perm) (wpOps_cons_store_full_erased (addr := fPtr + 32#64)
              (oldBs := Arm64.leBytes64 (ab 0 + 72#64 + 80#64) ++ Arm64.leBytes64 (ab 0 + 72#64))
              (by wp_arg_clean) (by simp [Arm64.leBytes64]) ?_)
            rw [show envGet _ 0 = .v128 0#128 by rfl, encodeLE_w128_zero]
            refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 88#64)
              (old := ab 0 + 72#64) (v := savedBuf) (by wp_arg_clean) (by wp_arg_clean) ?_)
            refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 96#64)
              (old := 80#64) (v := 0#64) (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
            wp_br
            -- Block 10: load flags (0), store 0, ret = 8 -> b11 -> ret
            wp_blk
            refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr) (dq := .full) (v := 0#32)
              (by wp_arg_clean) ?_)
            wp_pure_run
            refine Entails.trans (by sep_perm) (wpOps_storeU32_full (addr := fPtr) (old := 0#32) (v := 0#32)
              (by wp_arg_clean) (by wp_arg_clean) ?_)
            wp_pure_run; wp_cond_f
            wp_blk; wp_pure_run; apply wpOps_nil_erased; apply wpTerm_ret_erased
            simp only [vfprintf_l2, allocaRes, allocaResAux, sepConj_emp,
              envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero]
            -- Reclaim local allocas ab 0 (32B), ab 1 (40B), ab 2 (80B) back to uninit
            refine Entails.trans (by sep_perm : _ ⊢
              ptsToU64 (ab 0) .full stackPtr ∗
              ptsToU64 (ab 0 + 8#64) .full grTop ∗
              ptsToU64 (ab 0 + 16#64) .full vrTop ∗
              ptsToU32 (ab 0 + 24#64) .full 0xffffffe0#32 ∗
              ptsToU32 (ab 0 + 28#64) .full vrOffs ∗
              ptsToU64 (ab 0 + 32#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 40#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 56#64) .full 0#64 ∗
              ptsToU64 (ab 0 + 64#64) .full 0#64 ∗
              ptsTo (ab 0 + 72#64) .full (u04XBodyBytes c) ∗ _) ?_
            refine Entails.trans
              (bupd_sepConj_both (ptsToU64_to_uninit (ab 0) stackPtr)
              (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 8#64) grTop)
              (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 16#64) vrTop)
              (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 24#64) 0xffffffe0#32)
              (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 28#64) vrOffs)
              (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 32#64) 0#64)
              (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 40#64) 0#64)
              (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 48#64) 0#64)
              (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 56#64) 0#64)
              (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 64#64) 0#64)
              (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 72#64) (u04XBodyBytes c))
                (bupd_intro _)))))))))))) (bupd_mono ?_)
            rw [hab1_show, hab2_show, hab3_show,
              alloca_split_32 (ab 0), alloca_split_40 (ab 0 + 32#64),
              show ptsToUninit (ab 0 + 24#64) 8 =
                (ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4) by
                rw [show ab 0 + 28#64 = (ab 0 + 24#64) + 4#64 by bv_omega]
                exact ptsToUninit_add (m := 4) (n := 4) (by decide),
              show ptsToUninit (ab 0 + 72#64) 80 =
                (ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 72#64 + 8#64) (80 - 8)) from
                ptsToUninit_add (m := 8) (n := 72) (by decide),
              u04XBodyBytes_length,
              ptsTo_pair64_split (fPtr + 88#64) savedBuf 0#64,
              show fPtr + 88#64 + 8#64 = fPtr + 96#64 by bv_omega]
            simp only [show ab 0 + 32#64 + 8#64 = ab 0 + 40#64 by bv_omega,
              show ab 0 + 32#64 + 16#64 = ab 0 + 48#64 by bv_omega,
              show ab 0 + 32#64 + 24#64 = ab 0 + 56#64 by bv_omega,
              show ab 0 + 32#64 + 32#64 = ab 0 + 64#64 by bv_omega]
            have hret8 : (BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits
                (BitVec.zeroExtend W.w64.bits (if evalCmpPred CmpPred.eq W.w64
                  (BitVec.zeroExtend W.w64.bits 0#32 &&& 32#64) 0#64 = true then
                  BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits
                    (if evalCmpPred CmpPred.ne W.w64 (ab 0 + 72#64) 0#64 = true then
                      BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits rv_emit))
                    else 4294967295#32))
                else 4294967295#32)))).truncate 32 = 8#32 := by
              simp [evalCmpPred, hab2_ne, hemit8]; decide
            refine Entails.trans ?_ (sepConj_mono Entails.rfl (pure_sep_intro' hret8 Entails.rfl))
            have hu04x : u04XBodyBytes c ++ [0#8] = u04XBytes c := rfl
            rw [hu04x]
            sep_perm

/-! ## 2. `vsnprintf` (`vsnprintfAtom`) -/

private def vsnMemsetV4Spec : V4CallSpec SepProp where
  cc := ccIdC3_1
  pre := fun args =>
    match args with
    | [a0, a1, a2] =>
      match a0, a1, a2 with
      | .int .w64 dst, .int .w64 _, .int .w64 len =>
        ⌜dst.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst len.toNat
      | _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [a0, a1, a2], [r0] =>
      match a0, a1, a2, r0 with
      | .int .w64 dst, .int .w64 ch, .int .w64 len, .int .w64 ret =>
        ptsTo dst .full (List.replicate len.toNat (ch.truncate 8)) ∗ ⌜ret = dst⌝
      | _, _, _, _ => ⌜False⌝
    | _, _ => ⌜False⌝

private def vsnprintfV4Spec (dstPtr fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) : V4CallSpec SepProp where
  cc := ccIdC4_1
  pre := fun args =>
    match args with
    | [a0, a1, a2, a3] =>
      match a0, a1, a2, a3 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3 =>
        ⌜x0 = dstPtr ∧ x1 = 9#64 ∧ x2 = fmtPtr ∧ x3 = apPtr ∧
          c.toNat ≤ 0x1F ∧ fmtPtr.toNat + 9 ≤ 2 ^ 64 ∧ dstPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        VaListOwn apPtr stackPtr grTop vrTop 0xffffffd8#32 vrOffs ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsToUninit dstPtr 9
      | _, _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret =>
        ⌜ret.truncate 32 = 8#32⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        VaListOwn apPtr stackPtr grTop vrTop 0xffffffd8#32 vrOffs ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsTo dstPtr .full (u04XBytes c)
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private instance sepNoTpidr_vsnprintfV4Spec_pre
    (dstPtr fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) (args : List Val) :
    SepNoTpidr ((vsnprintfV4Spec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).pre args) := by
  dsimp only [vsnprintfV4Spec]
  rcases args with _ | ⟨a0, args1⟩; · infer_instance
  rcases args1 with _ | ⟨a1, args2⟩; · infer_instance
  rcases args2 with _ | ⟨a2, args3⟩; · infer_instance
  rcases args3 with _ | ⟨a3, args4⟩; · infer_instance
  rcases args4 with _ | ⟨_, _⟩
  · cases a0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try infer_instance
    cases a1 <;> try infer_instance
    rename_i w1 _; cases w1 <;> try infer_instance
    cases a2 <;> try infer_instance
    rename_i w2 _; cases w2 <;> try infer_instance
    cases a3 <;> try infer_instance
    rename_i w3 _; cases w3 <;> try (unfold ptsToU32; infer_instance)
  · infer_instance

private instance sepNoTpidr_vsnprintfV4Spec_post
    (dstPtr fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) (args rets : List Val) :
    SepNoTpidr ((vsnprintfV4Spec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).post args rets) := by
  dsimp only [vsnprintfV4Spec]
  rcases rets with _ | ⟨r0, rets1⟩; · infer_instance
  rcases rets1 with _ | ⟨_, _⟩
  · cases r0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try (unfold ptsToU32; infer_instance)
  · infer_instance

private theorem uninit_split_232 (f : BitVec 64) :
    ptsToUninit f 232 =
      (ptsToUninit f 4 ∗
       ptsToUninit (f + 4#64) 4 ∗
       ptsToUninit (f + 8#64) 16 ∗
       ptsToUninit (f + 24#64) 8 ∗
       ptsToUninit (f + 32#64) 16 ∗
       ptsToUninit (f + 48#64) 8 ∗
       ptsToUninit (f + 56#64) 8 ∗
       ptsToUninit (f + 64#64) 8 ∗
       ptsToUninit (f + 72#64) 8 ∗
       ptsToUninit (f + 80#64) 8 ∗
       ptsToUninit (f + 88#64) 16 ∗
       ptsToUninit (f + 104#64) 32 ∗
       ptsToUninit (f + 136#64) 4 ∗
       ptsToUninit (f + 140#64) 4 ∗
       ptsToUninit (f + 144#64) 4 ∗
       ptsToUninit (f + 148#64) 4 ∗
       ptsToUninit (f + 152#64) 8 ∗
       ptsToUninit (f + 160#64) 72) := by
  have step : ∀ (p : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
    fun p m n h => ptsToUninit_add h
  rw [show (232 : Nat) = 4 + 228 from rfl, step _ 4 228 (by decide)]
  rw [show (228 : Nat) = 4 + 224 from rfl, step _ 4 224 (by decide)]
  rw [show (224 : Nat) = 16 + 208 from rfl, step _ 16 208 (by decide)]
  rw [show (208 : Nat) = 8 + 200 from rfl, step _ 8 200 (by decide)]
  rw [show (200 : Nat) = 16 + 184 from rfl, step _ 16 184 (by decide)]
  rw [show (184 : Nat) = 8 + 176 from rfl, step _ 8 176 (by decide)]
  rw [show (176 : Nat) = 8 + 168 from rfl, step _ 8 168 (by decide)]
  rw [show (168 : Nat) = 8 + 160 from rfl, step _ 8 160 (by decide)]
  rw [show (160 : Nat) = 8 + 152 from rfl, step _ 8 152 (by decide)]
  rw [show (152 : Nat) = 8 + 144 from rfl, step _ 8 144 (by decide)]
  rw [show (144 : Nat) = 16 + 128 from rfl, step _ 16 128 (by decide)]
  rw [show (128 : Nat) = 32 + 96 from rfl, step _ 32 96 (by decide)]
  rw [show (96 : Nat) = 4 + 92 from rfl, step _ 4 92 (by decide)]
  rw [show (92 : Nat) = 4 + 88 from rfl, step _ 4 88 (by decide)]
  rw [show (88 : Nat) = 4 + 84 from rfl, step _ 4 84 (by decide)]
  rw [show (84 : Nat) = 4 + 80 from rfl, step _ 4 80 (by decide)]
  rw [show (80 : Nat) = 8 + 72 from rfl, step _ 8 72 (by decide)]
  simp only [show ∀ x : BitVec 64, x + 4#64 + 4#64 = x + 8#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 8#64 + 16#64 = x + 24#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 24#64 + 8#64 = x + 32#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 32#64 + 16#64 = x + 48#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 48#64 + 8#64 = x + 56#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 56#64 + 8#64 = x + 64#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 64#64 + 8#64 = x + 72#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 72#64 + 8#64 = x + 80#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 80#64 + 8#64 = x + 88#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 88#64 + 16#64 = x + 104#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 104#64 + 32#64 = x + 136#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 136#64 + 4#64 = x + 140#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 140#64 + 4#64 = x + 144#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 144#64 + 4#64 = x + 148#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 148#64 + 4#64 = x + 152#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 152#64 + 8#64 = x + 160#64 by intro x; bv_omega]

public theorem vsnprintf_u04X_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hvsn : ctx ⊢ CodeAtomLoaded vsnprintfAtom pl)
    (hvf : ctx ⊢ CodeAtomLoaded vfprintfAtom pl)
    (hpc : ctx ⊢ CodeAtomLoaded printf_coreAtom pl)
    (hfw : ctx ⊢ CodeAtomLoaded fwritexAtom pl)
    (hpop : ctx ⊢ CodeAtomLoaded pop_argAtom pl)
    (hpad : ctx ⊢ CodeAtomLoaded pad_part_0Atom pl)
    (htw : ctx ⊢ CodeAtomLoaded towriteAtom pl)
    (hsnw : ctx ⊢ CodeAtomLoaded sn_writeAtom pl)
    (hstates : ctx ⊢ RODataAtomLoaded statesAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded vfprintf_printf_coreAtom pl)
    (hpopjt : ctx ⊢ RODataAtomLoaded vfprintf_pop_argAtom pl)
    (hxdigits : ctx ⊢ RODataAtomLoaded xdigitsAtom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx snprintfMemsetUninitSpec)
    (dstPtr fmtPtr apPtr stackPtr grTop vrTop : BitVec 64)
    (vrOffs : BitVec 32) (dqFmt dqArg : Dfrac) (c : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr vsnprintfAtom.id) ctx
      (vsnprintfU04XSpec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccIdC3_1 ∧ spec = vsnMemsetV4Spec) ∨
        (sym = 1 ∧ cc = ccIdC3_1 ∧
          ∃ fPtr' cPtr' savedBuf' apPtr',
            spec = vfprintfV4Spec pl fPtr' cPtr' dstPtr savedBuf' fmtPtr apPtr' stackPtr grTop vrTop vrOffs dqFmt dqArg c)
      callsInd := fun _ _ _ => False
      symAddr := fun _ => pl.atomAddr sn_writeAtom.id }
  have hLower := vsnprintf_lower (onExit := onExit) pl ctx envCtx 1008 (fun d => d.stackNeed)
    hvsn (emp_to_ven_none hpl)
    (by
      intro d hd
      simp only [vsnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [vsnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · -- sym 0: memset (ccId 13, stackNeed 0)
        have hccEq : calleeCc = snprintfCcC 3 1 := by
          dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
          injection hcc with h; exact h.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 0 := by
          simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig; exact hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        change ctx ⊢ FnSpecAt onExit (pl.symAddr "memset") (V4CallSpec.toCallSpec (CallSig.c 3 1 0) spec)
        rcases hcall with ⟨_, _, rfl⟩ | ⟨h0, _⟩
        · refine fnSpecAt_v4_of_abiCallOk_bupd_pre (abi := snprintfMemsetUninitSpec)
            (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_) hmemset
          · change vsnMemsetV4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
              |==> snprintfMemsetUninitSpec.pre rb
            dsimp only [vsnMemsetV4Spec, snprintfMemsetUninitSpec]; exact bupd_intro _
          · change snprintfMemsetUninitSpec.post rb rb' ⊢
              vsnMemsetV4Spec.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
            dsimp only [vsnMemsetV4Spec, snprintfMemsetUninitSpec]; exact Entails.rfl
        · cases h0
      · -- sym 1: vfprintf (ccId 13, stackNeed 1008)
        have hccEq : calleeCc = snprintfCcC 3 1 := by
          dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
          injection hcc with h; exact h.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 1008 := by
          simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig; exact hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        change ctx ⊢ FnSpecAt onExit (pl.symAddr "vfprintf") (V4CallSpec.toCallSpec (CallSig.c 3 1 1008) spec)
        rcases hcall with ⟨h0, _⟩ | ⟨_, _, fPtr', cPtr', savedBuf', apPtr', rfl⟩
        · cases h0
        · refine fnSpecAt_v4_of_abiCallOk_bupd_pre
            (abi := vfprintfU04XSpec pl fPtr' cPtr' dstPtr savedBuf' fmtPtr apPtr' stackPtr grTop vrTop vrOffs dqFmt dqArg c)
            (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_)
            (sn_abiCallOk_sym hpl.sym_vfprintf
              (vfprintf_u04X_abi_ok hpl hvf hpc hfw hpop hpad htw hsnw hstates hjt hpopjt hxdigits
                hmemcpy hmemset fPtr' cPtr' dstPtr savedBuf' fmtPtr apPtr' stackPtr grTop vrTop vrOffs dqFmt dqArg c))
          · change (vfprintfV4Spec pl fPtr' cPtr' dstPtr savedBuf' fmtPtr apPtr' stackPtr grTop vrTop vrOffs dqFmt dqArg c).pre
                [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
              |==> (vfprintfU04XSpec pl fPtr' cPtr' dstPtr savedBuf' fmtPtr apPtr' stackPtr grTop vrTop vrOffs dqFmt dqArg c).pre rb
            dsimp only [vfprintfV4Spec, vfprintfU04XSpec]; exact bupd_intro _
          · change (vfprintfU04XSpec pl fPtr' cPtr' dstPtr savedBuf' fmtPtr apPtr' stackPtr grTop vrTop vrOffs dqFmt dqArg c).post rb rb' ⊢
              (vfprintfV4Spec pl fPtr' cPtr' dstPtr savedBuf' fmtPtr apPtr' stackPtr grTop vrTop vrOffs dqFmt dqArg c).post
                [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
            dsimp only [vfprintfV4Spec, vfprintfU04XSpec]; exact Entails.rfl)
    (hDataRefs := by
      intro desc hmem
      simp only [vsnprintf_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      change pl.atomAddr sn_writeAtom.id + BitVec.ofInt 64 0 =
        pl.atomAddr { unit := "vsnprintf", idx := 3 } + 0#64 + BitVec.ofInt 64 0
      have hid : sn_writeAtom.id = { unit := "vsnprintf", idx := 3 } := rfl
      rw [hid]; bv_omega)
  refine abiCallOk_of_v4_noTpidr
    (spec := vsnprintfV4Spec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c)
    (target := vsnprintfU04XSpec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c)
    (by simp [vsnprintf_hints, vsnprintfU04XSpec]) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun _ args ab hab => ?_)
  · change (vsnprintfU04XSpec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).pre rb ⊢
      (vsnprintfV4Spec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).pre
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3]
    dsimp only [vsnprintfU04XSpec, vsnprintfV4Spec]; exact Entails.rfl
  · change (vsnprintfV4Spec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).post
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] [.int .w64 rb'.x0] ⊢
      (vsnprintfU04XSpec dstPtr fmtPtr apPtr stackPtr grTop vrTop vrOffs dqFmt dqArg c).post rb rb'
    dsimp only [vsnprintfU04XSpec, vsnprintfV4Spec]; exact Entails.rfl
  · obtain ⟨hab1, hab2, hab3⟩ := vsnprintf_ab_rel hab
    have hab1_show : ab (0 + 1) = ab 0 + 32#64 := hab1
    have hab2_show : ab (0 + 1 + 1) = ab 0 + 56#64 := hab2
    have hab3_show : ab (0 + 1 + 1 + 1) = ab 0 + 72#64 := hab3
    rcases args with _ | ⟨a0, args1⟩
    · dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args1 with _ | ⟨a1, args2⟩
    · dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args2 with _ | ⟨a2, args3⟩
    · dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args3 with _ | ⟨a3, args4⟩
    · dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args4 with _ | ⟨_, _⟩
    rotate_left
    · dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim
    cases a0 <;> try (dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w0 x0
    cases w0 <;> try (dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a1 <;> try (dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w1 x1
    cases w1 <;> try (dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a2 <;> try (dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w2 x2
    cases w2 <;> try (dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a3 <;> try (dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w3 x3
    cases w3 <;> try (dsimp only [vsnprintfV4Spec]; exact pure_sepConj_elim_left False.elim)
    dsimp only [vsnprintfV4Spec]
    conv => lhs; simp only [vsnprintf_l2, allocaRes, allocaResAux, sepConj_emp, sepConj_assoc]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜x0 = dstPtr ∧ x1 = 9#64 ∧ x2 = fmtPtr ∧ x3 = apPtr ∧
        c.toNat ≤ 0x1F ∧ fmtPtr.toNat + 9 ≤ 2 ^ 64 ∧ dstPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hc_le, hfmt_va, hdst_va⟩ => ?_)
    subst x0; subst x1; subst x2; subst x3
    -- Extract USER_VA bound for ab 0 (gives ab 0 + 40 ≠ 0 and ab 0 + 72 ≠ 0) and ab 3 bound
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) 32 ∗ _)
      (Entails.trans (sepConj_mono (assert_pure_left (ptsToUninit_va_bound (by decide : 0 < 32))) Entails.rfl)
        (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hab0_uva => ?_)))
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab (0 + 1 + 1 + 1)).toNat + 232 ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun hab3_va => ?_)
    have hab40_ne : ab 0 + 40#64 ≠ 0#64 := by
      intro h0
      have hnat : (ab 0 + 40#64).toNat = 0 := by rw [h0]; rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      unfold USER_VA_LIMIT at hab0_uva; omega
    have hab72_ne : ab 0 + 72#64 ≠ 0#64 := by
      intro h0
      have hnat : (ab 0 + 72#64).toNat = 0 := by rw [h0]; rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      unfold USER_VA_LIMIT at hab0_uva; omega
    have hab3_va' : (ab 0 + 72#64).toNat + 232 ≤ 2 ^ 64 := by rw [← hab3_show]; exact hab3_va
    have hab2_split : ptsToUninit (ab 0 + 56#64) 16 =
        (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8) := by
      rw [show ab 0 + 64#64 = (ab 0 + 56#64) + 8#64 by bv_omega]
      exact ptsToUninit_add (m := 8) (n := 8) (by decide)
    rw [hab1_show, hab2_show, hab3_show,
      alloca_split_32 (ab 0), hab2_split,
      vaList_as_words (apPtr := apPtr)]
    -- Block 0: n = 9 != 0 -> b2
    wp_blk; wp_pure_run; wp_cond_t
    -- Block 2: store cookie (dstPtr, 8) at ab 0 + 56..64, call memset(ab 0 + 72, 0, 232)
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 56#64) (v := dstPtr)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 64#64) (v := 8#64)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean; decide) ?_)
    refine Entails.trans ?_
      (wpOps_cons_call_erased (spec := vsnMemsetV4Spec) (Or.inl ⟨rfl, rfl, rfl⟩)
        (P := ptsToU64 (ab 0 + 64#64) .full 8#64 ∗
          ptsToU64 (ab 0 + 56#64) .full dstPtr ∗
          ptsToUninit (ab 0) 8 ∗
          ptsToUninit (ab 0 + 8#64) 8 ∗
          ptsToUninit (ab 0 + 16#64) 8 ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗
          ptsToUninit (ab 0 + 32#64) 24 ∗
          ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ⌜(ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64⌝ ∗
          ⌜(ab 0 + 56#64).toNat + 16 ≤ 2 ^ 64⌝ ∗
          ptsTo fmtPtr dqFmt u04XFmtBytes ∗
          ptsToU64 apPtr .full stackPtr ∗
          ptsToU64 (apPtr + 8#64) .full grTop ∗
          ptsToU64 (apPtr + 16#64) .full vrTop ∗
          ptsToU64 (apPtr + 24#64) .full (vrOffs ++ 0xffffffd8#32) ∗
          ptsToU32 (grTop - 40#64) dqArg c ∗
          ptsToUninit dstPtr 9)
        fun rets => ?_)
    · dsimp only [vsnMemsetV4Spec]; wp_arg_clean
      have h232 : (232#64 : BitVec 64).toNat = 232 := rfl
      rw [h232]
      refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' hab3_va' Entails.rfl) Entails.rfl)
      sep_perm
    · rcases rets with _ | ⟨r0, rets1⟩
      · dsimp only [vsnMemsetV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      rcases rets1 with _ | ⟨_, _⟩
      rotate_left
      · dsimp only [vsnMemsetV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      cases r0 <;> try (dsimp only [vsnMemsetV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      rename_i wr rv_ms
      cases wr <;> try (dsimp only [vsnMemsetV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      dsimp only [vsnMemsetV4Spec]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      wp_arg_clean
      have h232 : (232#64 : BitVec 64).toNat = 232 := rfl
      have h0tr : BitVec.truncate 8 (0#64 : BitVec 64) = 0#8 := rfl
      have h72 : BitVec.ofInt 64 72 = 72#64 := rfl
      rw [h232, h0tr, h72, fileZero232_split (f := ab 0 + 72#64)]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rv_ms = ab 0 + 72#64⌝ ∗ _)
        (pure_sepConj_elim_left fun hrv_ms => ?_)
      subst rv_ms
      simp only [bv64_add_add (ab 0) 72#64 4#64 76#64 rfl,
        bv64_add_add (ab 0) 72#64 8#64 80#64 rfl,
        bv64_add_add (ab 0) 72#64 24#64 96#64 rfl,
        bv64_add_add (ab 0) 72#64 32#64 104#64 rfl,
        bv64_add_add (ab 0) 72#64 48#64 120#64 rfl,
        bv64_add_add (ab 0) 72#64 56#64 128#64 rfl,
        bv64_add_add (ab 0) 72#64 64#64 136#64 rfl,
        bv64_add_add (ab 0) 72#64 72#64 144#64 rfl,
        bv64_add_add (ab 0) 72#64 80#64 152#64 rfl,
        bv64_add_add (ab 0) 72#64 88#64 160#64 rfl,
        bv64_add_add (ab 0) 72#64 96#64 168#64 rfl,
        bv64_add_add (ab 0) 72#64 104#64 176#64 rfl,
        bv64_add_add (ab 0) 72#64 136#64 208#64 rfl,
        bv64_add_add (ab 0) 72#64 140#64 212#64 rfl,
        bv64_add_add (ab 0) 72#64 144#64 216#64 rfl,
        bv64_add_add (ab 0) 72#64 148#64 220#64 rfl,
        bv64_add_add (ab 0) 72#64 152#64 224#64 rfl,
        bv64_add_add (ab 0) 72#64 160#64 232#64 rfl]
      -- Copy apPtr -> ab 0, store initial NUL at dstPtr, initialize FILE fields, call vfprintf
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := apPtr) (dq := .full) (v := stackPtr)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := apPtr + 8#64) (dq := .full) (v := grTop)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := apPtr + 16#64) (dq := .full) (v := vrTop)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := apPtr + 24#64) (dq := .full)
        (v := vrOffs ++ 0xffffffd8#32) (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      -- Split dstPtr[0..9) into [0..1) and [1..9), store NUL at dstPtr, then re-uninit dstPtr[0..9)
      rw [show ptsToUninit dstPtr 9 = (ptsToUninit dstPtr 1 ∗ ptsToUninit (dstPtr + 1#64) 8) from
            ptsToUninit_add (m := 1) (n := 8) (by decide)]
      refine Entails.trans (by sep_perm) (wpOps_storeU8_uninit (addr := dstPtr) (b := 0#8)
        (by wp_arg_clean) (by wp_arg_clean) ?_)
      wp_pure_run
      refine wpOps_cons_store_bupd_uninit_erased (w := .w64) (addr := ab 0)
        (by wp_arg_clean; bv_omega)
        (F := ptsToUninit dstPtr 9 ∗
          ptsToUninit (ab 0 + 8#64) 8 ∗
          ptsToUninit (ab 0 + 16#64) 8 ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗
          ptsToUninit (ab 0 + 32#64) 24 ∗
          ptsToU64 (ab 0 + 56#64) .full dstPtr ∗
          ptsToU64 (ab 0 + 64#64) .full 8#64 ∗
          ptsToU32 (ab 0 + 72#64) .full 0#32 ∗
          ptsTo (ab 0 + 76#64) .full (List.replicate 4 0#8) ∗
          ptsTo (ab 0 + 80#64) .full (List.replicate 16 0#8) ∗
          ptsTo (ab 0 + 96#64) .full (List.replicate 8 0#8) ∗
          ptsTo (ab 0 + 104#64) .full (List.replicate 16 0#8) ∗
          ptsTo (ab 0 + 120#64) .full (List.replicate 8 0#8) ∗
          ptsToU64 (ab 0 + 128#64) .full 0#64 ∗
          ptsTo (ab 0 + 136#64) .full (List.replicate 8 0#8) ∗
          ptsToU64 (ab 0 + 144#64) .full 0#64 ∗
          ptsTo (ab 0 + 152#64) .full (List.replicate 8 0#8) ∗
          ptsToU64 (ab 0 + 160#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 168#64) .full 0#64 ∗
          ptsTo (ab 0 + 176#64) .full (List.replicate 32 0#8) ∗
          ptsToU32 (ab 0 + 208#64) .full 0#32 ∗
          ptsToU32 (ab 0 + 212#64) .full 0#32 ∗
          ptsToU32 (ab 0 + 216#64) .full 0#32 ∗
          ptsTo (ab 0 + 220#64) .full (List.replicate 4 0#8) ∗
          ptsToU64 (ab 0 + 224#64) .full 0#64 ∗
          ptsTo (ab 0 + 232#64) .full (List.replicate 72 0#8) ∗
          ptsTo fmtPtr dqFmt u04XFmtBytes ∗
          ptsToU64 apPtr .full stackPtr ∗
          ptsToU64 (apPtr + 8#64) .full grTop ∗
          ptsToU64 (apPtr + 16#64) .full vrTop ∗
          ptsToU64 (apPtr + 24#64) .full (vrOffs ++ 0xffffffd8#32) ∗
          ptsToU32 (grTop - 40#64) dqArg c ∗
          ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
          ⌜(ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64⌝ ∗
          ⌜(ab 0 + 56#64).toNat + 16 ≤ 2 ^ 64⌝)
        (by
          refine Entails.trans (by sep_perm : _ ⊢ ptsToU8 dstPtr .full 0#8 ∗ _)
            (Entails.trans (sepConj_mono (ptsToU8_to_uninit dstPtr 0#8) Entails.rfl)
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          rw [show ptsToUninit dstPtr 9 = (ptsToUninit dstPtr 1 ∗ ptsToUninit (dstPtr + 1#64) 8) from
                ptsToUninit_add (m := 1) (n := 8) (by decide)]
          sep_perm)
        ?_
      conv => lhs; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, encodeLE_w64_int]
      change _ ∗ ptsToU64 (ab 0) .full stackPtr ⊢ _
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 8#64) (v := grTop)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 16#64) (v := vrTop)
        (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 24#64)
        (v := vrOffs ++ 0xffffffd8#32) (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := ab 0 + 144#64) (old := 0#64)
        (v := pl.atomAddr sn_writeAtom.id) (by wp_arg_clean; bv_omega) (by wp_arg_clean; dsimp only [envCtx]; bv_omega) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := ab 0 + 160#64) (old := 0#64)
        (v := ab 0 + 40#64) (by wp_arg_clean; bv_omega) (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU32_full (addr := ab 0 + 212#64) (old := 0#32)
        (v := 0xffffffff#32) (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU32_full (addr := ab 0 + 216#64) (old := 0#32)
        (v := 0xffffffff#32) (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := ab 0 + 224#64) (old := 0#64)
        (v := ab 0 + 56#64) (by wp_arg_clean; bv_omega) (by wp_arg_clean; bv_omega) ?_)
      -- Call sym 1: vfprintf(ab 0 + 72, fmtPtr, ab 0)
      refine Entails.trans ?_
        (wpOps_cons_call_erased
          (spec := vfprintfV4Spec pl (ab 0 + 72#64) (ab 0 + 56#64) dstPtr (ab 0 + 40#64) fmtPtr
            (ab 0) stackPtr grTop vrTop vrOffs dqFmt dqArg c)
          (Or.inr ⟨rfl, rfl, ab 0 + 72#64, ab 0 + 56#64, ab 0 + 40#64, ab 0, rfl⟩)
          (P := ptsToUninit (ab 0 + 32#64) 24 ∗
            ptsTo (ab 0 + 76#64) .full (List.replicate 4 0#8) ∗
            ptsTo (ab 0 + 96#64) .full (List.replicate 8 0#8) ∗
            ptsTo (ab 0 + 120#64) .full (List.replicate 8 0#8) ∗
            ptsTo (ab 0 + 136#64) .full (List.replicate 8 0#8) ∗
            ptsTo (ab 0 + 152#64) .full (List.replicate 8 0#8) ∗
            ptsTo (ab 0 + 176#64) .full (List.replicate 32 0#8) ∗
            ptsTo (ab 0 + 220#64) .full (List.replicate 4 0#8) ∗
            ptsTo (ab 0 + 232#64) .full (List.replicate 72 0#8) ∗
            ptsToU64 apPtr .full stackPtr ∗
            ptsToU64 (apPtr + 8#64) .full grTop ∗
            ptsToU64 (apPtr + 16#64) .full vrTop ∗
            ptsToU64 (apPtr + 24#64) .full (vrOffs ++ 0xffffffd8#32) ∗
            ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
            ⌜(ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64⌝ ∗
            ⌜(ab 0 + 56#64).toNat + 16 ≤ 2 ^ 64⌝)
          fun rets => ?_)
      · dsimp only [vfprintfV4Spec]; wp_arg_clean
        rw [vaList_as_words (apPtr := ab 0)]
        simp only [bv64_add_add (ab 0) 72#64 8#64 80#64 rfl,
          bv64_add_add (ab 0) 72#64 32#64 104#64 rfl,
          bv64_add_add (ab 0) 72#64 56#64 128#64 rfl,
          bv64_add_add (ab 0) 72#64 72#64 144#64 rfl,
          bv64_add_add (ab 0) 72#64 88#64 160#64 rfl,
          bv64_add_add (ab 0) 72#64 96#64 168#64 rfl,
          bv64_add_add (ab 0) 72#64 136#64 208#64 rfl,
          bv64_add_add (ab 0) 72#64 140#64 212#64 rfl,
          bv64_add_add (ab 0) 72#64 144#64 216#64 rfl,
          bv64_add_add (ab 0) 72#64 152#64 224#64 rfl,
          bv64_add_add (ab 0) 56#64 8#64 64#64 rfl]
        refine Entails.trans ?_ (sepConj_mono (pure_sep_intro'
          ⟨by bv_omega, trivial, by bv_omega, hab72_ne, hab40_ne, hc_le, hfmt_va, hdst_va⟩ Entails.rfl) Entails.rfl)
        sep_perm
      · rcases rets with _ | ⟨r0, rets1⟩
        · dsimp only [vfprintfV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
        rcases rets1 with _ | ⟨_, _⟩
        rotate_left
        · dsimp only [vfprintfV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
        cases r0 <;> try (dsimp only [vfprintfV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
        rename_i wr rv_vf
        cases wr <;> try (dsimp only [vfprintfV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
        dsimp only [vfprintfV4Spec]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        apply wpOps_nil_erased
        apply wpTerm_ret_erased
        simp only [vsnprintf_l2, allocaRes, allocaResAux, sepConj_emp,
          envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero]
        rw [vaList_as_words (apPtr := ab 0)]
        simp only [bv64_add_add (ab 0) 72#64 8#64 80#64 rfl,
          bv64_add_add (ab 0) 72#64 32#64 104#64 rfl,
          bv64_add_add (ab 0) 72#64 56#64 128#64 rfl,
          bv64_add_add (ab 0) 72#64 72#64 144#64 rfl,
          bv64_add_add (ab 0) 72#64 88#64 160#64 rfl,
          bv64_add_add (ab 0) 72#64 136#64 208#64 rfl,
          bv64_add_add (ab 0) 72#64 140#64 212#64 rfl,
          bv64_add_add (ab 0) 72#64 144#64 216#64 rfl,
          bv64_add_add (ab 0) 72#64 152#64 224#64 rfl,
          bv64_add_add (ab 0) 56#64 8#64 64#64 rfl]
        -- Reclaim allocas ab 0 (32B), ab 2 (16B), ab 3 (232B) back to uninit (ab 1 stayed uninit)
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU64 (ab 0) .full stackPtr ∗
          ptsToU64 (ab 0 + 8#64) .full grTop ∗
          ptsToU64 (ab 0 + 16#64) .full vrTop ∗
          ptsToU64 (ab 0 + 24#64) .full (vrOffs ++ 0xffffffd8#32) ∗
          ptsToU64 (ab 0 + 56#64) .full (dstPtr + 8#64) ∗
          ptsToU64 (ab 0 + 64#64) .full 0#64 ∗
          ptsToU32 (ab 0 + 72#64) .full 0#32 ∗
          ptsTo (ab 0 + 76#64) .full (List.replicate 4 0#8) ∗
          ptsTo (ab 0 + 80#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
          ptsTo (ab 0 + 96#64) .full (List.replicate 8 0#8) ∗
          ptsTo (ab 0 + 104#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
          ptsTo (ab 0 + 120#64) .full (List.replicate 8 0#8) ∗
          ptsToU64 (ab 0 + 128#64) .full 0#64 ∗
          ptsTo (ab 0 + 136#64) .full (List.replicate 8 0#8) ∗
          ptsToU64 (ab 0 + 144#64) .full (pl.atomAddr sn_writeAtom.id) ∗
          ptsTo (ab 0 + 152#64) .full (List.replicate 8 0#8) ∗
          ptsTo (ab 0 + 160#64) .full (Arm64.leBytes64 (ab 0 + 40#64) ++ Arm64.leBytes64 0#64) ∗
          ptsTo (ab 0 + 176#64) .full (List.replicate 32 0#8) ∗
          ptsToU32 (ab 0 + 208#64) .full 0xffffffff#32 ∗
          ptsToU32 (ab 0 + 212#64) .full 0xffffffff#32 ∗
          ptsToU32 (ab 0 + 216#64) .full 0xffffffff#32 ∗
          ptsTo (ab 0 + 220#64) .full (List.replicate 4 0#8) ∗
          ptsToU64 (ab 0 + 224#64) .full (ab 0 + 56#64) ∗
          ptsTo (ab 0 + 232#64) .full (List.replicate 72 0#8) ∗ _) ?_
        refine Entails.trans
          (bupd_sepConj_both (ptsToU64_to_uninit (ab 0) stackPtr)
          (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 8#64) grTop)
          (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 16#64) vrTop)
          (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 24#64) (vrOffs ++ 0xffffffd8#32))
          (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 56#64) (dstPtr + 8#64))
          (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 64#64) 0#64)
          (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 72#64) 0#32)
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 76#64) (List.replicate 4 0#8))
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 80#64) (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64))
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 96#64) (List.replicate 8 0#8))
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 104#64) (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64))
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 120#64) (List.replicate 8 0#8))
          (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 128#64) 0#64)
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 136#64) (List.replicate 8 0#8))
          (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 144#64) (pl.atomAddr sn_writeAtom.id))
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 152#64) (List.replicate 8 0#8))
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 160#64) (Arm64.leBytes64 (ab 0 + 40#64) ++ Arm64.leBytes64 0#64))
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 176#64) (List.replicate 32 0#8))
          (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 208#64) 0xffffffff#32)
          (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 212#64) 0xffffffff#32)
          (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 216#64) 0xffffffff#32)
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 220#64) (List.replicate 4 0#8))
          (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 224#64) (ab 0 + 56#64))
          (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 232#64) (List.replicate 72 0#8))
            (bupd_intro _))))))))))))))))))))))))) (bupd_mono ?_)
        simp only [List.length_replicate, List.length_append, Arm64.leBytes64, List.length_cons,
          List.length_nil]
        refine Entails.trans (pure_sep_intro' hab3_va Entails.rfl) ?_
        rw [hab1_show, hab2_show, hab3_show,
          alloca_split_32 (ab 0), hab2_split, uninit_split_232 (ab 0 + 72#64)]
        simp only [show ab 0 + 72#64 + 4#64 = ab 0 + 76#64 by bv_omega,
          show ab 0 + 72#64 + 8#64 = ab 0 + 80#64 by bv_omega,
          show ab 0 + 72#64 + 24#64 = ab 0 + 96#64 by bv_omega,
          show ab 0 + 72#64 + 32#64 = ab 0 + 104#64 by bv_omega,
          show ab 0 + 72#64 + 48#64 = ab 0 + 120#64 by bv_omega,
          show ab 0 + 72#64 + 56#64 = ab 0 + 128#64 by bv_omega,
          show ab 0 + 72#64 + 64#64 = ab 0 + 136#64 by bv_omega,
          show ab 0 + 72#64 + 72#64 = ab 0 + 144#64 by bv_omega,
          show ab 0 + 72#64 + 80#64 = ab 0 + 152#64 by bv_omega,
          show ab 0 + 72#64 + 88#64 = ab 0 + 160#64 by bv_omega,
          show ab 0 + 72#64 + 104#64 = ab 0 + 176#64 by bv_omega,
          show ab 0 + 72#64 + 136#64 = ab 0 + 208#64 by bv_omega,
          show ab 0 + 72#64 + 140#64 = ab 0 + 212#64 by bv_omega,
          show ab 0 + 72#64 + 144#64 = ab 0 + 216#64 by bv_omega,
          show ab 0 + 72#64 + 148#64 = ab 0 + 220#64 by bv_omega,
          show ab 0 + 72#64 + 152#64 = ab 0 + 224#64 by bv_omega,
          show ab 0 + 72#64 + 160#64 = ab 0 + 232#64 by bv_omega]
        sep_perm

end VerifiedLibraries.Musl.Snprintf
