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
import ProofLib.ABI.RodataReloc
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.Musl.Proofs.Snprintf.WpFast
import VerifiedLibraries.Musl.Generated.SnprintfPrintfCoreV4Certs
import VerifiedLibraries.Musl.Proofs.Snprintf.Leaf

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.SnprintfPrintfCoreV4Certs

private theorem printfCore_lower
    {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded printf_coreAtom pl)
    (hStackLe : ∀ d ∈ printfCore_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ printfCore_hints.callees →
      snprintfCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ printfCore_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hJumpTables : ∀ (d : Arm64JumpTableDesc), d ∈ printfCore_hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16)) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr printf_coreAtom.id) ctx envCtx
      (snprintfCcC 5 1)
      (printfCore_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout printfCore_hints.frameSize printfCore_hints.chunks) printfCore_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers printfCore_l2 printfCore_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx hPers
      printfCore_l1 printfCore_l2 (L2Hints.canonical .erased)
      (fun _ _ h => by cases h)
      (by intro _ _ h; simp [rawTableLookup, L2Hints.canonical] at h) printfCore_cert2
  have hLow : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr printf_coreAtom.id) ctx envCtx
      (snprintfCcC 5 1)
      (printfCore_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout printfCore_hints.frameSize printfCore_hints.chunks) printfCore_l1 :=
    Arm64AbiLowerSoundTermTpidrWithEnv.to_with
      (arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc onExit printf_coreAtom pl ctx snprintfCcTable
        (snprintfCcC 5 1)
        printfCore_hints printfCore_l1 (fun _ => envCtx) maxCalleeStack calleeStack
        (hcc := rfl) (hPres := fun _ hl => hl) (hCode := hCode) (hVen := hVen) (hChk := printfCore_cert1)
        (hStackLe := hStackLe)
        (hCalls := fun _ d cc s sp _ hd hcc hsig hc => hCalls d cc s sp hd hcc hsig hc)
        (hDataRefs := fun _ d _ hd => hDataRefs d hd)
        (hJumpTables := fun _ d _ hd => hJumpTables d hd))
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := printfCore_l1) rfl Entails.rfl hRef hLow

/-! ## Local WP Macros & Shared Lemmas -/

local macro "wp_blk" : tactic =>
  `(tactic| (apply wpBlockTerm_step_erased rfl; simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, List.reverse, List.reverseAux]))

local macro "wp_pure_run" : tactic =>
  `(tactic| repeat wp_pure_fast_step)

local macro "wp_arg_clean" : tactic =>
  `(tactic| (simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Val.as64, Val.asInt, Val.asBool, evalCmpPred, W.bits, ↓reduceDIte, BitVec.zero_or]))

local macro "wp_br" : tactic =>
  `(tactic| (apply wpOps_nil_erased; apply wpTerm_br_erased))

local macro "wp_cond_t" : tactic =>
  `(tactic| (apply wpOps_nil_erased; refine wpTerm_condBr_true_erased (by wp_arg_clean; decide) ?_))

local macro "wp_cond_f" : tactic =>
  `(tactic| (apply wpOps_nil_erased; refine wpTerm_condBr_false_erased (by wp_arg_clean; decide) ?_))

private theorem adrp_add_eq (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hhi : a &&& 0xfffffffffffff000#64 = (a >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h12 : i < 12
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false :=
        (by decide : ∀ k : Fin 12, (0xfffffffffffff000#64 : BitVec 64).getLsbD k.val = false) ⟨i, h12⟩
      simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hm, h12]
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by
        have hall : ∀ k : Fin 52, (0xfffffffffffff000#64 : BitVec 64).getLsbD (k.val + 12) = true := by decide
        have := hall ⟨i - 12, by omega⟩
        simpa [show i - 12 + 12 = i by omega] using this
      simp [hm, h12, hi, show 12 + (i - 12) = i by omega]
  have hlo : a &&& 0x0000000000000fff#64 = (a.truncate 12).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h12 : i < 12
    · have hm : (0x0000000000000fff#64 : BitVec 64).getLsbD i = true :=
        (by decide : ∀ k : Fin 12, (0x0000000000000fff#64 : BitVec 64).getLsbD k.val = true) ⟨i, h12⟩
      simp [BitVec.truncate, BitVec.zeroExtend, hm, h12, hi]
    · have hm : (0x0000000000000fff#64 : BitVec 64).getLsbD i = false := by
        have hall : ∀ k : Fin 52, (0x0000000000000fff#64 : BitVec 64).getLsbD (k.val + 12) = false := by decide
        have := hall ⟨i - 12, by omega⟩
        simpa [show i - 12 + 12 = i by omega] using this
      simp only [BitVec.getLsbD_and, hm, Bool.and_false, BitVec.truncate, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, h12, decide_false, Bool.false_and]
  rw [hhi, hlo]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hmul : a.toNat / 2 ^ 12 * 2 ^ 12 < 2 ^ 64 := by omega
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hmul,
    Nat.mod_eq_of_lt (show a.toNat % 2 ^ 12 < 2 ^ 64 by omega)]
  have hdiv : a.toNat / 2 ^ 12 * 2 ^ 12 + a.toNat % 2 ^ 12 = a.toNat := by omega
  rw [hdiv, Nat.mod_eq_of_lt ha]

private theorem wpOps_cons_insertBits32_16_erased {v1 v2 : VarId}
    {a b c : BitVec 32} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h1 : envGet env v1 = .int .w32 a) (h2 : envGet env v2 = .int .w32 b)
    (hc : evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64
      (.insertBits .w32 16 16) [.int .w32 a, .int .w32 b] = .int .w32 c)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 c :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.pure (.insertBits .w32 16 16) [v1, v2] :: rest) env k := by
  refine wpOps_cons_pure_val_erased (v := .int .w32 c) ?_ hRest
  simp only [envGetList, List.map_cons, List.map_nil, h1, h2]
  exact hc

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

private theorem u32_uninit4_to_uninit8 (a : BitVec 64) (v : BitVec 32) :
    (ptsToU32 a .full v ∗ ptsToUninit (a + 4#64) 4) ⊢ |==> ptsToUninit a 8 := by
  refine Entails.trans (sepConj_mono (ptsToU32_to_uninit a v) Entails.rfl) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := a) (m := 4) (n := 4) (by decide)]
  exact Entails.rfl

private theorem u64_to_uninit4_4 (a v : BitVec 64) :
    ptsToU64 a .full v ⊢ |==> (ptsToUninit a 4 ∗ ptsToUninit (a + 4#64) 4) := by
  refine Entails.trans (ptsToU64_to_uninit a v) (bupd_mono ?_)
  rw [ptsToUninit_add (addr := a) (m := 4) (n := 4) (by decide)]
  exact Entails.rfl

private theorem alloca2_split_n (base : BitVec 64) (n : Nat) (hn : n ≤ 2) :
    ptsToUninit (base + 88#64) 40 =
      (ptsToUninit (base + 88#64) (40 - n) ∗
       ptsToUninit (base + 128#64 - BitVec.ofNat 64 n) n) := by
  have heq : (40 : Nat) = (40 - n) + n := by omega
  conv => lhs; rw [heq]
  rw [ptsToUninit_add (by omega)]
  have haddr : base + 88#64 + BitVec.ofNat 64 (40 - n) = base + 128#64 - BitVec.ofNat 64 n := by
    bv_omega
  rw [haddr]

private theorem emp_to_ven_none {pl : LinkPlacement} {ctx : SepProp} {atom : CodeAtom}
    (hpl : SnprintfPlacement pl) : ctx ⊢ AtomVeneersLoaded atom pl := by
  have h1 : ctx ⊢ emp := by
    have := sepConj_elim_right ctx emp
    rwa [sepConj_emp] at this
  exact Entails.trans h1 (atomVeneersLoaded_of_noVeneers (hpl.veneer_none atom.id))

private theorem printfCore_jt_bytes_eq :
    ∀ d ∈ printfCore_hints.jumpTablesExt,
      d.entries.flatMap AsmCore.leBytes16 = vfprintf_printf_coreAtom.bytes := by
  decide +kernel

private theorem printfCore_ab_offsets {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout printfCore_hints.frameSize printfCore_hints.chunks ab) :
    ab 1 = ab 0 + 80#64 ∧ ab 2 = ab 0 + 88#64 := by
  rcases hab with ⟨sp0, _, rfl⟩
  have h0 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑printfCore_hints.frameSize) 0 printfCore_hints.chunks).getD
      (-↑printfCore_hints.frameSize)) = BitVec.ofInt 64 (-128) := by decide
  have h1 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑printfCore_hints.frameSize) 1 printfCore_hints.chunks).getD
      (-↑printfCore_hints.frameSize)) = BitVec.ofInt 64 (-48) := by decide
  have h2 : L1.intToBv64 ((frameChunkAllocaOffAux (-↑printfCore_hints.frameSize) 2 printfCore_hints.chunks).getD
      (-↑printfCore_hints.frameSize)) = BitVec.ofInt 64 (-40) := by decide
  dsimp only [frameChunksAb]
  rw [h0, h1, h2]
  constructor <;> bv_omega

/-! ## Format String Byte Splitting (`"<U+%.4X>\0"`) -/

private theorem u04XFmt_bytes_split (fmtPtr : BitVec 64) (dq : Dfrac) :
    ptsTo fmtPtr dq u04XFmtBytes =
      (ptsToU8 fmtPtr dq 0x3c#8 ∗
       ptsToU8 (fmtPtr + 1#64) dq 0x55#8 ∗
       ptsToU8 (fmtPtr + 2#64) dq 0x2b#8 ∗
       ptsToU8 (fmtPtr + 3#64) dq 0x25#8 ∗
       ptsToU8 (fmtPtr + 4#64) dq 0x2e#8 ∗
       ptsToU8 (fmtPtr + 5#64) dq 0x34#8 ∗
       ptsToU8 (fmtPtr + 6#64) dq 0x58#8 ∗
       ptsToU8 (fmtPtr + 7#64) dq 0x3e#8 ∗
       ptsToU8 (fmtPtr + 8#64) dq 0x00#8) := by
  have h1 : ∀ (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)),
      bs.length < 16 →
      ptsTo a dq (b :: bs) = (ptsToU8 a dq b ∗ ptsTo (a + 1#64) dq bs) := by
    intro a b bs hlen
    unfold ptsToU8
    have hcons : b :: bs = [b] ++ bs := rfl
    rw [hcons, ptsTo_append (by simp; omega)]
    rfl
  unfold u04XFmtBytes
  rw [h1 _ _ _ (by decide), h1 _ _ _ (by decide), h1 _ _ _ (by decide),
      h1 _ _ _ (by decide), h1 _ _ _ (by decide), h1 _ _ _ (by decide),
      h1 _ _ _ (by decide), h1 _ _ _ (by decide)]
  simp only [show ∀ x : BitVec 64, x + 1#64 + 1#64 = x + 2#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 2#64 + 1#64 = x + 3#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 3#64 + 1#64 = x + 4#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 4#64 + 1#64 = x + 5#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 5#64 + 1#64 = x + 6#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 6#64 + 1#64 = x + 7#64 by intro x; bv_omega,
    show ∀ x : BitVec 64, x + 7#64 + 1#64 = x + 8#64 by intro x; bv_omega]
  rfl

private theorem alloca0_split_dry (base : BitVec 64) :
    ptsToUninit base 80 =
      (ptsToUninit base 8 ∗
       ptsToUninit (base + 8#64) 8 ∗
       ptsToUninit (base + 16#64) 8 ∗
       ptsToUninit (base + 24#64) 8 ∗
       ptsToUninit (base + 32#64) 8 ∗
       ptsToUninit (base + 40#64) 8 ∗
       ptsToUninit (base + 48#64) 4 ∗
       ptsToUninit (base + 52#64) 28) := by
  have h0 : ptsToUninit base 80 = (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 72) :=
    ptsToUninit_add (m := 8) (n := 72) (by decide)
  have h1 : ptsToUninit (base + 8#64) 72 = (ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 64) := by
    rw [show base + 16#64 = (base + 8#64) + 8#64 by bv_omega]
    exact ptsToUninit_add (m := 8) (n := 64) (by decide)
  have h2 : ptsToUninit (base + 16#64) 64 = (ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 56) := by
    rw [show base + 24#64 = (base + 16#64) + 8#64 by bv_omega]
    exact ptsToUninit_add (m := 8) (n := 56) (by decide)
  have h3 : ptsToUninit (base + 24#64) 56 = (ptsToUninit (base + 24#64) 8 ∗ ptsToUninit (base + 32#64) 48) := by
    rw [show base + 32#64 = (base + 24#64) + 8#64 by bv_omega]
    exact ptsToUninit_add (m := 8) (n := 48) (by decide)
  have h4 : ptsToUninit (base + 32#64) 48 = (ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 40) := by
    rw [show base + 40#64 = (base + 32#64) + 8#64 by bv_omega]
    exact ptsToUninit_add (m := 8) (n := 40) (by decide)
  have h5 : ptsToUninit (base + 40#64) 40 = (ptsToUninit (base + 40#64) 8 ∗ ptsToUninit (base + 48#64) 32) := by
    rw [show base + 48#64 = (base + 40#64) + 8#64 by bv_omega]
    exact ptsToUninit_add (m := 8) (n := 32) (by decide)
  have h6 : ptsToUninit (base + 48#64) 32 = (ptsToUninit (base + 48#64) 4 ∗ ptsToUninit (base + 52#64) 28) := by
    rw [show base + 52#64 = (base + 48#64) + 4#64 by bv_omega]
    exact ptsToUninit_add (m := 4) (n := 28) (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6]

/-! ## 1. `printf_core` Dry-Run Pass (`f = 0`) -/

private def printfCoreDryV4Spec (pl : LinkPlacement) (fmtPtr : BitVec 64) (dqFmt : Dfrac) :
    V4CallSpec SepProp where
  cc := ccIdC5_1
  pre := fun args =>
    match args with
    | [a0, a1, a2, a3, a4] =>
      match a0, a1, a2, a3, a4 with
      | .int .w64 x0, .int .w64 x1, .int .w64 _, .int .w64 _, .int .w64 _ =>
        ⌜x0 = 0#64 ∧ x1 = fmtPtr⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8
      | _, _, _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret =>
        ⌜ret.truncate 32 = 0#32⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private instance sepNoTpidr_printfCoreDryV4Spec_pre (pl : LinkPlacement) (fmtPtr : BitVec 64)
    (dqFmt : Dfrac) (args : List Val) :
    SepNoTpidr ((printfCoreDryV4Spec pl fmtPtr dqFmt).pre args) := by
  dsimp only [printfCoreDryV4Spec]
  rcases args with _ | ⟨a0, args1⟩; · infer_instance
  rcases args1 with _ | ⟨a1, args2⟩; · infer_instance
  rcases args2 with _ | ⟨a2, args3⟩; · infer_instance
  rcases args3 with _ | ⟨a3, args4⟩; · infer_instance
  rcases args4 with _ | ⟨a4, args5⟩; · infer_instance
  rcases args5 with _ | ⟨_, _⟩
  · cases a0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try infer_instance
    cases a1 <;> try infer_instance
    rename_i w1 _; cases w1 <;> try infer_instance
    cases a2 <;> try infer_instance
    rename_i w2 _; cases w2 <;> try infer_instance
    cases a3 <;> try infer_instance
    rename_i w3 _; cases w3 <;> try infer_instance
    cases a4 <;> try infer_instance
    rename_i w4 _; cases w4 <;> try (unfold ptsToU8; infer_instance)
  · infer_instance

private instance sepNoTpidr_printfCoreDryV4Spec_post (pl : LinkPlacement) (fmtPtr : BitVec 64)
    (dqFmt : Dfrac) (args rets : List Val) :
    SepNoTpidr ((printfCoreDryV4Spec pl fmtPtr dqFmt).post args rets) := by
  dsimp only [printfCoreDryV4Spec]
  rcases rets with _ | ⟨r0, rets1⟩; · infer_instance
  rcases rets1 with _ | ⟨_, _⟩
  · cases r0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try infer_instance
  · infer_instance

public theorem printf_core_u04X_dry_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl)
    (hstates : ctx ⊢ RODataAtomLoaded statesAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded vfprintf_printf_coreAtom pl)
    (fmtPtr : BitVec 64) (dqFmt : Dfrac) :
    AbiCallOk onExit (pl.atomAddr printf_coreAtom.id) ctx
      (printfCoreU04XDrySpec fmtPtr dqFmt) := by
  refine abiCallOk_intro_ctx_pre (P := ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8)
    (states_X_pts hstates) ?_
  let envCtx : Arm64EnvCtx :=
    { calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      symAddr := fun sym =>
        match sym with
        | 0 => pl.atomAddr statesAtom.id
        | 1 => pl.atomAddr vfprintf_printf_coreAtom.id
        | 2 => pl.atomAddr xdigitsAtom.id
        | _ => pl.atomAddr { unit := "vfprintf", idx := 21 } }
  have hLower := printfCore_lower (onExit := onExit) pl ctx envCtx 0 (fun _ => 0)
    hcode (emp_to_ven_none hpl)
    (fun _ _ => Nat.le_refl 0)
    (fun _ _ _ _ _ _ _ hcall => False.elim hcall)
    (fun desc hd => by
      simp only [printfCore_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;>
        simp only [envCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] <;> rfl)
    (fun d hd => by
      have hbytes := printfCore_jt_bytes_eq d hd
      simp only [printfCore_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      have haddr : envCtx.symAddr 1 + BitVec.ofInt 64 0 = pl.atomAddr vfprintf_printf_coreAtom.id := by
        simp only [envCtx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [haddr, hbytes]
      have hrel : realizeRODataBytes vfprintf_printf_coreAtom pl = vfprintf_printf_coreAtom.bytes := rfl
      rw [← hrel]
      exact Entails.trans hjt (roDataAtomLoaded_realizes_bytes vfprintf_printf_coreAtom pl (by decide)))
  refine abiCallOk_of_v4_noTpidr
    (spec := printfCoreDryV4Spec pl fmtPtr dqFmt)
    (target := { printfCoreU04XDrySpec fmtPtr dqFmt with
      pre := fun rb => ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
        (printfCoreU04XDrySpec fmtPtr dqFmt).pre rb })
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun _ args ab _ => ?_)
  · change ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
        (printfCoreU04XDrySpec fmtPtr dqFmt).pre rb ⊢
      (printfCoreDryV4Spec pl fmtPtr dqFmt).pre
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4]
    dsimp only [printfCoreU04XDrySpec, printfCoreDryV4Spec]
    sep_perm
  · change (printfCoreDryV4Spec pl fmtPtr dqFmt).post
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4]
        [.int .w64 rb'.x0] ⊢
      (printfCoreU04XDrySpec fmtPtr dqFmt).post rb rb'
    dsimp only [printfCoreU04XDrySpec, printfCoreDryV4Spec]
    exact Entails.rfl
  · rcases args with _ | ⟨a0, args1⟩
    · dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args1 with _ | ⟨a1, args2⟩
    · dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args2 with _ | ⟨a2, args3⟩
    · dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args3 with _ | ⟨a3, args4⟩
    · dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args4 with _ | ⟨a4, args5⟩
    · dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args5 with _ | ⟨_, _⟩
    rotate_left
    · dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim
    cases a0 <;> try (dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w0 x0; cases w0 <;> try (dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a1 <;> try (dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w1 x1; cases w1 <;> try (dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a2 <;> try (dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w2 x2; cases w2 <;> try (dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a3 <;> try (dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w3 x3; cases w3 <;> try (dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a4 <;> try (dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w4 x4; cases w4 <;> try (dsimp only [printfCoreDryV4Spec]; exact pure_sepConj_elim_left False.elim)
    dsimp only [printfCoreDryV4Spec]
    conv => lhs; simp only [printfCore_l2, allocaRes, allocaResAux, sepConj_emp, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
    subst x0; subst x1
    rw [alloca0_split_dry (ab 0), u04XFmt_bytes_split fmtPtr dqFmt]
    -- Block 0
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0) (v := x2)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 8#64) (v := ab 0 + 64#64)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 24#64) (v := x4)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 32#64) (v := x3)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU32_uninit (addr := ab 0 + 48#64) (v := 0#32)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_br
    -- Block 11: load '<' (fmt+0)
    wp_blk
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr) (dq := dqFmt) (b := 0x3c#8)
      (by wp_arg_clean) ?_)
    wp_pure_run; wp_cond_f
    -- Block 12 -> 13 -> 14 ('U') -> 13 -> 14 ('+') -> 13 -> 14 ('%') -> 13 -> 1
    wp_blk; wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 1#64) (dq := dqFmt) (b := 0x55#8)
      (by wp_arg_clean) ?_)
    wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 2#64) (dq := dqFmt) (b := 0x2b#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 3#64) (dq := dqFmt) (b := 0x25#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_t
    -- Block 1 -> 3 ('%' -> 4) -> 4 (load '.' != '%' -> 5) -> 5 -> 6 (f=0 -> 8) -> 8 (l=3 != 0 -> 9) -> 9 -> 10 -> 11
    have hfmt3 : fmtPtr + 1#64 + 1#64 + 1#64 - fmtPtr = 3#64 := by bv_omega
    wp_blk; wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 4#64) (dq := dqFmt) (b := 0x2e#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt3]; decide) ?_
    wp_blk; wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt3]; decide) ?_
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt3]; decide) ?_
    wp_blk; wp_pure_run; wp_br
    -- Second outer loop at fmt+3 = '%': b11 -> b12 -> b13 -> b1 -> b3 -> b4 -> b5 -> b6 -> b8 (l=0 -> b16)
    wp_blk
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 3#64) (dq := dqFmt) (b := 0x25#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 4#64) (dq := dqFmt) (b := 0x2e#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_cond_f
    have hfmt0 : fmtPtr + 1#64 + 1#64 + 1#64 - (fmtPtr + 1#64 + 1#64 + 1#64) = 0#64 := by bv_omega
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt0, hfmt3]; decide) ?_
    wp_blk; wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_true_erased (by wp_arg_clean; rw [hfmt0]; decide) ?_
    -- Block 16: load '.' (fmt+4) -> 18 -> 20 -> 21 -> 22 -> 26 -> 24 -> 27 -> 28 -> 29
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 4#64) (dq := dqFmt) (b := 0x2e#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run
    refine wpOps_cons_insertBits32_16_erased (a := 10377#32) (b := 1#32) (c := 0x00012889#32)
      rfl rfl rfl ?_
    wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt0]; decide) ?_
    wp_blk; wp_pure_run; wp_cond_f
    -- Block 29: load '4' (fmt+5) -> 31 -> 34 -> 35 -> 36 -> 33 ('X', fmt+6) -> 34 -> 37 -> 39 -> 40
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 5#64) (dq := dqFmt) (b := 0x34#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run
    refine wpOps_cons_insertBits32_16_erased (a := 52428#32) (b := 3276#32) (c := 0x0ccccccc#32)
      rfl rfl rfl ?_
    wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt0]; decide) ?_
    wp_blk; wp_pure_run; wp_br
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 6#64) (dq := dqFmt) (b := 0x58#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run; wp_br
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; decide) ?_
    -- Block 40: load states[23] = 0x0b -> 42 -> 43 -> 44 -> 52 -> 54 -> 96 (ret 0)
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := pl.atomAddr statesAtom.id + 23#64)
      (dq := .discarded) (b := 0x0b#8)
      (by
        wp_arg_clean
        simp only [envCtx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, adrp_add_eq]
        rw [BitVec.add_assoc]; congr 1) ?_)
    wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run; wp_cond_t
    wp_blk; wp_pure_run; wp_br
    wp_blk; wp_pure_run; apply wpOps_nil_erased; apply wpTerm_ret_erased
    simp only [printfCore_l2, allocaRes, allocaResAux, sepConj_emp,
      envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero]
    -- Reclaim 5 local stack stores back to ptsToUninit (ab 0) 80
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0) .full x2 ∗
      ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
      ptsToU64 (ab 0 + 24#64) .full x4 ∗
      ptsToU64 (ab 0 + 32#64) .full x3 ∗
      ptsToU32 (ab 0 + 48#64) .full 0#32 ∗ _) ?_
    refine Entails.trans (bupd_sepConj_both (ptsToU64_to_uninit (ab 0) x2)
      (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 8#64) (ab 0 + 64#64))
      (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 24#64) x4)
      (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 32#64) x3)
      (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 48#64) 0#32) (bupd_intro _)))))) (bupd_mono ?_)
    rw [alloca0_split_dry (ab 0)]
    refine Entails.trans ?_ (sepConj_mono Entails.rfl (pure_sep_intro' (by decide) Entails.rfl))
    -- Drop discarded states byte via sepConj_elim_right
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗ _)
      (Entails.trans (sepConj_elim_right _ _) (by sep_perm))

/-! ## 2. `printf_core` Emitting Pass (`f = fPtr ≠ 0`, `c.toNat ≤ 0x1F`) -/

private def pcFwritexV4Spec (fPtr bufPtr srcPtr : BitVec 64) (dq : Dfrac)
    (written addBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccIdC3_1
  pre := fun args =>
    match args with
    | [a0, a1, a2] =>
      match a0, a1, a2 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2 =>
        ⌜x0 = srcPtr ∧
          x1 = BitVec.ofNat 64 addBs.length ∧
          x2 = fPtr ∧
          written.length + addBs.length ≤ 80 ∧
          srcPtr.toNat + addBs.length ≤ 2 ^ 64⌝ ∗
        ptsTo srcPtr dq addBs ∗
        SnBufFileOwn fPtr bufPtr written
      | _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret =>
        ⌜ret = BitVec.ofNat 64 addBs.length⌝ ∗
        ptsTo srcPtr dq addBs ∗
        SnBufFileOwn fPtr bufPtr (written ++ addBs)
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private def pcPopArgV4Spec (argPtr apPtr stackPtr grTop : BitVec 64) (dq : Dfrac) (cp : Nat) :
    V4CallSpec SepProp where
  cc := ccIdC3_0
  pre := fun args =>
    match args with
    | [a0, a1, a2] =>
      match a0, a1, a2 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2 =>
        ⌜x0 = argPtr ∧ x1.truncate 32 = 11#32 ∧ x2 = apPtr ∧ cp < 2 ^ 32⌝ ∗
        ptsToUninit argPtr 8 ∗
        ptsToU64 apPtr .full stackPtr ∗
        ptsToU64 (apPtr + 8#64) .full grTop ∗
        ptsToU32 (apPtr + 24#64) .full 0xffffffd8#32 ∗
        ptsToU32 (grTop - 40#64) dq (BitVec.ofNat 32 cp)
      | _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [] =>
      ptsToU64 argPtr .full (BitVec.ofNat 64 cp) ∗
      ptsToU64 apPtr .full stackPtr ∗
      ptsToU64 (apPtr + 8#64) .full grTop ∗
      ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
      ptsToU32 (grTop - 40#64) dq (BitVec.ofNat 32 cp)
    | _ => ⌜False⌝

private def pcPadPart0V4Spec (fPtr bufPtr : BitVec 64) (ch : BitVec 8)
    (written : List (BitVec 8)) (w l : Nat) : V4CallSpec SepProp where
  cc := ccIdC4_0
  pre := fun args =>
    match args with
    | [a0, a1, a2, a3] =>
      match a0, a1, a2, a3 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3 =>
        ⌜x0 = fPtr ∧
          x1.truncate 8 = ch ∧
          x2.truncate 32 = BitVec.ofNat 32 w ∧
          x3.truncate 32 = BitVec.ofNat 32 l ∧
          l < w ∧ w < 2 ^ 31 ∧ w - l < 256 ∧
          written.length + (w - l) ≤ 80⌝ ∗
        SnBufFileOwn fPtr bufPtr written
      | _, _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [] => SnBufFileOwn fPtr bufPtr (written ++ List.replicate (w - l) ch)
    | _ => ⌜False⌝

private def printfCoreEmitV4Spec (pl : LinkPlacement)
    (fPtr bufPtr fmtPtr apPtr stackPtr grTop : BitVec 64)
    (dqFmt dqArg : Dfrac) (c : BitVec 32) : V4CallSpec SepProp where
  cc := ccIdC5_1
  pre := fun args =>
    match args with
    | [a0, a1, a2, a3, a4] =>
      match a0, a1, a2, a3, a4 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 _, .int .w64 _ =>
        ⌜x0 = fPtr ∧
          x1 = fmtPtr ∧
          x2 = apPtr ∧
          fPtr ≠ 0#64 ∧
          c.toNat ≤ 0x1F ∧
          fmtPtr.toNat + 9 ≤ 2 ^ 64⌝ ∗
        ptsTo fmtPtr dqFmt u04XFmtBytes ∗
        SnBufFileOwn fPtr bufPtr [] ∗
        ptsToU64 apPtr .full stackPtr ∗
        ptsToU64 (apPtr + 8#64) .full grTop ∗
        ptsToU32 (apPtr + 24#64) .full 0xffffffd8#32 ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
        ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
          (hexUpperByte (c.toNat % 16)) ∗
        ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1)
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

private instance sepNoTpidr_printfCoreEmitV4Spec_pre (pl : LinkPlacement)
    (fPtr bufPtr fmtPtr apPtr stackPtr grTop : BitVec 64)
    (dqFmt dqArg : Dfrac) (c : BitVec 32) (args : List Val) :
    SepNoTpidr ((printfCoreEmitV4Spec pl fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).pre args) := by
  dsimp only [printfCoreEmitV4Spec]
  rcases args with _ | ⟨a0, args1⟩; · infer_instance
  rcases args1 with _ | ⟨a1, args2⟩; · infer_instance
  rcases args2 with _ | ⟨a2, args3⟩; · infer_instance
  rcases args3 with _ | ⟨a3, args4⟩; · infer_instance
  rcases args4 with _ | ⟨a4, args5⟩; · infer_instance
  rcases args5 with _ | ⟨_, _⟩
  · cases a0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try infer_instance
    cases a1 <;> try infer_instance
    rename_i w1 _; cases w1 <;> try infer_instance
    cases a2 <;> try infer_instance
    rename_i w2 _; cases w2 <;> try infer_instance
    cases a3 <;> try infer_instance
    rename_i w3 _; cases w3 <;> try infer_instance
    cases a4 <;> try infer_instance
    rename_i w4 _; cases w4 <;> try (unfold ptsToU64 ptsToU32 ptsToU8; infer_instance)
  · infer_instance

private instance sepNoTpidr_printfCoreEmitV4Spec_post (pl : LinkPlacement)
    (fPtr bufPtr fmtPtr apPtr stackPtr grTop : BitVec 64)
    (dqFmt dqArg : Dfrac) (c : BitVec 32) (args rets : List Val) :
    SepNoTpidr ((printfCoreEmitV4Spec pl fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).post args rets) := by
  dsimp only [printfCoreEmitV4Spec]
  rcases rets with _ | ⟨r0, rets1⟩; · infer_instance
  rcases rets1 with _ | ⟨_, _⟩
  · cases r0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try (unfold ptsToU64 ptsToU32; infer_instance)
  · infer_instance

private theorem alloca0_split_emit (base : BitVec 64) :
    ptsToUninit base 80 =
      (ptsToUninit base 8 ∗
       ptsToUninit (base + 8#64) 8 ∗
       ptsToUninit (base + 16#64) 4 ∗
       ptsToUninit (base + 20#64) 4 ∗
       ptsToUninit (base + 24#64) 8 ∗
       ptsToUninit (base + 32#64) 8 ∗
       ptsToUninit (base + 40#64) 4 ∗
       ptsToUninit (base + 44#64) 4 ∗
       ptsToUninit (base + 48#64) 4 ∗
       ptsToUninit (base + 52#64) 4 ∗
       ptsToUninit (base + 56#64) 24) := by
  rw [alloca0_split_dry base]
  have h16 : ptsToUninit (base + 16#64) 8 =
      (ptsToUninit (base + 16#64) 4 ∗ ptsToUninit (base + 20#64) 4) := by
    rw [show base + 20#64 = (base + 16#64) + 4#64 by bv_omega]
    exact ptsToUninit_add (m := 4) (n := 4) (by decide)
  have h40 : ptsToUninit (base + 40#64) 8 =
      (ptsToUninit (base + 40#64) 4 ∗ ptsToUninit (base + 44#64) 4) := by
    rw [show base + 44#64 = (base + 40#64) + 4#64 by bv_omega]
    exact ptsToUninit_add (m := 4) (n := 4) (by decide)
  have h52 : ptsToUninit (base + 52#64) 28 =
      (ptsToUninit (base + 52#64) 4 ∗ ptsToUninit (base + 56#64) 24) := by
    rw [show base + 56#64 = (base + 52#64) + 4#64 by bv_omega]
    exact ptsToUninit_add (m := 4) (n := 24) (by decide)
  rw [h16, h40, h52]
  simp only [sepConj_assoc]

private theorem u04XFmt_3_bytes (fmtPtr : BitVec 64) (dq : Dfrac) :
    ptsTo fmtPtr dq [0x3c#8, 0x55#8, 0x2b#8] =
      (ptsToU8 fmtPtr dq 0x3c#8 ∗
       ptsToU8 (fmtPtr + 1#64) dq 0x55#8 ∗
       ptsToU8 (fmtPtr + 2#64) dq 0x2b#8) := by
  have h1 : ∀ (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)),
      bs.length < 16 → ptsTo a dq (b :: bs) = (ptsToU8 a dq b ∗ ptsTo (a + 1#64) dq bs) := by
    intro a b bs hlen; unfold ptsToU8
    have hcons : b :: bs = [b] ++ bs := rfl
    rw [hcons, ptsTo_append (by simp; omega)]; rfl
  rw [h1 _ _ _ (by decide), h1 _ _ _ (by decide),
    show fmtPtr + 1#64 + 1#64 = fmtPtr + 2#64 by bv_omega]
  rfl

private theorem u04XFmt_4_bytes (fmtPtr : BitVec 64) (dq : Dfrac) :
    ptsTo (fmtPtr + 3#64) dq [0x25#8, 0x2e#8, 0x34#8, 0x58#8] =
      (ptsToU8 (fmtPtr + 3#64) dq 0x25#8 ∗
       ptsToU8 (fmtPtr + 4#64) dq 0x2e#8 ∗
       ptsToU8 (fmtPtr + 5#64) dq 0x34#8 ∗
       ptsToU8 (fmtPtr + 6#64) dq 0x58#8) := by
  have h1 : ∀ (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)),
      bs.length < 16 → ptsTo a dq (b :: bs) = (ptsToU8 a dq b ∗ ptsTo (a + 1#64) dq bs) := by
    intro a b bs hlen; unfold ptsToU8
    have hcons : b :: bs = [b] ++ bs := rfl
    rw [hcons, ptsTo_append (by simp; omega)]; rfl
  rw [h1 _ _ _ (by decide), h1 _ _ _ (by decide), h1 _ _ _ (by decide),
    show fmtPtr + 3#64 + 1#64 = fmtPtr + 4#64 by bv_omega,
    show fmtPtr + 4#64 + 1#64 = fmtPtr + 5#64 by bv_omega,
    show fmtPtr + 5#64 + 1#64 = fmtPtr + 6#64 by bv_omega]
  rfl

private theorem ctx_sep_3 {ctx P1 P2 P3 : SepProp} [SepPersistent ctx]
    (h1 : ctx ⊢ P1) (h2 : ctx ⊢ P2) (h3 : ctx ⊢ P3) : ctx ⊢ P1 ∗ P2 ∗ P3 :=
  Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono h1 (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono h2 h3)))

private abbrev printfCoreEmitEnvCtx (pl : LinkPlacement)
    (fPtr bufPtr apPtr stackPtr grTop : BitVec 64)
    (dqArg : Dfrac) (c : BitVec 32) : Arm64EnvCtx :=
  { calls := fun sym cc spec =>
      (sym = 0 ∧ cc = ccIdC3_1 ∧ ∃ srcPtr dq written addBs,
        spec = pcFwritexV4Spec fPtr bufPtr srcPtr dq written addBs) ∨
      (sym = 1 ∧ cc = ccIdC3_0 ∧ ∃ argPtr,
        spec = pcPopArgV4Spec argPtr apPtr stackPtr grTop dqArg c.toNat) ∨
      (sym = 2 ∧ cc = ccIdC4_0 ∧ ∃ ch written w l,
        spec = pcPadPart0V4Spec fPtr bufPtr ch written w l)
    callsInd := fun _ _ _ => False
    symAddr := fun sym =>
      match sym with
      | 0 => pl.atomAddr statesAtom.id
      | 1 => pl.atomAddr vfprintf_printf_coreAtom.id
      | 2 => pl.atomAddr xdigitsAtom.id
      | _ => pl.atomAddr { unit := "vfprintf", idx := 21 } }

private theorem printf_core_emit_tail_b69 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (fPtr bufPtr fmtPtr apPtr stackPtr grTop x3 x4 tp : BitVec 64)
    (dqFmt dqArg : Dfrac) (c : BitVec 32) (ab : Nat → BitVec 64)
    (hf_ne : fPtr ≠ 0#64) (_hc_le : c.toNat ≤ 0x1F) (_hfmt_va : fmtPtr.toNat + 9 ≤ 2 ^ 64)
    (hbuf_va : bufPtr.toNat + 80 < 2 ^ 64)
    (hab1_show : ab (0 + 1) = ab 0 + 80#64)
    (hab2_show : ab (0 + 1 + 1) = ab 0 + 88#64) :
    ∀ (hexBs : List (BitVec 8)),
      hexBs.length ≤ 2 →
      [0x3c#8, 0x55#8, 0x2b#8] ++ List.replicate (4 - hexBs.length) 0x30#8 ++
        hexBs ++ [0x3e#8] = u04XBodyBytes c →
      (SnBufFileOwn fPtr bufPtr [0x3c#8, 0x55#8, 0x2b#8] ∗
       ptsTo (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) .full hexBs ∗
       ptsToUninit (ab 0 + 88#64) (40 - hexBs.length) ∗
       ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
       ptsTo (fmtPtr + 3#64) dqFmt [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
       ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
       ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
       ptsToU64 apPtr .full stackPtr ∗
       ptsToU64 (apPtr + 8#64) .full grTop ∗
       ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
       ptsToU32 (grTop - 40#64) dqArg c ∗
       ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
       ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
         (hexUpperByte (c.toNat % 16)) ∗
       ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
       ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
       ptsToU64 (ab 0) .full apPtr ∗
       ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
       ptsToU32 (ab 0 + 16#64) .full 1#32 ∗
       ptsToUninit (ab 0 + 20#64) 4 ∗
       ptsToU64 (ab 0 + 24#64) .full x4 ∗
       ptsToU64 (ab 0 + 32#64) .full x3 ∗
       ptsToU32 (ab 0 + 40#64) .full 0#32 ∗
       ptsToUninit (ab 0 + 44#64) 4 ∗
       ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
       ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
       ptsToUninit (ab 0 + 56#64) 24 ∗
       ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
       ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat) ∗
       ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝) ⊢
      wpBlockTerm arm64V4Arch .erased (printfCoreEmitEnvCtx pl fPtr bufPtr apPtr stackPtr grTop dqArg c)
        { tlsBase := tp } printfCore_l2 ab
        (fun rets => |==> (allocaRes printfCore_l2.allocas ab ∗
          (printfCoreEmitV4Spec pl fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).post
            [.int .w64 fPtr, .int .w64 fmtPtr, .int .w64 apPtr, .int .w64 x3, .int .w64 x4] rets))
        (fun rets => |==> (allocaRes printfCore_l2.allocas ab ∗
          (printfCoreEmitV4Spec pl fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).post
            [.int .w64 fPtr, .int .w64 fmtPtr, .int .w64 apPtr, .int .w64 x3, .int .w64 x4] rets))
        (fun out _ => onExit out) 69
        [.int .w64 (BitVec.ofNat 64 c.toNat),
         .int .w64 1#64,
         .int .w64 (fmtPtr + 7#64),
         .int .w64 (pl.atomAddr statesAtom.id),
         .int .w64 3#64,
         .int .w64 0#64,
         .int .w64 0x7ffffffc#64,
         .int .w64 fPtr,
         .int .w64 0#64,
         .int .w64 0#64,
         .int .w64 4#64,
         .int .w64 (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length)] := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccIdC3_1 ∧ ∃ srcPtr dq written addBs,
          spec = pcFwritexV4Spec fPtr bufPtr srcPtr dq written addBs) ∨
        (sym = 1 ∧ cc = ccIdC3_0 ∧ ∃ argPtr,
          spec = pcPopArgV4Spec argPtr apPtr stackPtr grTop dqArg c.toNat) ∨
        (sym = 2 ∧ cc = ccIdC4_0 ∧ ∃ ch written w l,
          spec = pcPadPart0V4Spec fPtr bufPtr ch written w l)
      callsInd := fun _ _ _ => False
      symAddr := fun sym =>
        match sym with
        | 0 => pl.atomAddr statesAtom.id
        | 1 => pl.atomAddr vfprintf_printf_coreAtom.id
        | 2 => pl.atomAddr xdigitsAtom.id
        | _ => pl.atomAddr { unit := "vfprintf", idx := 21 } }
  have hbuf3 : SnBufFileOwn fPtr bufPtr [0x3c#8, 0x55#8, 0x2b#8] =
      (ptsToU32 fPtr .full 0#32 ∗
       ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
       ptsToU64 (fPtr + 40#64) .full (bufPtr + 3#64) ∗
       ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
       ptsTo bufPtr .full [0x3c#8, 0x55#8, 0x2b#8] ∗
       ptsToUninit (bufPtr + 3#64) 77) := sn_bufFile_eq (by decide) hbuf_va
  change ∀ (hexBs : List (BitVec 8)),
      hexBs.length ≤ 2 →
      [0x3c#8, 0x55#8, 0x2b#8] ++ List.replicate (4 - hexBs.length) 0x30#8 ++
        hexBs ++ [0x3e#8] = u04XBodyBytes c →
      _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx _ _ _ _ _ _ _ _
  intro hexBs hlen hbody
  have hza : (ab 0 + BitVec.ofInt 64 128) - (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) =
      BitVec.ofNat 64 hexBs.length := by
    rw [show BitVec.ofInt 64 128 = 128#64 from rfl]; bv_omega
  have hlen_cases : hexBs.length = 0 ∨ hexBs.length = 1 ∨ hexBs.length = 2 := by omega
  have hcz_cases :
      evalCmpPred CmpPred.ne W.w64 (BitVec.ofNat 64 c.toNat) 0#64 = true ∨
      evalCmpPred CmpPred.ne W.w64 (BitVec.ofNat 64 c.toNat) 0#64 = false := by
    cases evalCmpPred CmpPred.ne W.w64 (BitVec.ofNat 64 c.toNat) 0#64 <;> simp
  have hmax4 :
      (if evalCmpPred CmpPred.sge W.w64
          ((BitVec.zeroExtend W.w64.bits
              (if evalCmpPred CmpPred.ne W.w64 (BitVec.ofNat 64 c.toNat) 0#64 = true
               then 0#32 else 1#32) &&& 255#64) +
            (ab 0 + BitVec.ofInt 64 128 - (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length)))
          ((4#64 <<< ((32#64).toNat % W.w64.bits)).sshiftRight ((32#64).toNat % W.w64.bits)) = true
      then
        (BitVec.zeroExtend W.w64.bits
            (if evalCmpPred CmpPred.ne W.w64 (BitVec.ofNat 64 c.toNat) 0#64 = true
             then 0#32 else 1#32) &&& 255#64) +
          (ab 0 + BitVec.ofInt 64 128 - (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length))
      else
        (4#64 <<< ((32#64).toNat % W.w64.bits)).sshiftRight ((32#64).toNat % W.w64.bits)) = 4#64 := by
    rw [hza]
    rcases hcz_cases with hz | hz <;> rcases hlen_cases with h | h | h <;>
      (simp only [hz, h, ↓reduceIte]; decide)
  -- Block 69 -> 70 -> 71 -> 73 -> 74 -> 75 -> 76
  wp_blk; wp_pure_run; wp_cond_f
  wp_blk; wp_pure_run
  apply wpOps_nil_erased
  refine wpTerm_condBr_true_erased (by
    rcases hcz_cases with hz | hz <;>
      (simp only [envGet, List.getD_cons_zero, Val.asBool, hz, ↓reduceIte]; decide)) ?_
  wp_blk; wp_pure_run
  apply wpOps_nil_erased
  refine wpTerm_condBr_true_erased (by
    simp only [envGet, List.getD_cons_zero, Val.asBool]
    rw [hmax4, hza]
    rcases hlen_cases with h | h | h <;> (rw [h]; decide)) ?_
  rw [hmax4, hza]
  wp_blk; wp_pure_run; wp_cond_f
  wp_blk; wp_pure_run; wp_cond_f
  wp_blk; wp_pure_run; wp_cond_f
  -- Block 76: load f->flags = 0 -> b89 (0-byte prefix __fwritex)
  rw [hbuf3]
  wp_blk; wp_pure_run
  refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr) (dq := .full) (v := 0#32)
    (by wp_arg_clean) ?_)
  wp_pure_run; wp_cond_t
  -- Block 89: store w32 (4) at +16, store w64 at +40 (merge u32+uninit4), call __fwritex(prefix, 0, fPtr)
  wp_blk; wp_pure_run
  refine Entails.trans (by sep_perm) (wpOps_storeU32_full (addr := ab 0 + 16#64)
    (old := 1#32) (v := 4#32)
    (by wp_arg_clean; bv_omega)
    (by wp_arg_clean; decide) ?_)
  wp_pure_run
  refine wpOps_cons_store_bupd_uninit_erased (w := .w64) (addr := ab 0 + 40#64)
    (by wp_arg_clean; bv_omega)
    (F := ptsToU32 (ab 0 + 16#64) .full 4#32 ∗
      ptsToU32 fPtr .full 0#32 ∗
      ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
      ptsToU64 (fPtr + 40#64) .full (bufPtr + 3#64) ∗
      ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
      ptsTo bufPtr .full [0x3c#8, 0x55#8, 0x2b#8] ∗
      ptsToUninit (bufPtr + 3#64) 77 ∗
      ptsTo (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) .full hexBs ∗
      ptsToUninit (ab 0 + 88#64) (40 - hexBs.length) ∗
      ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
      ptsTo (fmtPtr + 3#64) dqFmt [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
      ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
      ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
      ptsToU64 apPtr .full stackPtr ∗
      ptsToU64 (apPtr + 8#64) .full grTop ∗
      ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
      ptsToU32 (grTop - 40#64) dqArg c ∗
      ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
      ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
        (hexUpperByte (c.toNat % 16)) ∗
      ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
      ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0) .full apPtr ∗
      ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
      ptsToUninit (ab 0 + 20#64) 4 ∗
      ptsToU64 (ab 0 + 24#64) .full x4 ∗
      ptsToU64 (ab 0 + 32#64) .full x3 ∗
      ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
      ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
      ptsToUninit (ab 0 + 56#64) 24 ∗
      ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat) ∗
      ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝)
    (by
      refine Entails.trans (by rw [show ab 0 + 40#64 + 4#64 = ab 0 + 44#64 by bv_omega]; sep_perm : _ ⊢
        (ptsToU32 (ab 0 + 40#64) .full 0#32 ∗ ptsToUninit (ab 0 + 40#64 + 4#64) 4) ∗ _) ?_
      exact Entails.trans (sepConj_mono (u32_uninit4_to_uninit8 (ab 0 + 40#64) 0#32) Entails.rfl)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))) ?_
  conv => lhs; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, encodeLE_w64_int]
  change _ ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 hexBs.length) ⊢ _
  let pfxPtr : BitVec 64 := pl.atomAddr { unit := "vfprintf", idx := 21 }
  refine Entails.trans ?_ (wpOps_cons_call_erased
    (spec := pcFwritexV4Spec fPtr bufPtr pfxPtr .full [0x3c#8, 0x55#8, 0x2b#8] [])
    (Or.inl ⟨rfl, rfl, pfxPtr, .full, [0x3c#8, 0x55#8, 0x2b#8], [], rfl⟩)
    (P := ptsToU32 (ab 0 + 16#64) .full 4#32 ∗
      ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 hexBs.length) ∗
      ptsTo (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) .full hexBs ∗
      ptsToUninit (ab 0 + 88#64) (40 - hexBs.length) ∗
      ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
      ptsTo (fmtPtr + 3#64) dqFmt [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
      ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
      ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
      ptsToU64 apPtr .full stackPtr ∗
      ptsToU64 (apPtr + 8#64) .full grTop ∗
      ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
      ptsToU32 (grTop - 40#64) dqArg c ∗
      ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
      ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
        (hexUpperByte (c.toNat % 16)) ∗
      ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
      ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0) .full apPtr ∗
      ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
      ptsToUninit (ab 0 + 20#64) 4 ∗
      ptsToU64 (ab 0 + 24#64) .full x4 ∗
      ptsToU64 (ab 0 + 32#64) .full x3 ∗
      ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
      ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
      ptsToUninit (ab 0 + 56#64) 24 ∗
      ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat) ∗
      ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝)
    fun rets => ?_)
  · dsimp only [pcFwritexV4Spec]
    wp_arg_clean
    rw [ptsTo_nil, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono (pure_sep_intro'
      ⟨by simp only [envCtx, pfxPtr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, adrp_add_eq],
       by decide, trivial, by decide, by simp; exact Nat.le_of_lt pfxPtr.isLt⟩ Entails.rfl) Entails.rfl)
    rw [hbuf3]; sep_perm
  · rcases rets with _ | ⟨r0, rets1⟩
    · dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
    rcases rets1 with _ | ⟨_, _⟩
    rotate_left
    · dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
    cases r0 <;> try (dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
    rename_i wr rv
    cases wr <;> try (dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
    dsimp only [pcFwritexV4Spec]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.append_nil,
      ptsTo_nil, emp_sepConj]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = BitVec.ofNat 64 ([] : List (BitVec 8)).length⌝ ∗ _)
      (pure_sepConj_elim_left fun _ => ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := ab 0 + 16#64) (dq := .full)
      (v := 4#32) (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := ab 0 + 40#64) (dq := .full)
      (v := BitVec.ofNat 64 hexBs.length) (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_br
    -- Block 77 -> 78 -> 79 (pad_part_0(fPtr, '0', 4, hexBs.length))
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by
      wp_arg_clean; rcases hlen_cases with h | h | h <;> (rw [h]; decide)) ?_
    -- Block 79: store w64 at +16 (merge u32+uninit4), store w32 at +40 (split u64), call pad_part_0
    wp_blk; wp_pure_run
    refine wpOps_cons_store_bupd_uninit_erased (w := .w64) (addr := ab 0 + 16#64)
      (by wp_arg_clean; bv_omega)
      (F := SnBufFileOwn fPtr bufPtr [0x3c#8, 0x55#8, 0x2b#8] ∗
        ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 hexBs.length) ∗
        ptsTo (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) .full hexBs ∗
        ptsToUninit (ab 0 + 88#64) (40 - hexBs.length) ∗
        ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
        ptsTo (fmtPtr + 3#64) dqFmt [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
        ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
        ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
        ptsToU64 apPtr .full stackPtr ∗
        ptsToU64 (apPtr + 8#64) .full grTop ∗
        ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
        ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
          (hexUpperByte (c.toNat % 16)) ∗
        ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
        ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0) .full apPtr ∗
        ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
        ptsToU64 (ab 0 + 24#64) .full x4 ∗
        ptsToU64 (ab 0 + 32#64) .full x3 ∗
        ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
        ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
        ptsToUninit (ab 0 + 56#64) 24 ∗
        ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat) ∗
        ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝)
      (by
        refine Entails.trans (by rw [show ab 0 + 16#64 + 4#64 = ab 0 + 20#64 by bv_omega]; sep_perm : _ ⊢
          (ptsToU32 (ab 0 + 16#64) .full 4#32 ∗
            ptsToUninit (ab 0 + 16#64 + 4#64) 4) ∗ _) ?_
        exact Entails.trans (sepConj_mono (u32_uninit4_to_uninit8 (ab 0 + 16#64) 4#32) Entails.rfl)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))) ?_
    conv => lhs; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, encodeLE_w64_int]
    change _ ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 hexBs.length) ⊢ _
    wp_pure_run
    refine wpOps_cons_store_bupd_uninit_erased (w := .w32) (addr := ab 0 + 40#64)
      (by wp_arg_clean; bv_omega)
      (F := ptsToUninit (ab 0 + 44#64) 4 ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 hexBs.length) ∗
        SnBufFileOwn fPtr bufPtr [0x3c#8, 0x55#8, 0x2b#8] ∗
        ptsTo (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) .full hexBs ∗
        ptsToUninit (ab 0 + 88#64) (40 - hexBs.length) ∗
        ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
        ptsTo (fmtPtr + 3#64) dqFmt [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
        ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
        ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
        ptsToU64 apPtr .full stackPtr ∗
        ptsToU64 (apPtr + 8#64) .full grTop ∗
        ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
        ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
          (hexUpperByte (c.toNat % 16)) ∗
        ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
        ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0) .full apPtr ∗
        ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
        ptsToU64 (ab 0 + 24#64) .full x4 ∗
        ptsToU64 (ab 0 + 32#64) .full x3 ∗
        ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
        ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
        ptsToUninit (ab 0 + 56#64) 24 ∗
        ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat) ∗
        ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝)
      (by
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 hexBs.length) ∗ _) ?_
        refine Entails.trans (sepConj_mono (u64_to_uninit4_4 (ab 0 + 40#64) _) Entails.rfl) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        rw [show ab 0 + 40#64 + 4#64 = ab 0 + 44#64 by bv_omega]; sep_perm) ?_
    conv => lhs; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, encodeLE_w32_int,
      show BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits 4#32) = 4#32 by decide]
    change _ ∗ ptsToU32 (ab 0 + 40#64) .full 4#32 ⊢ _
    refine Entails.trans ?_ (wpOps_cons_call_erased
      (spec := pcPadPart0V4Spec fPtr bufPtr 0x30#8 [0x3c#8, 0x55#8, 0x2b#8] 4 hexBs.length)
      (Or.inr (Or.inr ⟨rfl, rfl, 0x30#8, [0x3c#8, 0x55#8, 0x2b#8], 4, hexBs.length, rfl⟩))
      (P := ptsToU32 (ab 0 + 40#64) .full 4#32 ∗
        ptsToUninit (ab 0 + 44#64) 4 ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 hexBs.length) ∗
        ptsTo (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) .full hexBs ∗
        ptsToUninit (ab 0 + 88#64) (40 - hexBs.length) ∗
        ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
        ptsTo (fmtPtr + 3#64) dqFmt [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
        ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
        ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
        ptsToU64 apPtr .full stackPtr ∗
        ptsToU64 (apPtr + 8#64) .full grTop ∗
        ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
        ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
          (hexUpperByte (c.toNat % 16)) ∗
        ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
        ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0) .full apPtr ∗
        ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
        ptsToU64 (ab 0 + 24#64) .full x4 ∗
        ptsToU64 (ab 0 + 32#64) .full x3 ∗
        ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
        ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
        ptsToUninit (ab 0 + 56#64) 24 ∗
        ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat) ∗
        ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝)
      fun rets => ?_)
    · dsimp only [pcPadPart0V4Spec]
      wp_arg_clean
      refine Entails.trans ?_ (sepConj_mono (pure_sep_intro'
        ⟨trivial, by decide, by decide,
         by rcases hlen_cases with h | h | h <;> (rw [h]; decide),
         by omega, by decide, by omega, by simp; omega⟩ Entails.rfl) Entails.rfl)
      sep_perm
    · rcases rets with _ | ⟨_, _⟩
      rotate_left
      · dsimp only [pcPadPart0V4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      dsimp only [pcPadPart0V4Spec]
      simp only [List.reverse_nil, List.nil_append]
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := ab 0 + 40#64) (dq := .full)
        (v := 4#32) (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := ab 0 + 16#64) (dq := .full)
        (v := BitVec.ofNat 64 hexBs.length) (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run; wp_br
      -- Block 80: load f->flags = 0 -> b91 (call __fwritex(a, hexBs.length, fPtr))
      let w1 := [0x3c#8, 0x55#8, 0x2b#8] ++ List.replicate (4 - hexBs.length) 0x30#8
      have hw1_len : w1.length ≤ 80 := by simp [w1]; omega
      have hbuf_w1 : SnBufFileOwn fPtr bufPtr w1 =
          (ptsToU32 fPtr .full 0#32 ∗
           ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
           ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 w1.length) ∗
           ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
           ptsTo bufPtr .full w1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 w1.length) (80 - w1.length)) :=
        sn_bufFile_eq hw1_len hbuf_va
      rw [show SnBufFileOwn fPtr bufPtr ([0x3c#8, 0x55#8, 0x2b#8] ++ List.replicate (4 - hexBs.length) 0x30#8) =
          (ptsToU32 fPtr .full 0#32 ∗
           ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
           ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 w1.length) ∗
           ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
           ptsTo bufPtr .full w1 ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 w1.length) (80 - w1.length)) from hbuf_w1]
      wp_blk; wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr) (dq := .full) (v := 0#32)
        (by wp_arg_clean) ?_)
      wp_pure_run; wp_cond_t
      -- Block 91: store w32 at +16 (split u64), call __fwritex(a, hexBs.length, fPtr)
      wp_blk; wp_pure_run
      refine wpOps_cons_store_bupd_uninit_erased (w := .w32) (addr := ab 0 + 16#64)
        (by wp_arg_clean; bv_omega)
        (F := ptsToUninit (ab 0 + 20#64) 4 ∗
          ptsToU32 fPtr .full 0#32 ∗
          ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
          ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 w1.length) ∗
          ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
          ptsTo bufPtr .full w1 ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 w1.length) (80 - w1.length) ∗
          ptsTo (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) .full hexBs ∗
          ptsToUninit (ab 0 + 88#64) (40 - hexBs.length) ∗
          ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
          ptsTo (fmtPtr + 3#64) dqFmt [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
          ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
          ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
          ptsToU64 apPtr .full stackPtr ∗
          ptsToU64 (apPtr + 8#64) .full grTop ∗
          ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
          ptsToU32 (grTop - 40#64) dqArg c ∗
          ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
          ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
            (hexUpperByte (c.toNat % 16)) ∗
          ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
          ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0) .full apPtr ∗
          ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
          ptsToU64 (ab 0 + 24#64) .full x4 ∗
          ptsToU64 (ab 0 + 32#64) .full x3 ∗
          ptsToU32 (ab 0 + 40#64) .full 4#32 ∗
          ptsToUninit (ab 0 + 44#64) 4 ∗
          ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
          ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
          ptsToUninit (ab 0 + 56#64) 24 ∗
          ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat) ∗
          ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝)
        (by
          refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 hexBs.length) ∗ _) ?_
          refine Entails.trans (sepConj_mono (u64_to_uninit4_4 (ab 0 + 16#64) _) Entails.rfl) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          rw [show ab 0 + 16#64 + 4#64 = ab 0 + 20#64 by bv_omega]; sep_perm) ?_
      conv => lhs; simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, encodeLE_w32_int,
        show BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits 4#32) = 4#32 by decide]
      change _ ∗ ptsToU32 (ab 0 + 16#64) .full 4#32 ⊢ _
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝ ∗ _)
        (pure_sepConj_elim_left fun hab2_va => ?_)
      have ha_va : (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length).toNat + hexBs.length ≤ 2 ^ 64 := by
        rw [hab2_show] at hab2_va
        have : (ab 0 + 88#64).toNat + 40 ≤ 2 ^ 64 := hab2_va
        have hsub : (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) =
            (ab 0 + 88#64) + BitVec.ofNat 64 (40 - hexBs.length) := by bv_omega
        rw [hsub]; bv_omega
      refine Entails.trans ?_ (wpOps_cons_call_erased
        (spec := pcFwritexV4Spec fPtr bufPtr (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length)
          .full w1 hexBs)
        (Or.inl ⟨rfl, rfl, ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length, .full, w1, hexBs, rfl⟩)
        (P := ptsToU32 (ab 0 + 16#64) .full 4#32 ∗
          ptsToUninit (ab 0 + 20#64) 4 ∗
          ptsToUninit (ab 0 + 88#64) (40 - hexBs.length) ∗
          ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
          ptsTo (fmtPtr + 3#64) dqFmt [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
          ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
          ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
          ptsToU64 apPtr .full stackPtr ∗
          ptsToU64 (apPtr + 8#64) .full grTop ∗
          ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
          ptsToU32 (grTop - 40#64) dqArg c ∗
          ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
          ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
            (hexUpperByte (c.toNat % 16)) ∗
          ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
          ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0) .full apPtr ∗
          ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
          ptsToU64 (ab 0 + 24#64) .full x4 ∗
          ptsToU64 (ab 0 + 32#64) .full x3 ∗
          ptsToU32 (ab 0 + 40#64) .full 4#32 ∗
          ptsToUninit (ab 0 + 44#64) 4 ∗
          ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
          ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
          ptsToUninit (ab 0 + 56#64) 24 ∗
          ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat))
        fun rets => ?_)
      · dsimp only [pcFwritexV4Spec]
        wp_arg_clean
        refine Entails.trans ?_ (sepConj_mono (pure_sep_intro'
          ⟨trivial, trivial,
           trivial, by simp [w1]; omega, ha_va⟩ Entails.rfl) Entails.rfl)
        rw [hbuf_w1]; sep_perm
      · rcases rets with _ | ⟨r0, rets1⟩
        · dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
        rcases rets1 with _ | ⟨_, _⟩
        rotate_left
        · dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
        cases r0 <;> try (dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
        rename_i wr rv
        cases wr <;> try (dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
        dsimp only [pcFwritexV4Spec]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = BitVec.ofNat 64 hexBs.length⌝ ∗ _)
          (pure_sepConj_elim_left fun _ => ?_)
        wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := ab 0 + 16#64) (dq := .full)
          (v := 4#32) (by wp_arg_clean; bv_omega) ?_)
        wp_pure_run; wp_br
        -- Block 81 -> 10 -> 11 ('>') -> 12 -> 13 -> 14 ('\0') -> 13 -> 1 -> 3 -> 5 -> 6 -> 7 -> 15 (">")
        wp_blk; wp_pure_run; wp_cond_f
        wp_blk; wp_pure_run; wp_br
        wp_blk
        refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 7#64) (dq := dqFmt)
          (b := 0x3e#8) (by wp_arg_clean) ?_)
        wp_pure_run; wp_cond_f
        wp_blk; wp_pure_run; wp_br
        wp_blk; wp_pure_run; wp_cond_f
        wp_blk; wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 8#64) (dq := dqFmt)
          (b := 0x00#8) (by wp_arg_clean; bv_omega) ?_)
        wp_pure_run; wp_br
        wp_blk; wp_pure_run; wp_cond_t
        wp_blk; wp_pure_run; wp_br
        wp_blk; wp_pure_run; wp_cond_t
        have hfmt1 : fmtPtr + 7#64 + 1#64 - (fmtPtr + 7#64) = 1#64 := by bv_omega
        wp_blk; wp_pure_run
        apply wpOps_nil_erased
        refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt1]; decide) ?_
        wp_blk; wp_pure_run
        apply wpOps_nil_erased
        refine wpTerm_condBr_false_erased (by wp_arg_clean; simp [hf_ne]) ?_
        let w2 := w1 ++ hexBs
        have hw2_len : w2.length ≤ 80 := by simp [w2, w1]; omega
        have hbuf_w2 : SnBufFileOwn fPtr bufPtr w2 =
            (ptsToU32 fPtr .full 0#32 ∗
             ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
             ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 w2.length) ∗
             ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
             ptsTo bufPtr .full w2 ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 w2.length) (80 - w2.length)) :=
          sn_bufFile_eq hw2_len hbuf_va
        rw [hbuf_w2]
        wp_blk; wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr) (dq := .full)
          (v := 0#32) (by wp_arg_clean) ?_)
        wp_pure_run; wp_cond_t
        -- Block 15: call __fwritex(fmtPtr + 7, 1, fPtr) for ">"
        wp_blk; wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_storeU32_full (addr := ab 0 + 16#64)
          (old := 4#32) (v := 1#32)
          (by wp_arg_clean; bv_omega) (by wp_arg_clean; rw [hfmt1]; decide) ?_)
        wp_pure_run
        refine Entails.trans ?_ (wpOps_cons_call_erased
          (spec := pcFwritexV4Spec fPtr bufPtr (fmtPtr + 7#64) dqFmt w2 [0x3e#8])
          (Or.inl ⟨rfl, rfl, fmtPtr + 7#64, dqFmt, w2, [0x3e#8], rfl⟩)
          (P := ptsToU32 (ab 0 + 16#64) .full 1#32 ∗
            ptsToUninit (ab 0 + 20#64) 4 ∗
            ptsTo (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) .full hexBs ∗
            ptsToUninit (ab 0 + 88#64) (40 - hexBs.length) ∗
            ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
            ptsTo (fmtPtr + 3#64) dqFmt [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
            ptsToU8 (fmtPtr + 8#64) dqFmt 0x00#8 ∗
            ptsToU64 apPtr .full stackPtr ∗
            ptsToU64 (apPtr + 8#64) .full grTop ∗
            ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
            ptsToU32 (grTop - 40#64) dqArg c ∗
            ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
            ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
              (hexUpperByte (c.toNat % 16)) ∗
            ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
            ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0) .full apPtr ∗
            ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
            ptsToU64 (ab 0 + 24#64) .full x4 ∗
            ptsToU64 (ab 0 + 32#64) .full x3 ∗
            ptsToU32 (ab 0 + 40#64) .full 4#32 ∗
            ptsToUninit (ab 0 + 44#64) 4 ∗
            ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
            ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
            ptsToUninit (ab 0 + 56#64) 24 ∗
            ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat))
          fun rets => ?_)
        · dsimp only [pcFwritexV4Spec]
          wp_arg_clean
          rw [hfmt1]
          refine Entails.trans ?_ (sepConj_mono (pure_sep_intro'
            ⟨trivial, by decide, trivial, by simp [w2, w1]; omega, by simp; bv_omega⟩ Entails.rfl) Entails.rfl)
          rw [hbuf_w2]; sep_perm
        · rcases rets with _ | ⟨r0, rets1⟩
          · dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
          rcases rets1 with _ | ⟨_, _⟩
          rotate_left
          · dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
          cases r0 <;> try (dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
          rename_i wr rv
          cases wr <;> try (dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
          dsimp only [pcFwritexV4Spec]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = BitVec.ofNat 64 [0x3e#8].length⌝ ∗ _)
            (pure_sepConj_elim_left fun _ => ?_)
          wp_pure_run
          refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := ab 0 + 16#64) (dq := .full)
            (v := 1#32) (by wp_arg_clean; bv_omega) ?_)
          wp_pure_run; wp_br
          -- Block 8 (l=1 != 0 -> 9) -> 9 -> 10 -> 11 ('\0' -> 92) -> 92 (fPtr != 0 -> 96) -> 96 (ret 8)
          wp_blk; wp_pure_run
          apply wpOps_nil_erased
          refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt1]; decide) ?_
          wp_blk; wp_pure_run; wp_cond_f
          wp_blk; wp_pure_run; wp_br
          wp_blk
          refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 8#64) (dq := dqFmt)
            (b := 0x00#8) (by wp_arg_clean; bv_omega) ?_)
          wp_pure_run; wp_cond_t
          wp_blk; wp_pure_run
          apply wpOps_nil_erased
          refine wpTerm_condBr_true_erased (by wp_arg_clean; simp [hf_ne]) ?_
          wp_blk; wp_pure_run; apply wpOps_nil_erased; apply wpTerm_ret_erased
          dsimp only [printfCoreEmitV4Spec]
          simp only [printfCore_l2, allocaRes, allocaResAux, sepConj_emp,
            envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero]
          -- Reclaim all 3 allocas back to uninit
          refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 (ab 0) .full apPtr ∗
            ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
            ptsToU32 (ab 0 + 16#64) .full 1#32 ∗
            ptsToU64 (ab 0 + 24#64) .full x4 ∗
            ptsToU64 (ab 0 + 32#64) .full x3 ∗
            ptsToU32 (ab 0 + 40#64) .full 4#32 ∗
            ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
            ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
            ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat) ∗
            ptsTo (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) .full hexBs ∗ _) ?_
          refine Entails.trans (bupd_sepConj_both (ptsToU64_to_uninit (ab 0) apPtr)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 8#64) (ab 0 + 64#64))
            (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 16#64) 1#32)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 24#64) x4)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 32#64) x3)
            (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 40#64) 4#32)
            (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 48#64) 0#32)
            (bupd_sepConj_both (ptsToU32_to_uninit (ab 0 + 52#64) 0#32)
            (bupd_sepConj_both (ptsToU64_to_uninit (ab 0 + 80#64) (BitVec.ofNat 64 c.toNat))
            (bupd_sepConj_both (ptsTo_uninit_of_full (ab 0 + 128#64 - BitVec.ofNat 64 hexBs.length) hexBs)
              (bupd_intro _))))))))))) (bupd_mono ?_)
          refine Entails.trans (pure_sep_intro' hab2_va Entails.rfl) ?_
          rw [hab1_show, hab2_show, alloca0_split_emit (ab 0), alloca2_split_n (ab 0) hexBs.length hlen,
            u04XFmt_split_3_4_1_1 fmtPtr dqFmt]
          have hbody' : w2 ++ [0x3e#8] = u04XBodyBytes c := hbody
          rw [hbody']
          refine Entails.trans ?_ (sepConj_mono Entails.rfl (pure_sep_intro' (by decide) Entails.rfl))
          -- Drop the 3 discarded rodata bytes and unused pure rv equality
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
             ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
               (hexUpperByte (c.toNat % 16)) ∗
             ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
             ⌜rv = BitVec.ofNat 64 [0x3e#8].length⌝) ∗ _)
            (Entails.trans (sepConj_elim_right _ _) ?_)
          unfold ptsToU8; sep_perm

private theorem printf_core_emit_from_b62 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (fPtr bufPtr fmtPtr apPtr stackPtr grTop x3 x4 tp : BitVec 64)
    (dqFmt dqArg : Dfrac) (c : BitVec 32) (ab : Nat → BitVec 64)
    (hf_ne : fPtr ≠ 0#64) (hc_le : c.toNat ≤ 0x1F) (hfmt_va : fmtPtr.toNat + 9 ≤ 2 ^ 64)
    (hbuf_va : bufPtr.toNat + 80 < 2 ^ 64)
    (hab1_show : ab (0 + 1) = ab 0 + 80#64)
    (hab2_show : ab (0 + 1 + 1) = ab 0 + 88#64) :
    (SnBufFileOwn fPtr bufPtr [0x3c#8, 0x55#8, 0x2b#8] ∗
     ptsToUninit (ab 0 + 88#64) 40 ∗
     ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
     ptsTo (fmtPtr + 3#64) dqFmt [0x25#8, 0x2e#8, 0x34#8, 0x58#8] ∗
     ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
     ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
     ptsToU64 apPtr .full stackPtr ∗
     ptsToU64 (apPtr + 8#64) .full grTop ∗
     ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
     ptsToU32 (grTop - 40#64) dqArg c ∗
     ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
     ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
       (hexUpperByte (c.toNat % 16)) ∗
     ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
     ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
     ptsToU64 (ab 0) .full apPtr ∗
     ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
     ptsToU32 (ab 0 + 16#64) .full 1#32 ∗
     ptsToUninit (ab 0 + 20#64) 4 ∗
     ptsToU64 (ab 0 + 24#64) .full x4 ∗
     ptsToU64 (ab 0 + 32#64) .full x3 ∗
     ptsToU32 (ab 0 + 40#64) .full 0#32 ∗
     ptsToUninit (ab 0 + 44#64) 4 ∗
     ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
     ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
     ptsToUninit (ab 0 + 56#64) 24 ∗
     ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
     ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 c.toNat) ∗
     ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝) ⊢
    wpBlockTerm arm64V4Arch .erased (printfCoreEmitEnvCtx pl fPtr bufPtr apPtr stackPtr grTop dqArg c)
      { tlsBase := tp } printfCore_l2 ab
      (fun rets => |==> (allocaRes printfCore_l2.allocas ab ∗
        (printfCoreEmitV4Spec pl fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).post
          [.int .w64 fPtr, .int .w64 fmtPtr, .int .w64 apPtr, .int .w64 x3, .int .w64 x4] rets))
      (fun rets => |==> (allocaRes printfCore_l2.allocas ab ∗
        (printfCoreEmitV4Spec pl fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).post
          [.int .w64 fPtr, .int .w64 fmtPtr, .int .w64 apPtr, .int .w64 x3, .int .w64 x4] rets))
      (fun out _ => onExit out) 62
      [.int .w64 (BitVec.ofNat 64 c.toNat),
       .int .w64 (pl.atomAddr xdigitsAtom.id),
       .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 c.toNat),
       .int .w64 1#64,
       .int .w64 (fmtPtr + 7#64),
       .int .w64 (pl.atomAddr statesAtom.id),
       .int .w64 3#64,
       .int .w64 0#64,
       .int .w64 0x7ffffffc#64,
       .int .w64 fPtr,
       .int .w64 0#64,
       .int .w64 0#64,
       .int .w64 4#64,
       .int .w64 (ab 0 + 128#64)] := by
  -- Shared emit tail from b69 through b96 (reused across c = 0, 1..15, 16..31)
  have htail_b69 := printf_core_emit_tail_b69 (onExit := onExit) pl
    fPtr bufPtr fmtPtr apPtr stackPtr grTop x3 x4 tp dqFmt dqArg c ab
    hf_ne hc_le hfmt_va hbuf_va hab1_show hab2_show
  -- Now dispatch the 3 cases of c.toNat ≤ 31 at b62 -> b61 -> b63 -> b64 -> b69!
  by_cases hc0 : c.toNat = 0
  · -- Case 1: c = 0 (0 iterations of b61)
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hc0]; decide) ?_
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_true_erased (by wp_arg_clean; rw [hc0]; decide) ?_
    simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [show ab 0 + 128#64 = ab 0 + 128#64 - BitVec.ofNat 64 ([] : List (BitVec 8)).length by
      simp only [List.length_nil]; bv_omega]
    refine Entails.trans ?_ (htail_b69 [] (by decide) (by
      simp [u04XBodyBytes, hexUpperByte, hc0]))
    rw [ptsTo_nil, emp_sepConj,
      show (40 - ([] : List (BitVec 8)).length) = 40 from rfl]
    sep_perm
  · by_cases hc16 : c.toNat < 16
    · -- Case 2: 1 ≤ c ≤ 15 (1 iteration of b61)
      have hne0 : (BitVec.ofNat 64 c.toNat != 0#64) = true := by
        simp only [bne_iff_ne]; intro h; bv_omega
      have hshr0 : BitVec.ofNat 64 c.toNat >>> ((4#64).toNat % 64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64), Nat.shiftRight_eq_div_pow]
        change c.toNat / 16 = 0; omega
      have hand15 : BitVec.ofNat 64 c.toNat &&& 15#64 = BitVec.ofNat 64 (c.toNat % 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : c.toNat % 16 < 2 ^ 64),
          show 15 % 2 ^ 64 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      rw [alloca2_split_n (ab 0) 1 (by decide)]
      wp_blk; wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased (by wp_arg_clean; exact hne0) ?_
      -- b61 iteration 1: load xdigits[c % 16], store at ab 0 + 127
      wp_blk; wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU8
        (addr := pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16))
        (dq := .discarded) (b := hexUpperByte (c.toNat % 16))
        (by wp_arg_clean; rw [hand15]) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU8_uninit
        (addr := ab 0 + 128#64 - BitVec.ofNat 64 1) (b := hexUpperByte (c.toNat % 16))
        (by wp_arg_clean; bv_omega)
        (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run; wp_br
      -- b62 exit: u >>> 4 = 0 -> b63 -> b64 -> b69
      wp_blk; wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hshr0]; decide) ?_
      wp_blk; wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased (by wp_arg_clean; simp only [beq_eq_false_iff_ne]; intro h; bv_omega) ?_
      wp_blk; wp_pure_run; wp_cond_t
      simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ]
      have ha1 : ab 0 + 128#64 + 18446744073709551615#64 =
          ab 0 + 128#64 - BitVec.ofNat 64 [hexUpperByte (c.toNat % 16)].length := by
        simp only [List.length_cons, List.length_nil]; bv_omega
      try rw [ha1]
      try rw [show ab 0 + 128#64 - 1#64 = ab 0 + 128#64 - BitVec.ofNat 64 [hexUpperByte (c.toNat % 16)].length by
        simp only [List.length_cons, List.length_nil]; bv_omega]
      refine Entails.trans ?_ (htail_b69 [hexUpperByte (c.toNat % 16)] (by simp) (by
        have hdiv : c.toNat / 16 = 0 := by omega
        simp [u04XBodyBytes, hexUpperByte, hdiv]))
      rw [show [hexUpperByte (c.toNat % 16)].length = 1 from rfl]
      unfold ptsToU8
      sep_perm
    · -- Case 3: 16 ≤ c ≤ 31 (2 iterations of b61)
      have hne0 : (BitVec.ofNat 64 c.toNat != 0#64) = true := by
        simp only [bne_iff_ne]; intro h; bv_omega
      have hshr1 : BitVec.ofNat 64 c.toNat >>> ((4#64).toNat % 64) = 1#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64), Nat.shiftRight_eq_div_pow]
        change c.toNat / 16 = 1; omega
      have hand15 : BitVec.ofNat 64 c.toNat &&& 15#64 = BitVec.ofNat 64 (c.toNat % 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : c.toNat % 16 < 2 ^ 64),
          show 15 % 2 ^ 64 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      rw [alloca2_split_n (ab 0) 2 (by decide),
        ptsToUninit_add (addr := ab 0 + 128#64 - BitVec.ofNat 64 2) (m := 1) (n := 1) (by decide)]
      wp_blk; wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased (by wp_arg_clean; exact hne0) ?_
      -- b61 iteration 1: load xdigits[c % 16], store at ab 0 + 127
      wp_blk; wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU8
        (addr := pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16))
        (dq := .discarded) (b := hexUpperByte (c.toNat % 16))
        (by wp_arg_clean; rw [hand15]) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU8_uninit
        (addr := ab 0 + 128#64 - BitVec.ofNat 64 2 + BitVec.ofNat 64 1)
        (b := hexUpperByte (c.toNat % 16))
        (by wp_arg_clean; bv_omega)
        (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run; wp_br
      -- b62 iteration 2: u = 1 != 0 -> b61
      wp_blk; wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased (by wp_arg_clean; rw [hshr1]; decide) ?_
      -- b61 iteration 2: load xdigits[1], store at ab 0 + 126
      wp_blk; wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU8
        (addr := pl.atomAddr xdigitsAtom.id + 1#64)
        (dq := .discarded) (b := hexUpperByte 1)
        (by wp_arg_clean; rw [hshr1]; congr 1) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU8_uninit
        (addr := ab 0 + 128#64 - BitVec.ofNat 64 2)
        (b := hexUpperByte 1)
        (by wp_arg_clean; bv_omega)
        (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run; wp_br
      -- b62 exit: 1 >>> 4 = 0 -> b63 -> b64 -> b69
      wp_blk; wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hshr1]; decide) ?_
      wp_blk; wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased (by wp_arg_clean; simp only [beq_eq_false_iff_ne]; intro h; bv_omega) ?_
      wp_blk; wp_pure_run; wp_cond_t
      simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ]
      have ha2 : ab 0 + 128#64 + 18446744073709551615#64 + 18446744073709551615#64 =
          ab 0 + 128#64 - BitVec.ofNat 64 [hexUpperByte 1, hexUpperByte (c.toNat % 16)].length := by
        simp only [List.length_cons, List.length_nil]; bv_omega
      try rw [ha2]
      try rw [show ab 0 + 128#64 - 1#64 - 1#64 =
          ab 0 + 128#64 - BitVec.ofNat 64 [hexUpperByte 1, hexUpperByte (c.toNat % 16)].length by
        simp only [List.length_cons, List.length_nil]; bv_omega]
      have hjoin2 : (ptsToU8 (ab 0 + 128#64 - BitVec.ofNat 64 2) .full (hexUpperByte 1) ∗
          ptsToU8 (ab 0 + 128#64 - BitVec.ofNat 64 2 + BitVec.ofNat 64 1) .full
            (hexUpperByte (c.toNat % 16))) =
          ptsTo (ab 0 + 128#64 - BitVec.ofNat 64 2) .full
            [hexUpperByte 1, hexUpperByte (c.toNat % 16)] := by
        unfold ptsToU8
        have hcons : [hexUpperByte 1, hexUpperByte (c.toNat % 16)] =
            [hexUpperByte 1] ++ [hexUpperByte (c.toNat % 16)] := rfl
        rw [hcons, ptsTo_append (by simp)]
        rfl
      refine Entails.trans ?_ (htail_b69 [hexUpperByte 1, hexUpperByte (c.toNat % 16)]
        (by simp) (by
          have hdiv : c.toNat / 16 = 1 := by omega
          simp [u04XBodyBytes, hdiv]))
      rw [show [hexUpperByte 1, hexUpperByte (c.toNat % 16)].length = 2 from rfl,
        ← hjoin2]
      sep_perm

public theorem printf_core_u04X_emit_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl)
    (hfw : ctx ⊢ CodeAtomLoaded fwritexAtom pl)
    (hpop : ctx ⊢ CodeAtomLoaded pop_argAtom pl)
    (hpad : ctx ⊢ CodeAtomLoaded pad_part_0Atom pl)
    (hstates : ctx ⊢ RODataAtomLoaded statesAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded vfprintf_printf_coreAtom pl)
    (hpopjt : ctx ⊢ RODataAtomLoaded vfprintf_pop_argAtom pl)
    (hxdigits : ctx ⊢ RODataAtomLoaded xdigitsAtom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx snprintfMemsetUninitSpec)
    (fPtr bufPtr fmtPtr apPtr stackPtr grTop : BitVec 64)
    (dqFmt dqArg : Dfrac) (c : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr printf_coreAtom.id) ctx
      (printfCoreU04XEmitSpec fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c) := by
  have hro_pre : ctx ⊢
      ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
      ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
        (hexUpperByte (c.toNat % 16)) ∗
      ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) :=
    ctx_sep_3 (states_X_pts hstates)
      (xdigits_byte_pts hxdigits (c.toNat % 16) (by omega))
      (xdigits_byte_pts hxdigits 1 (by decide))
  refine abiCallOk_intro_ctx_pre hro_pre ?_
  have hfw_sym : ∀ (srcPtr : BitVec 64) (dq : Dfrac) (written addBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__fwritex") ctx
        (fwritexBufSpec fPtr bufPtr srcPtr dq written addBs) := fun srcPtr dq written addBs =>
    sn_abiCallOk_sym hpl.sym_fwritex
      (fwritex_buf_abi_ok hpl hfw hmemcpy fPtr bufPtr srcPtr dq written addBs)
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccIdC3_1 ∧ ∃ srcPtr dq written addBs,
          spec = pcFwritexV4Spec fPtr bufPtr srcPtr dq written addBs) ∨
        (sym = 1 ∧ cc = ccIdC3_0 ∧ ∃ argPtr,
          spec = pcPopArgV4Spec argPtr apPtr stackPtr grTop dqArg c.toNat) ∨
        (sym = 2 ∧ cc = ccIdC4_0 ∧ ∃ ch written w l,
          spec = pcPadPart0V4Spec fPtr bufPtr ch written w l)
      callsInd := fun _ _ _ => False
      symAddr := fun sym =>
        match sym with
        | 0 => pl.atomAddr statesAtom.id
        | 1 => pl.atomAddr vfprintf_printf_coreAtom.id
        | 2 => pl.atomAddr xdigitsAtom.id
        | _ => pl.atomAddr { unit := "vfprintf", idx := 21 } }
  have hLower := printfCore_lower (onExit := onExit) pl ctx envCtx 368
    (fun d => d.stackNeed)
    hcode (emp_to_ven_none hpl)
    (fun d hd => by
      simp only [printfCore_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide)
    (fun desc calleeCc sig spec hd hcc hsig hcall => by
      simp only [printfCore_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · rcases hcall with ⟨_, _, srcPtr, dq, written, addBs, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
        · have hccEq : calleeCc = snprintfCcC 3 1 := by
            dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
            injection hcc with h; exact h.symm
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 48 := by
            simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig
            exact hsig.symm
          subst hsigEq
          refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using
            fnSpecAt_v4_of_abiCallOk_bupd_pre
              (abi := fwritexBufSpec fPtr bufPtr srcPtr dq written addBs)
              (Nat.le_refl _)
              (fun rb => by
                change (pcFwritexV4Spec fPtr bufPtr srcPtr dq written addBs).pre
                    [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
                  |==> (fwritexBufSpec fPtr bufPtr srcPtr dq written addBs).pre rb
                dsimp only [pcFwritexV4Spec, fwritexBufSpec]
                exact bupd_intro _)
              (fun rb rb' _ => by
                change (fwritexBufSpec fPtr bufPtr srcPtr dq written addBs).post rb rb' ⊢
                  (pcFwritexV4Spec fPtr bufPtr srcPtr dq written addBs).post
                    [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
                dsimp only [pcFwritexV4Spec, fwritexBufSpec]
                exact Entails.rfl)
              (hfw_sym srcPtr dq written addBs)
        · cases h0
        · cases h0
      · rcases hcall with ⟨h0, _, _⟩ | ⟨_, _, argPtr, rfl⟩ | ⟨h0, _, _⟩
        · cases h0
        · have hccEq : calleeCc = snprintfCcC 3 0 := by
            dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
            injection hcc with h; exact h.symm
          subst hccEq
          have hsigEq : sig = CallSig.c 3 0 0 := by
            simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig
            exact hsig.symm
          subst hsigEq
          refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using
            fnSpecAt_v4_of_abiCallOk_bupd_pre
              (abi := popArgUintSpec argPtr apPtr stackPtr grTop dqArg c.toNat)
              (Nat.le_refl _)
              (fun rb => by
                change (pcPopArgV4Spec argPtr apPtr stackPtr grTop dqArg c.toNat).pre
                    [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
                  |==> (popArgUintSpec argPtr apPtr stackPtr grTop dqArg c.toNat).pre rb
                dsimp only [pcPopArgV4Spec, popArgUintSpec]
                exact bupd_intro _)
              (fun rb rb' _ => by
                change (popArgUintSpec argPtr apPtr stackPtr grTop dqArg c.toNat).post rb rb' ⊢
                  (pcPopArgV4Spec argPtr apPtr stackPtr grTop dqArg c.toNat).post
                    [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] []
                dsimp only [pcPopArgV4Spec, popArgUintSpec]
                exact Entails.rfl)
              (pop_arg_uint_abi_ok hpl hpop hpopjt argPtr apPtr stackPtr grTop dqArg c.toNat)
        · cases h0
      · rcases hcall with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, ch, written, w, l, rfl⟩
        · cases h0
        · cases h0
        · have hccEq : calleeCc = snprintfCcC 4 0 := by
            dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
            injection hcc with h; exact h.symm
          subst hccEq
          have hsigEq : sig = CallSig.c 4 0 368 := by
            simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig
            exact hsig.symm
          subst hsigEq
          refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using
            fnSpecAt_v4_of_abiCallOk_bupd_pre
              (abi := padPart0BufSpec fPtr bufPtr ch written w l)
              (Nat.le_refl _)
              (fun rb => by
                change (pcPadPart0V4Spec fPtr bufPtr ch written w l).pre
                    [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] ⊢
                  |==> (padPart0BufSpec fPtr bufPtr ch written w l).pre rb
                dsimp only [pcPadPart0V4Spec, padPart0BufSpec]
                exact bupd_intro _)
              (fun rb rb' _ => by
                change (padPart0BufSpec fPtr bufPtr ch written w l).post rb rb' ⊢
                  (pcPadPart0V4Spec fPtr bufPtr ch written w l).post
                    [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] []
                dsimp only [pcPadPart0V4Spec, padPart0BufSpec]
                exact Entails.rfl)
              (pad_part_0_buf_abi_ok hpl hpad hfw hmemcpy hmemset fPtr bufPtr ch written w l))
    (fun desc hd => by
      simp only [printfCore_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;>
        simp only [envCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] <;> rfl)
    (fun d hd => by
      have hbytes := printfCore_jt_bytes_eq d hd
      simp only [printfCore_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      have haddr : envCtx.symAddr 1 + BitVec.ofInt 64 0 = pl.atomAddr vfprintf_printf_coreAtom.id := by
        simp only [envCtx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [haddr, hbytes]
      have hrel : realizeRODataBytes vfprintf_printf_coreAtom pl = vfprintf_printf_coreAtom.bytes := rfl
      rw [← hrel]
      exact Entails.trans hjt (roDataAtomLoaded_realizes_bytes vfprintf_printf_coreAtom pl (by decide)))
  refine abiCallOk_of_v4_noTpidr
    (spec := printfCoreEmitV4Spec pl fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c)
    (target := { printfCoreU04XEmitSpec fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c with
      pre := fun rb =>
        (ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
         ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
           (hexUpperByte (c.toNat % 16)) ∗
         ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1)) ∗
        (printfCoreU04XEmitSpec fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).pre rb })
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun tp args ab hab => ?_)
  · change (ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
         ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
           (hexUpperByte (c.toNat % 16)) ∗
         ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1)) ∗
        (printfCoreU04XEmitSpec fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).pre rb ⊢
      (printfCoreEmitV4Spec pl fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).pre
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4]
    dsimp only [printfCoreU04XEmitSpec, printfCoreEmitV4Spec]
    sep_perm
  · change (printfCoreEmitV4Spec pl fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).post
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4]
        [.int .w64 rb'.x0] ⊢
      (printfCoreU04XEmitSpec fPtr bufPtr fmtPtr apPtr stackPtr grTop dqFmt dqArg c).post rb rb'
    dsimp only [printfCoreU04XEmitSpec, printfCoreEmitV4Spec]
    exact Entails.rfl
  · rcases args with _ | ⟨a0, args1⟩
    · dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args1 with _ | ⟨a1, args2⟩
    · dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args2 with _ | ⟨a2, args3⟩
    · dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args3 with _ | ⟨a3, args4⟩
    · dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args4 with _ | ⟨a4, args5⟩
    · dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args5 with _ | ⟨_, _⟩
    rotate_left
    · dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim
    cases a0 <;> try (dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w0 x0; cases w0 <;> try (dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a1 <;> try (dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w1 x1; cases w1 <;> try (dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a2 <;> try (dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w2 x2; cases w2 <;> try (dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a3 <;> try (dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w3 x3; cases w3 <;> try (dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a4 <;> try (dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w4 x4; cases w4 <;> try (dsimp only [printfCoreEmitV4Spec]; exact pure_sepConj_elim_left False.elim)
    dsimp only [printfCoreEmitV4Spec]
    conv => lhs; simp only [printfCore_l2, allocaRes, allocaResAux, sepConj_emp, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hf_ne, hc_le, hfmt_va⟩ => ?_
    subst x0; subst x1; subst x2
    obtain ⟨hab1_eq, hab2_eq⟩ := printfCore_ab_offsets hab
    have hab1_show : ab (0 + 1) = ab 0 + 80#64 := hab1_eq
    have hab2_show : ab (0 + 1 + 1) = ab 0 + 88#64 := hab2_eq
    -- Extract bufPtr VA bound from SnBufFileOwn
    conv => lhs; unfold SnBufFileOwn; simp only [sepConj_assoc]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜([] : List (BitVec 8)).length ≤ 80 ∧ bufPtr.toNat + 80 < 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨_, hbuf_va⟩ => ?_)
    have hpack0 : (ptsToU32 fPtr .full 0#32 ∗
        ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
        ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
        ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
        ptsTo bufPtr .full [] ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (80 - ([] : List (BitVec 8)).length)) =
        SnBufFileOwn fPtr bufPtr [] := (sn_bufFile_eq (by decide) hbuf_va).symm
    -- Split alloca 0 and format string
    conv => lhs; rw [alloca0_split_emit (ab 0), u04XFmt_split_3_4_1_1 fmtPtr dqFmt,
      u04XFmt_3_bytes fmtPtr dqFmt, u04XFmt_4_bytes fmtPtr dqFmt]
    -- Block 0
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0) (v := apPtr)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 8#64) (v := ab 0 + 64#64)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 24#64) (v := x4)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := ab 0 + 32#64) (v := x3)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU32_uninit (addr := ab 0 + 48#64) (v := 0#32)
      (by wp_arg_clean; bv_omega) (by wp_arg_clean) ?_)
    wp_br
    -- Block 11 -> 12 -> 13 -> 14 ('U') -> 13 -> 14 ('+') -> 13 -> 14 ('%') -> 13 -> 1 -> 3 -> 4 ('.') -> 5 -> 6
    wp_blk
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr) (dq := dqFmt) (b := 0x3c#8)
      (by wp_arg_clean) ?_)
    wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 1#64) (dq := dqFmt) (b := 0x55#8)
      (by wp_arg_clean) ?_)
    wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 2#64) (dq := dqFmt) (b := 0x2b#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 3#64) (dq := dqFmt) (b := 0x25#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_t
    have hfmt3 : fmtPtr + 1#64 + 1#64 + 1#64 - fmtPtr = 3#64 := by bv_omega
    wp_blk; wp_pure_run; wp_br
    wp_blk; wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 4#64) (dq := dqFmt) (b := 0x2e#8)
      (by wp_arg_clean; bv_omega) ?_)
    wp_pure_run; wp_cond_f
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt3]; decide) ?_
    -- Block 6: fPtr != 0 -> b7 (load f->flags = 0 -> b15)
    wp_blk; wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; simp [hf_ne]) ?_
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr) (dq := .full) (v := 0#32)
      (by wp_arg_clean) ?_)
    wp_pure_run; wp_cond_t
    -- Block 15: call __fwritex(fmtPtr, 3, fPtr) for "<U+"
    wp_blk; wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU32_uninit (addr := ab 0 + 16#64)
      (v := 3#32) (by wp_arg_clean; bv_omega) (by wp_arg_clean; rw [hfmt3]; decide) ?_)
    wp_pure_run
    refine Entails.trans ?_ (wpOps_cons_call_erased
      (spec := pcFwritexV4Spec fPtr bufPtr fmtPtr dqFmt [] [0x3c#8, 0x55#8, 0x2b#8])
      (Or.inl ⟨rfl, rfl, fmtPtr, dqFmt, [], [0x3c#8, 0x55#8, 0x2b#8], rfl⟩)
      (P := ptsToU32 (ab 0 + 16#64) .full 3#32 ∗
        ptsToU8 (fmtPtr + 3#64) dqFmt 0x25#8 ∗
        ptsToU8 (fmtPtr + 4#64) dqFmt 0x2e#8 ∗
        ptsToU8 (fmtPtr + 5#64) dqFmt 0x34#8 ∗
        ptsToU8 (fmtPtr + 6#64) dqFmt 0x58#8 ∗
        ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
        ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
        ptsToU64 apPtr .full stackPtr ∗
        ptsToU64 (apPtr + 8#64) .full grTop ∗
        ptsToU32 (apPtr + 24#64) .full 0xffffffd8#32 ∗
        ptsToU32 (grTop - 40#64) dqArg c ∗
        ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
        ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
          (hexUpperByte (c.toNat % 16)) ∗
        ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
        ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0) .full apPtr ∗
        ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
        ptsToUninit (ab 0 + 20#64) 4 ∗
        ptsToU64 (ab 0 + 24#64) .full x4 ∗
        ptsToU64 (ab 0 + 32#64) .full x3 ∗
        ptsToUninit (ab 0 + 40#64) 4 ∗
        ptsToUninit (ab 0 + 44#64) 4 ∗
        ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
        ptsToUninit (ab 0 + 52#64) 4 ∗
        ptsToUninit (ab 0 + 56#64) 24 ∗
        ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab (0 + 1)) 8 ∗
        ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab (0 + 1 + 1)) 40)
      fun rets => ?_)
    · dsimp only [pcFwritexV4Spec]
      wp_arg_clean
      rw [hfmt3]
      refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' ⟨trivial, by decide, trivial, by decide, by simp; omega⟩ Entails.rfl) Entails.rfl)
      rw [u04XFmt_3_bytes fmtPtr dqFmt, ← hpack0]
      sep_perm
    · rcases rets with _ | ⟨r0, rets1⟩
      · dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      rcases rets1 with _ | ⟨_, _⟩
      rotate_left
      · dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      cases r0 <;> try (dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      rename_i wr rv
      cases wr <;> try (dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      dsimp only [pcFwritexV4Spec]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = BitVec.ofNat 64 [0x3c#8, 0x55#8, 0x2b#8].length⌝ ∗ _)
        (pure_sepConj_elim_left fun _ => ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := ab 0 + 16#64) (dq := .full) (v := 3#32)
        (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run; wp_br
      -- Block 8 (l=3 != 0 -> 9) -> 9 -> 10 -> 11 ('%') -> 12 -> 13 -> 1 -> 3 -> 4 ('.') -> 5 -> 6 -> 7 -> 15 (0-byte __fwritex)
      wp_blk; wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt3]; decide) ?_
      wp_blk; wp_pure_run; wp_cond_f
      wp_blk; wp_pure_run; wp_br
      -- Second outer loop at fmt+3 = '%':
      wp_blk
      refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 3#64) (dq := dqFmt) (b := 0x25#8)
        (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run; wp_cond_f
      wp_blk; wp_pure_run; wp_br
      wp_blk; wp_pure_run; wp_cond_t
      wp_blk; wp_pure_run; wp_br
      wp_blk; wp_pure_run; wp_cond_f
      wp_blk; wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 4#64) (dq := dqFmt) (b := 0x2e#8)
        (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run; wp_cond_f
      have hfmt0 : fmtPtr + 1#64 + 1#64 + 1#64 - (fmtPtr + 1#64 + 1#64 + 1#64) = 0#64 := by bv_omega
      wp_blk; wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt0]; decide) ?_
      -- Block 6 -> 7 -> 15 (0-byte __fwritex)
      wp_blk; wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased (by wp_arg_clean; simp [hf_ne]) ?_
      have hbuf3 : SnBufFileOwn fPtr bufPtr [0x3c#8, 0x55#8, 0x2b#8] =
          (ptsToU32 fPtr .full 0#32 ∗
           ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
           ptsToU64 (fPtr + 40#64) .full (bufPtr + 3#64) ∗
           ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
           ptsTo bufPtr .full [0x3c#8, 0x55#8, 0x2b#8] ∗
           ptsToUninit (bufPtr + 3#64) 77) := sn_bufFile_eq (by decide) hbuf_va
      rw [hbuf3]
      wp_blk; wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr) (dq := .full) (v := 0#32)
        (by wp_arg_clean) ?_)
      wp_pure_run; wp_cond_t
      -- Block 15 (0-byte __fwritex at fmtPtr+3)
      wp_blk; wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU32_full (addr := ab 0 + 16#64)
        (old := 3#32) (v := 0#32) (by wp_arg_clean; bv_omega) (by wp_arg_clean; rw [hfmt0]; decide) ?_)
      wp_pure_run
      refine Entails.trans ?_ (wpOps_cons_call_erased
        (spec := pcFwritexV4Spec fPtr bufPtr (fmtPtr + 3#64) dqFmt [0x3c#8, 0x55#8, 0x2b#8] [])
        (Or.inl ⟨rfl, rfl, fmtPtr + 3#64, dqFmt, [0x3c#8, 0x55#8, 0x2b#8], [], rfl⟩)
        (P := ptsToU32 (ab 0 + 16#64) .full 0#32 ∗
          ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
          ptsToU8 (fmtPtr + 3#64) dqFmt 0x25#8 ∗
          ptsToU8 (fmtPtr + 4#64) dqFmt 0x2e#8 ∗
          ptsToU8 (fmtPtr + 5#64) dqFmt 0x34#8 ∗
          ptsToU8 (fmtPtr + 6#64) dqFmt 0x58#8 ∗
          ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
          ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
          ptsToU64 apPtr .full stackPtr ∗
          ptsToU64 (apPtr + 8#64) .full grTop ∗
          ptsToU32 (apPtr + 24#64) .full 0xffffffd8#32 ∗
          ptsToU32 (grTop - 40#64) dqArg c ∗
          ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
          ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
            (hexUpperByte (c.toNat % 16)) ∗
          ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
          ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0) .full apPtr ∗
          ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
          ptsToUninit (ab 0 + 20#64) 4 ∗
          ptsToU64 (ab 0 + 24#64) .full x4 ∗
          ptsToU64 (ab 0 + 32#64) .full x3 ∗
          ptsToUninit (ab 0 + 40#64) 4 ∗
          ptsToUninit (ab 0 + 44#64) 4 ∗
          ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
          ptsToUninit (ab 0 + 52#64) 4 ∗
          ptsToUninit (ab 0 + 56#64) 24 ∗
          ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab (0 + 1)) 8 ∗
          ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab (0 + 1 + 1)) 40)
        fun rets => ?_)
      · dsimp only [pcFwritexV4Spec]
        wp_arg_clean
        rw [hfmt0, ptsTo_nil, emp_sepConj]
        refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' ⟨by bv_omega, by decide, trivial, by decide, by simp; omega⟩ Entails.rfl) Entails.rfl)
        rw [hbuf3]
        sep_perm
      · rcases rets with _ | ⟨r0, rets1⟩
        · dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
        rcases rets1 with _ | ⟨_, _⟩
        rotate_left
        · dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
        cases r0 <;> try (dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
        rename_i wr rv
        cases wr <;> try (dsimp only [pcFwritexV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
        dsimp only [pcFwritexV4Spec]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.append_nil,
          ptsTo_nil, emp_sepConj]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = BitVec.ofNat 64 ([] : List (BitVec 8)).length⌝ ∗ _)
          (pure_sepConj_elim_left fun _ => ?_)
        wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := ab 0 + 16#64) (dq := .full) (v := 0#32)
          (by wp_arg_clean; bv_omega) ?_)
        wp_pure_run; wp_br
        -- Block 8 (l=0 -> b16)
        wp_blk; wp_pure_run
        apply wpOps_nil_erased
        refine wpTerm_condBr_true_erased (by wp_arg_clean; rw [hfmt0]; decide) ?_
        -- Block 16 -> 18 -> 20 -> 21 -> 22 -> 26 -> 24 -> 27 -> 28 -> 29 -> 31 -> 34 -> 35 -> 36 -> 33 -> 34 -> 37 -> 39 -> 40 -> 42 -> 43 -> 44 -> 52 (f != 0 -> 53)
        wp_blk; wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 4#64) (dq := dqFmt) (b := 0x2e#8)
          (by wp_arg_clean; bv_omega) ?_)
        wp_pure_run; wp_cond_t
        wp_blk; wp_pure_run
        refine wpOps_cons_insertBits32_16_erased (a := 10377#32) (b := 1#32) (c := 0x00012889#32)
          rfl rfl rfl ?_
        wp_pure_run; wp_br
        wp_blk; wp_pure_run; wp_cond_f
        wp_blk; wp_pure_run; wp_cond_f
        wp_blk; wp_pure_run; wp_cond_t
        wp_blk; wp_pure_run; wp_br
        wp_blk; wp_pure_run; wp_cond_t
        wp_blk; wp_pure_run
        apply wpOps_nil_erased
        refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt0]; decide) ?_
        wp_blk; wp_pure_run; wp_cond_f
        wp_blk; wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 5#64) (dq := dqFmt) (b := 0x34#8)
          (by wp_arg_clean; bv_omega) ?_)
        wp_pure_run; wp_cond_t
        wp_blk; wp_pure_run
        refine wpOps_cons_insertBits32_16_erased (a := 52428#32) (b := 3276#32) (c := 0x0ccccccc#32)
          rfl rfl rfl ?_
        wp_pure_run; wp_br
        wp_blk; wp_pure_run; wp_cond_f
        wp_blk; wp_pure_run
        apply wpOps_nil_erased
        refine wpTerm_condBr_false_erased (by wp_arg_clean; rw [hfmt0]; decide) ?_
        wp_blk; wp_pure_run; wp_br
        wp_blk; wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 6#64) (dq := dqFmt) (b := 0x58#8)
          (by wp_arg_clean; bv_omega) ?_)
        wp_pure_run; wp_br
        wp_blk; wp_pure_run; wp_cond_t
        wp_blk; wp_pure_run; wp_br
        wp_blk; wp_pure_run; wp_cond_f
        wp_blk; wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := pl.atomAddr statesAtom.id + 23#64)
          (dq := .discarded) (b := 0x0b#8)
          (by
            wp_arg_clean
            simp only [envCtx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, adrp_add_eq]
            rw [BitVec.add_assoc]; congr 1) ?_)
        wp_pure_run; wp_cond_t
        wp_blk; wp_pure_run; wp_cond_f
        wp_blk; wp_pure_run; wp_cond_f
        wp_blk; wp_pure_run; wp_cond_t
        -- Block 52: fPtr != 0 -> b53
        wp_blk; wp_pure_run
        apply wpOps_nil_erased
        refine wpTerm_condBr_false_erased (by wp_arg_clean; simp [hf_ne]) ?_
        -- Block 53: call pop_arg(ab 0 + 80, 11, apPtr)
        wp_blk; wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := ab 0) (dq := .full) (v := apPtr)
          (by wp_arg_clean; bv_omega) ?_)
        wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_storeU32_full (addr := ab 0 + 16#64)
          (old := 0#32) (v := 1#32) (by wp_arg_clean; bv_omega) (by wp_arg_clean; decide) ?_)
        wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_storeU32_uninit (addr := ab 0 + 40#64)
          (v := 0#32) (by wp_arg_clean; bv_omega) (by wp_arg_clean; decide) ?_)
        wp_pure_run
        refine Entails.trans (by sep_perm) (wpOps_storeU32_uninit (addr := ab 0 + 52#64)
          (v := 0#32) (by wp_arg_clean; bv_omega) (by wp_arg_clean; decide) ?_)
        wp_pure_run
        refine Entails.trans ?_ (wpOps_cons_call_erased
          (spec := pcPopArgV4Spec (ab 0 + 80#64) apPtr stackPtr grTop dqArg c.toNat)
          (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 80#64, rfl⟩))
          (P := ptsToU32 (ab 0 + 16#64) .full 1#32 ∗
            ptsToU32 (ab 0 + 40#64) .full 0#32 ∗
            ptsToU32 (ab 0 + 52#64) .full 0#32 ∗
            SnBufFileOwn fPtr bufPtr [0x3c#8, 0x55#8, 0x2b#8] ∗
            ptsTo fmtPtr dqFmt [0x3c#8, 0x55#8, 0x2b#8] ∗
            ptsToU8 (fmtPtr + 3#64) dqFmt 0x25#8 ∗
            ptsToU8 (fmtPtr + 4#64) dqFmt 0x2e#8 ∗
            ptsToU8 (fmtPtr + 5#64) dqFmt 0x34#8 ∗
            ptsToU8 (fmtPtr + 6#64) dqFmt 0x58#8 ∗
            ptsTo (fmtPtr + 7#64) dqFmt [0x3e#8] ∗
            ptsTo (fmtPtr + 8#64) dqFmt [0x00#8] ∗
            ptsToU8 (pl.atomAddr statesAtom.id + 23#64) .discarded 0x0b#8 ∗
            ptsToU8 (pl.atomAddr xdigitsAtom.id + BitVec.ofNat 64 (c.toNat % 16)) .discarded
              (hexUpperByte (c.toNat % 16)) ∗
            ptsToU8 (pl.atomAddr xdigitsAtom.id + 1#64) .discarded (hexUpperByte 1) ∗
            ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0) .full apPtr ∗
            ptsToU64 (ab 0 + 8#64) .full (ab 0 + 64#64) ∗
            ptsToUninit (ab 0 + 20#64) 4 ∗
            ptsToU64 (ab 0 + 24#64) .full x4 ∗
            ptsToU64 (ab 0 + 32#64) .full x3 ∗
            ptsToUninit (ab 0 + 44#64) 4 ∗
            ptsToU32 (ab 0 + 48#64) .full 0#32 ∗
            ptsToUninit (ab 0 + 56#64) 24 ∗
            ⌜(ab (0 + 1)).toNat + 8 ≤ 2 ^ 64⌝ ∗
            ⌜(ab (0 + 1 + 1)).toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab (0 + 1 + 1)) 40)
          fun rets => ?_)
        · dsimp only [pcPopArgV4Spec]
          wp_arg_clean
          rw [hab1_show, show BitVec.ofNat 32 c.toNat = c by bv_omega]
          refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' ⟨by bv_omega, by decide, trivial, by omega⟩ Entails.rfl) Entails.rfl)
          sep_perm
        · rcases rets with _ | ⟨_, _⟩
          rotate_left
          · dsimp only [pcPopArgV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
          dsimp only [pcPopArgV4Spec]
          simp only [List.reverse_nil, List.nil_append]
          wp_pure_run
          refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := ab 0 + 16#64) (dq := .full) (v := 1#32)
            (by wp_arg_clean; bv_omega) ?_)
          wp_pure_run
          refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := ab 0 + 40#64) (dq := .full) (v := 0#32)
            (by wp_arg_clean; bv_omega) ?_)
          wp_pure_run
          refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := ab 0 + 52#64) (dq := .full) (v := 0#32)
            (by wp_arg_clean; bv_omega) ?_)
          wp_pure_run; wp_br
          -- Block 47: check f->flags = 0 -> b48 -> b50 -> b51 (switch arm 23 -> b57)
          rw [hbuf3]
          wp_blk; wp_pure_run
          refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr) (dq := .full) (v := 0#32)
            (by wp_arg_clean) ?_)
          wp_pure_run; wp_cond_f
          wp_blk; wp_pure_run
          refine Entails.trans (by sep_perm) (wpOps_loadU8 (addr := fmtPtr + 6#64) (dq := dqFmt) (b := 0x58#8)
            (by wp_arg_clean; bv_omega) ?_)
          wp_pure_run; wp_cond_t
          wp_blk; wp_pure_run; wp_cond_f
          -- Block 51: switch on 'X' - 'A' = 23 -> arm 23 = b57!
          wp_blk; apply wpOps_nil_erased
          refine wpTerm_switch_arm_erased (tgt := 57) (armArgs := [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]) ?_ ?_
          · simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.asNat]; decide
          -- Block 57: load arg = c.toNat from ab 0 + 80 -> br 62!
          wp_blk; wp_pure_run
          refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := ab 0 + 80#64) (dq := .full)
            (v := BitVec.ofNat 64 c.toNat) (by wp_arg_clean; bv_omega) ?_)
          wp_pure_run; wp_br
          -- Normalize the 15 arguments entering b62
          have hargs62 : envGetList
              [Val.int W.w64
                  ((envCtx.symAddr 2 + BitVec.ofInt 64 0 &&& 18446744073709547520#64) +
                    (envCtx.symAddr 2 + BitVec.ofInt 64 0 &&& 4095#64)),
                Val.int W.w64 (envCtx.symAddr 2 + BitVec.ofInt 64 0 &&& 4095#64), Val.int W.w64 4095#64,
                Val.int W.w64 (envCtx.symAddr 2 + BitVec.ofInt 64 0), Val.int W.w64 (ab 0 + BitVec.ofInt 64 128),
                Val.int W.w64 (envCtx.symAddr 2 + BitVec.ofInt 64 0 &&& 18446744073709547520#64),
                Val.int W.w64 18446744073709547520#64, Val.int W.w64 (envCtx.symAddr 2 + BitVec.ofInt 64 0),
                Val.int W.w64 (BitVec.ofNat 64 c.toNat), Val.int W.w64 (ab 0 + BitVec.ofInt 64 80),
                Val.int W.w64
                  (BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits 88#8) &&& 32#32)),
                Val.int W.w32 (BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits 88#8) &&& 32#32), Val.int W.w32 32#32,
                Val.int W.w32 (BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits 88#8)),
                Val.int W.w64
                  (BitVec.zeroExtend W.w64.bits
                    (if
                        evalCmpPred CmpPred.sle W.w32
                            (BitVec.truncate W.w32.bits
                              (BitVec.zeroExtend W.w64.bits
                                (BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits 52#8) - 48#32)))
                            (BitVec.truncate W.w32.bits 2147483647#64 +
                              evalBinOp BinOp.mul W.w32
                                (BitVec.truncate W.w32.bits
                                  (BitVec.zeroExtend W.w64.bits
                                    (BitVec.truncate W.w32.bits (fmtPtr + 1#64 + 1#64 + 1#64 - (fmtPtr + 1#64 + 1#64 + 1#64)))))
                                (BitVec.truncate W.w32.bits 4294967286#64)) =
                          true then
                      BitVec.truncate W.w32.bits
                          (BitVec.zeroExtend W.w64.bits
                            (BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits 52#8) - 48#32)) +
                        (BitVec.truncate W.w32.bits
                              (BitVec.zeroExtend W.w64.bits
                                (BitVec.truncate W.w32.bits (fmtPtr + 1#64 + 1#64 + 1#64 - (fmtPtr + 1#64 + 1#64 + 1#64)))) +
                            BitVec.truncate W.w32.bits
                                (BitVec.zeroExtend W.w64.bits
                                  (BitVec.truncate W.w32.bits
                                    (fmtPtr + 1#64 + 1#64 + 1#64 - (fmtPtr + 1#64 + 1#64 + 1#64)))) <<<
                              ((2#32).toNat % W.w32.bits)) <<<
                          ((1#32).toNat % W.w32.bits)
                    else BitVec.truncate W.w32.bits 4294967295#64)),
                Val.int W.w64
                  (BitVec.zeroExtend W.w64.bits
                    (BitVec.truncate W.w32.bits (fmtPtr + 1#64 + 1#64 + 1#64 - (fmtPtr + 1#64 + 1#64 + 1#64)))),
                Val.int W.w64
                  (BitVec.zeroExtend W.w64.bits
                    (if evalCmpPred CmpPred.ne W.w64 (0#64 &&& 8192#64) 0#64 = true then
                      BitVec.truncate W.w32.bits 0#64 &&& 4294901759#32
                    else BitVec.truncate W.w32.bits 0#64)),
                Val.int W.w64 fPtr,
                Val.int W.w64
                  (BitVec.zeroExtend W.w64.bits
                    (2147483647#32 -
                      BitVec.truncate W.w32.bits
                        (BitVec.zeroExtend W.w64.bits
                          (BitVec.truncate W.w32.bits
                              (BitVec.zeroExtend W.w64.bits
                                (BitVec.truncate W.w32.bits 0#64 + BitVec.truncate W.w32.bits 0#64)) +
                            BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits 3#32))))),
                Val.int W.w64 (fmtPtr + 1#64 + 1#64 + 1#64 - (fmtPtr + 1#64 + 1#64 + 1#64)),
                Val.int W.w64
                  (BitVec.zeroExtend W.w64.bits
                    (BitVec.truncate W.w32.bits
                        (BitVec.zeroExtend W.w64.bits (BitVec.truncate W.w32.bits 0#64 + BitVec.truncate W.w32.bits 0#64)) +
                      BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits 3#32))),
                Val.int W.w64
                  ((envCtx.symAddr 0 + BitVec.ofInt 64 0 &&& 18446744073709547520#64) +
                    (envCtx.symAddr 0 + BitVec.ofInt 64 0 &&& 4095#64)),
                Val.int W.w64 (fmtPtr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64),
                Val.int W.w64 (BitVec.zeroExtend W.w64.bits 1#32), Val.int W.w64 (BitVec.zeroExtend W.w64.bits 88#8)]
              [8, 0, 10, 8, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 4] =
              [.int .w64 (BitVec.ofNat 64 c.toNat),
               .int .w64 (pl.atomAddr xdigitsAtom.id),
               .int .w64 0#64,
               .int .w64 (BitVec.ofNat 64 c.toNat),
               .int .w64 1#64,
               .int .w64 (fmtPtr + 7#64),
               .int .w64 (pl.atomAddr statesAtom.id),
               .int .w64 3#64,
               .int .w64 0#64,
               .int .w64 0x7ffffffc#64,
               .int .w64 fPtr,
               .int .w64 0#64,
               .int .w64 0#64,
               .int .w64 4#64,
               .int .w64 (ab 0 + 128#64)] := by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero,
              List.getD_cons_succ, hfmt0, envCtx, show BitVec.ofInt 64 0 = 0#64 from rfl,
              BitVec.add_zero, adrp_add_eq, show BitVec.ofInt 64 128 = 128#64 from rfl,
              List.cons.injEq, and_true, true_and]
            repeat' apply And.intro
            all_goals (apply congrArg (Val.int .w64); first | rfl | decide | bv_omega)
          rw [hargs62]
          refine Entails.trans ?_ (printf_core_emit_from_b62 (onExit := onExit) pl
            fPtr bufPtr fmtPtr apPtr stackPtr grTop x3 x4 tp dqFmt dqArg c ab
            hf_ne hc_le hfmt_va hbuf_va hab1_show hab2_show)
          rw [hab2_show, hbuf3, u04XFmt_4_bytes fmtPtr dqFmt,
            show BitVec.ofNat 32 c.toNat = c by bv_omega]
          sep_perm

end VerifiedLibraries.Musl.Snprintf
