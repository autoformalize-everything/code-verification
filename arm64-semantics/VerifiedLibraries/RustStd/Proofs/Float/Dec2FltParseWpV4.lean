/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4Ops
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseTailV4
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimalSound
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseFracV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## Standalone BitVec & Pure Helpers (No Inline `bv_omega` Inside WP Proofs) -/

private theorem pds_bv64_loc776_add4 (loc : BitVec 64) : loc + 776#64 + 4#64 = loc + 780#64 := by bv_omega

private theorem pds_bv64_loc8_add768 (loc : BitVec 64) : loc + 8#64 + 768#64 = loc + 776#64 := by bv_omega

private theorem replicate_add {α : Type} (n m : Nat) (x : α) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem spanBytes_append_eq (p : BitVec 8 → Bool) :
    ∀ xs : List (BitVec 8), (spanBytes p xs).1 ++ (spanBytes p xs).2 = xs
  | [] => rfl
  | b :: rest => by
    unfold spanBytes
    cases p b
    · simp
    · simp only [↓reduceIte, List.cons_append]
      exact congrArg (b :: ·) (spanBytes_append_eq p rest)

/-! ## Phase 4: Integer Digit Loop (Blocks 6–14, 22 -> Block 23 / 40 / 46) -/

private theorem pds_blk7_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (z0 : List (BitVec 8)) (afterZ0Len : Nat)
    (hz0_len : z0.length + afterZ0Len = bs.length)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full (pureParseDecimalSeq bs) ∗
              ptsTo slicePtr dq bs)) ⊢ post [])
    (hspan_z0 : (spanBytes (· == 0x30#8) bs).2 = bs.drop z0.length) :
    ∀ (curRest : List (BitVec 8)) (curB : BitVec 8) (intPre : List (BitVec 8))
      (buf : List (BitVec 8)),
      isAsciiDigitB curB = true →
      bs.take (z0.length + intPre.length) = z0 ++ intPre →
      bs.drop (z0.length + intPre.length) = curB :: curRest →
      (∀ x ∈ intPre, isAsciiDigitB x = true) →
      (intPre = [] → curB ≠ 0x30#8) →
      (intPre ≠ [] → intPre.getD 0 0#8 ≠ 0x30#8) →
      PdsBufMatches buf (intPre.map (fun (b : BitVec 8) => b.toNat - 0x30)) →
      (PdsLocalState (ab 0) 0#64 buf 0#32 0#8 ∗
       ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          7 [.int .w64 (BitVec.ofNat 64 intPre.length),
             .int .w64 (ab 0 + 8#64),
             .int .w64 (BitVec.ofNat 64 z0.length),
             .int .w64 (BitVec.ofNat 64 afterZ0Len),
             .int .w64 (BitVec.ofNat 64 (curB.toNat - 0x30)),
             .int .w64 (BitVec.ofNat 64 (afterZ0Len - 1)),
             .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 slicePtr, .int .w64 (ab 0)] := by
  intro curRest
  induction curRest with
  | nil =>
    intro curB intPre buf hcurB htake hdrop hint_dig hfirst0 hfirst_ne hbuf
    have hbs_eq : bs = z0 ++ (intPre ++ [curB]) := by
      have h1 : bs = bs.take (z0.length + intPre.length) ++ bs.drop (z0.length + intPre.length) :=
        (List.take_append_drop _ _).symm
      rw [htake, hdrop, List.append_assoc] at h1; exact h1
    have haz_eq : afterZ0Len = intPre.length + 1 := by
      have hl := congrArg List.length hbs_eq; simp at hl; omega
    have hint_len_lt : intPre.length < 2 ^ 64 := by omega
    let intAll := intPre ++ [curB]
    let intDigs := intAll.map (fun (b : BitVec 8) => b.toNat - 0x30)
    have hdigs_snoc : intDigs = intPre.map (fun (b : BitVec 8) => b.toNat - 0x30) ++ [curB.toNat - 0x30] := by
      simp [intDigs, intAll]
    have hBlk9 : ∀ (buf1 : List (BitVec 8)),
        PdsBufMatches buf1 intDigs →
        (PdsLocalState (ab 0) 0#64 buf1 0#32 0#8 ∗
         ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          9 [.int .w64 (BitVec.ofNat 64 intPre.length),
             .int .w64 (ab 0 + 8#64),
             .int .w64 (BitVec.ofNat 64 z0.length),
             .int .w64 (BitVec.ofNat 64 afterZ0Len),
             .int .w64 (BitVec.ofNat 64 (afterZ0Len - 1)),
             .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 slicePtr, .int .w64 (ab 0)] := by
      intro buf1 hbuf1
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 9 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [show afterZ0Len - 1 = intPre.length by omega, beq_self_eq_true]
      simp only [↓reduceIte]
      -- Block 22 -> Block 23
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 22 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      unfold PdsLocalState
      refine Entails.trans (by sep_perm)
        (wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ (ab 0) 0#64 (BitVec.ofNat 64 intPre.length + 1#64)
          (by v4_eval) (by v4_eval) ?_)
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      rw [pds_bv64_add_ofNat_1, pds_bv64_add_comm_ofNat,
          show z0.length + (intPre.length + 1) = bs.length by omega,
          show intPre.length + 1 = intDigs.length by simp [intDigs, intAll]]
      have hint_all_dig : ∀ x ∈ intAll, isAsciiDigitB x = true := by
        intro x hx; rcases List.mem_append.mp hx with h1 | h2
        · exact hint_dig x h1
        · simp at h2; subst h2; exact hcurB
      have hdrop_z0 : bs.drop z0.length = intAll := by
        rw [hbs_eq, List.drop_left]
      have hpure : pureParseDecimalSeq bs =
          let (d', dpM, t') :=
            if intDigs.isEmpty then ([], 0#32, false)
            else
              let trimmed := trimTrailingZeros intDigs
              let dpM := 0#32 + BitVec.ofNat 32 intDigs.length
              if trimmed.length > 768 then (trimmed.take 768, dpM, true)
              else (trimmed, dpM, false)
          { digits := d', dp := dpM + parseDecSeqExp [], truncated := t' } := by
        unfold pureParseDecimalSeq
        have hsp1 : (spanBytes (· == 0x30#8) bs).2 = intAll := by rw [hspan_z0, hdrop_z0]
        have hsp2 : spanBytes isAsciiDigitB intAll = (intAll, []) :=
          spanBytes_eq_of_all isAsciiDigitB hint_all_dig
        dsimp only
        rw [hsp1, hsp2]
      have hbackZ : intDigs ≠ [] → countBackZeros (bs.take bs.length).reverse =
          intDigs.length - (trimTrailingZeros intDigs).length := by
        intro _
        rw [List.take_length, hbs_eq]
        have hf_dig : isAsciiDigitB (intAll.getD 0 0#8) = true := by
          cases hi : intPre with
          | nil => simpa [intAll, hi] using hcurB
          | cons i0 is => simpa [intAll, hi] using hint_dig i0 (by rw [hi]; exact List.mem_cons_self ..)
        have hf_nz : intAll.getD 0 0#8 ≠ 0x30#8 := by
          cases hi : intPre with
          | nil => simpa [intAll, hi] using hfirst0 hi
          | cons i0 is => simpa [intAll, hi] using hfirst_ne (by rw [hi]; simp)
        rw [pds_backZ_of_mant (fun x hx => Or.inr (hint_all_dig x hx)) (by simp [intAll]) hf_dig hf_nz,
            digitsIgnoringDot_map_digits hint_all_dig]
      rw [hpure] at hPost
      refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
        PdsLocalState (ab 0) (BitVec.ofNat 64 intDigs.length) buf1 0#32 0#8 ∗
        ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
      exact pds_blk23_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
        intDigs [] bs.length buf1 (by simp [intDigs, intAll]; omega) hbackZ
        (by simp) (by simp) hbuf1 hbs_lt hsret_va hloc_va hPost
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 7 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [pds_bv64_gt767_iff intPre.length hint_len_lt]
    by_cases hlt768 : intPre.length < 768
    · have hnot_gt : ¬(767 < intPre.length) := by omega
      simp only [hnot_gt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 8 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      unfold PdsLocalState
      refine Entails.trans (by sep_perm)
        (wpOps_store_byte_at_erased _ _ _ _ _ _ _ _ _ _ (ab 0 + 8#64) buf intPre.length
          (BitVec.ofNat 8 (curB.toNat - 0x30))
          (by v4_eval) (by v4_eval; rw [pds_bv64_trunc8_ofNat]) (by rw [hbuf.1]; omega) ?_)
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
        PdsLocalState (ab 0) 0#64 (buf.set intPre.length (BitVec.ofNat 8 (curB.toNat - 0x30))) 0#32 0#8 ∗
        ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
      exact hBlk9 _ (by
        rw [hdigs_snoc]
        have h1 := pdsBufMatches_snoc_lt (d := curB.toNat - 0x30) hbuf (by simp; omega)
        simpa using h1)
    · have hgt : 767 < intPre.length := by omega
      simp only [hgt, decide_true, ↓reduceIte]
      exact hBlk9 buf (by
        rw [hdigs_snoc]
        exact pdsBufMatches_snoc_ge hbuf (by simp; omega))
  | cons nextB rest2 ih =>
    intro curB intPre buf hcurB htake hdrop hint_dig hfirst0 hfirst_ne hbuf
    have hbs_eq : bs = z0 ++ intPre ++ (curB :: nextB :: rest2) := by
      have h1 : bs = bs.take (z0.length + intPre.length) ++ bs.drop (z0.length + intPre.length) :=
        (List.take_append_drop _ _).symm
      rw [htake, hdrop] at h1; exact h1
    have haz_eq : afterZ0Len = intPre.length + (curB :: nextB :: rest2).length := by
      have hl := congrArg List.length hbs_eq; simp at hl ⊢; omega
    have hint_len_lt : intPre.length < 2 ^ 64 := by omega
    let intAll := intPre ++ [curB]
    let intDigs := intAll.map (fun (b : BitVec 8) => b.toNat - 0x30)
    have hdigs_snoc : intDigs = intPre.map (fun (b : BitVec 8) => b.toNat - 0x30) ++ [curB.toNat - 0x30] := by
      simp [intDigs, intAll]
    have htake1 : bs.take (z0.length + intAll.length) = z0 ++ intAll := by
      have h1 : bs = (z0 ++ intAll) ++ (nextB :: rest2) := by
        simpa [intAll, List.append_assoc] using hbs_eq
      have hl : (z0 ++ intAll).length = z0.length + intAll.length := List.length_append
      conv => lhs; rw [h1, ← hl]
      exact List.take_left
    have hdrop1 : bs.drop (z0.length + intAll.length) = nextB :: rest2 := by
      have h1 : bs = (z0 ++ intAll) ++ (nextB :: rest2) := by
        simpa [intAll, List.append_assoc] using hbs_eq
      have hl : (z0 ++ intAll).length = z0.length + intAll.length := List.length_append
      conv => lhs; rw [h1, ← hl]
      exact List.drop_left
    have hget_next : bs.getD (z0.length + intPre.length + 1) 0#8 = nextB := by
      have hlen1 : z0.length + intAll.length = z0.length + intPre.length + 1 := by simp [intAll]; omega
      rw [hlen1] at hdrop1
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    have hint_all_dig : ∀ x ∈ intAll, isAsciiDigitB x = true := by
      intro x hx; rcases List.mem_append.mp hx with h1 | h2
      · exact hint_dig x h1
      · simp at h2; subst h2; exact hcurB
    have hf_dig : isAsciiDigitB (intAll.getD 0 0#8) = true := by
      cases hi : intPre with
      | nil => simpa [intAll, hi] using hcurB
      | cons i0 is => simpa [intAll, hi] using hint_dig i0 (by rw [hi]; exact List.mem_cons_self ..)
    have hf_nz : intAll.getD 0 0#8 ≠ 0x30#8 := by
      cases hi : intPre with
      | nil => simpa [intAll, hi] using hfirst0 hi
      | cons i0 is => simpa [intAll, hi] using hfirst_ne (by rw [hi]; simp)
    have hBlk9 : ∀ (buf1 : List (BitVec 8)),
        PdsBufMatches buf1 intDigs →
        (PdsLocalState (ab 0) 0#64 buf1 0#32 0#8 ∗
         ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          9 [.int .w64 (BitVec.ofNat 64 intPre.length),
             .int .w64 (ab 0 + 8#64),
             .int .w64 (BitVec.ofNat 64 z0.length),
             .int .w64 (BitVec.ofNat 64 afterZ0Len),
             .int .w64 (BitVec.ofNat 64 (afterZ0Len - 1)),
             .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 slicePtr, .int .w64 (ab 0)] := by
      intro buf1 hbuf1
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 9 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pds_bv64_eq_iff (by omega) hint_len_lt]
      have hne_end : afterZ0Len - 1 ≠ intPre.length := by simp at haz_eq; omega
      simp only [hne_end, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 10: load nextB at slicePtr + z0.length + intPre.length + 1
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 10 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine Entails.trans (by sep_perm)
        (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs (z0.length + intPre.length + 1)
          (by v4_eval; rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega)
          (by simp at haz_eq; omega) ?_)
      rw [hget_next]
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pds_bv8_sub48_le9_iff]
      cases hnext : isAsciiDigitB nextB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 11: store len := intPre.length + 1 and check nextB ≠ '.'
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 11 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_; v4_eval
        unfold PdsLocalState
        refine Entails.trans (by sep_perm)
          (wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ (ab 0) 0#64 (BitVec.ofNat 64 intPre.length + 1#64)
            (by v4_eval; exact pds_bv64_add_ofInt0 _) (by v4_eval) ?_)
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        have hdot_iff : (BitVec.zeroExtend 32 nextB == 46#32) = (nextB == 0x2e#8) :=
          pds_bv8_zext32_eq_iff nextB 0x2e#8
        simp only [bne, pds_bv8_zext64_trunc32, hdot_iff]
        rw [pds_bv64_add_ofNat_1,
            pds_bv64_sub_of_le (by simp at haz_eq; omega : intPre.length + 1 ≤ afterZ0Len) (by omega),
            pds_bv64_add_ofNat_add,
            show afterZ0Len - (intPre.length + 1) = (nextB :: rest2).length by simp at haz_eq ⊢; omega,
            show z0.length + (intPre.length + 1) = z0.length + intAll.length by simp [intAll],
            show intPre.length + 1 = intDigs.length by simp [intDigs, intAll]]
        have hsp1 : (spanBytes (· == 0x30#8) bs).2 = intAll ++ (nextB :: rest2) := by
          rw [hspan_z0]
          have h1 : bs = z0 ++ (intAll ++ (nextB :: rest2)) := by
            simpa [intAll, List.append_assoc] using hbs_eq
          rw [h1, List.drop_left]
        have hsp2 : spanBytes isAsciiDigitB (intAll ++ (nextB :: rest2)) = (intAll, nextB :: rest2) :=
          spanBytes_eq_of_split isAsciiDigitB hint_all_dig hnext
        cases hdot : (nextB == 0x2e#8)
        · simp only [Bool.not_false, ↓reduceIte]
          -- Not '.': jump to Block 23
          have hne_dot : nextB ≠ 0x2e#8 := ne_of_beq_false hdot
          have hpure : pureParseDecimalSeq bs =
              let (d', dpM, t') :=
                if intDigs.isEmpty then ([], 0#32, false)
                else
                  let trimmed := trimTrailingZeros intDigs
                  let dpM := 0#32 + BitVec.ofNat 32 intDigs.length
                  if trimmed.length > 768 then (trimmed.take 768, dpM, true)
                  else (trimmed, dpM, false)
              { digits := d', dp := dpM + parseDecSeqExp (nextB :: rest2), truncated := t' } := by
            unfold pureParseDecimalSeq
            dsimp only
            rw [hsp1, hsp2]
            have hmatch : (match nextB :: rest2 with
                | 0x2e#8 :: afterDot =>
                  if intDigs.isEmpty then
                    let (zFrac, afterZFrac) := spanBytes (· == 0x30#8) afterDot
                    let (fracBytes, rem) := spanBytes isAsciiDigitB afterZFrac
                    let fracDigs := fracBytes.map fun (b : BitVec 8) => b.toNat - 0x30
                    (fracDigs, -(BitVec.ofNat 32 (zFrac.length + fracDigs.length)), rem)
                  else
                    let (fracBytes, rem) := spanBytes isAsciiDigitB afterDot
                    let fracDigs := fracBytes.map fun (b : BitVec 8) => b.toNat - 0x30
                    (intDigs ++ fracDigs, -(BitVec.ofNat 32 fracDigs.length), rem)
                | _ => (intDigs, 0#32, nextB :: rest2)) = (intDigs, 0#32, nextB :: rest2) := by
              cases hnb : nextB == 0x2e#8
              · split
                · next _ h_eq => exact absurd (List.cons.inj h_eq).1 hne_dot
                · rfl
              · rw [hdot] at hnb; cases hnb
            exact congrArg (fun (p : List Nat × BitVec 32 × List (BitVec 8)) =>
              let (allDigs, dpBase, rem) := p
              let (digits', dpMant, trunc') :=
                if allDigs.isEmpty then ([], dpBase, false)
                else
                  let trimmed := trimTrailingZeros allDigs
                  let dpM := dpBase + BitVec.ofNat 32 allDigs.length
                  if trimmed.length > 768 then (trimmed.take 768, dpM, true)
                  else (trimmed, dpM, false)
              ({ digits := digits', dp := dpMant + parseDecSeqExp rem, truncated := trunc' } : PureDecSeq)) hmatch
          have hbackZ : intDigs ≠ [] → countBackZeros (bs.take (z0.length + intAll.length)).reverse =
              intDigs.length - (trimTrailingZeros intDigs).length := by
            intro _
            rw [htake1, pds_backZ_of_mant (fun x hx => Or.inr (hint_all_dig x hx)) (by simp [intAll]) hf_dig hf_nz,
                digitsIgnoringDot_map_digits hint_all_dig]
          rw [hpure] at hPost
          refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
            PdsLocalState (ab 0) (BitVec.ofNat 64 intDigs.length) buf1 0#32 0#8 ∗
            ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
          exact pds_blk23_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            intDigs (nextB :: rest2) (z0.length + intAll.length) buf1
            (by simp [intDigs, intAll] at haz_eq ⊢; omega) hbackZ
            (by simp [intAll] at haz_eq ⊢; omega) hdrop1 hbuf1 hbs_lt hsret_va hloc_va hPost
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          -- Is '.': Block 12 -> Block 13 -> Block 40 or 14 -> 46
          have hnb_dot : nextB = 0x2e#8 := beq_iff_eq.mp hdot
          subst hnb_dot
          refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 12 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
          rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
              pds_bv64_eq_iff (by simp [intDigs, intAll]; omega) (by decide)]
          have hne0 : intDigs.length ≠ 0 := by simp [intDigs, intAll]
          simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [pds_bv64_not_add_sub (by simp [intDigs, intAll] at haz_eq ⊢; omega) (by omega),
              show afterZ0Len - intDigs.length - 1 = rest2.length by simp [intDigs, intAll] at haz_eq ⊢; omega,
              pds_bv64_add_ofNat_succ]
          -- Block 13: check 8 ≤ rest2.length
          refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 13 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
          rw [BitVec.zero_or, pds_bv64_ge8_iff rest2.length (by simp at haz_eq; omega)]
          have htake_dot : bs.take (z0.length + intAll.length + 1) = z0 ++ (intAll ++ [0x2e#8]) := by
            have h1 : bs = (z0 ++ (intAll ++ [0x2e#8])) ++ rest2 := by
              simpa [intAll, List.append_assoc] using hbs_eq
            have hl : (z0 ++ (intAll ++ [0x2e#8])).length = z0.length + intAll.length + 1 := by
              simp [intAll]; omega
            conv => lhs; rw [h1, ← hl]
            exact List.take_left
          have hdrop_dot : bs.drop (z0.length + intAll.length + 1) = rest2 := by
            have h1 : bs = (z0 ++ (intAll ++ [0x2e#8])) ++ rest2 := by
              simpa [intAll, List.append_assoc] using hbs_eq
            have hl : (z0 ++ (intAll ++ [0x2e#8])).length = z0.length + intAll.length + 1 := by
              simp [intAll]; omega
            conv => lhs; rw [h1, ← hl]
            exact List.drop_left
          have hinv_frac : FracMantInv bs z0 (intAll ++ [0x2e#8]) rest2 intDigs
              (z0.length + intAll.length + 1) rest2.length := by
            have hm_pos : 0 < intAll.length := by simp [intAll]
            have hhd : (intAll ++ [0x2e#8]).getD 0 0#8 = intAll.getD 0 0#8 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm_pos, ← List.getD_eq_getElem?_getD]
            refine ⟨htake_dot, hdrop_dot, by simp [intAll] at haz_eq ⊢; omega, Nat.le_refl _,
                    by simp [digitsIgnoringDot_append, digitsIgnoringDot, digitsIgnoringDot_map_digits hint_all_dig, intDigs],
                    fun x hx => by
                      rcases List.mem_append.mp hx with h1 | h2
                      · exact Or.inr (hint_all_dig x h1)
                      · simp at h2; exact Or.inl h2,
                    fun _ => ⟨by simp, by rw [hhd]; exact hf_dig, by rw [hhd]; exact hf_nz⟩,
                    fun hnil => by simp [intDigs, intAll] at hnil⟩
          have hPost_frac : FracPost sretPtr slicePtr dq bs intDigs rest2 rest2.length ab post := by
            have hpure : pureParseDecimalSeq bs =
                let (fracBytes, rem) := spanBytes isAsciiDigitB rest2
                let allDigs := intDigs ++ fracBytes.map (fun (b : BitVec 8) => b.toNat - 0x30)
                let dpBase := -(BitVec.ofNat 32 (rest2.length - rem.length))
                let (d', dpM, t') :=
                  if allDigs.isEmpty then ([], dpBase, false)
                  else
                    let trimmed := trimTrailingZeros allDigs
                    let dpM := dpBase + BitVec.ofNat 32 allDigs.length
                    if trimmed.length > 768 then (trimmed.take 768, dpM, true)
                    else (trimmed, dpM, false)
                { digits := d', dp := dpM + parseDecSeqExp rem, truncated := t' } := by
              unfold pureParseDecimalSeq
              dsimp only
              rw [hsp1, hsp2]
              have hne_emp : (List.map (fun (b : BitVec 8) => b.toNat - 0x30) intAll).isEmpty = false := by
                simp [intAll]
              simp only [hne_emp, Bool.false_eq_true, ↓reduceIte]
              have hsp_len : (spanBytes isAsciiDigitB rest2).1.length =
                  rest2.length - (spanBytes isAsciiDigitB rest2).2.length := by
                have h := congrArg List.length (spanBytes_append_eq isAsciiDigitB rest2)
                rw [List.length_append] at h; omega
              dsimp only [intDigs]
              simp only [List.length_map, hsp_len]
            rw [hpure] at hPost
            exact hPost
          have hpre_le : intDigs.length ≤ bs.length := by simp [intDigs, intAll] at haz_eq ⊢; omega
          by_cases h8 : 8 ≤ rest2.length
          · simp only [h8, decide_true, ↓reduceIte]
            refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
              PdsLocalState (ab 0) (BitVec.ofNat 64 intDigs.length) buf1 0#32 0#8 ∗
              ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
            exact pds_blk40_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
              z0 (intAll ++ [0x2e#8]) rest2 intDigs (z0.length + intAll.length + 1) rest2.length
              buf1 h8 hpre_le hinv_frac hbuf1 hbs_lt hsret_va hloc_va hPost_frac
          · simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- Block 14 -> Block 46
            refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 14 _ _ _ _ rfl _ ?_
            apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
            refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
              PdsLocalState (ab 0) (BitVec.ofNat 64 intDigs.length) buf1 0#32 0#8 ∗
              ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
            exact pds_blk46_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
              z0 (intAll ++ [0x2e#8]) rest2 intDigs (z0.length + intAll.length + 1) rest2.length
              buf1 hpre_le hinv_frac hbuf1 hbs_lt hsret_va hloc_va hPost_frac
      · simp only [↓reduceIte]
        rw [pds_bv8_sub48_val64 hnext, pds_bv64_add_ofNat_1,
            show intPre.length + 1 = intAll.length by simp [intAll]]
        refine Entails.trans (by sep_perm)
          (ih nextB intAll buf1 hnext htake1 hdrop1 hint_all_dig
            (fun h0 => by simp [intAll] at h0) (fun _ => hf_nz) hbuf1)
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 7 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [pds_bv64_gt767_iff intPre.length hint_len_lt]
    by_cases hlt768 : intPre.length < 768
    · have hnot_gt : ¬(767 < intPre.length) := by omega
      simp only [hnot_gt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 8 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      unfold PdsLocalState
      refine Entails.trans (by sep_perm)
        (wpOps_store_byte_at_erased _ _ _ _ _ _ _ _ _ _ (ab 0 + 8#64) buf intPre.length
          (BitVec.ofNat 8 (curB.toNat - 0x30))
          (by v4_eval) (by v4_eval; rw [pds_bv64_trunc8_ofNat]) (by rw [hbuf.1]; omega) ?_)
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
        PdsLocalState (ab 0) 0#64 (buf.set intPre.length (BitVec.ofNat 8 (curB.toNat - 0x30))) 0#32 0#8 ∗
        ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
      exact hBlk9 _ (by
        rw [hdigs_snoc]
        have h1 := pdsBufMatches_snoc_lt (d := curB.toNat - 0x30) hbuf (by simp; omega)
        simpa using h1)
    · have hgt : 767 < intPre.length := by omega
      simp only [hgt, decide_true, ↓reduceIte]
      exact hBlk9 buf (by
        rw [hdigs_snoc]
        exact pdsBufMatches_snoc_ge hbuf (by simp; omega))

/-! ## Phase 5: Leading-Zero Loop (Blocks 2–5, 15–16, 30) & Entry (Block 0–1) -/

private theorem pds_blk2_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (buf : List (BitVec 8))
    (hbuf : PdsBufMatches buf [])
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
              DecimalSeqAt sretPtr .full (pureParseDecimalSeq bs) ∗
              ptsTo slicePtr dq bs)) ⊢ post []) :
    ∀ (cur z0Seen : List (BitVec 8)),
      cur ≠ [] →
      bs = z0Seen ++ cur →
      (∀ b ∈ z0Seen, b = 0x30#8) →
      (PdsLocalState (ab 0) 0#64 buf 0#32 0#8 ∗
       ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          2 [.int .w64 (ab 0 + 8#64),
             .int .w64 (BitVec.ofNat 64 z0Seen.length),
             .int .w64 (BitVec.ofNat 64 cur.length),
             .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 slicePtr, .int .w64 (ab 0)] := by
  intro cur
  induction cur with
  | nil => intro _ hne; exact absurd rfl hne
  | cons b rest ih =>
    intro z0Seen _ hbs_eq hz0_all
    have hlen_bs : z0Seen.length + (b :: rest).length = bs.length := by
      rw [hbs_eq, List.length_append]
    have hoff_lt : z0Seen.length < bs.length := by simp at hlen_bs; omega
    have hdrop : bs.drop z0Seen.length = b :: rest := by rw [hbs_eq, List.drop_left]
    have hget : bs.getD z0Seen.length 0#8 = b := by
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 2 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    refine Entails.trans (by sep_perm)
      (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs z0Seen.length
        (by v4_eval) hoff_lt ?_)
    rw [hget]
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have hz_iff : (BitVec.zeroExtend 32 b == 48#32) = (b == 0x30#8) :=
      pds_bv8_zext32_eq_iff b 0x30#8
    simp only [bne, hz_iff]
    cases hz : (b == 0x30#8)
    · simp only [Bool.not_false, ↓reduceIte]
      have hspan_z0 : (spanBytes (· == 0x30#8) bs).2 = b :: rest := by
        rw [hbs_eq]
        exact congrArg Prod.snd
          (spanBytes_eq_of_split (· == 0x30#8) (fun x hx => beq_iff_eq.mpr (hz0_all x hx)) hz)
      -- Block 5: check b is digit
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 5 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pds_bv32_zext64_trunc32, pds_bv8_sub48_gt9_iff]
      cases hb : isAsciiDigitB b
      · simp only [Bool.not_false, ↓reduceIte]
        -- Block 15: store 0 at ab 0 and check b ≠ '.'
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 15 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_; v4_eval
        unfold PdsLocalState
        refine Entails.trans (by sep_perm)
          (wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ (ab 0) 0#64 0#64
            (by v4_eval; exact pds_bv64_add_ofInt0 _) (by v4_eval) ?_)
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        have hdot_iff : (BitVec.zeroExtend 32 b == 46#32) = (b == 0x2e#8) :=
          pds_bv8_zext32_eq_iff b 0x2e#8
        simp only [bne, pds_bv8_zext64_trunc32, hdot_iff]
        rw [pds_bv64_sub_of_le (by omega : z0Seen.length ≤ bs.length) (by omega),
            show bs.length - z0Seen.length = (b :: rest).length by omega]
        cases hdot : (b == 0x2e#8)
        · simp only [Bool.not_false, ↓reduceIte]
          -- Block 30 -> Block 31
          refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 30 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          have hne_dot : b ≠ 0x2e#8 := ne_of_beq_false hdot
          have hpure : pureParseDecimalSeq bs =
              { digits := [], dp := 0#32 + parseDecSeqExp (b :: rest), truncated := false } := by
            unfold pureParseDecimalSeq
            dsimp only
            rw [hspan_z0]
            simp only [spanBytes, hb, Bool.false_eq_true, ↓reduceIte, List.map_nil]
            cases hb_eq : b == 0x2e#8
            · have hb_ne : b ≠ 0x2e#8 := ne_of_beq_false hb_eq
              split
              · next _ h_eq => exact absurd (List.cons.inj h_eq).1 hb_ne
              · rfl
            · exact absurd (beq_iff_eq.mp hb_eq) hne_dot
          rw [hpure] at hPost
          refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
            PdsLocalState (ab 0) 0#64 buf 0#32 0#8 ∗
            ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
          exact pds_blk31_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            [] 0#32 false (b :: rest) z0Seen.length buf hlen_bs hdrop (by simp) hbuf.1 (by simp)
            hbs_lt hsret_va hloc_va hPost
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          -- Block 16 -> Block 17
          have hb_dot : b = 0x2e#8 := beq_iff_eq.mp hdot
          subst hb_dot
          refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 16 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          rw [pds_bv64_not_add_sub (by simp at hlen_bs; omega) (by omega),
              show bs.length - z0Seen.length - 1 = rest.length by simp at hlen_bs; omega,
              pds_bv64_add_ofNat_succ,
              show (0x2e#8 :: rest).length = rest.length + 1 by simp]
          have hdrop_ad : bs.drop (z0Seen.length + 1) = rest := by
            rw [← List.drop_drop, hdrop]; rfl
          have hPost_ad : (let (_, afterZFrac) := spanBytes (· == 0x30#8) rest
              FracPost sretPtr slicePtr dq bs [] afterZFrac rest.length ab post) := by
            have hpure : pureParseDecimalSeq bs =
                let (_, afterZFrac) := spanBytes (· == 0x30#8) rest
                let (fracBytes, rem) := spanBytes isAsciiDigitB afterZFrac
                let allDigs := [] ++ fracBytes.map (fun (b : BitVec 8) => b.toNat - 0x30)
                let dpBase := -(BitVec.ofNat 32 (rest.length - rem.length))
                let (d', dpM, t') :=
                  if allDigs.isEmpty then ([], dpBase, false)
                  else
                    let trimmed := trimTrailingZeros allDigs
                    let dpM := dpBase + BitVec.ofNat 32 allDigs.length
                    if trimmed.length > 768 then (trimmed.take 768, dpM, true)
                    else (trimmed, dpM, false)
                { digits := d', dp := dpM + parseDecSeqExp rem, truncated := t' } := by
              unfold pureParseDecimalSeq
              dsimp only
              rw [hspan_z0]
              simp only [spanBytes, hb, Bool.false_eq_true, ↓reduceIte, List.map_nil,
                List.isEmpty_nil, List.nil_append]
              have hlen1 := congrArg List.length (spanBytes_append_eq (· == 0x30#8) rest)
              have hlen2 := congrArg List.length
                (spanBytes_append_eq isAsciiDigitB (spanBytes (· == 0x30#8) rest).2)
              rw [List.length_append] at hlen1 hlen2
              have hsum : (spanBytes (· == 0x30#8) rest).1.length +
                  (spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) rest).2).1.length =
                  rest.length - (spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) rest).2).2.length := by
                omega
              simp only [List.length_map, hsum]
            rw [hpure] at hPost
            exact hPost
          refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
            PdsLocalState (ab 0) 0#64 buf 0#32 0#8 ∗
            ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
          exact pds_blk17_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            rest z0Seen.length buf (by simp at hlen_bs; omega) hdrop_ad hbuf hbs_lt hsret_va hloc_va hPost_ad
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        -- Block 6 -> Block 7 (integer digit loop!)
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 6 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        rw [pds_bv8_sub48_val64 hb,
            pds_bv64_not_add_sub (by simp at hlen_bs; omega) (by omega),
            show bs.length - z0Seen.length - 1 = (b :: rest).length - 1 by omega]
        refine Entails.trans (by sep_perm)
          (pds_blk7_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            z0Seen (b :: rest).length hlen_bs hbs_lt hsret_va hloc_va hPost
            (by rw [hspan_z0, hdrop]) rest b [] buf hb
            (by simp [hbs_eq]) (by simpa using hdrop) (fun _ h => nomatch h)
            (fun _ => ne_of_beq_false hz) (fun h => absurd rfl h) (by simpa using hbuf))
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hb0 : b = 0x30#8 := beq_iff_eq.mp hz
      subst hb0
      -- Block 3: check bs.length ≠ z0Seen.length + 1
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 3 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pds_bv64_add_ofNat_1, pds_bv64_sub1_of_pos (by simp) (by omega)]
      have hne_end : (!(BitVec.ofNat 64 bs.length == BitVec.ofNat 64 (z0Seen.length + 1))) =
          decide (rest ≠ []) := by
        rw [pds_bv64_eq_iff (by omega) (by omega)]
        cases rest <;> simp at hlen_bs ⊢ <;> omega
      simp only [bne, hne_end]
      cases hrest : rest with
      | nil =>
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Block 4 -> Block 74 (all-zero slice!)
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 4 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        have hpure : pureParseDecimalSeq bs = { digits := [], dp := 0#32, truncated := false } := by
          unfold pureParseDecimalSeq
          have hall0 : ∀ x ∈ bs, (x == 0x30#8) = true := by
            intro x hx; rw [hbs_eq, hrest] at hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact beq_iff_eq.mpr (hz0_all x h1)
            · simp at h2; subst h2; rfl
          have hsp : spanBytes (· == 0x30#8) bs = (bs, []) := spanBytes_eq_of_all _ hall0
          simp [hsp, spanBytes, parseDecSeqExp]
        rw [hpure] at hPost
        refine Entails.trans (by sep_perm)
          (pds_blk74_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
            { digits := [], dp := 0#32, truncated := false } buf (by simp) hbuf.1 (by simp)
            hsret_va hloc_va hPost)
      | cons b2 r2 =>
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte]
        rw [show (0x30#8 :: b2 :: r2).length - 1 = (b2 :: r2).length by simp,
            show z0Seen.length + 1 = (z0Seen ++ [0x30#8]).length by simp,
            ← hrest]
        refine Entails.trans (by sep_perm)
          (ih (z0Seen ++ [0x30#8]) (by rw [hrest]; simp)
            (by rw [hbs_eq, hrest]; simp [List.append_assoc])
            (fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact hz0_all x h1
              · simp at h2; exact h2))

/-! ## Top-Level V4 WP Theorem for `parse_decimal_seq` -/

private theorem split_zero781 (loc : BitVec 64) :
    ptsTo loc .full (List.replicate 781 (BitVec.truncate 8 0#64)) ⊢
      ptsToU64 loc .full 0#64 ∗
      ptsTo (loc + 8#64) .full (List.replicate 768 0#8) ∗
      ptsToU32 (loc + 776#64) .full 0#32 ∗
      ptsToU8 (loc + 780#64) .full 0#8 := by
  have hrep : List.replicate 781 (BitVec.truncate 8 0#64) =
      Arm64.leBytes64 0#64 ++ (List.replicate 768 0#8 ++ (Arm64.leBytes32 0#32 ++ [0#8])) := by
    change List.replicate (8 + (768 + (4 + 1))) (0#8 : BitVec 8) = _
    rw [replicate_add, replicate_add, replicate_add]
    rfl
  rw [hrep]
  have m3 : ptsTo (loc + 776#64) .full (Arm64.leBytes32 0#32 ++ [0#8]) =
      (ptsTo (loc + 776#64) .full (Arm64.leBytes32 0#32) ∗ ptsTo (loc + 780#64) .full [0#8]) := by
    rw [ptsTo_append (by decide), show (Arm64.leBytes32 0#32).length = 4 from rfl]
    rw [show BitVec.ofNat 64 4 = 4#64 from rfl, pds_bv64_loc776_add4]
  have m2 : ptsTo (loc + 8#64) .full (List.replicate 768 0#8 ++ (Arm64.leBytes32 0#32 ++ [0#8])) =
      (ptsTo (loc + 8#64) .full (List.replicate 768 0#8) ∗
       ptsTo (loc + 776#64) .full (Arm64.leBytes32 0#32 ++ [0#8])) := by
    rw [ptsTo_append (by simp only [List.length_append, List.length_replicate,
          show (Arm64.leBytes32 0#32).length = 4 from rfl, List.length_singleton]; decide),
        List.length_replicate]
    rw [show BitVec.ofNat 64 768 = 768#64 from rfl, pds_bv64_loc8_add768]
  have m1 : ptsTo loc .full
      (Arm64.leBytes64 0#64 ++ (List.replicate 768 0#8 ++ (Arm64.leBytes32 0#32 ++ [0#8]))) =
      (ptsTo loc .full (Arm64.leBytes64 0#64) ∗
       ptsTo (loc + 8#64) .full (List.replicate 768 0#8 ++ (Arm64.leBytes32 0#32 ++ [0#8]))) := by
    rw [ptsTo_append (by simp only [List.length_append, List.length_replicate,
          show (Arm64.leBytes64 0#64).length = 8 from rfl,
          show (Arm64.leBytes32 0#32).length = 4 from rfl, List.length_singleton]; decide),
        show (Arm64.leBytes64 0#64).length = 8 from rfl]
  rw [m1, m2, m3]
  unfold ptsToU64 ptsToU32 ptsToU8
  sep_perm

/-- Complete V4 WP proof for `core::num::dec2flt::decimal_seq::parse_decimal_seq`. -/
theorem parseDecimalSeq_wp_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemsetU : envCtx.calls 0 16 memsetUninitV4Spec)
    (hMemsetF : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64) :
    (ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs ∗
     allocaRes parseDecimalSeq_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab
        (fun rets => |==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
          ⌜rets = []⌝ ∗
          DecimalSeqAt sretPtr .full (pureParseDecimalSeq bs) ∗
          ptsTo slicePtr dq bs ∗
          ⌜(pureParseDecimalSeq bs).WF⌝))
        (fun _ => ⌜False⌝)
        onExit
        [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 sretPtr] := by
  have ha : allocaRes parseDecimalSeq_l2.allocas ab =
      (⌜(ab 0).toNat + 784 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 784 ∗ emp) := rfl
  refine Entails.trans (by rw [ha]; sep_perm : _ ⊢ ⌜(ab 0).toNat + 784 ≤ 2 ^ 64⌝ ∗
    (ptsToUninit (ab 0) 784 ∗ ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs)) ?_
  apply sepImp_elim; apply AtomSep.pure_elim; intro hloc_va; apply sepImp_intro
  have hPost : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
      DecimalSeqAt sretPtr .full (pureParseDecimalSeq bs) ∗ ptsTo slicePtr dq bs)) ⊢
      (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
        ⌜([] : List Val) = []⌝ ∗
        DecimalSeqAt sretPtr .full (pureParseDecimalSeq bs) ∗
        ptsTo slicePtr dq bs ∗
        ⌜(pureParseDecimalSeq bs).WF⌝)) := by
    refine bupd_mono ?_
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (emp ∗ _))
      (Entails.trans
        (sepConj_mono (AtomSep.pure_intro (rfl : ([] : List Val) = []))
          (sepConj_mono (AtomSep.pure_intro (pureParseDecimalSeq_wf bs)) (Entails.refl _)))
        (by sep_perm))
  -- Split alloca 784 = 781 + 3
  have hsplit784 : ptsToUninit (ab 0) 784 =
      (ptsToUninit (ab 0) 781 ∗ ptsToUninit (ab 0 + 781#64) 3) :=
    ptsToUninit_split (ab 0) 781 3 (by decide)
  rw [hsplit784]
  -- Enter Block 0
  unfold wpFnTerm
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 0 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_; v4_eval
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0) (781#64 : BitVec 64).toNat ∗
    (ptsToUninit (ab 0 + 781#64) 3 ∗ ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs)) ?_
  refine wpOps_call_memset_uninit_erased envCtx cfg ab onExit 0 _ _ _ _ _
    (ab 0) 0#64 781#64 hMemsetU
    (by v4_eval; rw [pds_bv64_add_ofInt0]) (by change (ab 0).toNat + 781 ≤ 2 ^ 64; omega) ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  have hlocal0 : ptsTo (ab 0) .full (List.replicate (781#64 : BitVec 64).toNat (BitVec.truncate 8 0#64)) ∗
      (ptsToUninit (ab 0 + 781#64) 3 ∗ ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      PdsLocalState (ab 0) 0#64 (List.replicate 768 0#8) 0#32 0#8 ∗
      ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs := by
    refine Entails.trans (sepConj_mono (split_zero781 (ab 0)) (Entails.refl _)) ?_
    unfold PdsLocalState; sep_perm
  refine Entails.trans hlocal0 ?_
  simp only [BitVec.zero_or, pds_bv64_add_ofInt0]
  have hzero_eq : (BitVec.ofNat 64 bs.length == 0#64) = decide (bs.length = 0) := by
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        pds_bv64_eq_iff (by omega) (by decide)]
  simp only [hzero_eq]
  cases hbs : bs with
  | nil =>
    simp only [List.length_nil, decide_true, ↓reduceIte]
    rw [hbs] at hPost
    have hpure : pureParseDecimalSeq [] = { digits := [], dp := 0#32, truncated := false } := by
      unfold pureParseDecimalSeq; simp [spanBytes, parseDecSeqExp]
    have hPost0 : (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
        DecimalSeqAt sretPtr .full { digits := [], dp := 0#32, truncated := false } ∗
        ptsTo slicePtr dq [])) ⊢
        (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
          ⌜([] : List Val) = []⌝ ∗
          DecimalSeqAt sretPtr .full (pureParseDecimalSeq []) ∗
          ptsTo slicePtr dq [] ∗
          ⌜(pureParseDecimalSeq []).WF⌝)) := by
      rw [← hpure]; exact hPost
    exact pds_blk74_wp envCtx cfg ab _ _ onExit hMemsetF hMemcpy sretPtr slicePtr dq []
      { digits := [], dp := 0#32, truncated := false } (List.replicate 768 0#8)
      (by simp) List.length_replicate (by simp) hsret_va hloc_va hPost0
  | cons b0 rest0 =>
    simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 1 -> Block 2
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 1 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [BitVec.zero_or, ← List.length_cons (a := b0), ← hbs]
    exact pds_blk2_wp envCtx cfg ab _ _ onExit hMemsetF hMemcpy sretPtr slicePtr dq bs
      (List.replicate 768 0#8) (pdsBufMatches_nil _ List.length_replicate) hbs_lt hsret_va hloc_va hPost
      bs [] (by rw [hbs]; simp) (by simp) (fun _ h => nomatch h)

end VerifiedLibraries.RustStd
