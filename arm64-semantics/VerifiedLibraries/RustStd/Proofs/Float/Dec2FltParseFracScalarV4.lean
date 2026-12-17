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

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## Standalone BitVec & Pure Helpers (No Inline `bv_omega` Inside WP Proofs) -/

private theorem pds_bv64_not_add (a b : BitVec 64) : ~~~a + b = b - a - 1#64 := by bv_omega

theorem pds_bv64_insertBits_swarCF :
    bvInsertBits 0 16 (0xcfcfcfcfcfcfcfcf#64 : BitVec 64) 0x000000000000cfd0#64 =
      0xcfcfcfcfcfcfcfd0#64 := by decide

theorem pds_bv64_add8_sub8 (x : BitVec 64) : x + 8#64 - 8#64 = x := by bv_omega

theorem pds_bv64_add8_add (loc : BitVec 64) (n : Nat) :
    loc + (BitVec.ofNat 64 n + 8#64) = loc + 8#64 + BitVec.ofNat 64 n := by bv_omega

private theorem pds_bv64_add_loc8_add (loc : BitVec 64) (a b : Nat) :
    loc + BitVec.ofNat 64 a + 8#64 + BitVec.ofNat 64 b = loc + 8#64 + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem pds_bv64_add_ofNat_add1_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + 1#64 + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b + 1) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega

theorem pds_bv64_add_ofNat_add8 (p : BitVec 64) (a : Nat) :
    p + BitVec.ofNat 64 a + 8#64 = p + BitVec.ofNat 64 (a + 8) := by
  rw [BitVec.ofNat_add]; bv_omega

theorem pds_bv64_add_ofNat_add1 (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + 1#64 = p + BitVec.ofNat 64 (a + b + 1) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add]; bv_omega

theorem pds_bv64_add_comm_ofNat (p : BitVec 64) (a b : Nat) :
    BitVec.ofNat 64 a + (p + BitVec.ofNat 64 b) = p + BitVec.ofNat 64 (b + a) := by
  rw [BitVec.ofNat_add]; bv_omega

theorem pds_bv64_add_ofNat_add1' (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b + 1#64 = BitVec.ofNat 64 (a + b + 1) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add]

theorem pds_bv64_add_ofNat_8 (a : Nat) :
    BitVec.ofNat 64 a + 8#64 = BitVec.ofNat 64 (a + 8) := by
  rw [BitVec.ofNat_add]

theorem pds_bv64_add_ofNat_1 (a : Nat) :
    BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) := by
  rw [BitVec.ofNat_add]

theorem pds_bv64_trunc8_ofNat (n : Nat) :
    BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth]

private theorem pds_bv64_or_zero_l (x : BitVec 64) : 0#64 ||| x = x := BitVec.zero_or

theorem pds_bv64_gt767_iff (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ult 767#64 (BitVec.ofNat 64 n) = decide (767 < n) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt hn]

theorem pds_bv64_gt7_iff (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ult 7#64 (BitVec.ofNat 64 n) = decide (7 < n) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt hn]

theorem pds_bv64_lt8_iff (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 n) 8#64 = decide (n < 8) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt hn]

theorem pds_bv64_ge8_iff (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ule 8#64 (BitVec.ofNat 64 n) = decide (8 ≤ n) := by
  simp [BitVec.ule, Nat.mod_eq_of_lt hn]

theorem pds_bv64_ge768_iff (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ule 768#64 (BitVec.ofNat 64 n) = decide (768 ≤ n) := by
  simp [BitVec.ule, Nat.mod_eq_of_lt hn]

theorem pds_bv64_gt768_iff (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ult 768#64 (BitVec.ofNat 64 n) = decide (768 < n) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt hn]

theorem pds_bv8_zext64_trunc32 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b :=
  pds_trunc32_zext64_bv8 b

theorem pds_bv32_zext64_trunc32 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_omega

theorem pds_bv64_not_add_sub {a b : Nat} (hle : a + 1 ≤ b) (hb : b < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 a) + BitVec.ofNat 64 b = BitVec.ofNat 64 (b - a - 1) := by
  rw [pds_bv64_not_add, pds_bv64_sub_of_le (by omega) hb,
      pds_bv64_sub1_of_pos (by omega) (by omega)]

private theorem countBackZeros_append_of_has_nz {xs ys : List (BitVec 8)}
    (h : ∃ b ∈ xs, b ≠ 0x2e#8 ∧ b ≠ 0x30#8) :
    countBackZeros (xs ++ ys) = countBackZeros xs := by
  induction xs with
  | nil => rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons b r ih =>
    simp only [List.cons_append, countBackZeros]
    by_cases hdot : b = 0x2e#8
    · subst hdot; simp only [beq_self_eq_true, ↓reduceIte]
      exact ih (by
        rcases h with ⟨x, hx, hx1, hx2⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact absurd rfl hx1
        · exact ⟨x, hxr, hx1, hx2⟩)
    · simp only [beq_false_of_ne hdot, Bool.false_eq_true, ↓reduceIte]
      by_cases hz : b = 0x30#8
      · subst hz; simp only [beq_self_eq_true, ↓reduceIte]
        exact congrArg (1 + ·) (ih (by
          rcases h with ⟨x, hx, hx1, hx2⟩
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact absurd rfl hx2
          · exact ⟨x, hxr, hx1, hx2⟩))
      · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]

theorem pds_backZ_of_mant {leadBs mantBs : List (BitVec 8)}
    (hall : ∀ b ∈ mantBs, b = 0x2e#8 ∨ isAsciiDigitB b = true)
    (hne : mantBs ≠ [])
    (hfirst_dig : isAsciiDigitB (mantBs.getD 0 0#8) = true)
    (hfirst_nz : mantBs.getD 0 0#8 ≠ 0x30#8) :
    countBackZeros (leadBs ++ mantBs).reverse =
      (digitsIgnoringDot mantBs).length - (trimTrailingZeros (digitsIgnoringDot mantBs)).length := by
  rw [List.reverse_append]
  have hhas_nz : ∃ b ∈ mantBs.reverse, b ≠ 0x2e#8 ∧ b ≠ 0x30#8 := by
    cases hm : mantBs with
    | nil => exact absurd hm hne
    | cons m0 ms =>
      rw [hm] at hfirst_dig hfirst_nz
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        at hfirst_dig hfirst_nz
      refine ⟨m0, List.mem_reverse.mpr (List.mem_cons_self ..), ?_, hfirst_nz⟩
      intro hdot; subst hdot; simp [isAsciiDigitB] at hfirst_dig
  rw [countBackZeros_append_of_has_nz hhas_nz]
  have hcb := countBackZeros_eq_sub_trimmed (rev := mantBs.reverse)
    (fun b hb => hall b (List.mem_reverse.mp hb))
    (by simp [hne])
    (by simpa using hfirst_dig)
    (by simpa using hfirst_nz)
  simpa using hcb.symm

theorem spanBytes_append_prefix (p : BitVec 8 → Bool) {pre rest : List (BitVec 8)}
    (hpre : ∀ b ∈ pre, p b = true) :
    spanBytes p (pre ++ rest) = (pre ++ (spanBytes p rest).1, (spanBytes p rest).2) := by
  induction pre with
  | nil => simp
  | cons b xs ih =>
    have hb : p b = true := hpre b (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, p y = true := fun y hy => hpre y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append, spanBytes, hb, ↓reduceIte, ih hxs]

theorem spanBytes_eq_of_all (p : BitVec 8 → Bool) {pre : List (BitVec 8)}
    (hpre : ∀ b ∈ pre, p b = true) :
    spanBytes p pre = (pre, []) := by
  simpa [spanBytes] using spanBytes_append_prefix p (rest := []) hpre

theorem spanBytes_eq_of_split (p : BitVec 8 → Bool) {pre : List (BitVec 8)}
    {b : BitVec 8} {rest : List (BitVec 8)}
    (hpre : ∀ x ∈ pre, p x = true) (hb : p b = false) :
    spanBytes p (pre ++ b :: rest) = (pre, b :: rest) := by
  simpa [spanBytes, hb] using spanBytes_append_prefix p (rest := b :: rest) hpre

/-- Shared mantissa invariant for fractional scanning (`Blocks 40..56 -> 57`). -/
structure FracMantInv (bs : List (BitVec 8)) (leadBs mantPre cur : List (BitVec 8))
    (preDigs : List Nat) (off afterDotLen : Nat) : Prop where
  htake : bs.take off = leadBs ++ mantPre
  hdrop : bs.drop off = cur
  hoff : off + cur.length = bs.length
  hle_ad : cur.length ≤ afterDotLen
  hdigs : digitsIgnoringDot mantPre = preDigs
  hall : ∀ b ∈ mantPre, b = 0x2e#8 ∨ isAsciiDigitB b = true
  hnz_nonempty : preDigs ≠ [] →
    mantPre ≠ [] ∧ isAsciiDigitB (mantPre.getD 0 0#8) = true ∧ mantPre.getD 0 0#8 ≠ 0x30#8
  hfirst_nz : preDigs = [] → cur ≠ [] → cur.getD 0 0#8 ≠ 0x30#8

private theorem fracMantInv_snoc {bs leadBs mantPre : List (BitVec 8)} {b : BitVec 8}
    {curRest : List (BitVec 8)} {preDigs : List Nat} {off afterDotLen : Nat}
    (h : FracMantInv bs leadBs mantPre (b :: curRest) preDigs off afterDotLen)
    (hb : isAsciiDigitB b = true) :
    ∃ leadBs' mantPre',
      FracMantInv bs leadBs' mantPre' curRest (preDigs ++ [b.toNat - 0x30]) (off + 1) afterDotLen := by
  have hoff_lt : off < bs.length := by have := h.hoff; simp at this; omega
  have hget : bs.getD off 0#8 = b := by
    have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) h.hdrop
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
  have htake1 : bs.take (off + 1) = bs.take off ++ [b] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hoff_lt]
    have hgb : bs[off]'hoff_lt = b := by
      simpa [List.getD_eq_getElem?_getD, hoff_lt] using hget
    simp [hgb]
  have hdrop1 : bs.drop (off + 1) = curRest := by
    rw [← List.drop_drop, h.hdrop]; rfl
  have hnot_dot : (b == 0x2e#8) = false := pds_asciiDigit_ne_dot hb
  by_cases hemp : preDigs = []
  · refine ⟨bs.take off, [b], ?_⟩
    have hbnz : b ≠ 0x30#8 := by
      have := h.hfirst_nz hemp (by simp)
      simpa using this
    refine ⟨by simpa using htake1, hdrop1, by have := h.hoff; simp at this; omega,
            by have := h.hle_ad; simp at this; omega, ?_, ?_, ?_, ?_⟩
    · simp [digitsIgnoringDot, hnot_dot, hemp]
    · intro x hx; simp at hx; subst hx; exact Or.inr hb
    · intro _; simp [hb, hbnz]
    · intro hnil; simp at hnil
  · refine ⟨leadBs, mantPre ++ [b], ?_⟩
    have hnz := h.hnz_nonempty hemp
    have hm_pos : 0 < mantPre.length := by
      cases mantPre with | nil => exact absurd rfl hnz.1 | cons _ _ => simp
    have hhd : (mantPre ++ [b]).getD 0 0#8 = mantPre.getD 0 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm_pos, ← List.getD_eq_getElem?_getD]
    refine ⟨by rw [htake1, h.htake, List.append_assoc], hdrop1,
            by have := h.hoff; simp at this; omega,
            by have := h.hle_ad; simp at this; omega, ?_, ?_, ?_, ?_⟩
    · simp [digitsIgnoringDot_append, digitsIgnoringDot, hnot_dot, h.hdigs]
    · intro x hx
      rcases List.mem_append.mp hx with hxm | hxb
      · exact h.hall x hxm
      · simp at hxb; subst hxb; exact Or.inr hb
    · intro _; exact ⟨by simp, by rw [hhd]; exact hnz.2.1, by rw [hhd]; exact hnz.2.2⟩
    · intro hnil; simp at hnil

theorem fracMantInv_append8 {bs leadBs mantPre chunk curRest : List (BitVec 8)}
    {preDigs : List Nat} {off afterDotLen : Nat}
    (h : FracMantInv bs leadBs mantPre (chunk ++ curRest) preDigs off afterDotLen)
    (hclen : chunk.length = 8) (hcdig : ∀ b ∈ chunk, isAsciiDigitB b = true) :
    ∃ leadBs' mantPre',
      FracMantInv bs leadBs' mantPre' curRest
        (preDigs ++ chunk.map (fun (b : BitVec 8) => b.toNat - 0x30)) (off + 8) afterDotLen := by
  have htake8 : bs.take (off + 8) = bs.take off ++ chunk := by
    have h1 : bs = bs.take off ++ (chunk ++ curRest) := by
      rw [← h.hdrop, List.take_append_drop]
    have htl : (bs.take off).length = off := List.length_take_of_le (by have := h.hoff; omega)
    conv => lhs; rw [h1, ← List.append_assoc]
    have hl : (bs.take off ++ chunk).length = off + 8 := by rw [List.length_append, htl, hclen]
    rw [← hl, List.take_left]
  have hdrop8 : bs.drop (off + 8) = curRest := by
    rw [← List.drop_drop, h.hdrop]
    simp [← hclen]
  have hdigs_chunk : digitsIgnoringDot chunk = chunk.map (fun (b : BitVec 8) => b.toNat - 0x30) :=
    digitsIgnoringDot_map_digits hcdig
  have hc_ne : chunk ≠ [] := by intro h0; rw [h0] at hclen; simp at hclen
  by_cases hemp : preDigs = []
  · refine ⟨bs.take off, chunk, ?_⟩
    have hc_pos : 0 < chunk.length := by omega
    have hhd_eq : (chunk ++ curRest).getD 0 0#8 = chunk.getD 0 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hc_pos, ← List.getD_eq_getElem?_getD]
    have hfnz : chunk.getD 0 0#8 ≠ 0x30#8 := by
      rw [← hhd_eq]
      exact h.hfirst_nz hemp (by intro h0; cases h1 : chunk with | nil => exact hc_ne h1 | cons _ _ => rw [h1] at h0; simp at h0)
    have hfdig : isAsciiDigitB (chunk.getD 0 0#8) = true := by
      cases hc : chunk with
      | nil => exact absurd hc hc_ne
      | cons c0 cs =>
        simpa using hcdig c0 (by rw [hc]; exact List.mem_cons_self ..)
    refine ⟨htake8, hdrop8, by have := h.hoff; rw [List.length_append, hclen] at this; omega,
            by have := h.hle_ad; rw [List.length_append, hclen] at this; omega,
            by simp [hdigs_chunk, hemp],
            fun x hx => Or.inr (hcdig x hx),
            fun _ => ⟨hc_ne, hfdig, hfnz⟩,
            fun hnil => by
              have hl := congrArg List.length hnil; simp [hclen] at hl⟩
  · refine ⟨leadBs, mantPre ++ chunk, ?_⟩
    have hnz := h.hnz_nonempty hemp
    have hm_pos : 0 < mantPre.length := by
      cases mantPre with | nil => exact absurd rfl hnz.1 | cons _ _ => simp
    have hhd : (mantPre ++ chunk).getD 0 0#8 = mantPre.getD 0 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm_pos, ← List.getD_eq_getElem?_getD]
    refine ⟨by rw [htake8, h.htake, List.append_assoc], hdrop8,
            by have := h.hoff; rw [List.length_append, hclen] at this; omega,
            by have := h.hle_ad; rw [List.length_append, hclen] at this; omega,
            by rw [digitsIgnoringDot_append, h.hdigs, hdigs_chunk],
            fun x hx => by
              rcases List.mem_append.mp hx with hxm | hxc
              · exact h.hall x hxm
              · exact Or.inr (hcdig x hxc),
            fun _ => ⟨by simp [hc_ne], by rw [hhd]; exact hnz.2.1, by rw [hhd]; exact hnz.2.2⟩,
            fun hnil => by
              have hl := congrArg List.length hnil; simp [hclen] at hl⟩

private theorem fracMantInv_to_backZ {bs leadBs mantPre cur : List (BitVec 8)}
    {preDigs : List Nat} {off afterDotLen : Nat}
    (h : FracMantInv bs leadBs mantPre cur preDigs off afterDotLen)
    (hne : preDigs ≠ []) :
    countBackZeros (bs.take off).reverse =
      preDigs.length - (trimTrailingZeros preDigs).length := by
  have hnz := h.hnz_nonempty hne
  rw [h.htake, pds_backZ_of_mant h.hall hnz.1 hnz.2.1 hnz.2.2, h.hdigs]

/-- Common fractional-phase postcondition at Block 57. -/
abbrev FracPost (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (preDigs : List Nat) (cur : List (BitVec 8)) (afterDotLen : Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) : Prop :=
  let (fracBytes, rem) := spanBytes isAsciiDigitB cur
  let allDigs := preDigs ++ fracBytes.map (fun (b : BitVec 8) => b.toNat - 0x30)
  let dpBase := -(BitVec.ofNat 32 (afterDotLen - rem.length))
  let (d', dpM, t') :=
    if allDigs.isEmpty then ([], dpBase, false)
    else
      let trimmed := trimTrailingZeros allDigs
      let dpM := dpBase + BitVec.ofNat 32 allDigs.length
      if trimmed.length > 768 then (trimmed.take 768, dpM, true)
      else (trimmed, dpM, false)
  (|==> (allocaRes parseDecimalSeq_l2.allocas ab ∗
         DecimalSeqAt sretPtr .full { digits := d', dp := dpM + parseDecSeqExp rem, truncated := t' } ∗
         ptsTo slicePtr dq bs)) ⊢ post []

/-! ## Phase 1: Scalar Fractional Loop (Blocks 46–56 -> Block 57) -/

private theorem digitsIgnoringDot_length_le : ∀ xs : List (BitVec 8),
    (digitsIgnoringDot xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | b :: rest => by
    unfold digitsIgnoringDot
    cases h : (b == 0x2e#8)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ (digitsIgnoringDot_length_le rest)
    · simp only [↓reduceIte, List.length_cons]
      exact Nat.le_succ_of_le (digitsIgnoringDot_length_le rest)

private theorem fracMantInv_digs_le_off {bs leadBs mantPre cur : List (BitVec 8)}
    {preDigs : List Nat} {off afterDotLen : Nat}
    (h : FracMantInv bs leadBs mantPre cur preDigs off afterDotLen) :
    preDigs.length ≤ off := by
  have h1 : preDigs.length ≤ mantPre.length := by rw [← h.hdigs]; exact digitsIgnoringDot_length_le mantPre
  have h2 := congrArg List.length h.htake
  rw [List.length_take_of_le (by have := h.hoff; omega), List.length_append] at h2
  omega

private theorem pds_blk49_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (startLen startOff afterDotLen : Nat)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hstartLen_le : startLen ≤ bs.length) :
    ∀ (curRest : List (BitVec 8)) (b : BitVec 8)
      (leadBs mantPre : List (BitVec 8)) (preDigs : List Nat) (buf : List (BitVec 8))
      (k : Nat) (locLen0 : BitVec 64),
      isAsciiDigitB b = true →
      preDigs.length = startLen + k →
      startOff + k + (b :: curRest).length = bs.length →
      FracMantInv bs leadBs mantPre (b :: curRest) preDigs (startOff + k) afterDotLen →
      PdsBufMatches buf preDigs →
      FracPost sretPtr slicePtr dq bs preDigs (b :: curRest) afterDotLen ab post →
      (PdsLocalState (ab 0) locLen0 buf 0#32 0#8 ∗
       ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          49 [.int .w64 (BitVec.ofNat 64 startLen),
              .int .w64 (BitVec.ofNat 64 (b :: curRest).length),
              .int .w64 (BitVec.ofNat 64 afterDotLen),
              .int .w64 (slicePtr + BitVec.ofNat 64 startOff),
              .int .w64 (BitVec.ofNat 64 (b.toNat - 0x30)),
              .int .w64 (BitVec.ofNat 64 (curRest.length + k)),
              .int .w64 (slicePtr + BitVec.ofNat 64 startOff + 1#64),
              .int .w64 (ab 0 + BitVec.ofNat 64 startLen + 8#64),
              .int .w64 (BitVec.ofNat 64 k),
              .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 slicePtr, .int .w64 (ab 0)] := by
  intro curRest
  induction curRest with
  | nil =>
    intro b leadBs mantPre preDigs buf k locLen0 hb hplen hsoff hinv hbuf hPost
    have hdigs_len : preDigs.length < 2 ^ 64 := by
      have : k ≤ bs.length := by simp at hsoff; omega
      omega
    rcases fracMantInv_snoc hinv hb with ⟨leadBs', mantPre', hinv'⟩
    have hinv_fin : FracMantInv bs leadBs' mantPre' [] (preDigs ++ [b.toNat - 0x30])
        (startOff + (k + 1)) afterDotLen := by
      simpa [Nat.add_assoc] using hinv'
    -- Block 49 -> 50 (if < 768) or 51 (if ≥ 768) -> 54 -> 55 -> 56 -> 57
    have hBlk51 : ∀ (buf1 : List (BitVec 8)),
        PdsBufMatches buf1 (preDigs ++ [b.toNat - 0x30]) →
        (PdsLocalState (ab 0) locLen0 buf1 0#32 0#8 ∗
         ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          51 [.int .w64 (BitVec.ofNat 64 startLen),
              .int .w64 (BitVec.ofNat 64 1),
              .int .w64 (BitVec.ofNat 64 afterDotLen),
              .int .w64 (slicePtr + BitVec.ofNat 64 startOff),
              .int .w64 (BitVec.ofNat 64 k),
              .int .w64 (slicePtr + BitVec.ofNat 64 startOff + 1#64),
              .int .w64 (ab 0 + BitVec.ofNat 64 startLen + 8#64),
              .int .w64 (BitVec.ofNat 64 k),
              .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 slicePtr, .int .w64 (ab 0)] := by
      intro buf1 hbuf1
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 51 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      simp only [beq_self_eq_true, ↓reduceIte]
      -- Block 54 -> 55 -> 56 -> 57
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 54 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 55 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      rw [pds_bv64_add_ofNat_add1', pds_bv64_add_ofNat_add1,
          show startLen + k + 1 = (preDigs ++ [b.toNat - 0x30]).length by simp [hplen],
          show startOff + k + 1 = startOff + (k + 1) by omega]
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 56 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      unfold PdsLocalState
      refine Entails.trans (by sep_perm)
        (wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ (ab 0) locLen0
          (BitVec.ofNat 64 (preDigs ++ [b.toNat - 0x30]).length)
          (by v4_eval; exact pds_bv64_add_ofInt0 _) (by v4_eval) ?_)
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
        PdsLocalState (ab 0) (BitVec.ofNat 64 (preDigs ++ [b.toNat - 0x30]).length) buf1 0#32 0#8 ∗
        ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
      dsimp only [FracPost] at hPost
      simp only [spanBytes, hb, ↓reduceIte, List.map_cons, List.map_nil] at hPost
      exact pds_blk57_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
        (preDigs ++ [b.toNat - 0x30]) [] afterDotLen (startOff + (k + 1)) buf1
        (by have hle := fracMantInv_digs_le_off hinv_fin; have := hinv_fin.hoff; omega) (Nat.zero_le _)
        (fun hne => fracMantInv_to_backZ hinv_fin hne)
        hinv_fin.hoff hinv_fin.hdrop hbuf1 hbs_lt hsret_va hloc_va hPost
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 49 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [BitVec.zero_or, ← BitVec.ofNat_add, ← hplen, pds_bv64_gt767_iff preDigs.length hdigs_len,
        show ([] : List (BitVec 8)).length + k = k from Nat.zero_add k]
    by_cases hlt768 : preDigs.length < 768
    · have hnot_gt : ¬(767 < preDigs.length) := by omega
      simp only [hnot_gt, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 50: store digit at ab 0 + 8 + (startLen + k)
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 50 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      unfold PdsLocalState
      refine Entails.trans (by sep_perm)
        (wpOps_store_byte_at_erased _ _ _ _ _ _ _ _ _ _ (ab 0 + 8#64) buf preDigs.length
          (BitVec.ofNat 8 (b.toNat - 0x30))
          (by v4_eval; rw [pds_bv64_add_loc8_add, ← hplen])
          (by v4_eval; rw [pds_bv64_trunc8_ofNat]) (by rw [hbuf.1]; omega) ?_)
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
        PdsLocalState (ab 0) locLen0 (buf.set preDigs.length (BitVec.ofNat 8 (b.toNat - 0x30))) 0#32 0#8 ∗
        ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
      exact hBlk51 _ (pdsBufMatches_snoc_lt hbuf hlt768)
    · have hgt : 767 < preDigs.length := by omega
      simp only [hgt, decide_true, ↓reduceIte]
      exact hBlk51 buf (pdsBufMatches_snoc_ge hbuf (by omega))
  | cons b2 rest2 ih =>
    intro b leadBs mantPre preDigs buf k locLen0 hb hplen hsoff hinv hbuf hPost
    have hdigs_len : preDigs.length < 2 ^ 64 := by
      have : k ≤ bs.length := by simp at hsoff; omega
      omega
    rcases fracMantInv_snoc hinv hb with ⟨leadBs', mantPre', hinv'⟩
    have hinv1 : FracMantInv bs leadBs' mantPre' (b2 :: rest2) (preDigs ++ [b.toNat - 0x30])
        (startOff + (k + 1)) afterDotLen := by
      simpa [Nat.add_assoc] using hinv'
    have hsoff1 : startOff + (k + 1) < bs.length := by simp at hsoff; omega
    have hget2 : bs.getD (startOff + (k + 1)) 0#8 = b2 := by
      have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hinv1.hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
    -- Shared continuation at Block 51 (after optional store in Block 50)
    have hBlk51 : ∀ (buf1 : List (BitVec 8)),
        PdsBufMatches buf1 (preDigs ++ [b.toNat - 0x30]) →
        (PdsLocalState (ab 0) locLen0 buf1 0#32 0#8 ∗
         ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
          51 [.int .w64 (BitVec.ofNat 64 startLen),
              .int .w64 (BitVec.ofNat 64 (b :: b2 :: rest2).length),
              .int .w64 (BitVec.ofNat 64 afterDotLen),
              .int .w64 (slicePtr + BitVec.ofNat 64 startOff),
              .int .w64 (BitVec.ofNat 64 ((b2 :: rest2).length + k)),
              .int .w64 (slicePtr + BitVec.ofNat 64 startOff + 1#64),
              .int .w64 (ab 0 + BitVec.ofNat 64 startLen + 8#64),
              .int .w64 (BitVec.ofNat 64 k),
              .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
              .int .w64 slicePtr, .int .w64 (ab 0)] := by
      intro buf1 hbuf1
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 51 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pds_bv64_eq_iff (by simp [List.length_cons] at hsoff ⊢; omega) (by simp at hsoff; omega)]
      have hne_k : (b2 :: rest2).length + k ≠ k := by simp
      simp only [hne_k, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 52: load b2 at slicePtr + startOff + 1 + k = slicePtr + (startOff + k + 1)
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 52 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      refine Entails.trans (by sep_perm)
        (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs (startOff + (k + 1))
          (by v4_eval; rw [pds_bv64_add_ofNat_add1_add, show startOff + k + 1 = startOff + (k + 1) by omega])
          hsoff1 ?_)
      rw [hget2]
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      rw [pds_bv8_sub48_le9_iff]
      cases hb2 : isAsciiDigitB b2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 53 -> 55 -> 56 -> 57
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 53 _ _ _ _ rfl _ ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 55 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        rw [pds_bv64_add_ofNat_add1', pds_bv64_add_ofNat_add1,
            pds_bv64_sub1_of_pos (by simp : 1 ≤ (b :: b2 :: rest2).length) (by simp [List.length_cons] at hsoff ⊢; omega),
            show (b :: b2 :: rest2).length - 1 = (b2 :: rest2).length by simp,
            show startLen + k + 1 = (preDigs ++ [b.toNat - 0x30]).length by simp [hplen],
            show startOff + k + 1 = startOff + (k + 1) by omega]
        refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 56 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_; v4_eval
        unfold PdsLocalState
        refine Entails.trans (by sep_perm)
          (wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ (ab 0) locLen0
            (BitVec.ofNat 64 (preDigs ++ [b.toNat - 0x30]).length)
            (by v4_eval; exact pds_bv64_add_ofInt0 _) (by v4_eval) ?_)
        apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
        refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
          PdsLocalState (ab 0) (BitVec.ofNat 64 (preDigs ++ [b.toNat - 0x30]).length) buf1 0#32 0#8 ∗
          ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
        dsimp only [FracPost] at hPost
        simp only [spanBytes, hb, hb2, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil] at hPost
        exact pds_blk57_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
          (preDigs ++ [b.toNat - 0x30]) (b2 :: rest2) afterDotLen (startOff + (k + 1)) buf1
          (by have hle := fracMantInv_digs_le_off hinv1; have := hinv1.hoff; omega) hinv1.hle_ad
          (fun hne => fracMantInv_to_backZ hinv1 hne)
          hinv1.hoff hinv1.hdrop hbuf1 hbs_lt hsret_va hloc_va hPost
      · simp only [↓reduceIte]
        rw [pds_bv8_sub48_val64 hb2, pds_bv64_add_ofNat_1,
            pds_bv64_sub1_of_pos (by simp : 1 ≤ (b :: b2 :: rest2).length) (by simp [List.length_cons] at hsoff ⊢; omega),
            show (b :: b2 :: rest2).length - 1 = (b2 :: rest2).length by simp,
            show (b2 :: rest2).length + k = rest2.length + (k + 1) by simp; omega]
        have hPost1 : FracPost sretPtr slicePtr dq bs (preDigs ++ [b.toNat - 0x30])
            (b2 :: rest2) afterDotLen ab post := by
          dsimp only [FracPost] at hPost ⊢
          have hsp : spanBytes isAsciiDigitB (b :: b2 :: rest2) =
              (b :: (spanBytes isAsciiDigitB (b2 :: rest2)).1,
               (spanBytes isAsciiDigitB (b2 :: rest2)).2) := by
            conv => lhs; unfold spanBytes
            simp only [hb, ↓reduceIte]
          rw [hsp, List.map_cons] at hPost
          have hcat : (preDigs ++ [b.toNat - 0x30]) ++
              List.map (fun (x : BitVec 8) => x.toNat - 0x30) (spanBytes isAsciiDigitB (b2 :: rest2)).1 =
              preDigs ++ (b.toNat - 0x30) ::
              List.map (fun (x : BitVec 8) => x.toNat - 0x30) (spanBytes isAsciiDigitB (b2 :: rest2)).1 := by
            simp
          simpa [hcat] using hPost
        refine Entails.trans (by sep_perm)
          (ih b2 leadBs' mantPre' (preDigs ++ [b.toNat - 0x30]) buf1 (k + 1) locLen0 hb2
            (by simp [hplen]; omega) (by simp at hsoff ⊢; omega) hinv1 hbuf1 hPost1)
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 49 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [BitVec.zero_or, ← BitVec.ofNat_add, ← hplen, pds_bv64_gt767_iff preDigs.length hdigs_len]
    by_cases hlt768 : preDigs.length < 768
    · have hnot_gt : ¬(767 < preDigs.length) := by omega
      simp only [hnot_gt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 50 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_; v4_eval
      unfold PdsLocalState
      refine Entails.trans (by sep_perm)
        (wpOps_store_byte_at_erased _ _ _ _ _ _ _ _ _ _ (ab 0 + 8#64) buf preDigs.length
          (BitVec.ofNat 8 (b.toNat - 0x30))
          (by v4_eval; rw [pds_bv64_add_loc8_add, ← hplen])
          (by v4_eval; rw [pds_bv64_trunc8_ofNat]) (by rw [hbuf.1]; omega) ?_)
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
        PdsLocalState (ab 0) locLen0 (buf.set preDigs.length (BitVec.ofNat 8 (b.toNat - 0x30))) 0#32 0#8 ∗
        ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
      exact hBlk51 _ (pdsBufMatches_snoc_lt hbuf hlt768)
    · have hgt : 767 < preDigs.length := by omega
      simp only [hgt, decide_true, ↓reduceIte]
      exact hBlk51 buf (pdsBufMatches_snoc_ge hbuf (by omega))

/-- Block 47: non-empty scalar fractional entry -> Block 56 (if non-digit) or Block 48 -> 49. -/
theorem pds_blk47_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (leadBs mantPre cur : List (BitVec 8)) (preDigs : List Nat)
    (off afterDotLen : Nat) (buf : List (BitVec 8)) (locLen0 : BitVec 64)
    (hcur_ne : cur ≠ [])
    (hpre_le : preDigs.length ≤ bs.length)
    (hinv : FracMantInv bs leadBs mantPre cur preDigs off afterDotLen)
    (hbuf : PdsBufMatches buf preDigs)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : FracPost sretPtr slicePtr dq bs preDigs cur afterDotLen ab post) :
    (PdsLocalState (ab 0) locLen0 buf 0#32 0#8 ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        47 [.int .w64 (BitVec.ofNat 64 preDigs.length),
            .int .w64 (BitVec.ofNat 64 cur.length),
            .int .w64 (BitVec.ofNat 64 afterDotLen),
            .int .w64 (slicePtr + BitVec.ofNat 64 off),
            .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 slicePtr, .int .w64 (ab 0)] := by
  rcases hcur : cur with _ | ⟨b, rest⟩
  · exact absurd hcur hcur_ne
  subst hcur
  have hoff_lt : off < bs.length := by have := hinv.hoff; simp at this; omega
  have hget : bs.getD off 0#8 = b := by
    have h1 := congrArg (fun (l : List (BitVec 8)) => l.getD 0 0#8) hinv.hdrop
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h1
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 47 _ _ _ _ rfl _ ?_
  refine Entails.trans (by sep_perm)
    (wpOps_load_byte_at_erased _ _ _ _ _ _ _ _ _ slicePtr dq bs off (by v4_eval) hoff_lt ?_)
  rw [hget]
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [pds_bv8_sub48_gt9_iff]
  cases hb : isAsciiDigitB b
  · simp only [Bool.not_false, ↓reduceIte]
    -- Block 56 -> Block 57
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 56 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_; v4_eval
    unfold PdsLocalState
    refine Entails.trans (by sep_perm)
      (wpOps_store_u64_erased _ _ _ _ _ _ _ _ _ _ (ab 0) locLen0
        (BitVec.ofNat 64 preDigs.length)
        (by v4_eval; exact pds_bv64_add_ofInt0 _) (by v4_eval) ?_)
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    refine Entails.trans (by unfold PdsLocalState; sep_perm : _ ⊢
      PdsLocalState (ab 0) (BitVec.ofNat 64 preDigs.length) buf 0#32 0#8 ∗
      ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ?_
    dsimp only [FracPost] at hPost
    simp only [spanBytes, hb, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.append_nil] at hPost
    exact pds_blk57_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      preDigs (b :: rest) afterDotLen off buf (by omega) hinv.hle_ad
      (fun hne => fracMantInv_to_backZ hinv hne) hinv.hoff hinv.hdrop hbuf hbs_lt hsret_va hloc_va hPost
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Block 48 -> Block 49
    refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 48 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
    rw [pds_bv8_sub48_val64 hb, pds_bv64_add_ofInt0,
        BitVec.add_comm (BitVec.ofNat 64 preDigs.length) (ab 0),
        pds_bv64_sub1_of_pos (by simp : 1 ≤ (b :: rest).length) (by have := hinv.hoff; omega),
        show (b :: rest).length - 1 = rest.length + 0 by simp]
    refine Entails.trans (by sep_perm)
      (pds_blk49_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
        preDigs.length off afterDotLen hbs_lt hsret_va hloc_va hpre_le
        rest b leadBs mantPre preDigs buf 0 locLen0 hb (by omega)
        (by simpa using hinv.hoff) (by simpa using hinv) hbuf hPost)

/-- Block 46: check `cur = []` -> Block 57, else Block 47. -/
theorem pds_blk46_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hMemset : ∀ oldBs : List (BitVec 8), envCtx.calls 0 16 (memsetV4Spec oldBs))
    (hMemcpy : ∀ prefixBs : List (BitVec 8), envCtx.calls 1 16 (memcpyUninitTrailingPadV4Spec prefixBs 3))
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (leadBs mantPre cur : List (BitVec 8)) (preDigs : List Nat)
    (off afterDotLen : Nat) (buf : List (BitVec 8))
    (hpre_le : preDigs.length ≤ bs.length)
    (hinv : FracMantInv bs leadBs mantPre cur preDigs off afterDotLen)
    (hbuf : PdsBufMatches buf preDigs)
    (hbs_lt : bs.length < 2 ^ 62)
    (hsret_va : sretPtr.toNat + 784 ≤ 2 ^ 64)
    (hloc_va : (ab 0).toNat + 784 ≤ 2 ^ 64)
    (hPost : FracPost sretPtr slicePtr dq bs preDigs cur afterDotLen ab post) :
    (PdsLocalState (ab 0) (BitVec.ofNat 64 preDigs.length) buf 0#32 0#8 ∗
     ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg parseDecimalSeq_l2 ab post tailPost onExit
        46 [.int .w64 (BitVec.ofNat 64 preDigs.length),
            .int .w64 (BitVec.ofNat 64 cur.length),
            .int .w64 (BitVec.ofNat 64 afterDotLen),
            .int .w64 (slicePtr + BitVec.ofNat 64 off),
            .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 bs.length),
            .int .w64 slicePtr, .int .w64 (ab 0)] := by
  refine wpBlockTerm_enter envCtx cfg parseDecimalSeq_l2 ab _ _ onExit 46 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      pds_bv64_eq_iff (by have := hinv.hoff; omega) (by decide)]
  cases hcur : cur with
  | nil =>
    simp only [List.length_nil, decide_true, ↓reduceIte]
    rw [hcur] at hPost hinv
    dsimp only [FracPost] at hPost
    simp only [spanBytes, List.map_nil, List.append_nil] at hPost
    exact pds_blk57_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      preDigs [] afterDotLen off buf (by omega) (Nat.zero_le _)
      (fun hne => fracMantInv_to_backZ hinv hne) hinv.hoff hinv.hdrop hbuf hbs_lt hsret_va hloc_va hPost
  | cons b r =>
    simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [← List.length_cons (a := b), ← hcur]
    exact pds_blk47_wp envCtx cfg ab post tailPost onExit hMemset hMemcpy sretPtr slicePtr dq bs
      leadBs mantPre cur preDigs off afterDotLen buf (BitVec.ofNat 64 preDigs.length)
      (by rw [hcur]; simp) hpre_le hinv hbuf hbs_lt hsret_va hloc_va hPost


end VerifiedLibraries.RustStd
