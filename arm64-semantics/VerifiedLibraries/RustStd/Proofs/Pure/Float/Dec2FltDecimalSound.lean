/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimal
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTableProps
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltRel

/-!
# Soundness & Termination of `core::num::dec2flt::decimal_seq` (`Dec2FltDecimalSound`)

- **Role**: Machine-free pure proof module for `VerifiedLibraries.RustStd` (`core::num::dec2flt`).
- **Contents**:
  1. `DecFloatLit.unsignedBytes`, `spanBytes` helpers, and unconditional `pureParseDecimalSeq_wf`.
  2. Exact parser characterization `pureParseDecimalSeq_decFloatLit` connecting
     `pureParseDecimalSeq lit.unsignedBytes` to `DecSeqApprox` and `DecSeqFaithful`.
  3. Exact half-integer rounding soundness `pureDecimalRound_spec` against `rneQuot`.
  4. Unconditional termination & `WF` preservation of `decToF64Loop1`, `decToF64Loop2`, and
     `decToF64Loop3` on arbitrary well-formed `PureDecSeq` with `-324 ≤ dp ≤ 309` (reused by
     `ArmFromStr.lean` for total-`stdin` termination).
  5. End-to-end decimal-fallback soundness theorem:
     `pureDecimalToF64_sound : lit.Valid → pureDecimalToF64 (pureParseDecimalSeq lit.unsignedBytes) = decToF64 false lit.sig lit.decExp`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. `DecFloatLit.unsignedBytes` & `spanBytes` Helpers -/

/-- Unsigned body of a decimal float literal (`intDs ('.' fracDs)? ([eE][+-]? expDs)?`). -/
@[expose] def DecFloatLit.unsignedBytes (lit : DecFloatLit) : List (BitVec 8) :=
  lit.intDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++
  (if lit.hasDot then [0x2e#8] ++ lit.fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) else []) ++
  (match lit.exp with | none => [] | some e => e.bytes)

theorem DecFloatLit.bytes_eq_sign_append_unsigned (lit : DecFloatLit) :
    lit.bytes = lit.sign.bytes ++ lit.unsignedBytes := by
  simp only [DecFloatLit.bytes, DecFloatLit.unsignedBytes, List.append_assoc]; rfl

theorem DecFloatLit.unsignedBytes_length_le (lit : DecFloatLit) (hV : lit.Valid) :
    lit.unsignedBytes.length ≤ 2 ^ 28 := by
  have h := hV.len_le
  rw [lit.bytes_eq_sign_append_unsigned, List.length_append] at h
  omega

theorem DecFloatLit.unsignedBytes_head_ne_sign {lit : DecFloatLit} (hV : lit.Valid) :
    ∃ b0 utail, lit.unsignedBytes = b0 :: utail ∧ b0 ≠ 0x2d#8 ∧ b0 ≠ 0x2b#8 := by
  cases hds : lit.intDs with
  | cons d0 ds =>
    have hd0 : d0 < 10 := hV.int_lt10 d0 (by rw [hds]; exact List.mem_cons_self ..)
    have hu : ∃ utail, lit.unsignedBytes = BitVec.ofNat 8 (0x30 + d0) :: utail := by
      unfold DecFloatLit.unsignedBytes; rw [hds]; simp only [List.map_cons, List.cons_append]; exact ⟨_, rfl⟩
    rcases hu with ⟨utail, hutail⟩
    refine ⟨BitVec.ofNat 8 (0x30 + d0), utail, hutail, ?_, ?_⟩
    · intro h; have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d0 < 256)] at this; omega
    · intro h; have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d0 < 256)] at this; omega
  | nil =>
    have hfrac_ne : lit.fracDs ≠ [] := hV.digits_ne.resolve_left (by simp [hds])
    have hdot : lit.hasDot = true := by
      cases h : lit.hasDot with
      | true => rfl
      | false => exact absurd (hV.frac_nodot h) hfrac_ne
    have hu : ∃ utail, lit.unsignedBytes = 0x2e#8 :: utail := by
      unfold DecFloatLit.unsignedBytes
      simp only [hds, hdot, List.map_nil, List.nil_append, ↓reduceIte, List.cons_append]
      exact ⟨_, rfl⟩
    rcases hu with ⟨utail, hutail⟩
    exact ⟨0x2e#8, utail, hutail, by decide, by decide⟩

theorem spanBytes_eq_append (p : BitVec 8 → Bool) (bs : List (BitVec 8)) :
    (spanBytes p bs).1 ++ (spanBytes p bs).2 = bs := by
  induction bs with
  | nil => simp [spanBytes]
  | cons b rest ih =>
    unfold spanBytes
    split
    · simp only [List.cons_append]; exact congrArg (b :: ·) ih
    · rfl

theorem spanBytes_fst_all (p : BitVec 8 → Bool) (bs : List (BitVec 8)) :
    ∀ b ∈ (spanBytes p bs).1, p b = true := by
  induction bs with
  | nil => simp [spanBytes]
  | cons b rest ih =>
    unfold spanBytes
    split
    · next hp =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hp
      · exact ih x hx'
    · simp

theorem spanBytes_snd_head_false (p : BitVec 8 → Bool) (bs : List (BitVec 8)) :
    ∀ b rest, (spanBytes p bs).2 = b :: rest → p b = false := by
  induction bs with
  | nil => simp [spanBytes]
  | cons x xs ih =>
    unfold spanBytes
    split
    · exact ih
    · next hp =>
      intro b rest h
      injection h with hxb _
      subst hxb
      cases hpx : p x
      · rfl
      · exact absurd hpx hp

theorem spanBytes_append_of_all (p : BitVec 8 → Bool) (xs ys : List (BitVec 8))
    (hxs : ∀ b ∈ xs, p b = true)
    (hys : ∀ b rest, ys = b :: rest → p b = false) :
    spanBytes p (xs ++ ys) = (xs, ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    cases ys with
    | nil => simp [spanBytes]
    | cons b rest =>
      unfold spanBytes
      have hb : p b = false := hys b rest rfl
      simp [hb]
  | cons x xs ih =>
    simp only [List.cons_append]
    unfold spanBytes
    have hx : p x = true := hxs x (List.mem_cons_self ..)
    simp only [hx, ↓reduceIte]
    rw [ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))]

private theorem digitByte_isAsciiDigit {d : Nat} (hd : d < 10) :
    isAsciiDigitB (BitVec.ofNat 8 (0x30 + d)) = true := by
  unfold isAsciiDigitB
  have h : (BitVec.ofNat 8 (0x30 + d)).toNat = 0x30 + d := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)]
  rw [h]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem digitByte_toNat_sub {d : Nat} (hd : d < 10) :
    (BitVec.ofNat 8 (0x30 + d)).toNat - 0x30 = d := by
  have h : (BitVec.ofNat 8 (0x30 + d)).toNat = 0x30 + d := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)]
  omega

private theorem digitByte_eq_zero_iff {d : Nat} (hd : d < 10) :
    (BitVec.ofNat 8 (0x30 + d) == 0x30#8) = (d == 0) := by
  have h : (BitVec.ofNat 8 (0x30 + d)).toNat = 0x30 + d := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d < 256)]
  cases hd0 : (d == 0)
  · apply beq_false_of_ne
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [h] at h1
    have h0 : d = 0 := by change 0x30 + d = 0x30 at h1; omega
    rw [h0] at hd0; simp at hd0
  · have h0 : d = 0 := beq_iff_eq.mp hd0
    subst h0; rfl

private theorem isAsciiDigitB_dot : isAsciiDigitB 0x2e#8 = false := by decide
private theorem isAsciiDigitB_exp (upper : Bool) :
    isAsciiDigitB (if upper then 0x45#8 else 0x65#8) = false := by
  cases upper <;> decide
private theorem eq_zero_dot : (0x2e#8 == 0x30#8) = false := by decide
private theorem eq_zero_exp (upper : Bool) :
    ((if upper then 0x45#8 else 0x65#8) == 0x30#8) = false := by
  cases upper <;> decide

private theorem decDigitsVal_replicate_zero_append (k : Nat) (ds : List Nat) :
    decDigitsVal (List.replicate k 0 ++ ds) = decDigitsVal ds := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, decDigitsVal_cons, Nat.zero_mul, Nat.zero_add, ih]

private theorem dropLeadingZeros_split (ds : List Nat) :
    ∃ z rest, ds = List.replicate z 0 ++ rest ∧ (rest = [] ∨ rest.getD 0 0 ≠ 0) := by
  induction ds with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons d ds ih =>
    by_cases hd : d = 0
    · rcases ih with ⟨z, rest, heq, hrest⟩
      refine ⟨z + 1, rest, ?_, hrest⟩
      rw [hd, heq, List.replicate_succ, List.cons_append]
    · exact ⟨0, d :: ds, rfl, Or.inr (by simpa using hd)⟩

/-! ## 2. Unconditional Well-Formedness of `pureParseDecimalSeq` -/

/-- Unconditional `PureDecSeq.WF` for `pureParseDecimalSeq` on ANY byte slice `bs`. -/
theorem pureParseDecimalSeq_wf (bs : List (BitVec 8)) :
    (pureParseDecimalSeq bs).WF := by
  unfold pureParseDecimalSeq
  dsimp only
  have hAfterZ0 : ∀ b rest, (spanBytes (· == 0x30#8) bs).2 = b :: rest → (b == 0x30#8) = false :=
    spanBytes_snd_head_false (· == 0x30#8) bs
  have hIntAll : ∀ b ∈ (spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1,
      isAsciiDigitB b = true :=
    spanBytes_fst_all isAsciiDigitB _
  have hIntDigs_lt10 : ∀ d ∈ ((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
      fun (b : BitVec 8) => b.toNat - 0x30), d < 10 := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨b, hb, rfl⟩
    have h := hIntAll b hb
    unfold isAsciiDigitB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  have hIntDigs_head_nz :
      ∀ hne : ((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
          fun (b : BitVec 8) => b.toNat - 0x30) ≠ [],
      (((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
          fun (b : BitVec 8) => b.toNat - 0x30).getD 0 0) ≠ 0 := by
    intro hne
    cases hfst : (spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1 with
    | nil => simp [hfst] at hne
    | cons b0 rest0 =>
      have happ := spanBytes_eq_append isAsciiDigitB (spanBytes (· == 0x30#8) bs).2
      rw [hfst, List.cons_append] at happ
      have hne0 := hAfterZ0 b0 (rest0 ++ (spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).2) happ.symm
      have hdig := hIntAll b0 (by rw [hfst]; exact List.mem_cons_self ..)
      unfold isAsciiDigitB at hdig
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdig
      simp only [List.map_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      intro h0
      have hb0 : b0 = 0x30#8 := BitVec.eq_of_toNat_eq (by change b0.toNat = 0x30; omega)
      rw [hb0] at hne0; simp at hne0
  -- Establish `allDigs` properties: all `< 10` and head nonzero if nonempty.
  have hAllProps :
      let intDigs := (spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
        fun (b : BitVec 8) => b.toNat - 0x30
      let p :=
        match (spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).2 with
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
        | afterInt => (intDigs, 0#32, afterInt)
      (∀ d ∈ p.1, d < 10) ∧ (p.1 ≠ [] → p.1.getD 0 0 ≠ 0) := by
    dsimp only
    cases hrem : (spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).2 with
    | nil => exact ⟨hIntDigs_lt10, hIntDigs_head_nz⟩
    | cons c cs =>
      by_cases hdot : c = 0x2e#8
      · subst hdot
        by_cases hemp : ((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
            fun (b : BitVec 8) => b.toNat - 0x30).isEmpty
        · simp only [hemp, ↓reduceIte]
          have hAfterZFrac := spanBytes_snd_head_false (· == 0x30#8) cs
          have hFracAll := spanBytes_fst_all isAsciiDigitB (spanBytes (· == 0x30#8) cs).2
          refine ⟨?_, ?_⟩
          · intro d hd
            rcases List.mem_map.mp hd with ⟨b, hb, rfl⟩
            have h := hFracAll b hb
            unfold isAsciiDigitB at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            omega
          · intro hne
            cases hff : (spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) cs).2).1 with
            | nil => simp [hff] at hne
            | cons b0 rest0 =>
              have happ := spanBytes_eq_append isAsciiDigitB (spanBytes (· == 0x30#8) cs).2
              rw [hff, List.cons_append] at happ
              have hne0 := hAfterZFrac b0 _ happ.symm
              have hdig := hFracAll b0 (by rw [hff]; exact List.mem_cons_self ..)
              unfold isAsciiDigitB at hdig
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hdig
              simp only [List.map_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
              intro h0
              have hb0 : b0 = 0x30#8 := BitVec.eq_of_toNat_eq (by change b0.toNat = 0x30; omega)
              rw [hb0] at hne0; simp at hne0
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          have hFracAll := spanBytes_fst_all isAsciiDigitB cs
          have hIntNe : ((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
              fun (b : BitVec 8) => b.toNat - 0x30) ≠ [] := by
            intro h; rw [h] at hemp; simp at hemp
          refine ⟨?_, ?_⟩
          · intro d hd
            rcases List.mem_append.mp hd with h1 | h2
            · exact hIntDigs_lt10 d h1
            · rcases List.mem_map.mp h2 with ⟨b, hb, rfl⟩
              have h := hFracAll b hb
              unfold isAsciiDigitB at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              omega
          · intro _
            cases hmap : ((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
                fun (b : BitVec 8) => b.toNat - 0x30) with
            | nil => exact absurd hmap hIntNe
            | cons d0 tl =>
              have hh := hIntDigs_head_nz hIntNe
              rw [hmap] at hh
              simpa using hh
      · have hneDot : (match c :: cs with
            | 0x2e#8 :: afterDot =>
              if ((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
                  fun (b : BitVec 8) => b.toNat - 0x30).isEmpty then
                let (zFrac, afterZFrac) := spanBytes (· == 0x30#8) afterDot
                let (fracBytes, rem) := spanBytes isAsciiDigitB afterZFrac
                let fracDigs := fracBytes.map fun (b : BitVec 8) => b.toNat - 0x30
                (fracDigs, -(BitVec.ofNat 32 (zFrac.length + fracDigs.length)), rem)
              else
                let (fracBytes, rem) := spanBytes isAsciiDigitB afterDot
                let fracDigs := fracBytes.map fun (b : BitVec 8) => b.toNat - 0x30
                (((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
                  fun (b : BitVec 8) => b.toNat - 0x30) ++ fracDigs, -(BitVec.ofNat 32 fracDigs.length), rem)
            | afterInt => ((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
                  fun (b : BitVec 8) => b.toNat - 0x30, 0#32, afterInt)) =
            ((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
                  fun (b : BitVec 8) => b.toNat - 0x30, 0#32, c :: cs) := by
          split
          · next h => injection h with hc _; exact absurd hc hdot
          · rfl
        rw [hneDot]
        exact ⟨hIntDigs_lt10, hIntDigs_head_nz⟩
  -- Abstract over the triple `(allDigs, dpBase, rem)`.
  dsimp only at hAllProps ⊢
  have hgen : ∀ (allDigs : List Nat) (dpBase : BitVec 32) (rem : List (BitVec 8)),
      (∀ d ∈ allDigs, d < 10) → (allDigs ≠ [] → allDigs.getD 0 0 ≠ 0) →
      PureDecSeq.WF (
        let (digits', dpMant, trunc') :=
          if allDigs.isEmpty then ([], dpBase, false)
          else
            let trimmed := trimTrailingZeros allDigs
            let dpM := dpBase + BitVec.ofNat 32 allDigs.length
            if trimmed.length > 768 then (trimmed.take 768, dpM, true)
            else (trimmed, dpM, false)
        { digits := digits', dp := dpMant + parseDecSeqExp rem, truncated := trunc' }) := by
    intro allDigs dpBase rem hlt10 hhead
    cases allDigs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact ⟨by simp, by simp, fun h => absurd rfl h, fun _ h => absurd rfl h⟩
    | cons d0 rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hd0 : d0 ≠ 0 := by simpa using hhead (List.cons_ne_nil _ _)
      have htr_head := trimTrailingZeros_head (ds := rest) hd0
      have htr_lt10 := trimTrailingZeros_lt10 hlt10
      have htr_last := trimTrailingZeros_last_nz (d0 :: rest) htr_head.1
      by_cases hgt : (trimTrailingZeros (d0 :: rest)).length > 768
      · simp only [hgt, ↓reduceIte]
        refine ⟨by simp [List.length_take]; omega,
          fun d hd => htr_lt10 d (List.mem_of_mem_take hd), ?_, fun h => Bool.noConfusion h⟩
        intro _
        cases htr : trimTrailingZeros (d0 :: rest) with
        | nil => exact absurd htr htr_head.1
        | cons t0 ts =>
          rw [htr] at htr_head
          simp only [List.take_succ_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            Option.getD_some] at htr_head ⊢
          rw [htr_head.2]; exact hd0
      · simp only [hgt, ↓reduceIte]
        refine ⟨by dsimp only; omega, htr_lt10, fun _ => ?_, fun _ _ => htr_last⟩
        dsimp only; rw [htr_head.2]; exact hd0
  cases hrem : (spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).2 with
  | nil =>
    rw [hrem] at hAllProps
    exact hgen _ _ _ hAllProps.1 hAllProps.2
  | cons c cs =>
    rw [hrem] at hAllProps
    by_cases hdot : c = 0x2e#8
    · subst hdot
      by_cases hemp : ((spanBytes isAsciiDigitB (spanBytes (· == 0x30#8) bs).2).1.map
          fun (b : BitVec 8) => b.toNat - 0x30).isEmpty
      · simp only [hemp, ↓reduceIte] at hAllProps ⊢
        exact hgen _ _ _ hAllProps.1 hAllProps.2
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hAllProps ⊢
        exact hgen _ _ _ hAllProps.1 hAllProps.2
    · split at hAllProps
      · next h => injection h with hc _; exact absurd hc hdot
      · split
        · next h => injection h with hc _; exact absurd hc hdot
        · exact hgen _ _ _ hAllProps.1 hAllProps.2

/-! ## 3. Exact Parsing of `DecFloatLit` (`pureParseDecimalSeq_decFloatLit`) -/

private theorem parseSatExpDigits_spec (ds : List Nat) (hlt : ∀ d ∈ ds, d < 10) :
    ∀ acc : Nat, acc < 10 * 0x10000 →
    let res := parseSatExpDigits (ds.map fun d => BitVec.ofNat 8 (0x30 + d)) acc
    res.2 = [] ∧
    res.1 < 10 * 0x10000 ∧
    (acc * 10 ^ ds.length + decDigitsVal ds < 0x10000 →
      res.1 = acc * 10 ^ ds.length + decDigitsVal ds) ∧
    (acc * 10 ^ ds.length + decDigitsVal ds ≥ 0x10000 →
      0x10000 ≤ res.1) := by
  induction ds with
  | nil =>
    intro acc hacc
    simp [parseSatExpDigits, decDigitsVal]
    omega
  | cons d rest ih =>
    intro acc hacc
    have hd : d < 10 := hlt d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons]
    unfold parseSatExpDigits
    rw [digitByte_isAsciiDigit hd, digitByte_toNat_sub hd]
    simp only [↓reduceIte]
    have hval_eq : acc * 10 ^ (d :: rest).length + decDigitsVal (d :: rest) =
        (acc * 10 + d) * 10 ^ rest.length + decDigitsVal rest := by
      rw [List.length_cons, Nat.pow_succ', decDigitsVal_cons, Nat.add_mul, Nat.mul_assoc]
      omega
    by_cases hlt16 : acc < 0x10000
    · simp only [hlt16, ↓reduceIte]
      have hacc' : acc * 10 + d < 10 * 0x10000 := by omega
      have hih := ih hrest (acc * 10 + d) hacc'
      rw [hval_eq]
      exact hih
    · simp only [hlt16, ↓reduceIte]
      have hih := ih hrest acc hacc
      have hge16 : acc * 10 ^ rest.length + decDigitsVal rest ≥ 0x10000 := by
        have hpos : 1 ≤ 10 ^ rest.length := Nat.pow_pos (by decide)
        have hmul : acc * 1 ≤ acc * 10 ^ rest.length := Nat.mul_le_mul_left acc hpos
        omega
      have hge16_orig : acc * 10 ^ (d :: rest).length + decDigitsVal (d :: rest) ≥ 0x10000 := by
        rw [hval_eq]
        have hpos : 1 ≤ 10 ^ rest.length := Nat.pow_pos (by decide)
        have hmul : (acc * 10 + d) * 1 ≤ (acc * 10 + d) * 10 ^ rest.length :=
          Nat.mul_le_mul_left _ hpos
        omega
      refine ⟨hih.1, hih.2.1, fun h => by omega, fun _ => hih.2.2.2 hge16⟩

private theorem parseDecSeqExp_none : parseDecSeqExp [] = 0#32 := rfl

private theorem parseDecSeqExp_some (e : DecFloatExp) (hne : e.digits ≠ [])
    (hlt : ∀ d ∈ e.digits, d < 10) :
    let v := parseDecSeqExp e.bytes;
    let em := decDigitsVal e.digits;
    -655360 < v.toInt ∧ v.toInt < 655360 ∧
    (em < 0x10000 → v.toInt = (if e.sign == .minus then -(em : Int) else (em : Int))) ∧
    (em ≥ 0x10000 → (if e.sign == .minus then v.toInt ≤ -65536 else 65536 ≤ v.toInt)) := by
  have hsat := parseSatExpDigits_spec e.digits hlt 0 (by decide)
  dsimp only at hsat
  simp only [Nat.zero_mul, Nat.zero_add] at hsat
  have heChar : (((if e.upper then 0x45#8 else 0x65#8) ||| 0x20#8) == 0x65#8) = true := by
    cases e.upper <;> decide
  have hdigSlice :
      parseDecSeqExp e.bytes =
      (let acc := (parseSatExpDigits (e.digits.map fun d => BitVec.ofNat 8 (0x30 + d)) 0).1
       let v := BitVec.ofNat 32 acc
       if e.sign == .minus then -v else v) := by
    unfold parseDecSeqExp DecFloatExp.bytes
    simp only [List.cons_append, List.nil_append, heChar, ↓reduceIte]
    cases hs : e.sign with
    | minus => simp [SignChar.bytes]
    | plus => simp [SignChar.bytes]
    | none =>
      cases hd : e.digits with
      | nil => exact absurd hd hne
      | cons d0 tl =>
        have hd0 : d0 < 10 := hlt d0 (by rw [hd]; exact List.mem_cons_self ..)
        have hne_minus : (BitVec.ofNat 8 (0x30 + d0) == 0x2d#8) = false := by
          apply beq_false_of_ne; intro h
          have h1 := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d0 < 256)] at h1
          omega
        have hne_plus : (BitVec.ofNat 8 (0x30 + d0) == 0x2b#8) = false := by
          apply beq_false_of_ne; intro h
          have h1 := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + d0 < 256)] at h1
          omega
        simp [SignChar.bytes, hne_minus, hne_plus]
  dsimp only
  rw [hdigSlice]
  dsimp only
  generalize hacc : (parseSatExpDigits (e.digits.map fun d => BitVec.ofNat 8 (0x30 + d)) 0).1 = acc at hsat ⊢
  have hpos_toInt : (BitVec.ofNat 32 acc).toInt = (acc : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hnat : (BitVec.ofNat 32 acc).toNat = acc := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32)]
    rw [hnat]
    have hlt2 : 2 * acc < 2 ^ 32 := by omega
    simp [hlt2]
  have hneg_toInt : (-(BitVec.ofNat 32 acc)).toInt = -(acc : Int) := by
    by_cases h0 : acc = 0
    · subst h0; decide
    · rw [BitVec.toInt_eq_toNat_cond]
      have hnat : (-(BitVec.ofNat 32 acc)).toNat = 2 ^ 32 - acc := by
        rw [BitVec.toNat_neg]
        have ha : (BitVec.ofNat 32 acc).toNat = acc := by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32)]
        rw [ha, Nat.mod_eq_of_lt (by omega)]
      rw [hnat]
      have hge : ¬(2 * (2 ^ 32 - acc) < 2 ^ 32) := by omega
      simp [hge]; omega
  cases hsign : (e.sign == .minus)
  · simp only [Bool.false_eq_true, ↓reduceIte, hpos_toInt]
    refine ⟨by omega, by omega, fun h => by rw [hsat.2.2.1 h], fun h => by have := hsat.2.2.2 h; omega⟩
  · simp only [↓reduceIte, hneg_toInt]
    refine ⟨by omega, by omega, fun h => by rw [hsat.2.2.1 h], fun h => by have := hsat.2.2.2 h; omega⟩

private theorem bv32_toInt_add_small (a b : Int) (ha : -(2 ^ 29) ≤ a ∧ a ≤ 2 ^ 29)
    (hb : -(2 ^ 29) ≤ b ∧ b ≤ 2 ^ 29) :
    (BitVec.ofInt 32 a + BitVec.ofInt 32 b).toInt = a + b := by
  have heq : BitVec.ofInt 32 a + BitVec.ofInt 32 b = BitVec.ofInt 32 (a + b) := by
    rw [BitVec.ofInt_add]
  rw [heq, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv32_ofNat_eq_ofInt (n : Nat) : BitVec.ofNat 32 n = BitVec.ofInt 32 (n : Int) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.ofInt_natCast]

private theorem bv32_neg_ofNat_eq_ofInt (n : Nat) :
    -(BitVec.ofNat 32 n) = BitVec.ofInt 32 (-(n : Int)) := by
  rw [bv32_ofNat_eq_ofInt, BitVec.ofInt_neg]

private theorem ten_pow_log10_le {m : Nat} (hm : 0 < m) : 10 ^ log10 m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    unfold log10
    split
    · simp; omega
    · have hdiv : 0 < n / 10 := by omega
      have hlt : n / 10 < n := by omega
      have hih := ih (n / 10) hlt hdiv
      rw [Nat.pow_add, Nat.pow_one]
      omega

private theorem lt_ten_pow_log10_succ (m : Nat) : m < 10 ^ (log10 m + 1) := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    unfold log10
    split
    · simpa using ‹n < 10›
    · have hlt : n / 10 < n := by omega
      have hih := ih (n / 10) hlt
      have hpow : 10 ^ (1 + log10 (n / 10) + 1) = 10 ^ (log10 (n / 10) + 1) * 10 := by
        rw [Nat.add_comm 1 (log10 (n / 10)), Nat.pow_succ]
      rw [hpow]
      omega

private theorem list_replicate_add {α : Type _} (m n : Nat) (a : α) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem log10_eq_length_sub_one {ds : List Nat} (hne : ds ≠ [])
    (hlt : ∀ d ∈ ds, d < 10) (hh : ds.getD 0 0 ≠ 0) :
    log10 (decDigitsVal ds) + 1 = ds.length := by
  have hge := decDigitsVal_ge_pow10_of_head_nz hne hh
  have hltp := decDigitsVal_lt_pow10 hlt
  have hpos : 0 < decDigitsVal ds := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hge
  have hl1 := ten_pow_log10_le hpos
  have hl2 := lt_ten_pow_log10_succ (decDigitsVal ds)
  have h1 : ds.length - 1 ≤ log10 (decDigitsVal ds) := by
    rcases Nat.lt_or_ge (log10 (decDigitsVal ds)) (ds.length - 1) with h | h
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 10) (show log10 (decDigitsVal ds) + 1 ≤ ds.length - 1 by omega)
      omega
    · exact h
  have h2 : log10 (decDigitsVal ds) < ds.length := by
    rcases Nat.lt_or_ge (log10 (decDigitsVal ds)) ds.length with h | h
    · exact h
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 10) h
      omega
  cases ds with
  | nil => exact absurd rfl hne
  | cons _ _ => simp only [List.length_cons] at h1 h2 ⊢; omega

private theorem ratToF64_eq_posInf_of_ge_pow1024 {num den : Nat}
    (hnp : 0 < num) (hdp : 0 < den) (hbig : den * 2 ^ 1024 ≤ num) :
    ratToF64 false num den = f64PosInf := by
  have he2 : 1024 ≤ ratLog2 num den := by
    have h := isRatLog2_ratLog2 hnp hdp
    unfold IsRatLog2 at h
    by_cases h0 : ratLog2 num den ≥ 0
    · simp only [h0, ↓reduceIte] at h
      by_cases hlt : ratLog2 num den < 1024
      · have hle : (ratLog2 num den).toNat + 1 ≤ 1024 := by clear hbig h; omega
        have hmul := Nat.mul_le_mul_left den (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        exact absurd (Nat.lt_of_lt_of_le h.2 hmul) (Nat.not_lt_of_ge hbig)
      · clear hbig h; omega
    · simp only [h0, ↓reduceIte] at h
      have h1 : num ≤ num * 2 ^ ((-(ratLog2 num den)).toNat - 1) :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      have h2 : den ≤ den * 2 ^ 1024 := Nat.le_mul_of_pos_right den (@Nat.pow_pos 2 1024 (by decide))
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h2 hbig) (Nat.lt_of_le_of_lt h1 h.2)) (Nat.lt_irrefl _)
  dsimp only [ratToF64, packF64FromRounded]
  have hnotlt : ¬(ratLog2 num den < -1022) := by omega
  simp only [hnotlt, ↓reduceIte]
  by_cases hq : (rneQuot (scaleByPow2 num den (max (-1074) (ratLog2 num den - 52))).1
                        (scaleByPow2 num den (max (-1074) (ratLog2 num den - 52))).2 == 1 <<< 53) = true
  · simp only [hq, ↓reduceIte, show (ratLog2 num den + 1024).toNat ≥ 2047 by omega,
      Bool.false_eq_true, BitVec.zero_or]
  · simp only [hq, ↓reduceIte, show (ratLog2 num den + 1023).toNat ≥ 2047 by omega,
      Bool.false_eq_true, BitVec.zero_or]

private theorem rat_scale_cmp (a b : Nat) (ea eb : Int) (shift : Nat) (hsh : ea = eb + (shift : Int)) :
    let rA := if ea ≥ 0 then (a * 10 ^ ea.toNat, 1) else (a, 10 ^ (-ea).toNat)
    let rB := if eb ≥ 0 then (b * 10 ^ eb.toNat, 1) else (b, 10 ^ (-eb).toNat)
    (a * 10 ^ shift ≤ b → rA.1 * rB.2 ≤ rB.1 * rA.2) ∧
    (a * 10 ^ shift = b → rA.1 * rB.2 = rB.1 * rA.2) ∧
    (a * 10 ^ shift < b → rA.1 * rB.2 < rB.1 * rA.2) ∧
    (b < (a + 1) * 10 ^ shift →
      ∀ (m : Nat), (m : Int) = -ea →
      rB.1 * (rA.2 * 10 ^ m) < (rA.1 * 10 ^ m + rA.2) * rB.2) := by
  dsimp only
  let rA := if ea ≥ 0 then (a * 10 ^ ea.toNat, 1) else (a, 10 ^ (-ea).toNat)
  let rB := if eb ≥ 0 then (b * 10 ^ eb.toNat, 1) else (b, 10 ^ (-eb).toNat)
  let P : Nat := if eb ≥ 0 then 0 else (-eb).toNat
  have hP_pos : 0 < 10 ^ P := Nat.pow_pos (by decide)
  let Q : Nat := if eb ≥ 0 then eb.toNat else 0
  have hQ_pos : 0 < 10 ^ Q := Nat.pow_pos (by decide)
  have hA_eq : rA.1 * 10 ^ P = a * 10 ^ shift * 10 ^ Q * rA.2 := by
    dsimp only [rA, P, Q]
    by_cases heb : eb ≥ 0
    · have hea : ea ≥ 0 := by omega
      simp only [heb, hea, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
      rw [Nat.mul_assoc, ← Nat.pow_add, show ea.toNat = shift + eb.toNat by omega]
    · simp only [heb, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
      by_cases hea : ea ≥ 0
      · simp only [hea, ↓reduceIte, Nat.mul_one]
        rw [Nat.mul_assoc, ← Nat.pow_add, show ea.toNat + (-eb).toNat = shift by omega]
      · simp only [hea, ↓reduceIte]
        rw [show (-eb).toNat = shift + (-ea).toNat by omega, Nat.pow_add, Nat.mul_assoc]
  have hB_eq : rB.1 * 10 ^ P = b * 10 ^ Q * rB.2 := by
    dsimp only [rB, P, Q]
    by_cases heb : eb ≥ 0
    · simp only [heb, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
    · simp only [heb, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hle
    have h1 : rA.1 * rB.2 * 10 ^ P ≤ rB.1 * rA.2 * 10 ^ P := by
      calc rA.1 * rB.2 * 10 ^ P
          = rA.1 * 10 ^ P * rB.2 := Nat.mul_right_comm _ _ _
        _ = a * 10 ^ shift * 10 ^ Q * rA.2 * rB.2 := by rw [hA_eq]
        _ ≤ b * 10 ^ Q * rA.2 * rB.2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle))
        _ = b * 10 ^ Q * rB.2 * rA.2 := Nat.mul_right_comm _ _ _
        _ = rB.1 * 10 ^ P * rA.2 := by rw [← hB_eq]
        _ = rB.1 * rA.2 * 10 ^ P := Nat.mul_right_comm _ _ _
    exact Nat.le_of_mul_le_mul_right h1 hP_pos
  · intro heq
    have h1 : rA.1 * rB.2 * 10 ^ P = rB.1 * rA.2 * 10 ^ P := by
      calc rA.1 * rB.2 * 10 ^ P
          = rA.1 * 10 ^ P * rB.2 := Nat.mul_right_comm _ _ _
        _ = a * 10 ^ shift * 10 ^ Q * rA.2 * rB.2 := by rw [hA_eq]
        _ = b * 10 ^ Q * rA.2 * rB.2 := by rw [heq]
        _ = b * 10 ^ Q * rB.2 * rA.2 := Nat.mul_right_comm _ _ _
        _ = rB.1 * 10 ^ P * rA.2 := by rw [← hB_eq]
        _ = rB.1 * rA.2 * 10 ^ P := Nat.mul_right_comm _ _ _
    exact Nat.eq_of_mul_eq_mul_right hP_pos h1
  · intro hlt
    have hpos_rA2 : 0 < rA.2 := by dsimp only [rA]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
    have hpos_rB2 : 0 < rB.2 := by dsimp only [rB]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
    have h1 : rA.1 * rB.2 * 10 ^ P < rB.1 * rA.2 * 10 ^ P := by
      calc rA.1 * rB.2 * 10 ^ P
          = rA.1 * 10 ^ P * rB.2 := Nat.mul_right_comm _ _ _
        _ = a * 10 ^ shift * 10 ^ Q * rA.2 * rB.2 := by rw [hA_eq]
        _ < b * 10 ^ Q * rA.2 * rB.2 :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hlt hQ_pos) hpos_rA2) hpos_rB2
        _ = b * 10 ^ Q * rB.2 * rA.2 := Nat.mul_right_comm _ _ _
        _ = rB.1 * 10 ^ P * rA.2 := by rw [← hB_eq]
        _ = rB.1 * rA.2 * 10 ^ P := Nat.mul_right_comm _ _ _
    exact Nat.lt_of_mul_lt_mul_right h1
  · intro hlt m hm
    have hpos_rA2 : 0 < rA.2 := by dsimp only [rA]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
    have hpos_rB2 : 0 < rB.2 := by dsimp only [rB]; split <;> first | exact Nat.zero_lt_one | exact Nat.pow_pos (by decide)
    have hm_eq : (-ea).toNat = m := by omega
    have hrA_plus : rA.1 * 10 ^ m + rA.2 = (a + 1) * rA.2 := by
      dsimp only [rA]
      by_cases hea0 : ea ≥ 0
      · have hm0 : m = 0 := by omega
        have hea_eq0 : ea = 0 := by omega
        simp only [hm0, hea_eq0, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
        simp only [show (0 : Int) ≥ 0 by decide, ↓reduceIte, Nat.mul_one]
      · simp only [hea0, ↓reduceIte, hm_eq]
        rw [Nat.add_mul, Nat.one_mul]
    have h1 : rB.1 * (rA.2 * 10 ^ m) * 10 ^ P < (rA.1 * 10 ^ m + rA.2) * rB.2 * 10 ^ P := by
      have hA_plus : (a + 1) * rA.2 * 10 ^ P = (a + 1) * 10 ^ shift * 10 ^ Q * rA.2 * 10 ^ m := by
        dsimp only [P, Q]
        by_cases heb : eb ≥ 0
        · have hm0 : m = 0 := by omega
          have hsh0 : shift = 0 := by omega
          have heb0 : eb = 0 := by omega
          simp [hm0, hsh0, heb0]
        · simp only [heb, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
          rw [show (-eb).toNat = shift + m by omega, Nat.pow_add,
            ← Nat.mul_assoc ((a + 1) * rA.2), Nat.mul_right_comm (a + 1) rA.2]
      rw [hrA_plus]
      calc rB.1 * (rA.2 * 10 ^ m) * 10 ^ P
          = (rB.1 * 10 ^ P) * rA.2 * 10 ^ m := by
              rw [← Nat.mul_assoc rB.1, Nat.mul_right_comm (rB.1 * rA.2), Nat.mul_right_comm rB.1]
        _ = b * 10 ^ Q * rB.2 * rA.2 * 10 ^ m := by rw [hB_eq]
        _ < (a + 1) * 10 ^ shift * 10 ^ Q * rB.2 * rA.2 * 10 ^ m :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_pos_right hlt hQ_pos) hpos_rB2) hpos_rA2)
              (Nat.pow_pos (by decide))
        _ = ((a + 1) * 10 ^ shift * 10 ^ Q * rA.2 * 10 ^ m) * rB.2 := by
            rw [Nat.mul_right_comm ((a + 1) * 10 ^ shift * 10 ^ Q) rB.2,
              Nat.mul_right_comm ((a + 1) * 10 ^ shift * 10 ^ Q * rA.2) rB.2]
        _ = (a + 1) * rA.2 * 10 ^ P * rB.2 := by rw [← hA_plus]
        _ = (a + 1) * rA.2 * rB.2 * 10 ^ P := Nat.mul_right_comm _ _ _
    exact Nat.lt_of_mul_lt_mul_right h1

private theorem parseDecimalSeq_mantissa_stage {lit : DecFloatLit} (hV : lit.Valid) :
    let tailExp : List (BitVec 8) := match lit.exp with | none => [] | some e => e.bytes
    ∃ (zLead : Nat) (allDigs : List Nat) (dpBase : BitVec 32),
      lit.intDs ++ lit.fracDs = List.replicate zLead 0 ++ allDigs ∧
      (allDigs = [] ∨ allDigs.getD 0 0 ≠ 0) ∧
      (∀ d ∈ allDigs, d < 10) ∧
      allDigs.length ≤ 2 ^ 28 ∧
      lit.fracLen ≤ 2 ^ 28 ∧
      (allDigs ≠ [] → (dpBase + BitVec.ofNat 32 allDigs.length).toInt =
        (allDigs.length : Int) - (lit.fracLen : Int)) ∧
      pureParseDecimalSeq lit.unsignedBytes =
        let (digits', dpMant, trunc') :=
          if allDigs.isEmpty then ([], dpBase, false)
          else
            let trimmed := trimTrailingZeros allDigs
            let dpM := dpBase + BitVec.ofNat 32 allDigs.length
            if trimmed.length > 768 then (trimmed.take 768, dpM, true)
            else (trimmed, dpM, false)
        { digits := digits'
          dp := dpMant + parseDecSeqExp tailExp
          truncated := trunc' } := by
  dsimp only
  have hlen_u := lit.unsignedBytes_length_le hV
  rcases dropLeadingZeros_split lit.intDs with ⟨z0, intDigs, hint_eq, hint_nz⟩
  have hint_lt10 : ∀ d ∈ intDigs, d < 10 := fun d hd =>
    hV.int_lt10 d (by rw [hint_eq]; exact List.mem_append_right _ hd)
  let tailAfterInt : List (BitVec 8) :=
    (if lit.hasDot then [0x2e#8] ++ lit.fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) else []) ++
    (match lit.exp with | none => [] | some e => e.bytes)
  let tailExp : List (BitVec 8) :=
    match lit.exp with | none => [] | some e => e.bytes
  have htailExp_head : ∀ b rest, tailExp = b :: rest → isAsciiDigitB b = false ∧ (b == 0x30#8) = false := by
    intro b rest h
    cases hexp : lit.exp with
    | none => simp [tailExp, hexp] at h
    | some e =>
      simp only [tailExp, hexp, DecFloatExp.bytes, List.cons_append, List.nil_append] at h
      injection h with hb _; subst hb
      exact ⟨isAsciiDigitB_exp e.upper, eq_zero_exp e.upper⟩
  have htailAfterInt_head :
      ∀ b rest, tailAfterInt = b :: rest → isAsciiDigitB b = false ∧ (b == 0x30#8) = false := by
    intro b rest h
    cases hdot : lit.hasDot with
    | true =>
      simp only [tailAfterInt, hdot, ↓reduceIte, List.cons_append, List.nil_append] at h
      injection h with hb _; subst hb
      exact ⟨isAsciiDigitB_dot, eq_zero_dot⟩
    | false =>
      simp only [tailAfterInt, hdot, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
      exact htailExp_head b rest h
  have hu_eq : lit.unsignedBytes =
      List.replicate z0 0x30#8 ++
        (intDigs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tailAfterInt) := by
    unfold DecFloatLit.unsignedBytes
    rw [hint_eq, List.map_append, List.map_replicate]
    simp [tailAfterInt, List.append_assoc]
  have hspanZ0 : spanBytes (· == 0x30#8) lit.unsignedBytes =
      (List.replicate z0 0x30#8, intDigs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tailAfterInt) := by
    rw [hu_eq]
    apply spanBytes_append_of_all
    · intro b hb; rw [List.mem_replicate] at hb; simp [hb.2]
    · intro b rest h
      cases intDigs with
      | nil => exact (htailAfterInt_head b rest (by simpa using h)).2
      | cons d0 tl =>
        simp only [List.map_cons, List.cons_append] at h
        injection h with hb _; subst hb
        have hd0_lt : d0 < 10 := hint_lt10 d0 (List.mem_cons_self ..)
        have hd0_nz : d0 ≠ 0 := by
          rcases hint_nz with hnil | hnz
          · exact absurd hnil (List.cons_ne_nil _ _)
          · simpa using hnz
        rw [digitByte_eq_zero_iff hd0_lt]
        exact beq_false_of_ne hd0_nz
  have hspanInt :
      spanBytes isAsciiDigitB (intDigs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tailAfterInt) =
      (intDigs.map (fun d => BitVec.ofNat 8 (0x30 + d)), tailAfterInt) := by
    apply spanBytes_append_of_all
    · intro b hb
      rcases List.mem_map.mp hb with ⟨d, hd, rfl⟩
      exact digitByte_isAsciiDigit (hint_lt10 d hd)
    · intro b rest h; exact (htailAfterInt_head b rest h).1
  have hmap_back : ∀ (ds : List Nat), (∀ d ∈ ds, d < 10) →
      (ds.map fun d => BitVec.ofNat 8 (0x30 + d)).map (fun b => b.toNat - 0x30) = ds := by
    intro ds hds
    rw [List.map_map]
    conv => rhs; rw [← List.map_id ds]
    apply List.map_congr_left
    intro d hd; exact digitByte_toNat_sub (hds d hd)
  have hfrac_le : lit.fracLen ≤ 2 ^ 28 := by
    unfold DecFloatLit.fracLen
    cases hdot : lit.hasDot with
    | false => rw [hV.frac_nodot hdot]; simp
    | true =>
      have h := hlen_u
      simp [DecFloatLit.unsignedBytes, hdot] at h
      omega
  have hint_le : lit.intDs.length ≤ 2 ^ 28 := by
    have h := hlen_u
    simp [DecFloatLit.unsignedBytes] at h
    omega
  have hboth_le : lit.intDs.length + lit.fracDs.length ≤ 2 ^ 28 := by
    cases hdot : lit.hasDot with
    | false => rw [hV.frac_nodot hdot]; simp; exact hint_le
    | true =>
      have h := hlen_u
      simp [DecFloatLit.unsignedBytes, hdot] at h
      omega
  cases hdot : lit.hasDot with
  | false =>
    have hfrac_nil : lit.fracDs = [] := hV.frac_nodot hdot
    have htail_eq : tailAfterInt = tailExp := by simp [tailAfterInt, hdot, tailExp]
    refine ⟨z0, intDigs, 0#32, ?_, hint_nz, hint_lt10, ?_, hfrac_le, ?_, ?_⟩
    · rw [hfrac_nil, List.append_nil]; exact hint_eq
    · have := congrArg List.length hint_eq; rw [List.length_append, List.length_replicate] at this; omega
    · intro _
      simp only [DecFloatLit.fracLen, hfrac_nil, List.length_nil, Int.ofNat_zero, Int.sub_zero,
        BitVec.zero_add]
      have hlen_i : intDigs.length ≤ 2 ^ 28 := by
        have := congrArg List.length hint_eq; rw [List.length_append, List.length_replicate] at this; omega
      rw [bv32_ofNat_eq_ofInt, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    · unfold pureParseDecimalSeq
      rw [hspanZ0]; dsimp only
      rw [hspanInt]; dsimp only
      rw [hmap_back intDigs hint_lt10, htail_eq]
      cases hexp : lit.exp with
      | none =>
        have hte : tailExp = [] := by simp [tailExp, hexp]
        rw [hte]
      | some e =>
        cases hu : e.upper with
        | false =>
          dsimp only [tailExp]
          simp only [hexp, DecFloatExp.bytes, hu, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          rfl
        | true =>
          dsimp only [tailExp]
          simp only [hexp, DecFloatExp.bytes, hu, ↓reduceIte, List.cons_append]
          rfl
  | true =>
    have htail_eq : tailAfterInt =
        0x2e#8 :: (lit.fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tailExp) := by
      simp [tailAfterInt, hdot, tailExp]
    cases intDigs with
    | nil =>
      rcases dropLeadingZeros_split lit.fracDs with ⟨zF, fracDigs, hfrac_eq, hfrac_nz⟩
      have hfrac_lt10 : ∀ d ∈ fracDigs, d < 10 := fun d hd =>
        hV.frac_lt10 d (by rw [hfrac_eq]; exact List.mem_append_right _ hd)
      have hfb_eq : lit.fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tailExp =
          List.replicate zF 0x30#8 ++
            (fracDigs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tailExp) := by
        rw [hfrac_eq, List.map_append, List.map_replicate, List.append_assoc]
      have hspanZF :
          spanBytes (· == 0x30#8) (lit.fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tailExp) =
          (List.replicate zF 0x30#8, fracDigs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tailExp) := by
        rw [hfb_eq]
        apply spanBytes_append_of_all
        · intro b hb; rw [List.mem_replicate] at hb; simp [hb.2]
        · intro b rest h
          cases fracDigs with
          | nil => exact (htailExp_head b rest (by simpa using h)).2
          | cons d0 tl =>
            simp only [List.map_cons, List.cons_append] at h
            injection h with hb _; subst hb
            have hd0_lt := hfrac_lt10 d0 (List.mem_cons_self ..)
            have hd0_nz : d0 ≠ 0 := by
              rcases hfrac_nz with hnil | hnz
              · exact absurd hnil (List.cons_ne_nil _ _)
              · simpa using hnz
            rw [digitByte_eq_zero_iff hd0_lt]
            exact beq_false_of_ne hd0_nz
      have hspanFrac :
          spanBytes isAsciiDigitB (fracDigs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tailExp) =
          (fracDigs.map (fun d => BitVec.ofNat 8 (0x30 + d)), tailExp) := by
        apply spanBytes_append_of_all
        · intro b hb
          rcases List.mem_map.mp hb with ⟨d, hd, rfl⟩
          exact digitByte_isAsciiDigit (hfrac_lt10 d hd)
        · intro b rest h; exact (htailExp_head b rest h).1
      have hflen_eq : lit.fracLen = zF + fracDigs.length := by
        unfold DecFloatLit.fracLen
        have := congrArg List.length hfrac_eq
        rw [List.length_append, List.length_replicate] at this
        exact this
      refine ⟨z0 + zF, fracDigs, -(BitVec.ofNat 32 (zF + fracDigs.length)),
        ?_, hfrac_nz, hfrac_lt10, by omega, hfrac_le, ?_, ?_⟩
      · rw [hint_eq, hfrac_eq, List.append_nil, ← List.append_assoc, list_replicate_add]
      · intro _
        rw [hflen_eq, bv32_neg_ofNat_eq_ofInt, bv32_ofNat_eq_ofInt]
        rw [bv32_toInt_add_small _ _ (by omega) (by omega)]
        omega
      · unfold pureParseDecimalSeq
        rw [hspanZ0]; dsimp only
        rw [hspanInt]; dsimp only
        rw [hmap_back [] hint_lt10, htail_eq]
        simp only [List.isEmpty_nil, ↓reduceIte]
        rw [hspanZF]; dsimp only
        rw [hspanFrac]; dsimp only
        rw [hmap_back fracDigs hfrac_lt10, List.length_replicate]
    | cons d0 tl =>
      have hspanFrac :
          spanBytes isAsciiDigitB (lit.fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d)) ++ tailExp) =
          (lit.fracDs.map (fun d => BitVec.ofNat 8 (0x30 + d)), tailExp) := by
        apply spanBytes_append_of_all
        · intro b hb
          rcases List.mem_map.mp hb with ⟨d, hd, rfl⟩
          exact digitByte_isAsciiDigit (hV.frac_lt10 d hd)
        · intro b rest h; exact (htailExp_head b rest h).1
      have hall_lt10 : ∀ d ∈ (d0 :: tl) ++ lit.fracDs, d < 10 := by
        intro d hd
        rcases List.mem_append.mp hd with h1 | h2
        · exact hint_lt10 d h1
        · exact hV.frac_lt10 d h2
      have hall_nz : (d0 :: tl) ++ lit.fracDs = [] ∨ ((d0 :: tl) ++ lit.fracDs).getD 0 0 ≠ 0 := by
        right
        rcases hint_nz with hnil | hnz
        · exact absurd hnil (List.cons_ne_nil _ _)
        · simpa using hnz
      have hall_len : ((d0 :: tl) ++ lit.fracDs).length ≤ 2 ^ 28 := by
        have := congrArg List.length hint_eq; rw [List.length_append, List.length_replicate] at this
        rw [List.length_append]; omega
      refine ⟨z0, (d0 :: tl) ++ lit.fracDs, -(BitVec.ofNat 32 lit.fracDs.length),
        ?_, hall_nz, hall_lt10, hall_len, hfrac_le, ?_, ?_⟩
      · rw [hint_eq, List.append_assoc]
      · intro _
        rw [bv32_neg_ofNat_eq_ofInt, bv32_ofNat_eq_ofInt]
        rw [bv32_toInt_add_small _ _ (by unfold DecFloatLit.fracLen at hfrac_le; omega) (by omega)]
        unfold DecFloatLit.fracLen; omega
      · unfold pureParseDecimalSeq
        rw [hspanZ0]; dsimp only
        rw [hspanInt]; dsimp only
        rw [hmap_back (d0 :: tl) hint_lt10, htail_eq]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [hspanFrac]; dsimp only
        rw [hmap_back lit.fracDs hV.frac_lt10]

private theorem parseDecimalSeq_mid_approx {ds : PureDecSeq} {allDigs : List Nat}
    {sig : Nat} {decExp : Int}
    (hwf : ds.WF)
    (hall_ne : allDigs ≠ [])
    (hall_head : allDigs.getD 0 0 ≠ 0)
    (hall_lt10 : ∀ d ∈ allDigs, d < 10)
    (hsig_eq : sig = decDigitsVal allDigs)
    (hlog_eq : log10 sig + 1 = allDigs.length)
    (hlo : -324 ≤ ds.dp.toInt) (hhi : ds.dp.toInt ≤ 309)
    (hdp_exact : ds.dp.toInt = (log10 sig : Int) + 1 + decExp)
    (hdig_trunc :
      let trimmed := trimTrailingZeros allDigs
      if trimmed.length > 768 then ds.digits = trimmed.take 768 ∧ ds.truncated = true
      else ds.digits = trimmed ∧ ds.truncated = false) :
    let num := if decExp ≥ 0 then sig * 10 ^ decExp.toNat else sig
    let den := if decExp ≥ 0 then 1 else 10 ^ (-decExp).toNat
    DecSeqApprox ds num den ∧
    (ds.truncated = true → ds.rat.1 * den < num * ds.rat.2) ∧
    ds.dp.toInt = (log10 sig : Int) + 1 + decExp := by
  dsimp only at hdig_trunc ⊢
  let num := if decExp ≥ 0 then sig * 10 ^ decExp.toNat else sig
  let den := if decExp ≥ 0 then 1 else 10 ^ (-decExp).toNat
  have hden_pos : 0 < den := by
    dsimp only [den]; split
    · exact Nat.zero_lt_one
    · exact Nat.pow_pos (by decide)
  let trimmed := trimTrailingZeros allDigs
  have htr_val : sig = decDigitsVal trimmed * 10 ^ (allDigs.length - trimmed.length) := by
    rw [hsig_eq]; exact trimTrailingZeros_val allDigs
  have htr_len_le : trimmed.length ≤ allDigs.length := trimTrailingZeros_length_le allDigs
  have htr_lt10 : ∀ d ∈ trimmed, d < 10 := trimTrailingZeros_lt10 hall_lt10
  have htr_ne : trimmed ≠ [] := by
    dsimp only [trimmed]
    cases hall : allDigs with
    | nil => exact absurd hall hall_ne
    | cons d0 tl =>
      have hd0 : d0 ≠ 0 := by rw [hall] at hall_head; simpa using hall_head
      exact (trimTrailingZeros_head (ds := tl) hd0).1
  have htr_last : trimmed.getD (trimmed.length - 1) 0 ≠ 0 :=
    trimTrailingZeros_last_nz allDigs htr_ne
  have hlt_ten :
      if ds.dp.toInt ≥ 0 then num < den * 10 ^ ds.dp.toInt.toNat
      else num * 10 ^ (-ds.dp.toInt).toNat < den := by
    have hlt_sig : sig < 10 ^ (log10 sig + 1) := lt_ten_pow_log10_succ sig
    rw [hdp_exact]
    dsimp only [num, den]
    by_cases hdp0 : (log10 sig : Int) + 1 + decExp ≥ 0
    · simp only [hdp0, ↓reduceIte]
      by_cases he : decExp ≥ 0
      · simp only [he, ↓reduceIte, Nat.one_mul]
        rw [show ((log10 sig : Int) + 1 + decExp).toNat = (log10 sig + 1) + decExp.toNat by omega,
          Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlt_sig (Nat.pow_pos (by decide))
      · simp only [he, ↓reduceIte]
        rw [← Nat.pow_add,
          show (-decExp).toNat + ((log10 sig : Int) + 1 + decExp).toNat = log10 sig + 1 by omega]
        exact hlt_sig
    · simp only [hdp0, ↓reduceIte]
      have he : ¬(decExp ≥ 0) := by omega
      simp only [he, ↓reduceIte]
      rw [← show (log10 sig + 1) + (-((log10 sig : Int) + 1 + decExp)).toNat = (-decExp).toNat by omega,
        Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hlt_sig (Nat.pow_pos (by decide))
  by_cases hgt768 : trimmed.length > 768
  · simp only [show (trimTrailingZeros allDigs).length > 768 from hgt768, ↓reduceIte] at hdig_trunc
    obtain ⟨hdig_eq, htrunc_eq⟩ := hdig_trunc
    have hlen_dig : ds.digits.length = 768 := by
      rw [hdig_eq, List.length_take]; dsimp only [trimmed] at hgt768; omega
    have hne_dig : ds.digits ≠ [] := by
      intro h; rw [h] at hlen_dig; simp at hlen_dig
    have htb := decDigitsVal_take_bounds htr_lt10 768
    have hstrict_tr : decDigitsVal (trimmed.take 768) * 10 ^ (trimmed.length - 768) < decDigitsVal trimmed := by
      rcases Nat.lt_or_ge (decDigitsVal (trimmed.take 768) * 10 ^ (trimmed.length - 768)) (decDigitsVal trimmed) with h | hge
      · exact h
      · exfalso
        have heq : decDigitsVal (trimmed.take 768) * 10 ^ (trimmed.length - 768) = decDigitsVal trimmed := by
          omega
        have hall0 := (decDigitsVal_take_eq_iff_drop_zeros 768).mp heq
        have hmem : trimmed[trimmed.length - 1]'(by omega) ∈ trimmed.drop 768 := by
          rw [List.mem_iff_getElem]
          refine ⟨trimmed.length - 1 - 768, by rw [List.length_drop]; omega, ?_⟩
          rw [List.getElem_drop]
          simp only [show 768 + (trimmed.length - 1 - 768) = trimmed.length - 1 by omega]
        have h0 := hall0 _ hmem
        have hlast_eq : trimmed.getD (trimmed.length - 1) 0 = trimmed[trimmed.length - 1]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hlast_eq] at htr_last
        exact htr_last h0
    have hpow_mul : 10 ^ (trimmed.length - 768) * 10 ^ (allDigs.length - trimmed.length) =
        10 ^ (allDigs.length - 768) := by
      rw [← Nat.pow_add, show trimmed.length - 768 + (allDigs.length - trimmed.length) = allDigs.length - 768 by omega]
    have hstrict_sig : decDigitsVal (trimmed.take 768) * 10 ^ (allDigs.length - 768) < sig := by
      rw [htr_val, ← hpow_mul, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hstrict_tr (Nat.pow_pos (by decide))
    have hhi_sig : sig < (decDigitsVal (trimmed.take 768) + 1) * 10 ^ (allDigs.length - 768) := by
      rw [htr_val, ← hpow_mul, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right htb.2 (Nat.pow_pos (by decide))
    have hcmp := rat_scale_cmp (decDigitsVal (trimmed.take 768)) sig
      (ds.dp.toInt - 768) decExp (allDigs.length - 768) (by omega)
    dsimp only at hcmp
    have hrat_eq : ds.rat =
        if ds.dp.toInt - 768 ≥ 0 then
          (decDigitsVal (trimmed.take 768) * 10 ^ (ds.dp.toInt - 768).toNat, 1)
        else
          (decDigitsVal (trimmed.take 768), 10 ^ (-(ds.dp.toInt - 768)).toNat) := by
      unfold PureDecSeq.rat; rw [hlen_dig, hdig_eq]; rfl
    have hnumden_eq : (num, den) =
        if decExp ≥ 0 then (sig * 10 ^ decExp.toNat, 1) else (sig, 10 ^ (-decExp).toNat) := by
      dsimp only [num, den]; split <;> rfl
    have hval_lt : ds.rat.1 * den < num * ds.rat.2 := by
      rw [hrat_eq]
      have h := hcmp.2.2.1 hstrict_sig
      rw [← hnumden_eq] at h
      exact h
    have herr : num * (ds.rat.2 * 10 ^ (768 - ds.dp.toInt).toNat) <
        (ds.rat.1 * 10 ^ (768 - ds.dp.toInt).toNat + ds.rat.2) * den := by
      rw [hrat_eq]
      have h := hcmp.2.2.2 hhi_sig (768 - ds.dp.toInt).toNat (by omega)
      rw [← hnumden_eq] at h
      exact h
    refine ⟨{ wf := hwf, nonempty := hne_dig, dp_range := by omega,
              val_le := Nat.le_of_lt hval_lt, lt_ten_dp := hlt_ten,
              exact_of_not_trunc := fun h => by rw [htrunc_eq] at h; exact Bool.noConfusion h,
              err_lt_ulp := herr },
            fun _ => hval_lt, hdp_exact⟩
  · simp only [show ¬((trimTrailingZeros allDigs).length > 768) from hgt768, ↓reduceIte] at hdig_trunc
    obtain ⟨hdig_eq, htrunc_eq⟩ := hdig_trunc
    have hcmp := rat_scale_cmp (decDigitsVal trimmed) sig
      (ds.dp.toInt - (trimmed.length : Int)) decExp (allDigs.length - trimmed.length) (by omega)
    dsimp only at hcmp
    have hrat_eq : ds.rat =
        if ds.dp.toInt - (trimmed.length : Int) ≥ 0 then
          (decDigitsVal trimmed * 10 ^ (ds.dp.toInt - (trimmed.length : Int)).toNat, 1)
        else
          (decDigitsVal trimmed, 10 ^ (-(ds.dp.toInt - (trimmed.length : Int))).toNat) := by
      unfold PureDecSeq.rat; rw [hdig_eq]
    have hnumden_eq : (num, den) =
        if decExp ≥ 0 then (sig * 10 ^ decExp.toNat, 1) else (sig, 10 ^ (-decExp).toNat) := by
      dsimp only [num, den]; split <;> rfl
    have hval_eq : ds.rat.1 * den = num * ds.rat.2 := by
      rw [hrat_eq]
      have h := hcmp.2.1 htr_val.symm
      rw [← hnumden_eq] at h
      exact h
    have hr2_pos : 0 < ds.rat.2 := (decSeq_rat_pos hwf (by rw [hdig_eq]; exact htr_ne)).2
    have herr : num * (ds.rat.2 * 10 ^ (768 - ds.dp.toInt).toNat) <
        (ds.rat.1 * 10 ^ (768 - ds.dp.toInt).toNat + ds.rat.2) * den := by
      have hlhs : num * (ds.rat.2 * 10 ^ (768 - ds.dp.toInt).toNat) =
          ds.rat.1 * 10 ^ (768 - ds.dp.toInt).toNat * den := by
        rw [← Nat.mul_assoc, ← hval_eq, Nat.mul_right_comm]
      rw [hlhs, Nat.add_mul]
      have hpos : 0 < ds.rat.2 * den := Nat.mul_pos hr2_pos hden_pos
      omega
    refine ⟨{ wf := hwf, nonempty := by rw [hdig_eq]; exact htr_ne, dp_range := by omega,
              val_le := Nat.le_of_eq hval_eq, lt_ten_dp := hlt_ten,
              exact_of_not_trunc := fun _ => hval_eq, err_lt_ulp := herr },
            fun h => by rw [htrunc_eq] at h; exact Bool.noConfusion h, hdp_exact⟩

/-- Full characterization of `pureParseDecimalSeq lit.unsignedBytes` on any valid `DecFloatLit`:
    - `ds.WF` holds unconditionally;
    - `ds.digits = [] ↔ lit.sig = 0`;
    - when `lit.sig > 0`:
      - if `ds.dp.toInt < -324`, then `decToF64 false lit.sig lit.decExp = 0#64`;
      - if `ds.dp.toInt > 309`, then `decToF64 false lit.sig lit.decExp = f64PosInf`;
      - if `-324 ≤ ds.dp.toInt ≤ 309`, then `DecSeqApprox ds num den` and strictness on truncation
        hold for `(num, den) = (if lit.decExp ≥ 0 then (lit.sig * 10^lit.decExp.toNat, 1) else (lit.sig, 10^(-lit.decExp).toNat))`,
        with `ds.dp.toInt = (log10 lit.sig : Int) + 1 + lit.decExp`. -/
theorem pureParseDecimalSeq_decFloatLit {lit : DecFloatLit} (hV : lit.Valid) :
    let ds := pureParseDecimalSeq lit.unsignedBytes
    ds.WF ∧
    (ds.digits = [] ↔ lit.sig = 0) ∧
    (lit.sig > 0 →
      (ds.dp.toInt < -324 → decToF64 false lit.sig lit.decExp = 0#64) ∧
      (ds.dp.toInt > 309 → decToF64 false lit.sig lit.decExp = f64PosInf) ∧
      (-324 ≤ ds.dp.toInt → ds.dp.toInt ≤ 309 →
        let num := if lit.decExp ≥ 0 then lit.sig * 10 ^ lit.decExp.toNat else lit.sig
        let den := if lit.decExp ≥ 0 then 1 else 10 ^ (-lit.decExp).toNat
        DecSeqApprox ds num den ∧
        (ds.truncated = true → ds.rat.1 * den < num * ds.rat.2) ∧
        ds.dp.toInt = (log10 lit.sig : Int) + 1 + lit.decExp)) := by
  have hwf := pureParseDecimalSeq_wf lit.unsignedBytes
  let tailExp : List (BitVec 8) := match lit.exp with | none => [] | some e => e.bytes
  rcases parseDecimalSeq_mantissa_stage hV with
    ⟨zLead, allDigs, dpBase, hsplit, hall_nz, hall_lt10, hall_len, hfrac_le, hdpMant_toInt, hds_eq⟩
  have hsig_eq : lit.sig = decDigitsVal allDigs := by
    unfold DecFloatLit.sig
    rw [hsplit, decDigitsVal_replicate_zero_append]
  have hexpProps :
      -655360 < (parseDecSeqExp tailExp).toInt ∧ (parseDecSeqExp tailExp).toInt < 655360 ∧
      (lit.expVal.natAbs < 0x10000 → (parseDecSeqExp tailExp).toInt = lit.expVal) ∧
      (lit.expVal ≤ -65536 → (parseDecSeqExp tailExp).toInt ≤ -65536) ∧
      (65536 ≤ lit.expVal → 65536 ≤ (parseDecSeqExp tailExp).toInt) := by
    cases hexp : lit.exp with
    | none =>
      simp [tailExp, hexp, parseDecSeqExp_none, DecFloatLit.expVal]
    | some e =>
      have ⟨hene, helt, _⟩ := hV.exp_valid e hexp
      have hsp := parseDecSeqExp_some e hene helt
      dsimp only at hsp
      have htail : tailExp = e.bytes := by simp [tailExp, hexp]
      have hexpv : lit.expVal = if e.sign == .minus then -(decDigitsVal e.digits : Int) else (decDigitsVal e.digits : Int) := by
        simp [DecFloatLit.expVal, hexp]
      rw [htail, hexpv]
      refine ⟨hsp.1, hsp.2.1, ?_, ?_, ?_⟩
      · intro habs
        apply hsp.2.2.1
        cases hs : (e.sign == .minus) <;> simp [hs] at habs <;> omega
      · intro hle
        have hs : (e.sign == .minus) = true := by
          cases h : (e.sign == .minus)
          · simp [h] at hle; omega
          · rfl
        have hge : decDigitsVal e.digits ≥ 0x10000 := by simp [hs] at hle; omega
        have := hsp.2.2.2 hge
        simpa [hs] using this
      · intro hge
        have hs : (e.sign == .minus) = false := by
          cases h : (e.sign == .minus)
          · rfl
          · simp [h] at hge; omega
        have hge' : decDigitsVal e.digits ≥ 0x10000 := by simp [hs] at hge; omega
        have := hsp.2.2.2 hge'
        simpa [hs] using this
  dsimp only
  refine ⟨hwf, ?_, ?_⟩
  · rw [hds_eq, hsig_eq]
    cases allDigs with
    | nil => simp [decDigitsVal]
    | cons d0 tl =>
      have hd0 : d0 ≠ 0 := by
        rcases hall_nz with hnil | hnz
        · exact absurd hnil (List.cons_ne_nil _ _)
        · simpa using hnz
      have hsig_pos : 0 < decDigitsVal (d0 :: tl) :=
        Nat.lt_of_lt_of_le (Nat.pow_pos (by decide))
          (decDigitsVal_ge_pow10_of_head_nz (List.cons_ne_nil _ _) (by simpa using hd0))
      have htr := trimTrailingZeros_head (ds := tl) hd0
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      split
      · next hgt =>
        have hne_take : (trimTrailingZeros (d0 :: tl)).take 768 ≠ [] := by
          intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega
        exact ⟨fun h => absurd h hne_take, fun h => by omega⟩
      · exact ⟨fun h => absurd h htr.1, fun h => by omega⟩
  · intro hsig_pos
    have hall_ne : allDigs ≠ [] := by
      intro h; rw [h] at hsig_eq; simp [decDigitsVal] at hsig_eq; omega
    have hall_head : allDigs.getD 0 0 ≠ 0 := by
      rcases hall_nz with hnil | hnz
      · exact absurd hnil hall_ne
      · exact hnz
    have hlog_eq : log10 lit.sig + 1 = allDigs.length := by
      rw [hsig_eq]
      exact log10_eq_length_sub_one hall_ne hall_lt10 hall_head
    have hdpM := hdpMant_toInt hall_ne
    have hdp_add_toInt :
        ((dpBase + BitVec.ofNat 32 allDigs.length) + parseDecSeqExp tailExp).toInt =
        ((allDigs.length : Int) - (lit.fracLen : Int)) + (parseDecSeqExp tailExp).toInt := by
      have ha_eq : dpBase + BitVec.ofNat 32 allDigs.length =
          BitVec.ofInt 32 ((allDigs.length : Int) - (lit.fracLen : Int)) := by
        rw [← hdpM, BitVec.ofInt_toInt]
      have hb_eq : parseDecSeqExp tailExp = BitVec.ofInt 32 (parseDecSeqExp tailExp).toInt := by
        rw [BitVec.ofInt_toInt]
      rw [ha_eq]
      conv => lhs; rw [hb_eq]
      exact bv32_toInt_add_small _ _ (by omega) (by omega)
    have hdp_ds : (pureParseDecimalSeq lit.unsignedBytes).dp.toInt =
        ((allDigs.length : Int) - (lit.fracLen : Int)) + (parseDecSeqExp tailExp).toInt := by
      rw [hds_eq]
      have hemp : allDigs.isEmpty = false := by cases allDigs with | nil => exact absurd rfl hall_ne | cons _ _ => rfl
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      split <;> exact hdp_add_toInt
    have hsat_bounds : 0x10000 ≤ lit.expVal.natAbs →
        allDigs.length ≤ 60000 ∧ lit.fracLen ≤ 60000 := by
      intro habs
      cases hexp : lit.exp with
      | none => simp [DecFloatLit.expVal, hexp] at habs
      | some e =>
        have ⟨_, _, hsatLen⟩ := hV.exp_valid e hexp
        have hge : 0x10000 ≤ decDigitsVal e.digits := by
          simp only [DecFloatLit.expVal, hexp] at habs
          cases hs : (e.sign == .minus) <;> simp [hs] at habs <;> omega
        have hlen60 := hsatLen hge
        have hsp_len := congrArg List.length hsplit
        rw [List.length_append, List.length_append, List.length_replicate] at hsp_len
        unfold DecFloatLit.fracLen
        omega
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      rw [hdp_ds] at hlt
      have happrox : (log10 lit.sig : Int) + lit.decExp ≤ -326 := by
        unfold DecFloatLit.decExp
        by_cases habs : lit.expVal.natAbs < 0x10000
        · rw [hexpProps.2.2.1 habs] at hlt; omega
        · have ⟨ha60, hf60⟩ := hsat_bounds (by omega)
          by_cases hneg : lit.expVal ≤ -65536
          · omega
          · have hge : 65536 ≤ lit.expVal := by omega
            have := hexpProps.2.2.2.2 hge
            omega
      unfold decToF64
      have hm0 : (lit.sig == 0) = false := beq_false_of_ne (by omega)
      have hnot_hi : ¬((log10 lit.sig : Int) + lit.decExp ≥ 310) := by omega
      simp [hm0, hnot_hi, happrox]
      rfl
    · intro hgt
      rw [hdp_ds] at hgt
      have happrox : (log10 lit.sig : Int) + lit.decExp ≥ 309 := by
        unfold DecFloatLit.decExp
        by_cases habs : lit.expVal.natAbs < 0x10000
        · rw [hexpProps.2.2.1 habs] at hgt; omega
        · have ⟨ha60, hf60⟩ := hsat_bounds (by omega)
          by_cases hpos : 65536 ≤ lit.expVal
          · omega
          · have hle : lit.expVal ≤ -65536 := by omega
            have := hexpProps.2.2.2.1 hle
            omega
      rw [decToF64_eq_ratToF64 false hsig_pos lit.decExp]
      have h10_309 : 2 ^ 1024 < 10 ^ 309 := two_pow_1024_lt_ten_pow_309
      have hl1 := ten_pow_log10_le hsig_pos
      by_cases he : lit.decExp ≥ 0
      · simp only [he, ↓reduceIte]
        apply ratToF64_eq_posInf_of_ge_pow1024 (Nat.mul_pos hsig_pos (Nat.pow_pos (by decide))) (by decide)
        have h309 : 309 ≤ log10 lit.sig + lit.decExp.toNat := by omega
        have h2 : 10 ^ 309 ≤ 10 ^ (log10 lit.sig + lit.decExp.toNat) :=
          Nat.pow_le_pow_right (n := 10) (i := 309) (by decide) h309
        rw [Nat.pow_add] at h2
        have h3 : 10 ^ log10 lit.sig * 10 ^ lit.decExp.toNat ≤ lit.sig * 10 ^ lit.decExp.toNat :=
          Nat.mul_le_mul_right _ hl1
        have : 2 ^ 1024 ≤ lit.sig * 10 ^ lit.decExp.toNat :=
          Nat.le_trans (Nat.le_of_lt h10_309) (Nat.le_trans h2 h3)
        simpa only [Nat.one_mul] using this
      · simp only [he, ↓reduceIte]
        apply ratToF64_eq_posInf_of_ge_pow1024 hsig_pos (Nat.pow_pos (by decide))
        have h309 : (-lit.decExp).toNat + 309 ≤ log10 lit.sig := by omega
        have h2 : 10 ^ ((-lit.decExp).toNat + 309) ≤ 10 ^ log10 lit.sig :=
          Nat.pow_le_pow_right (by decide : 0 < 10) h309
        rw [Nat.pow_add] at h2
        have h3 : 10 ^ (-lit.decExp).toNat * 2 ^ 1024 ≤ 10 ^ (-lit.decExp).toNat * 10 ^ 309 :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt h10_309)
        exact Nat.le_trans h3 (Nat.le_trans h2 hl1)
    · intro hlo hhi
      have habs : lit.expVal.natAbs < 0x10000 := by
        rcases Nat.lt_or_ge lit.expVal.natAbs 0x10000 with h | h
        · exact h
        · have ⟨ha60, hf60⟩ := hsat_bounds (by omega)
          by_cases hneg : lit.expVal ≤ -65536
          · have := hexpProps.2.2.2.1 hneg; omega
          · have hge : 65536 ≤ lit.expVal := by omega
            have := hexpProps.2.2.2.2 hge; omega
      have hexp_eq : (parseDecSeqExp tailExp).toInt = lit.expVal := hexpProps.2.2.1 habs
      have hdp_exact : (pureParseDecimalSeq lit.unsignedBytes).dp.toInt =
          (log10 lit.sig : Int) + 1 + lit.decExp := by
        rw [hdp_ds, hexp_eq]; unfold DecFloatLit.decExp; omega
      have hdig_trunc :
          let trimmed := trimTrailingZeros allDigs
          if trimmed.length > 768 then
            (pureParseDecimalSeq lit.unsignedBytes).digits = trimmed.take 768 ∧
            (pureParseDecimalSeq lit.unsignedBytes).truncated = true
          else
            (pureParseDecimalSeq lit.unsignedBytes).digits = trimmed ∧
            (pureParseDecimalSeq lit.unsignedBytes).truncated = false := by
        have hemp : allDigs.isEmpty = false := by
          cases allDigs with | nil => exact absurd rfl hall_ne | cons _ _ => rfl
        rw [hds_eq]
        dsimp only
        by_cases hgt : (trimTrailingZeros allDigs).length > 768
        · simp [hemp, hgt]
        · simp [hemp, hgt]
      exact parseDecimalSeq_mid_approx hwf hall_ne hall_head hall_lt10 hsig_eq hlog_eq hlo hhi hdp_exact hdig_trunc

/-! ## 4. Exact Half-Integer Rounding Soundness (`pureDecimalRound_spec`) -/

private theorem range_foldl_digits (ds : List Nat) (n : Nat) :
    (List.range n).foldl (fun acc i => acc * 10 + ds.getD i 0) 0 =
      decDigitsVal (ds.take n) * 10 ^ (n - ds.length) := by
  induction n with
  | zero => simp [decDigitsVal]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    by_cases hlt : n < ds.length
    · have hsub1 : n - ds.length = 0 := by omega
      have hsub2 : n + 1 - ds.length = 0 := by omega
      rw [hsub1, hsub2, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
      have hget : ds.getD n 0 = ds[n]'hlt := by
        simp [List.getD_eq_getElem?_getD, hlt]
      rw [hget, List.take_succ_eq_append_getElem hlt, decDigitsVal_append, decDigitsVal_cons]
      simp [decDigitsVal]
    · have hge : ds.length ≤ n := by omega
      have hget : ds.getD n 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [hget, Nat.add_zero, List.take_of_length_le hge, List.take_of_length_le (by omega)]
      rw [show n + 1 - ds.length = (n - ds.length) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]

private theorem decSeq_rat_lt_pow10 {ds : PureDecSeq} (hwf : ds.WF) :
    if ds.dp.toInt ≥ 0 then ds.rat.1 < ds.rat.2 * 10 ^ ds.dp.toInt.toNat
    else ds.rat.1 * 10 ^ (-ds.dp.toInt).toNat < ds.rat.2 := by
  have hlt := decDigitsVal_lt_pow10 hwf.lt10
  unfold PureDecSeq.rat
  dsimp only
  by_cases he : ds.dp.toInt - (ds.digits.length : Int) ≥ 0
  · have h0 : ds.dp.toInt ≥ 0 := by omega
    simp only [he, h0, ↓reduceIte, Nat.one_mul]
    have hpow : 10 ^ ds.dp.toInt.toNat =
        10 ^ ds.digits.length * 10 ^ (ds.dp.toInt - (ds.digits.length : Int)).toNat := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
  · simp only [he, ↓reduceIte]
    by_cases h0 : ds.dp.toInt ≥ 0
    · simp only [h0, ↓reduceIte]
      rw [← Nat.pow_add]
      have hexp : (-(ds.dp.toInt - (ds.digits.length : Int))).toNat + ds.dp.toInt.toNat =
          ds.digits.length := by omega
      rw [hexp]; exact hlt
    · simp only [h0, ↓reduceIte]
      have hpow : 10 ^ (-(ds.dp.toInt - (ds.digits.length : Int))).toNat =
          10 ^ ds.digits.length * 10 ^ (-ds.dp.toInt).toNat := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))

private theorem decSeq_rat_ge_pow10_pred {ds : PureDecSeq} (hwf : ds.WF) (hne : ds.digits ≠ []) :
    if ds.dp.toInt - 1 ≥ 0 then ds.rat.2 * 10 ^ (ds.dp.toInt - 1).toNat ≤ ds.rat.1
    else ds.rat.2 ≤ ds.rat.1 * 10 ^ (1 - ds.dp.toInt).toNat := by
  have hge := decDigitsVal_ge_pow10_of_head_nz hne (hwf.head_nz hne)
  have hlen_pos : 1 ≤ ds.digits.length := by
    cases h : ds.digits with | nil => exact absurd h hne | cons _ _ => simp
  unfold PureDecSeq.rat
  dsimp only
  by_cases he : ds.dp.toInt - (ds.digits.length : Int) ≥ 0
  · have hdp1 : ds.dp.toInt - 1 ≥ 0 := by omega
    simp only [he, hdp1, ↓reduceIte, Nat.one_mul]
    have hexp : (ds.dp.toInt - 1).toNat =
        (ds.digits.length - 1) + (ds.dp.toInt - (ds.digits.length : Int)).toNat := by omega
    rw [hexp, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hge
  · simp only [he, ↓reduceIte]
    by_cases hdp1 : ds.dp.toInt - 1 ≥ 0
    · simp only [hdp1, ↓reduceIte]
      rw [← Nat.pow_add]
      have hexp : (-(ds.dp.toInt - (ds.digits.length : Int))).toNat + (ds.dp.toInt - 1).toNat =
          ds.digits.length - 1 := by omega
      rw [hexp]; exact hge
    · simp only [hdp1, ↓reduceIte]
      have hexp : (-(ds.dp.toInt - (ds.digits.length : Int))).toNat =
          (ds.digits.length - 1) + (1 - ds.dp.toInt).toNat := by omega
      rw [hexp, Nat.pow_add]
      exact Nat.mul_le_mul_right _ hge

private theorem decSeq_rat_lt_head_succ {ds : PureDecSeq} (hwf : ds.WF) (hne : ds.digits ≠ []) :
    let d0 := ds.digits.getD 0 0
    if ds.dp.toInt - 1 ≥ 0 then ds.rat.1 < ds.rat.2 * ((d0 + 1) * 10 ^ (ds.dp.toInt - 1).toNat)
    else ds.rat.1 * 10 ^ (1 - ds.dp.toInt).toNat < ds.rat.2 * (d0 + 1) := by
  cases hdigs : ds.digits with
  | nil => exact absurd hdigs hne
  | cons d0 tl =>
    have hlt_tl : decDigitsVal tl < 10 ^ tl.length :=
      decDigitsVal_lt_pow10 (fun x hx => hwf.lt10 x (by rw [hdigs]; exact List.mem_cons_of_mem _ hx))
    have hlt_all : decDigitsVal (d0 :: tl) < (d0 + 1) * 10 ^ tl.length := by
      rw [decDigitsVal_cons, Nat.add_mul, Nat.one_mul]; omega
    dsimp only
    have hd0_eq : (d0 :: tl).getD 0 0 = d0 := rfl
    rw [hd0_eq]
    unfold PureDecSeq.rat
    simp only [hdigs, List.length_cons]
    by_cases he : ds.dp.toInt - ((tl.length + 1 : Nat) : Int) ≥ 0
    · have hdp1 : ds.dp.toInt - 1 ≥ 0 := by omega
      simp only [he, hdp1, ↓reduceIte, Nat.one_mul]
      have hexp : (ds.dp.toInt - 1).toNat =
          tl.length + (ds.dp.toInt - ((tl.length + 1 : Nat) : Int)).toNat := by omega
      rw [hexp, Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hlt_all (Nat.pow_pos (by decide))
    · simp only [he, ↓reduceIte]
      by_cases hdp1 : ds.dp.toInt - 1 ≥ 0
      · simp only [hdp1, ↓reduceIte]
        have hmul : 10 ^ (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat *
            ((d0 + 1) * 10 ^ (ds.dp.toInt - 1).toNat) = (d0 + 1) * 10 ^ tl.length := by
          have hexp : (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat +
              (ds.dp.toInt - 1).toNat = tl.length := by omega
          calc 10 ^ (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat *
                  ((d0 + 1) * 10 ^ (ds.dp.toInt - 1).toNat)
              = (d0 + 1) * (10 ^ (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat *
                  10 ^ (ds.dp.toInt - 1).toNat) := by ac_rfl
            _ = (d0 + 1) * 10 ^ tl.length := by rw [← Nat.pow_add, hexp]
        rw [hmul]; exact hlt_all
      · simp only [hdp1, ↓reduceIte]
        have hexp : (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat =
            tl.length + (1 - ds.dp.toInt).toNat := by omega
        rw [hexp, Nat.pow_add]
        have h1 : decDigitsVal (d0 :: tl) * 10 ^ (1 - ds.dp.toInt).toNat <
            (d0 + 1) * 10 ^ tl.length * 10 ^ (1 - ds.dp.toInt).toNat :=
          Nat.mul_lt_mul_of_pos_right hlt_all (Nat.pow_pos (by decide))
        have hrhs : 10 ^ tl.length * 10 ^ (1 - ds.dp.toInt).toNat * (d0 + 1) =
            (d0 + 1) * 10 ^ tl.length * 10 ^ (1 - ds.dp.toInt).toNat := by ac_rfl
        rw [hrhs]; exact h1

private theorem decSeq_rat_ge_head {ds : PureDecSeq} (hne : ds.digits ≠ []) :
    let d0 := ds.digits.getD 0 0
    if ds.dp.toInt - 1 ≥ 0 then ds.rat.2 * (d0 * 10 ^ (ds.dp.toInt - 1).toNat) ≤ ds.rat.1
    else ds.rat.2 * d0 ≤ ds.rat.1 * 10 ^ (1 - ds.dp.toInt).toNat := by
  cases hdigs : ds.digits with
  | nil => exact absurd hdigs hne
  | cons d0 tl =>
    have hge_all : d0 * 10 ^ tl.length ≤ decDigitsVal (d0 :: tl) := by
      rw [decDigitsVal_cons]; omega
    dsimp only
    have hd0_eq : (d0 :: tl).getD 0 0 = d0 := rfl
    rw [hd0_eq]
    unfold PureDecSeq.rat
    simp only [hdigs, List.length_cons]
    by_cases he : ds.dp.toInt - ((tl.length + 1 : Nat) : Int) ≥ 0
    · have hdp1 : ds.dp.toInt - 1 ≥ 0 := by omega
      simp only [he, hdp1, ↓reduceIte, Nat.one_mul]
      have hexp : (ds.dp.toInt - 1).toNat =
          tl.length + (ds.dp.toInt - ((tl.length + 1 : Nat) : Int)).toNat := by omega
      rw [hexp, Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hge_all
    · simp only [he, ↓reduceIte]
      by_cases hdp1 : ds.dp.toInt - 1 ≥ 0
      · simp only [hdp1, ↓reduceIte]
        have hmul : 10 ^ (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat *
            (d0 * 10 ^ (ds.dp.toInt - 1).toNat) = d0 * 10 ^ tl.length := by
          have hexp : (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat +
              (ds.dp.toInt - 1).toNat = tl.length := by omega
          calc 10 ^ (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat *
                  (d0 * 10 ^ (ds.dp.toInt - 1).toNat)
              = d0 * (10 ^ (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat *
                  10 ^ (ds.dp.toInt - 1).toNat) := by ac_rfl
            _ = d0 * 10 ^ tl.length := by rw [← Nat.pow_add, hexp]
        rw [hmul]; exact hge_all
      · simp only [hdp1, ↓reduceIte]
        have hexp : (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat =
            tl.length + (1 - ds.dp.toInt).toNat := by omega
        rw [hexp, Nat.pow_add]
        have h1 : d0 * 10 ^ tl.length * 10 ^ (1 - ds.dp.toInt).toNat ≤
            decDigitsVal (d0 :: tl) * 10 ^ (1 - ds.dp.toInt).toNat :=
          Nat.mul_le_mul_right _ hge_all
        have hlhs : 10 ^ tl.length * 10 ^ (1 - ds.dp.toInt).toNat * d0 =
            d0 * 10 ^ tl.length * 10 ^ (1 - ds.dp.toInt).toNat := by ac_rfl
        rw [hlhs]; exact h1

private theorem decDigitsVal_nil : decDigitsVal [] = 0 := rfl

private theorem isRneQuot_of_lt_half {num den q : Nat}
    (hlo : q * den ≤ num) (hhi : 2 * num < (2 * q + 1) * den) :
    IsRneQuot num den q := by
  unfold IsRneQuot
  by_cases hq0 : q = 0
  · subst hq0; simp only [↓reduceIte]; rw [Nat.mul_zero, Nat.zero_add, Nat.one_mul] at hhi; omega
  · simp only [hq0, ↓reduceIte]
    have hpred : (2 * q - 1) * den + den = 2 * (q * den) := by
      have h1 : (2 * q - 1) * den + 1 * den = (2 * q - 1 + 1) * den := (Nat.add_mul (2 * q - 1) 1 den).symm
      rw [Nat.one_mul, show 2 * q - 1 + 1 = 2 * q by omega, Nat.mul_assoc] at h1
      exact h1
    have hpos : den > 0 := by
      cases den with | zero => simp at hhi | succ _ => omega
    by_cases hev : q % 2 = 0
    · simp only [hev, ↓reduceIte]; exact ⟨by omega, by omega⟩
    · simp only [hev, ↓reduceIte]; exact ⟨by omega, hhi⟩

private theorem isRneQuot_of_gt_half {num den q : Nat}
    (hlo : (2 * q + 1) * den < 2 * num) (hhi : num < (q + 1) * den) :
    IsRneQuot num den (q + 1) := by
  unfold IsRneQuot
  have hne : q + 1 ≠ 0 := Nat.succ_ne_zero q
  simp only [hne, ↓reduceIte]
  have hlo' : (2 * (q + 1) - 1) * den = (2 * q + 1) * den := by congr 1
  have hhi' : (2 * (q + 1) + 1) * den = 2 * ((q + 1) * den) + den := by
    rw [Nat.add_mul (2 * (q + 1)) 1, Nat.one_mul, Nat.mul_assoc]
  rw [hlo']
  by_cases hev : (q + 1) % 2 = 0
  · simp only [hev, ↓reduceIte]; exact ⟨by omega, by omega⟩
  · simp only [hev, ↓reduceIte]; exact ⟨hlo, by omega⟩

private theorem isRneQuot_of_eq_half_even {num den q : Nat}
    (heq : 2 * num = (2 * q + 1) * den) (heven : q % 2 = 0) :
    IsRneQuot num den q := by
  unfold IsRneQuot
  by_cases hq0 : q = 0
  · subst hq0; simp only [↓reduceIte]; rw [Nat.mul_zero, Nat.zero_add, Nat.one_mul] at heq; omega
  · simp only [hq0, ↓reduceIte, heven]
    have h1 : (2 * q - 1) * den + 2 * den = (2 * q + 1) * den := by
      rw [← Nat.add_mul]; congr 1; omega
    exact ⟨by omega, by omega⟩

private theorem isRneQuot_of_eq_half_odd {num den q : Nat}
    (heq : 2 * num = (2 * q + 1) * den) (hodd : q % 2 = 1) :
    IsRneQuot num den (q + 1) := by
  unfold IsRneQuot
  have hne : q + 1 ≠ 0 := Nat.succ_ne_zero q
  have heven : (q + 1) % 2 = 0 := by omega
  simp only [hne, ↓reduceIte, heven]
  have hlo' : (2 * (q + 1) - 1) * den = (2 * q + 1) * den := by congr 1
  have hhi' : (2 * (q + 1) + 1) * den = (2 * q + 1) * den + 2 * den := by
    rw [← Nat.add_mul]; congr 1
  exact ⟨by omega, by omega⟩

/-- Exact rounding soundness of `pureDecimalRound`: whenever `ds` is `DecSeqFaithful` to `num / den`
    at half-integer resolution (`k = -1`) and `ds.dp.toInt ≤ 18`, `pureDecimalRound ds` produces
    the exact IEEE-754 RNE integer `rneQuot num den ≤ 10^18`. -/
private theorem pureDecimalRound_frac_lt5 {ds : PureDecSeq} {num den dp intVal d sfxLen : Nat}
    (hF : DecSeqFaithful ds num den (-1))
    (hdyad1 : ∀ a : Nat, a * den ≤ num * 2 → a * ds.rat.2 ≤ ds.rat.1 * 2)
    (hrat_eq : ds.rat = (decDigitsVal ds.digits, 10 ^ (sfxLen + 1)))
    (hval_split : decDigitsVal ds.digits = (intVal * 10 + d) * 10 ^ sfxLen + decDigitsVal (ds.digits.drop (dp + 1)))
    (hsfx_lt : decDigitsVal (ds.digits.drop (dp + 1)) < 10 ^ sfxLen)
    (hnum_lo : intVal * den ≤ num)
    (hd5_lt : d < 5) :
    rneQuot num den = intVal := by
  have hrat_lt_half : 2 * ds.rat.1 < (2 * intVal + 1) * ds.rat.2 := by
    rw [hrat_eq]; dsimp only
    rw [hval_split, Nat.pow_succ']
    have h1 : 2 * ((intVal * 10 + d) * 10 ^ sfxLen + decDigitsVal (ds.digits.drop (dp + 1))) <
        2 * ((intVal * 10 + d + 1) * 10 ^ sfxLen) := by
      rw [Nat.add_mul (intVal * 10 + d) 1, Nat.one_mul]; omega
    have h2 : 2 * ((intVal * 10 + d + 1) * 10 ^ sfxLen) ≤
        (2 * intVal + 1) * (10 * 10 ^ sfxLen) := by
      rw [← Nat.mul_assoc 2, ← Nat.mul_assoc (2 * intVal + 1)]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hnum_lt_half : 2 * num < (2 * intVal + 1) * den := by
    apply Nat.lt_of_not_ge
    intro hge
    have h := hdyad1 (2 * intVal + 1) (by omega)
    omega
  exact rneQuot_eq_of_isRneQuot hF.den_pos (isRneQuot_of_lt_half hnum_lo hnum_lt_half)

private theorem pureDecimalRound_frac_gt5 {ds : PureDecSeq} {num den dp intVal d sfxLen : Nat}
    (hF : DecSeqFaithful ds num den (-1))
    (hrat_eq : ds.rat = (decDigitsVal ds.digits, 10 ^ (sfxLen + 1)))
    (hval_split : decDigitsVal ds.digits = (intVal * 10 + d) * 10 ^ sfxLen + decDigitsVal (ds.digits.drop (dp + 1)))
    (hnum_hi : num < (intVal + 1) * den)
    (hd5_gt : d > 5) :
    rneQuot num den = intVal + 1 := by
  have hp10_pos : 0 < 10 ^ sfxLen := Nat.pow_pos (by decide)
  have hrat_gt_half : (2 * intVal + 1) * ds.rat.2 < 2 * ds.rat.1 := by
    rw [hrat_eq]; dsimp only
    rw [hval_split, Nat.pow_succ', ← Nat.mul_assoc (2 * intVal + 1), Nat.mul_add, ← Nat.mul_assoc 2]
    have hlt : ((2 * intVal + 1) * 10) * 10 ^ sfxLen <
        (2 * (intVal * 10 + d)) * 10 ^ sfxLen :=
      Nat.mul_lt_mul_of_pos_right (by omega) hp10_pos
    omega
  have hnum_gt_half : (2 * intVal + 1) * den < 2 * num := by
    have h1 : (2 * intVal + 1) * den * ds.rat.2 < 2 * num * ds.rat.2 := by
      calc (2 * intVal + 1) * den * ds.rat.2
          = (2 * intVal + 1) * ds.rat.2 * den := Nat.mul_right_comm _ _ _
        _ < 2 * ds.rat.1 * den := Nat.mul_lt_mul_of_pos_right hrat_gt_half hF.den_pos
        _ = 2 * (ds.rat.1 * den) := Nat.mul_assoc _ _ _
        _ ≤ 2 * (num * ds.rat.2) := Nat.mul_le_mul_left 2 hF.val_le
        _ = 2 * num * ds.rat.2 := (Nat.mul_assoc _ _ _).symm
    exact Nat.lt_of_mul_lt_mul_right h1
  exact rneQuot_eq_of_isRneQuot hF.den_pos (isRneQuot_of_gt_half hnum_gt_half hnum_hi)

private theorem pureDecimalRound_frac_eq5_last {ds : PureDecSeq} {num den dp intVal : Nat}
    (hF : DecSeqFaithful ds num den (-1))
    (hrpos2 : 0 < ds.rat.2)
    (_hdp_lt : dp < ds.digits.length)
    (hlast : dp + 1 = ds.digits.length)
    (hint_pfx : intVal = decDigitsVal (ds.digits.take dp))
    (hrat_eq : ds.rat = (decDigitsVal ds.digits, 10 ^ ((ds.digits.drop (dp + 1)).length + 1)))
    (hval_split : decDigitsVal ds.digits =
      (intVal * 10 + 5) * 10 ^ (ds.digits.drop (dp + 1)).length + decDigitsVal (ds.digits.drop (dp + 1)))
    (hnum_hi : num < (intVal + 1) * den)
    (hint_succ_bound : intVal + 1 ≤ 10 ^ 18) :
    BitVec.ofNat 64 (if (ds.truncated || (decide (dp > 0) && ds.digits.getD (dp - 1) 0 % 2 == 1)) = true
      then intVal + 1 else intVal) = BitVec.ofNat 64 (rneQuot num den) ∧ rneQuot num den ≤ 10 ^ 18 := by
  have hsfx_nil : ds.digits.drop (dp + 1) = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_drop]; omega)
  have hrat_half : 2 * ds.rat.1 = (2 * intVal + 1) * ds.rat.2 := by
    rw [hrat_eq]; dsimp only
    rw [hval_split, hsfx_nil, decDigitsVal_nil]
    simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, Nat.pow_one]
    omega
  have hparity : (dp > 0 && ds.digits.getD (dp - 1) 0 % 2 == 1) = decide (intVal % 2 = 1) := by
    by_cases hdp0 : dp = 0
    · have hi0 : intVal = 0 := by rw [hint_pfx]; simp [hdp0, decDigitsVal_nil]
      simp [hdp0, hi0]
    · have hdp_pos : 0 < dp := by omega
      have hdp1_lt : dp - 1 < ds.digits.length := by omega
      have hpfx_split : ds.digits.take dp = ds.digits.take (dp - 1) ++ [ds.digits[dp - 1]'hdp1_lt] := by
        have h := List.take_succ_eq_append_getElem hdp1_lt
        rw [show dp - 1 + 1 = dp by omega] at h
        exact h
      have hint_mod : intVal % 2 = (ds.digits.getD (dp - 1) 0) % 2 := by
        rw [hint_pfx, hpfx_split, decDigitsVal_append, decDigitsVal_cons, decDigitsVal_nil]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_one,
          Nat.pow_zero, Nat.mul_one, Nat.add_zero, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hdp1_lt, Option.getD_some]
        omega
      rw [hint_mod]
      simp only [decide_eq_true hdp_pos, Bool.true_and]
      by_cases hodd : ds.digits.getD (dp - 1) 0 % 2 = 1
      · rw [decide_eq_true hodd, beq_iff_eq.mpr hodd]
      · rw [decide_eq_false hodd, beq_false_of_ne hodd]
  rw [hparity]
  cases htr : ds.truncated with
  | true =>
    simp only [Bool.true_or, ↓reduceIte]
    have hnum_gt_half : (2 * intVal + 1) * den < 2 * num := by
      have h1 : (2 * intVal + 1) * den * ds.rat.2 < 2 * num * ds.rat.2 := by
        calc (2 * intVal + 1) * den * ds.rat.2
            = (2 * intVal + 1) * ds.rat.2 * den := Nat.mul_right_comm _ _ _
          _ = 2 * ds.rat.1 * den := by rw [← hrat_half]
          _ = 2 * (ds.rat.1 * den) := Nat.mul_assoc _ _ _
          _ < 2 * (num * ds.rat.2) := Nat.mul_lt_mul_of_pos_left (hF.strict_of_trunc htr) (by decide)
          _ = 2 * num * ds.rat.2 := (Nat.mul_assoc _ _ _).symm
      exact Nat.lt_of_mul_lt_mul_right h1
    have hq : rneQuot num den = intVal + 1 :=
      rneQuot_eq_of_isRneQuot hF.den_pos (isRneQuot_of_gt_half hnum_gt_half hnum_hi)
    rw [hq]; exact ⟨rfl, hint_succ_bound⟩
  | false =>
    simp only [Bool.false_or]
    have hnum_eq_half : 2 * num = (2 * intVal + 1) * den := by
      have h1 : 2 * num * ds.rat.2 = (2 * intVal + 1) * den * ds.rat.2 := by
        calc 2 * num * ds.rat.2
            = 2 * (num * ds.rat.2) := Nat.mul_assoc _ _ _
          _ = 2 * (ds.rat.1 * den) := by rw [← hF.exact_of_not_trunc htr]
          _ = 2 * ds.rat.1 * den := (Nat.mul_assoc _ _ _).symm
          _ = (2 * intVal + 1) * ds.rat.2 * den := by rw [hrat_half]
          _ = (2 * intVal + 1) * den * ds.rat.2 := Nat.mul_right_comm _ _ _
      exact Nat.eq_of_mul_eq_mul_right hrpos2 h1
    by_cases hodd : intVal % 2 = 1
    · simp only [hodd, decide_true, ↓reduceIte]
      have hq : rneQuot num den = intVal + 1 :=
        rneQuot_eq_of_isRneQuot hF.den_pos (isRneQuot_of_eq_half_odd hnum_eq_half hodd)
      rw [hq]; exact ⟨rfl, hint_succ_bound⟩
    · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hq : rneQuot num den = intVal :=
        rneQuot_eq_of_isRneQuot hF.den_pos (isRneQuot_of_eq_half_even hnum_eq_half (by omega))
      rw [hq]; exact ⟨rfl, by omega⟩

private theorem pureDecimalRound_frac_eq5_more {ds : PureDecSeq} {num den dp intVal : Nat}
    (hF : DecSeqFaithful ds num den (-1))
    (hdp_lt : dp < ds.digits.length)
    (hlast : dp + 1 ≠ ds.digits.length)
    (hrat_eq : ds.rat = (decDigitsVal ds.digits, 10 ^ ((ds.digits.drop (dp + 1)).length + 1)))
    (hval_split : decDigitsVal ds.digits =
      (intVal * 10 + 5) * 10 ^ (ds.digits.drop (dp + 1)).length + decDigitsVal (ds.digits.drop (dp + 1)))
    (hnum_hi : num < (intVal + 1) * den) :
    rneQuot num den = intVal + 1 := by
  let sfx := ds.digits.drop (dp + 1)
  change ds.rat = (decDigitsVal ds.digits, 10 ^ (sfx.length + 1)) at hrat_eq
  change decDigitsVal ds.digits = (intVal * 10 + 5) * 10 ^ sfx.length + decDigitsVal sfx at hval_split
  have hsfx_len : sfx.length = ds.digits.length - (dp + 1) := List.length_drop
  have h10_eq : (2 * intVal + 1) * (10 * 10 ^ sfx.length) =
      2 * ((intVal * 10 + 5) * 10 ^ sfx.length) := by
    rw [← Nat.mul_assoc (2 * intVal + 1), ← Nat.mul_assoc 2,
        show (2 * intVal + 1) * 10 = 2 * (intVal * 10 + 5) by omega]
  have hnum_gt_half : (2 * intVal + 1) * den < 2 * num := by
    cases htr : ds.truncated with
    | true =>
      have hrat_ge_half : (2 * intVal + 1) * ds.rat.2 ≤ 2 * ds.rat.1 := by
        rw [hrat_eq]; dsimp only
        rw [hval_split, Nat.pow_succ', h10_eq, Nat.mul_add]; omega
      have h1 : (2 * intVal + 1) * den * ds.rat.2 < 2 * num * ds.rat.2 := by
        calc (2 * intVal + 1) * den * ds.rat.2
            = (2 * intVal + 1) * ds.rat.2 * den := Nat.mul_right_comm _ _ _
          _ ≤ 2 * ds.rat.1 * den := Nat.mul_le_mul_right _ hrat_ge_half
          _ = 2 * (ds.rat.1 * den) := Nat.mul_assoc _ _ _
          _ < 2 * (num * ds.rat.2) := Nat.mul_lt_mul_of_pos_left (hF.strict_of_trunc htr) (by decide)
          _ = 2 * num * ds.rat.2 := (Nat.mul_assoc _ _ _).symm
      exact Nat.lt_of_mul_lt_mul_right h1
    | false =>
      have hlast_nz := hF.wf.last_nz htr hF.nonempty
      have hsfx_pos : 0 < decDigitsVal sfx := by
        have hlast_idx : ds.digits.length - 1 < ds.digits.length := by omega
        have hlast_in_sfx : sfx.length - 1 < sfx.length := by omega
        have hget_last : ds.digits.getD (ds.digits.length - 1) 0 =
            sfx[sfx.length - 1]'hlast_in_sfx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_idx, Option.getD_some]
          simp only [sfx, List.getElem_drop]
          congr 1; rw [List.length_drop]; omega
        have hsfx_last_nz : sfx[sfx.length - 1]'hlast_in_sfx ≠ 0 := by
          rw [← hget_last]; exact hlast_nz
        have hsfx_split : sfx = sfx.take (sfx.length - 1) ++ [sfx[sfx.length - 1]'hlast_in_sfx] := by
          have h := List.take_succ_eq_append_getElem hlast_in_sfx
          rw [show sfx.length - 1 + 1 = sfx.length by omega, List.take_length] at h
          exact h
        conv => rhs; rw [hsfx_split]
        rw [decDigitsVal_append, decDigitsVal_cons, decDigitsVal_nil]
        simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
        omega
      have hrat_gt_half : (2 * intVal + 1) * ds.rat.2 < 2 * ds.rat.1 := by
        rw [hrat_eq]; dsimp only
        rw [hval_split, Nat.pow_succ', h10_eq, Nat.mul_add]; omega
      have h1 : (2 * intVal + 1) * den * ds.rat.2 < 2 * num * ds.rat.2 := by
        calc (2 * intVal + 1) * den * ds.rat.2
            = (2 * intVal + 1) * ds.rat.2 * den := Nat.mul_right_comm _ _ _
          _ < 2 * ds.rat.1 * den := Nat.mul_lt_mul_of_pos_right hrat_gt_half hF.den_pos
          _ = 2 * (ds.rat.1 * den) := Nat.mul_assoc _ _ _
          _ ≤ 2 * (num * ds.rat.2) := Nat.mul_le_mul_left 2 hF.val_le
          _ = 2 * num * ds.rat.2 := (Nat.mul_assoc _ _ _).symm
      exact Nat.lt_of_mul_lt_mul_right h1
  exact rneQuot_eq_of_isRneQuot hF.den_pos (isRneQuot_of_gt_half hnum_gt_half hnum_hi)

/-- Round-to-nearest-even soundness of `pureDecimalRound` for any `ds` faithful to `num / den` at
    `k = -1` (so half-integers `a / 2` are exactly separated) with `ds.dp.toInt ≤ 18`. -/
theorem pureDecimalRound_spec {ds : PureDecSeq} {num den : Nat}
    (hF : DecSeqFaithful ds num den (-1))
    (hdp_hi : ds.dp.toInt ≤ 18) :
    pureDecimalRound ds = BitVec.ofNat 64 (rneQuot num den) ∧ rneQuot num den ≤ 10 ^ 18 := by
  have hne := hF.nonempty
  have hemp : ds.digits.isEmpty = false := by
    cases h : ds.digits with | nil => exact absurd h hne | cons _ _ => rfl
  have hrpos := decSeq_rat_pos hF.wf hne
  have hdyad1 : ∀ a : Nat, a * den ≤ num * 2 → a * ds.rat.2 ≤ ds.rat.1 * 2 := by
    intro a ha
    have h := hF.dyadic_le a
    simp only [show ¬((-1 : Int) ≥ 0) by decide, ↓reduceIte,
      show (-(-1 : Int)).toNat = 1 by decide, Nat.pow_one] at h
    exact h ha
  unfold pureDecimalRound
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  by_cases hneg : ds.dp.toInt < 0
  · have hmsb : ds.dp.msb = true := by
      rw [BitVec.msb_eq_toInt (x := ds.dp)]; exact decide_eq_true hneg
    simp only [hmsb, ↓reduceIte]
    have hlt_ten := decSeq_rat_lt_pow10 hF.wf
    simp only [show ¬(ds.dp.toInt ≥ 0) by omega, ↓reduceIte] at hlt_ten
    have h10_ge : 10 ≤ 10 ^ (-ds.dp.toInt).toNat := by
      have hpos : 1 ≤ (-ds.dp.toInt).toNat := by omega
      calc 10 = 10 ^ 1 := by decide
        _ ≤ 10 ^ (-ds.dp.toInt).toNat := Nat.pow_le_pow_right (by decide) hpos
    have hrat_lt_half : ds.rat.1 * 2 < ds.rat.2 := by
      have h1 : ds.rat.1 * 10 ≤ ds.rat.1 * 10 ^ (-ds.dp.toInt).toNat :=
        Nat.mul_le_mul_left _ h10_ge
      omega
    have hnum_lt : 2 * num < den := by
      apply Nat.lt_of_not_ge
      intro hge
      have := hdyad1 1 (by omega)
      omega
    have hq0 : rneQuot num den = 0 :=
      rneQuot_eq_of_isRneQuot hF.den_pos (by unfold IsRneQuot; simp; omega)
    rw [hq0]; exact ⟨rfl, Nat.zero_le _⟩
  · have hmsb : ds.dp.msb = false := by
      rw [BitVec.msb_eq_toInt (x := ds.dp)]; exact decide_eq_false (by omega)
    have hdp_toNat : (ds.dp.toNat : Int) = ds.dp.toInt :=
      (BitVec.toInt_eq_toNat_of_msb hmsb).symm
    have hdp_le18 : ds.dp.toNat ≤ 18 := by omega
    have hnot_gt18 : ¬(ds.dp.toNat > 18) := by omega
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, hnot_gt18]
    let dp : Nat := ds.dp.toNat
    let intVal : Nat := (List.range dp).foldl (fun acc i => acc * 10 + ds.digits.getD i 0) 0
    change (if ds.digits.length ≤ dp then BitVec.ofNat 64 intVal
            else BitVec.ofNat 64 (if (if (dp + 1 == ds.digits.length && ds.digits.getD dp 0 == 5) = true
              then ds.truncated || (decide (dp > 0) && ds.digits.getD (dp - 1) 0 % 2 == 1)
              else decide (ds.digits.getD dp 0 > 4)) = true then intVal + 1 else intVal)) =
            BitVec.ofNat 64 (rneQuot num den) ∧ rneQuot num den ≤ 10 ^ 18
    have hintVal_eq : intVal = decDigitsVal (ds.digits.take dp) * 10 ^ (dp - ds.digits.length) :=
      range_foldl_digits ds.digits dp
    by_cases hlen_le : ds.digits.length ≤ dp
    · simp only [hlen_le, ↓reduceIte]
      have hrat_eq : ds.rat = (intVal, 1) := by
        unfold PureDecSeq.rat
        have he : ds.dp.toInt - (ds.digits.length : Int) ≥ 0 := by omega
        simp only [he, ↓reduceIte]
        rw [hintVal_eq, List.take_of_length_le hlen_le,
            show (ds.dp.toInt - (ds.digits.length : Int)).toNat = dp - ds.digits.length by omega]
      have hint_ge : intVal * den ≤ num := by
        have h := hF.val_le; dsimp only at h; rw [hrat_eq] at h; simpa using h
      have hint_lt_half : 2 * num < (2 * intVal + 1) * den := by
        apply Nat.lt_of_not_ge
        intro hge
        have h := hdyad1 (2 * intVal + 1) (by omega)
        rw [hrat_eq] at h; simp at h; omega
      have hq : rneQuot num den = intVal :=
        rneQuot_eq_of_isRneQuot hF.den_pos (isRneQuot_of_lt_half hint_ge hint_lt_half)
      have hint_bound : intVal ≤ 10 ^ 18 := by
        rw [hintVal_eq, List.take_of_length_le hlen_le]
        have hlt := decDigitsVal_lt_pow10 hF.wf.lt10
        have h1 : decDigitsVal ds.digits * 10 ^ (dp - ds.digits.length) <
            10 ^ ds.digits.length * 10 ^ (dp - ds.digits.length) :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide))
        rw [← Nat.pow_add, show ds.digits.length + (dp - ds.digits.length) = dp by omega] at h1
        have h2 : 10 ^ dp ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) hdp_le18
        omega
      rw [hq]; exact ⟨rfl, hint_bound⟩
    · simp only [hlen_le, ↓reduceIte]
      have hdp_lt : dp < ds.digits.length := by omega
      let d : Nat := ds.digits.getD dp 0
      change BitVec.ofNat 64 (if (if (dp + 1 == ds.digits.length && d == 5) = true
        then ds.truncated || (decide (dp > 0) && ds.digits.getD (dp - 1) 0 % 2 == 1)
        else decide (d > 4)) = true then intVal + 1 else intVal) =
        BitVec.ofNat 64 (rneQuot num den) ∧ rneQuot num den ≤ 10 ^ 18
      have hd_eq : d = ds.digits[dp]'hdp_lt := by simp [d, List.getD_eq_getElem?_getD, hdp_lt]
      have hd_lt10 : d < 10 := by rw [hd_eq]; exact hF.wf.lt10 _ (List.getElem_mem _)
      let pfx := ds.digits.take dp
      let sfx := ds.digits.drop (dp + 1)
      have hpfx_len : pfx.length = dp := by rw [List.length_take]; omega
      have hsfx_len : sfx.length = ds.digits.length - (dp + 1) := List.length_drop
      have hint_pfx : intVal = decDigitsVal pfx := by
        rw [hintVal_eq, show dp - ds.digits.length = 0 by omega, Nat.pow_zero, Nat.mul_one]
      have hsplit : ds.digits = pfx ++ [d] ++ sfx := by
        have h1 : ds.digits = ds.digits.take (dp + 1) ++ ds.digits.drop (dp + 1) :=
          (List.take_append_drop (dp + 1) ds.digits).symm
        rw [List.take_succ_eq_append_getElem hdp_lt, ← hd_eq] at h1
        exact h1
      have hval_split : decDigitsVal ds.digits = (intVal * 10 + d) * 10 ^ sfx.length + decDigitsVal sfx := by
        conv => lhs; rw [hsplit]
        rw [decDigitsVal_append, decDigitsVal_append, decDigitsVal_cons, decDigitsVal_nil]
        simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, List.length_cons,
          Nat.zero_add, Nat.pow_one, Nat.add_zero, hint_pfx]
      have hsfx_lt : decDigitsVal sfx < 10 ^ sfx.length :=
        decDigitsVal_lt_pow10 (fun x hx => hF.wf.lt10 x (List.mem_of_mem_drop hx))
      have hrat_eq : ds.rat = (decDigitsVal ds.digits, 10 ^ (sfx.length + 1)) := by
        unfold PureDecSeq.rat
        have hne_ge : ¬(ds.dp.toInt - (ds.digits.length : Int) ≥ 0) := by omega
        simp only [hne_ge, ↓reduceIte]
        rw [show (-(ds.dp.toInt - (ds.digits.length : Int))).toNat = sfx.length + 1 by omega]
      have hrat_lo : intVal * ds.rat.2 ≤ ds.rat.1 := by
        rw [hrat_eq]; dsimp only
        rw [hval_split, Nat.pow_succ', Nat.add_mul, ← Nat.mul_assoc intVal 10]; omega
      have hrat_hi : ds.rat.1 < (intVal + 1) * ds.rat.2 := by
        rw [hrat_eq]; dsimp only
        rw [hval_split, Nat.pow_succ', ← Nat.mul_assoc (intVal + 1) 10]
        have h1 : (intVal * 10 + d) * 10 ^ sfx.length + decDigitsVal sfx <
            (intVal * 10 + d + 1) * 10 ^ sfx.length := by
          rw [Nat.add_mul (intVal * 10 + d) 1, Nat.one_mul]; omega
        have h2 : (intVal * 10 + d + 1) * 10 ^ sfx.length ≤ (intVal + 1) * 10 * 10 ^ sfx.length :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hnum_lo : intVal * den ≤ num := by
        have h1 : intVal * den * ds.rat.2 ≤ num * ds.rat.2 := by
          calc intVal * den * ds.rat.2 = intVal * ds.rat.2 * den := Nat.mul_right_comm _ _ _
            _ ≤ ds.rat.1 * den := Nat.mul_le_mul_right _ hrat_lo
            _ ≤ num * ds.rat.2 := hF.val_le
        exact Nat.le_of_mul_le_mul_right h1 hrpos.2
      have hnum_hi : num < (intVal + 1) * den := by
        apply Nat.lt_of_not_ge
        intro hge
        have h := hdyad1 (2 * (intVal + 1)) (by rw [Nat.mul_assoc]; omega)
        rw [Nat.mul_assoc] at h
        omega
      have hint_succ_bound : intVal + 1 ≤ 10 ^ 18 := by
        rw [hint_pfx]
        have hlt := decDigitsVal_lt_pow10 (ds := pfx) (fun x hx => hF.wf.lt10 x (List.mem_of_mem_take hx))
        rw [hpfx_len] at hlt
        have h2 : 10 ^ dp ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) hdp_le18
        omega
      by_cases hd5_lt : d < 5
      · have hnot_cond : ((dp + 1 == ds.digits.length && d == 5) = false) := by
          simp [beq_false_of_ne (by omega : d ≠ 5)]
        have hnot_gt4 : decide (d > 4) = false := decide_eq_false (by omega)
        simp only [hnot_cond, Bool.false_eq_true, ↓reduceIte, hnot_gt4]
        have hq := pureDecimalRound_frac_lt5 hF hdyad1 hrat_eq hval_split hsfx_lt hnum_lo hd5_lt
        rw [hq]; exact ⟨rfl, by omega⟩
      · by_cases hd5_gt : d > 5
        · have hnot_cond : ((dp + 1 == ds.digits.length && d == 5) = false) := by
            simp [beq_false_of_ne (by omega : d ≠ 5)]
          have hgt4 : decide (d > 4) = true := decide_eq_true (by omega)
          simp only [hnot_cond, Bool.false_eq_true, ↓reduceIte, hgt4]
          have hq := pureDecimalRound_frac_gt5 hF hrat_eq hval_split hnum_hi hd5_gt
          rw [hq]; exact ⟨rfl, hint_succ_bound⟩
        · have hd5 : d = 5 := by omega
          rw [hd5] at hval_split
          by_cases hlast : dp + 1 = ds.digits.length
          · have hcond : (dp + 1 == ds.digits.length && d == 5) = true := by simp [hlast, hd5]
            simp only [hcond, ↓reduceIte]
            exact pureDecimalRound_frac_eq5_last hF hrpos.2 hdp_lt hlast hint_pfx hrat_eq hval_split hnum_hi hint_succ_bound
          · have hnot_cond : ((dp + 1 == ds.digits.length && d == 5) = false) := by
              simp [beq_false_of_ne hlast]
            have hgt4 : decide (d > 4) = true := decide_eq_true (by omega)
            simp only [hnot_cond, Bool.false_eq_true, ↓reduceIte, hgt4]
            have hq := pureDecimalRound_frac_eq5_more hF hdp_lt hlast hrat_eq hval_split hnum_hi
            rw [hq]; exact ⟨rfl, hint_succ_bound⟩

/-! ## 5. Unconditional Termination & Invariants for `decToF64Loop1/2/3` -/

private theorem shiftTable_bounds {k : Nat} (hk1 : 1 ≤ k) (hk18 : k ≤ 18) :
    let sh := (shiftTable k).toNat
    1 ≤ sh ∧ sh ≤ 60 ∧ 2 ^ sh < 10 ^ k ∧ 10 ^ k < 2 * 2 ^ sh := by
  have hchk : (List.range 18).all (fun i =>
      let k := i + 1
      let sh := (shiftTable k).toNat
      decide (1 ≤ sh) && decide (sh ≤ 60) && decide (2 ^ sh < 10 ^ k) &&
      decide (10 ^ k < 2 * 2 ^ sh)) = true := by decide +kernel
  have hmem : k - 1 ∈ List.range 18 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hchk (k - 1) hmem
  rw [show k - 1 + 1 = k by omega] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem decSeqApprox_head_ge {ds : PureDecSeq} {num den k : Nat}
    (hA : DecSeqApprox ds num den)
    (hdp : ds.dp.toInt ≤ 1)
    (hge : k * den ≤ num * 10 ^ (1 - ds.dp.toInt).toNat) :
    k ≤ ds.digits.getD 0 0 := by
  cases hdigs : ds.digits with
  | nil => exact absurd hdigs hA.nonempty
  | cons d0 tl =>
    change k ≤ d0
    apply Nat.le_of_not_lt
    intro hlt_k
    have hlt_tl : decDigitsVal tl < 10 ^ tl.length :=
      decDigitsVal_lt_pow10 (fun x hx => hA.wf.lt10 x (by rw [hdigs]; exact List.mem_cons_of_mem _ hx))
    have hlt_all : decDigitsVal (d0 :: tl) + 1 ≤ k * 10 ^ tl.length := by
      rw [decDigitsVal_cons]
      have h1 : (d0 + 1) * 10 ^ tl.length ≤ k * 10 ^ tl.length := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hlen_le : tl.length + 1 ≤ 768 := by have := hA.wf.len_le; rw [hdigs] at this; simpa using this
    let N : Nat := decDigitsVal (d0 :: tl) * 10 ^ (768 - (tl.length + 1))
    have hN_succ : N + 1 ≤ k * 10 ^ 767 := by
      have h1 : (decDigitsVal (d0 :: tl) + 1) * 10 ^ (768 - (tl.length + 1)) ≤
          k * 10 ^ tl.length * 10 ^ (768 - (tl.length + 1)) := Nat.mul_le_mul_right _ hlt_all
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← Nat.pow_add,
        show tl.length + (768 - (tl.length + 1)) = 767 by omega] at h1
      have hpos : 1 ≤ 10 ^ (768 - (tl.length + 1)) := Nat.pow_pos (by decide)
      dsimp only [N]; omega
    let m : Nat := (768 - ds.dp.toInt).toNat
    have hm_split : m = 767 + (1 - ds.dp.toInt).toNat := by dsimp only [m]; omega
    have hN_rat : ds.rat.1 * 10 ^ m = N * ds.rat.2 := by
      unfold PureDecSeq.rat
      simp only [hdigs, List.length_cons]
      dsimp only [N, m]
      by_cases he : ds.dp.toInt - ((tl.length + 1 : Nat) : Int) ≥ 0
      · simp only [he, ↓reduceIte, Nat.mul_one]
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      · simp only [he, ↓reduceIte]
        have hms : (768 - ds.dp.toInt).toNat =
            (768 - (tl.length + 1)) + (-(ds.dp.toInt - ((tl.length + 1 : Nat) : Int))).toNat := by omega
        rw [hms, Nat.pow_add, ← Nat.mul_assoc]
    have herr := hA.err_lt_ulp
    dsimp only at herr
    have hr2_pos : 0 < ds.rat.2 := (decSeq_rat_pos hA.wf hA.nonempty).2
    have hden_pos : 0 < den := by
      have hlt := hA.lt_ten_dp
      by_cases h0 : ds.dp.toInt ≥ 0
      · simp only [h0, ↓reduceIte] at hlt
        cases den with | zero => simp at hlt | succ _ => omega
      · simp only [h0, ↓reduceIte] at hlt; omega
    have h1 : num * 10 ^ m * ds.rat.2 < (N + 1) * den * ds.rat.2 := by
      have hlhs : num * 10 ^ m * ds.rat.2 = num * (ds.rat.2 * 10 ^ m) := by ac_rfl
      have hrhs : (N + 1) * den * ds.rat.2 = (ds.rat.1 * 10 ^ m + ds.rat.2) * den := by
        rw [hN_rat, show N * ds.rat.2 + ds.rat.2 = (N + 1) * ds.rat.2 by rw [Nat.add_mul, Nat.one_mul]]
        ac_rfl
      rw [hlhs, hrhs]; exact herr
    have h2 : num * 10 ^ m < (N + 1) * den := Nat.lt_of_mul_lt_mul_right h1
    have h3 : num * 10 ^ m < k * 10 ^ 767 * den :=
      Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ hN_succ)
    rw [hm_split, Nat.pow_add] at h3
    have h4 : num * 10 ^ (1 - ds.dp.toInt).toNat * 10 ^ 767 < k * den * 10 ^ 767 := by
      generalize (10 ^ 767 : Nat) = P767 at h3 ⊢
      have hlhs : num * 10 ^ (1 - ds.dp.toInt).toNat * P767 =
          num * (P767 * 10 ^ (1 - ds.dp.toInt).toNat) := by
        rw [Nat.mul_comm P767, ← Nat.mul_assoc]
      have hrhs : k * den * P767 = k * P767 * den := by
        rw [Nat.mul_assoc, Nat.mul_comm den P767, ← Nat.mul_assoc]
      rw [hlhs, hrhs]; exact h3
    have h5 := Nat.lt_of_mul_lt_mul_right h4
    omega

private theorem bv32_add_toInt_small (x : BitVec 32) (c : Int)
    (hx : -200000 ≤ x.toInt ∧ x.toInt ≤ 200000) (hc : -200000 ≤ c ∧ c ≤ 200000) :
    (x + BitVec.ofInt 32 c).toInt = x.toInt + c := by
  have ha : x = BitVec.ofInt 32 x.toInt := (BitVec.ofInt_toInt).symm
  conv => lhs; rw [ha]
  exact bv32_toInt_add_small x.toInt c (by omega) (by omega)

private theorem bv32_add_ofNat_toInt_small (x : BitVec 32) (n : Nat)
    (hx : -200000 ≤ x.toInt ∧ x.toInt ≤ 200000) (hn : n ≤ 200000) :
    (x + BitVec.ofNat 32 n).toInt = x.toInt + (n : Int) := by
  rw [bv32_ofNat_eq_ofInt]
  exact bv32_add_toInt_small x (n : Int) hx (by omega)

private theorem int_le_of_not_lt {a b : Int} (h : ¬b < a) : a ≤ b := by omega
private theorem int_lt_of_not_ge {a b : Int} (h : ¬b ≤ a) : a < b := by omega

private theorem bv32_sub_ofNat_toInt_small (x : BitVec 32) (n : Nat)
    (hx : -200000 ≤ x.toInt ∧ x.toInt ≤ 200000) (hn : n ≤ 200000) :
    (x - BitVec.ofNat 32 n).toInt = x.toInt - (n : Int) := by
  have hb : -BitVec.ofNat 32 n = BitVec.ofInt 32 (-(n : Int)) := by
    apply BitVec.eq_of_toInt_eq
    have hne_min : BitVec.ofNat 32 n ≠ BitVec.intMin 32 := by
      intro heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have hmin : (BitVec.intMin 32).toNat = 2147483648 := by decide
      omega
    rw [BitVec.toInt_neg_of_ne_intMin hne_min]
    have hofNat : (BitVec.ofNat 32 n).toInt = (n : Int) := by
      rw [BitVec.toInt_eq_toNat_of_msb]
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_false (by omega)
    rw [hofNat, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  rw [BitVec.sub_eq_add_neg, hb]
  have := bv32_add_toInt_small x (-(n : Int)) hx (by omega)
  omega

/-- Termination measure for `decToF64Loop1`. -/
@[expose] def decLoop1Measure (ds : PureDecSeq) : Nat :=
  if ds.dp.toInt ≤ 0 then 0
  else if ds.dp.toInt = 1 then (if ds.digits.getD 0 0 < 2 then 1 else 2)
  else (ds.dp.toInt.toNat - 2) / 18 + 3

private theorem decLoop1Measure_le_20 {ds : PureDecSeq} (hdp : ds.dp.toInt ≤ 309) :
    decLoop1Measure ds ≤ 20 := by
  unfold decLoop1Measure
  split
  · omega
  · split
    · split <;> omega
    · omega

private theorem decLoop1_step_measure {ds : PureDecSeq}
    (hwf : ds.WF) (hne : ds.digits ≠ [])
    (hdp_pos : 0 < ds.dp.toInt) (hdp_hi : ds.dp.toInt ≤ 309) :
    let sh := if ds.dp.toInt < 19 then (shiftTable ds.dp.toNat).toNat else 60
    let ds' := pureDecimalRightShift ds sh
    1 ≤ sh ∧ sh ≤ 60 ∧
    ds'.WF ∧ ds'.digits ≠ [] ∧
    ds.dp.toInt - 19 ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ ds.dp.toInt ∧
    decLoop1Measure ds' < decLoop1Measure ds := by
  have hdp_msb : ds.dp.msb = false := by
    rw [BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)
  have hdp_toNat : (ds.dp.toNat : Int) = ds.dp.toInt := (BitVec.toInt_eq_toNat_of_msb hdp_msb).symm
  let sh := if ds.dp.toInt < 19 then (shiftTable ds.dp.toNat).toNat else 60
  have hsh_b : 1 ≤ sh ∧ sh ≤ 60 := by
    dsimp only [sh]
    by_cases hlt19 : ds.dp.toInt < 19
    · simp only [hlt19, ↓reduceIte]
      have hb := shiftTable_bounds (k := ds.dp.toNat) (by omega) (by omega)
      exact ⟨hb.1, hb.2.1⟩
    · simp only [hlt19, ↓reduceIte]; omega
  have hself := pureDecimalRightShift_approx_self hwf hne hsh_b.1 hsh_b.2 (by omega) (by omega)
  dsimp only at hself
  let ds' := pureDecimalRightShift ds sh
  change 1 ≤ sh ∧ sh ≤ 60 ∧ ds'.WF ∧ ds'.digits ≠ [] ∧
    ds.dp.toInt - 19 ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ ds.dp.toInt ∧
    decLoop1Measure ds' < decLoop1Measure ds
  refine ⟨hsh_b.1, hsh_b.2, hself.1.wf, hself.1.nonempty, hself.2.2.2.1, hself.2.2.2.2, ?_⟩
  have hval_le := hself.1.val_le
  dsimp only at hval_le
  have hrpos := decSeq_rat_pos hwf hne
  have hrpos' := decSeq_rat_pos hself.1.wf hself.1.nonempty
  have hge' :
      if ds'.dp.toInt - 1 ≥ 0 then ds'.rat.2 * 10 ^ (ds'.dp.toInt - 1).toNat ≤ ds'.rat.1
      else ds'.rat.2 ≤ ds'.rat.1 * 10 ^ (1 - ds'.dp.toInt).toNat :=
    decSeq_rat_ge_pow10_pred hself.1.wf hself.1.nonempty
  by_cases hlt19 : ds.dp.toInt < 19
  · have hsh_eq : sh = (shiftTable ds.dp.toNat).toNat := by dsimp only [sh]; simp [hlt19]
    have hb := shiftTable_bounds (k := ds.dp.toNat) (by omega) (by omega)
    dsimp only at hb
    rw [← hsh_eq] at hb
    have hrat_lt := decSeq_rat_lt_pow10 hwf
    simp only [show ds.dp.toInt ≥ 0 by omega, ↓reduceIte] at hrat_lt
    -- Show `ds'.rat.1 < 2 * ds'.rat.2`
    have hlt2 : ds'.rat.1 < 2 * ds'.rat.2 := by
      have h1 : ds'.rat.1 * (ds.rat.2 * 2 ^ sh) < 2 * ds'.rat.2 * (ds.rat.2 * 2 ^ sh) := by
        calc ds'.rat.1 * (ds.rat.2 * 2 ^ sh)
            ≤ ds.rat.1 * ds'.rat.2 := hval_le
          _ < ds.rat.2 * 10 ^ ds.dp.toInt.toNat * ds'.rat.2 :=
              Nat.mul_lt_mul_of_pos_right hrat_lt hrpos'.2
          _ = ds.rat.2 * 10 ^ ds.dp.toNat * ds'.rat.2 := by rw [show ds.dp.toInt.toNat = ds.dp.toNat by omega]
          _ < ds.rat.2 * (2 * 2 ^ sh) * ds'.rat.2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hb.2.2.2 hrpos.2) hrpos'.2
          _ = 2 * ds'.rat.2 * (ds.rat.2 * 2 ^ sh) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_right h1
    have hdp'_le1 : ds'.dp.toInt ≤ 1 := by
      apply int_le_of_not_lt; intro hgt1
      have hdp'1 : ds'.dp.toInt - 1 ≥ 0 := by omega
      simp only [hdp'1, ↓reduceIte] at hge'
      have h10_le : 10 ≤ 10 ^ (ds'.dp.toInt - 1).toNat := by
        calc 10 = 10 ^ 1 := by decide
          _ ≤ 10 ^ (ds'.dp.toInt - 1).toNat := Nat.pow_le_pow_right (by decide) (by omega)
      have : ds'.rat.2 * 10 ≤ ds'.rat.1 := Nat.le_trans (Nat.mul_le_mul_left _ h10_le) hge'
      omega
    have hmeas'_le1 : decLoop1Measure ds' ≤ 1 := by
      unfold decLoop1Measure
      by_cases hle0 : ds'.dp.toInt ≤ 0
      · simp only [hle0, ↓reduceIte]; omega
      · have hdp'1 : ds'.dp.toInt = 1 := by omega
        simp only [hdp'1, show ¬((1 : Int) ≤ 0) by decide, ↓reduceIte]
        have hhd_ge :
            if ds'.dp.toInt - 1 ≥ 0 then
              ds'.rat.2 * (ds'.digits.getD 0 0 * 10 ^ (ds'.dp.toInt - 1).toNat) ≤ ds'.rat.1
            else
              ds'.rat.2 * ds'.digits.getD 0 0 ≤ ds'.rat.1 * 10 ^ (1 - ds'.dp.toInt).toNat :=
          decSeq_rat_ge_head hself.1.nonempty
        simp only [hdp'1, show (1 : Int) - 1 ≥ 0 by decide, ↓reduceIte,
          show ((1 : Int) - 1).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at hhd_ge
        have hd0'_lt2 : ds'.digits.getD 0 0 < 2 := by
          have : ds'.rat.2 * ds'.digits.getD 0 0 < 2 * ds'.rat.2 := by omega
          rw [Nat.mul_comm 2 ds'.rat.2] at this
          exact Nat.lt_of_mul_lt_mul_left this
        simp only [hd0'_lt2, ↓reduceIte]; omega
    by_cases hdp1 : ds.dp.toInt = 1
    · have hsh3 : sh = 3 := by rw [hsh_eq, show ds.dp.toNat = 1 by omega]; decide
      by_cases hd0_lt2 : ds.digits.getD 0 0 < 2
      · -- `ds.dp = 1`, `d0 = 1`, `val(ds) < 2`, `val(ds') < 2 / 8 < 1`, so `ds'.dp ≤ 0`!
        have hhd_lt := decSeq_rat_lt_head_succ hwf hne
        simp only [hdp1, show (1 : Int) - 1 ≥ 0 by decide, ↓reduceIte,
          show ((1 : Int) - 1).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at hhd_lt
        have hlt1 : ds'.rat.1 < ds'.rat.2 := by
          have h1 : ds'.rat.1 * (ds.rat.2 * 2 ^ sh) < ds'.rat.2 * (ds.rat.2 * 2 ^ sh) := by
            calc ds'.rat.1 * (ds.rat.2 * 2 ^ sh)
                ≤ ds.rat.1 * ds'.rat.2 := hval_le
              _ < ds.rat.2 * (ds.digits.getD 0 0 + 1) * ds'.rat.2 :=
                  Nat.mul_lt_mul_of_pos_right hhd_lt hrpos'.2
              _ ≤ ds.rat.2 * 2 ^ sh * ds'.rat.2 := by
                  rw [hsh3]
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
              _ = ds'.rat.2 * (ds.rat.2 * 2 ^ sh) := by ac_rfl
          exact Nat.lt_of_mul_lt_mul_right h1
        have hdp'_le0 : ds'.dp.toInt ≤ 0 := by
          apply int_le_of_not_lt; intro hgt0
          have hdp'1 : ds'.dp.toInt - 1 ≥ 0 := by omega
          simp only [hdp'1, ↓reduceIte] at hge'
          have h1 : 1 ≤ 10 ^ (ds'.dp.toInt - 1).toNat := Nat.pow_pos (by decide)
          have h2 : ds'.rat.2 * 1 ≤ ds'.rat.2 * 10 ^ (ds'.dp.toInt - 1).toNat :=
            Nat.mul_le_mul_left _ h1
          omega
        have hm0 : decLoop1Measure ds' = 0 := by unfold decLoop1Measure; simp only [hdp'_le0, ↓reduceIte]
        have hm_old : decLoop1Measure ds = 1 := by
          unfold decLoop1Measure; simp only [hdp1, show ¬((1 : Int) ≤ 0) by decide, hd0_lt2, ↓reduceIte]
        omega
      · have hm_old : decLoop1Measure ds = 2 := by
          unfold decLoop1Measure; simp only [hdp1, show ¬((1 : Int) ≤ 0) by decide, hd0_lt2, ↓reduceIte]
        omega
    · have hm_old : 3 ≤ decLoop1Measure ds := by
        unfold decLoop1Measure; simp only [show ¬(ds.dp.toInt ≤ 0) by omega, hdp1, ↓reduceIte]; omega
      omega
  · -- `ds.dp ≥ 19`, `sh = 60`, `10^18 < 2^60` → `ds'.dp ≤ ds.dp - 18`
    have hsh60 : sh = 60 := by dsimp only [sh]; simp [hlt19]
    have h18_lt_60 : 10 ^ 18 < 2 ^ 60 := by decide +kernel
    have hdp'_le : ds'.dp.toInt ≤ ds.dp.toInt - 18 := by
      apply int_le_of_not_lt; intro hgt
      have hdp'1 : ds'.dp.toInt - 1 ≥ 0 := by omega
      simp only [hdp'1, ↓reduceIte] at hge'
      have hrat_lt := decSeq_rat_lt_pow10 hwf
      simp only [show ds.dp.toInt ≥ 0 by omega, ↓reduceIte] at hrat_lt
      have hpow_ge : 10 ^ ds.dp.toInt.toNat ≤ 10 ^ (ds'.dp.toInt - 1).toNat * 10 ^ 18 := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : ds.rat.2 * 10 ^ ds.dp.toInt.toNat * ds'.rat.2 <
          ds'.rat.1 * (ds.rat.2 * 2 ^ 60) := by
        calc ds.rat.2 * 10 ^ ds.dp.toInt.toNat * ds'.rat.2
            ≤ ds.rat.2 * (10 ^ (ds'.dp.toInt - 1).toNat * 10 ^ 18) * ds'.rat.2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_ge)
          _ < ds.rat.2 * (10 ^ (ds'.dp.toInt - 1).toNat * 2 ^ 60) * ds'.rat.2 :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_pos_left h18_lt_60 (Nat.pow_pos (by decide))) hrpos.2) hrpos'.2
          _ = ds'.rat.2 * 10 ^ (ds'.dp.toInt - 1).toNat * (ds.rat.2 * 2 ^ 60) := by ac_rfl
          _ ≤ ds'.rat.1 * (ds.rat.2 * 2 ^ 60) := Nat.mul_le_mul_right _ hge'
      have hval60 : ds'.rat.1 * (ds.rat.2 * 2 ^ 60) ≤ ds.rat.1 * ds'.rat.2 := by
        have h : ds'.rat.1 * (ds.rat.2 * 2 ^ sh) ≤ ds.rat.1 * ds'.rat.2 := hval_le
        rwa [hsh60] at h
      have h2 : ds.rat.1 * ds'.rat.2 < ds.rat.2 * 10 ^ ds.dp.toInt.toNat * ds'.rat.2 :=
        Nat.mul_lt_mul_of_pos_right hrat_lt hrpos'.2
      omega
    have hm_old : decLoop1Measure ds = (ds.dp.toInt.toNat - 2) / 18 + 3 := by
      unfold decLoop1Measure; simp [show ¬(ds.dp.toInt ≤ 0) by omega, show ds.dp.toInt ≠ 1 by omega]
    rw [hm_old]
    unfold decLoop1Measure
    by_cases hle0 : ds'.dp.toInt ≤ 0
    · simp only [hle0, ↓reduceIte]; omega
    · by_cases h1 : ds'.dp.toInt = 1
      · simp only [h1, show ¬((1 : Int) ≤ 0) by decide, ↓reduceIte]; split <;> omega
      · simp only [hle0, h1, ↓reduceIte]; omega

/-- Unconditional termination & `WF` preservation of `decToF64Loop1` on any well-formed `ds`
    with `ds.digits ≠ []` and `-324 ≤ ds.dp.toInt ≤ 309`. -/
theorem decToF64Loop1_uncond :
    ∀ (fuel : Nat) (ds : PureDecSeq) (exp2 : BitVec 32),
      ds.WF → ds.digits ≠ [] →
      -324 ≤ ds.dp.toInt → ds.dp.toInt ≤ 309 →
      -100000 ≤ exp2.toInt → exp2.toInt + 60 * (decLoop1Measure ds : Int) ≤ 100000 →
      decLoop1Measure ds ≤ fuel →
      ∃ ds1 e1,
        decToF64Loop1 fuel ds exp2 = some (ds1, e1) ∧
        ds1.WF ∧ ds1.digits ≠ [] ∧
        -324 ≤ ds1.dp.toInt ∧ ds1.dp.toInt ≤ 0 ∧
        exp2.toInt ≤ e1.toInt ∧ e1.toInt ≤ exp2.toInt + 60 * (decLoop1Measure ds : Int)
  | 0, ds, exp2, hwf, hne, hlo, _, _, _, hmeas => by
    have hdp_le0 : ds.dp.toInt ≤ 0 := by
      unfold decLoop1Measure at hmeas
      by_cases h0 : ds.dp.toInt ≤ 0
      · exact h0
      · simp only [h0, ↓reduceIte] at hmeas; split at hmeas <;> (try split at hmeas) <;> omega
    exact ⟨ds, exp2, rfl, hwf, hne, hlo, hdp_le0, Int.le_refl _, by omega⟩
  | fuel + 1, ds, exp2, hwf, hne, hlo, hhi, helo, hehi, hmeas => by
    unfold decToF64Loop1
    by_cases hpos : ds.dp.toInt > 0
    · simp only [hpos, ↓reduceIte]
      have hstep := decLoop1_step_measure hwf hne hpos hhi
      dsimp only at hstep
      let sh := if ds.dp.toInt < 19 then (shiftTable ds.dp.toNat).toNat else 60
      let ds' := pureDecimalRightShift ds sh
      change ∃ ds1 e1,
        (if ds'.dp.toInt ≤ -2048 then none else decToF64Loop1 fuel ds' (exp2 + BitVec.ofNat 32 sh)) = some (ds1, e1) ∧
        ds1.WF ∧ ds1.digits ≠ [] ∧
        -324 ≤ ds1.dp.toInt ∧ ds1.dp.toInt ≤ 0 ∧
        exp2.toInt ≤ e1.toInt ∧ e1.toInt ≤ exp2.toInt + 60 * (decLoop1Measure ds : Int)
      have hnot_under : ¬(ds'.dp.toInt ≤ -2048) := by
        dsimp only [ds', sh]; omega
      simp only [hnot_under, ↓reduceIte]
      have hexp' : (exp2 + BitVec.ofNat 32 sh).toInt = exp2.toInt + (sh : Int) := by
        have hsh_b : 1 ≤ sh ∧ sh ≤ 60 := ⟨hstep.1, hstep.2.1⟩
        exact bv32_add_ofNat_toInt_small exp2 sh (by omega) (by omega)
      have hsh_b : 1 ≤ sh ∧ sh ≤ 60 := ⟨hstep.1, hstep.2.1⟩
      have hdp'_lo : ds.dp.toInt - 19 ≤ ds'.dp.toInt := hstep.2.2.2.2.1
      have hdp'_hi : ds'.dp.toInt ≤ ds.dp.toInt := hstep.2.2.2.2.2.1
      have hmeas' : decLoop1Measure ds' < decLoop1Measure ds := hstep.2.2.2.2.2.2
      have ih := decToF64Loop1_uncond fuel ds' (exp2 + BitVec.ofNat 32 sh)
        hstep.2.2.1 hstep.2.2.2.1 (by omega) (by omega)
        (by omega) (by rw [hexp']; omega) (by omega)
      rcases ih with ⟨ds1, e1, hres, hwf1, hne1, hlo1, hhi1, helo1, hehi1⟩
      exact ⟨ds1, e1, hres, hwf1, hne1, hlo1, hhi1, by omega, by omega⟩
    · simp only [hpos, ↓reduceIte]
      exact ⟨ds, exp2, rfl, hwf, hne, hlo, by omega, Int.le_refl _, by omega⟩

/-- Termination measure for `decToF64Loop2`. -/
@[expose] def decLoop2Measure (ds : PureDecSeq) : Nat :=
  if ds.dp.toInt > 0 ∨ (ds.dp.toInt = 0 ∧ ds.digits.getD 0 0 > 4) then 0
  else if ds.dp.toInt = 0 then (if ds.digits.getD 0 0 ≥ 3 then 1 else 2)
  else if ds.dp.toInt = -1 then (if ds.digits.getD 0 0 ≥ 2 then 3 else 4)
  else ((-ds.dp.toInt).toNat - 2) / 18 + 5

private theorem decLoop2Measure_le2_of_dp0 {x : PureDecSeq} (h : x.dp.toInt = 0) :
    decLoop2Measure x ≤ 2 := by
  unfold decLoop2Measure
  split
  · omega
  · split
    · omega
    · omega

private theorem decLoop2Measure_eq_of_dp_m1 {x : PureDecSeq} (h : x.dp.toInt = -1) :
    decLoop2Measure x = if x.digits.getD 0 0 ≥ 2 then 3 else 4 := by
  unfold decLoop2Measure
  split
  · omega
  · split
    · omega
    · split
      · rfl
      · omega

private theorem decLoop2Measure_eq_of_dp_le_m2 {x : PureDecSeq} (h : x.dp.toInt ≤ -2) :
    decLoop2Measure x = ((-x.dp.toInt).toNat - 2) / 18 + 5 := by
  unfold decLoop2Measure
  split
  · omega
  · split
    · omega
    · split
      · omega
      · rfl

private theorem decLoop2Measure_le_22 {ds : PureDecSeq} (hlo : -324 ≤ ds.dp.toInt) :
    decLoop2Measure ds ≤ 22 := by
  unfold decLoop2Measure
  split
  · omega
  · split
    · split <;> omega
    · split
      · split <;> omega
      · omega

private theorem decLoop2_dp'_le0 {ds ds' : PureDecSeq} {sh : Nat}
    (happrox : DecSeqApprox ds' (ds.rat.1 * 2 ^ sh) ds.rat.2)
    (hmul_lt : ds.rat.1 * 2 ^ sh < ds.rat.2) :
    ds'.dp.toInt ≤ 0 := by
  apply int_le_of_not_lt; intro hgt0
  have hge' := decSeq_rat_ge_pow10_pred happrox.wf happrox.nonempty
  simp only [show ds'.dp.toInt - 1 ≥ 0 by omega, ↓reduceIte] at hge'
  have h1 : ds'.rat.2 ≤ ds'.rat.1 := by
    have hp : 1 ≤ 10 ^ (ds'.dp.toInt - 1).toNat := Nat.pow_pos (by decide)
    have hmul := Nat.mul_le_mul_left ds'.rat.2 hp
    rw [Nat.mul_one] at hmul
    exact Nat.le_trans hmul hge'
  have h2 := happrox.val_le; dsimp only at h2
  have h3 : ds'.rat.2 * ds.rat.2 ≤ ds.rat.1 * 2 ^ sh * ds'.rat.2 :=
    Nat.le_trans (Nat.mul_le_mul_right _ h1) h2
  have h4 : ds.rat.2 ≤ ds.rat.1 * 2 ^ sh := by
    rw [Nat.mul_comm ds'.rat.2 ds.rat.2] at h3
    exact Nat.le_of_mul_le_mul_right h3 (decSeq_rat_pos happrox.wf happrox.nonempty).2
  omega

private theorem decLoop2_step_measure_dp0 {ds : PureDecSeq}
    (hwf : ds.WF) (hne : ds.digits ≠ [])
    (hdp0 : ds.dp = 0#32)
    (hd0_le4 : ds.digits.getD 0 0 ≤ 4) :
    let sh := if ds.digits.getD 0 0 < 2 then 2 else 1
    let ds' := pureDecimalLeftShift ds sh
    1 ≤ sh ∧ sh ≤ 60 ∧ ds'.WF ∧ ds'.digits ≠ [] ∧
    ds.dp.toInt ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ 0 ∧
    decLoop2Measure ds' < decLoop2Measure ds := by
  have hhd_nz : 1 ≤ ds.digits.getD 0 0 := by have := hwf.head_nz hne; omega
  have hdp0_int : ds.dp.toInt = 0 := by rw [hdp0]; rfl
  dsimp only
  let sh := if ds.digits.getD 0 0 < 2 then 2 else 1
  have hsh_b : 1 ≤ sh ∧ sh ≤ 60 := by dsimp only [sh]; split <;> omega
  have hself := pureDecimalLeftShift_approx_self hwf hne hsh_b.1 hsh_b.2 (by omega) (by omega)
  dsimp only at hself
  let ds' := pureDecimalLeftShift ds sh
  change 1 ≤ sh ∧ sh ≤ 60 ∧ ds'.WF ∧ ds'.digits ≠ [] ∧
    ds.dp.toInt ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ 0 ∧
    decLoop2Measure ds' < decLoop2Measure ds
  have hhh_lt := decSeq_rat_lt_head_succ hwf hne
  simp only [hdp0_int, show ¬((0 : Int) - 1 ≥ 0) by decide, ↓reduceIte,
    show (1 - (0 : Int)).toNat = 1 by decide, Nat.pow_one] at hhh_lt
  have hmul_lt : ds.rat.1 * 2 ^ sh < ds.rat.2 := by
    have hfac : (ds.digits.getD 0 0 + 1) * 2 ^ sh ≤ 10 := by dsimp only [sh]; split <;> omega
    have h1 : ds.rat.1 * 10 * 2 ^ sh < ds.rat.2 * (ds.digits.getD 0 0 + 1) * 2 ^ sh :=
      Nat.mul_lt_mul_of_pos_right hhh_lt (Nat.pow_pos (by decide))
    have h2 : ds.rat.2 * (ds.digits.getD 0 0 + 1) * 2 ^ sh ≤ ds.rat.2 * 10 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hfac
    have h3 : ds.rat.1 * 2 ^ sh * 10 < ds.rat.2 * 10 := by
      rw [Nat.mul_right_comm ds.rat.1]; exact Nat.lt_of_lt_of_le h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3
  have hdp'_le0 : ds'.dp.toInt ≤ 0 := decLoop2_dp'_le0 hself.1 hmul_lt
  have hdp'_ge0 : ds.dp.toInt ≤ ds'.dp.toInt := hself.2.2.2.1
  have hdp'_eq0 : ds'.dp.toInt = 0 := by omega
  refine ⟨hsh_b.1, hsh_b.2, hself.1.wf, hself.1.nonempty, hdp'_ge0, hdp'_le0, ?_⟩
  have hhh_ge := decSeq_rat_ge_head hne
  simp only [hdp0_int, show ¬((0 : Int) - 1 ≥ 0) by decide, ↓reduceIte,
    show (1 - (0 : Int)).toNat = 1 by decide, Nat.pow_one] at hhh_ge
  by_cases hge3 : ds.digits.getD 0 0 ≥ 3
  · have hsh1 : sh = 1 := by dsimp only [sh]; simp only [show ¬(ds.digits.getD 0 0 < 2) by omega, ↓reduceIte]
    have hd0'_ge5 : 5 ≤ ds'.digits.getD 0 0 := by
      apply decSeqApprox_head_ge (ds := ds') hself.1 (by omega)
      rw [hdp'_eq0, show (1 - (0 : Int)).toNat = 1 by decide, Nat.pow_one, hsh1]
      have h1 : ds.rat.2 * 6 ≤ ds.rat.1 * 10 * 2 := by
        calc ds.rat.2 * 6 = ds.rat.2 * 3 * 2 := by rw [show (6 : Nat) = 3 * 2 by decide, ← Nat.mul_assoc]
          _ ≤ ds.rat.2 * ds.digits.getD 0 0 * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hge3)
          _ ≤ ds.rat.1 * 10 * 2 := Nat.mul_le_mul_right _ hhh_ge
      rw [Nat.pow_one, Nat.mul_right_comm ds.rat.1]; omega
    have hm' : decLoop2Measure ds' = 0 := by
      unfold decLoop2Measure
      simp only [show ds'.dp.toInt > 0 ∨ ds'.dp.toInt = 0 ∧ ds'.digits.getD 0 0 > 4 by omega, ↓reduceIte]
    have hm : decLoop2Measure ds = 1 := by
      unfold decLoop2Measure
      have h0 : ¬(ds.dp.toInt > 0 ∨ ds.dp.toInt = 0 ∧ ds.digits.getD 0 0 > 4) := by omega
      simp only [h0, ↓reduceIte]
      simp only [hdp0_int, hge3, ↓reduceIte]
    omega
  · have hd0'_ge3 : 3 ≤ ds'.digits.getD 0 0 := by
      apply decSeqApprox_head_ge (ds := ds') hself.1 (by omega)
      rw [hdp'_eq0, show (1 - (0 : Int)).toNat = 1 by decide, Nat.pow_one]
      have hfac : 4 ≤ ds.digits.getD 0 0 * 2 ^ sh := by dsimp only [sh]; split <;> omega
      have h1 : ds.rat.2 * 4 ≤ ds.rat.1 * 2 ^ sh * 10 := by
        calc ds.rat.2 * 4 ≤ ds.rat.2 * (ds.digits.getD 0 0 * 2 ^ sh) := Nat.mul_le_mul_left _ hfac
          _ = ds.rat.2 * ds.digits.getD 0 0 * 2 ^ sh := (Nat.mul_assoc _ _ _).symm
          _ ≤ ds.rat.1 * 10 * 2 ^ sh := Nat.mul_le_mul_right _ hhh_ge
          _ = ds.rat.1 * 2 ^ sh * 10 := Nat.mul_right_comm _ _ _
      omega
    have hm' : decLoop2Measure ds' ≤ 1 := by
      unfold decLoop2Measure
      by_cases hgt4 : ds'.digits.getD 0 0 > 4
      · simp only [show ds'.dp.toInt > 0 ∨ ds'.dp.toInt = 0 ∧ ds'.digits.getD 0 0 > 4 by omega, ↓reduceIte]; omega
      · have h0 : ¬(ds'.dp.toInt > 0 ∨ ds'.dp.toInt = 0 ∧ ds'.digits.getD 0 0 > 4) := by omega
        simp only [h0, ↓reduceIte]
        simp only [hdp'_eq0, hd0'_ge3, ↓reduceIte]; omega
    have hm : decLoop2Measure ds = 2 := by
      unfold decLoop2Measure
      have h0 : ¬(ds.dp.toInt > 0 ∨ ds.dp.toInt = 0 ∧ ds.digits.getD 0 0 > 4) := by omega
      simp only [h0, ↓reduceIte]
      simp only [hdp0_int, hge3, ↓reduceIte]
    omega

private theorem decLoop2_step_measure_neg {ds : PureDecSeq}
    (hwf : ds.WF) (hne : ds.digits ≠ [])
    (hdp_lo : -324 ≤ ds.dp.toInt) (hdp_neg : ds.dp.toInt < 0) :
    let negDp := (-ds.dp).toNat
    let sh := if negDp < 19 then (shiftTable negDp).toNat else 60
    let ds' := pureDecimalLeftShift ds sh
    1 ≤ sh ∧ sh ≤ 60 ∧ ds'.WF ∧ ds'.digits ≠ [] ∧
    ds.dp.toInt ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ 0 ∧
    decLoop2Measure ds' < decLoop2Measure ds := by
  have hrpos := decSeq_rat_pos hwf hne
  have hneg_toNat : (-ds.dp).toNat = (-ds.dp.toInt).toNat := by
    have h1 : -ds.dp = BitVec.ofInt 32 (-ds.dp.toInt) := by
      have ha : ds.dp = BitVec.ofInt 32 ds.dp.toInt := (BitVec.ofInt_toInt).symm
      conv => lhs; rw [ha]
      apply BitVec.eq_of_toInt_eq
      have h2 : (-BitVec.ofInt 32 ds.dp.toInt).toInt = -ds.dp.toInt := by
        rw [BitVec.toInt_neg_of_ne_intMin]
        · rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
        · intro heq
          have := congrArg BitVec.toInt heq
          rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this
          have hmin : (BitVec.intMin 32).toInt = -2147483648 := by decide
          omega
      rw [h2, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    rw [h1]
    have h2 : BitVec.ofInt 32 (-ds.dp.toInt) = BitVec.ofNat 32 (-ds.dp.toInt).toNat := by
      rw [show (-ds.dp.toInt) = ((-ds.dp.toInt).toNat : Int) by omega]; rfl
    rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let negDp : Nat := (-ds.dp).toNat
  have hnegDp_pos : 1 ≤ negDp := by dsimp only [negDp]; omega
  let sh := if negDp < 19 then (shiftTable negDp).toNat else 60
  have hsh_b : 1 ≤ sh ∧ sh ≤ 60 := by
    dsimp only [sh]
    by_cases hlt19 : negDp < 19
    · simp only [hlt19, ↓reduceIte]
      have hb := shiftTable_bounds hnegDp_pos (by omega)
      exact ⟨hb.1, hb.2.1⟩
    · simp only [hlt19, ↓reduceIte]; omega
  have hself := pureDecimalLeftShift_approx_self hwf hne hsh_b.1 hsh_b.2 (by omega) (by omega)
  dsimp only at hself
  let ds' := pureDecimalLeftShift ds sh
  change 1 ≤ sh ∧ sh ≤ 60 ∧ ds'.WF ∧ ds'.digits ≠ [] ∧
    ds.dp.toInt ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ 0 ∧
    decLoop2Measure ds' < decLoop2Measure ds
  have h2_lt_10 : 2 ^ sh < 10 ^ negDp := by
    dsimp only [sh]
    by_cases hlt19 : negDp < 19
    · simp only [hlt19, ↓reduceIte]
      exact (shiftTable_bounds hnegDp_pos (by omega)).2.2.1
    · simp only [hlt19, ↓reduceIte]
      have h60 : 2 ^ 60 < 10 ^ 19 := by decide
      exact Nat.lt_of_lt_of_le h60 (Nat.pow_le_pow_right (by decide) (by omega))
  have hrat_lt := decSeq_rat_lt_pow10 hwf
  simp only [show ¬(ds.dp.toInt ≥ 0) by omega, ↓reduceIte] at hrat_lt
  have hmul_lt : ds.rat.1 * 2 ^ sh < ds.rat.2 := by
    have h1 : ds.rat.1 * 2 ^ sh < ds.rat.1 * 10 ^ negDp :=
      Nat.mul_lt_mul_of_pos_left h2_lt_10 hrpos.1
    dsimp only [negDp] at h1
    rw [hneg_toNat] at h1; omega
  have hdp'_le0 : ds'.dp.toInt ≤ 0 := decLoop2_dp'_le0 hself.1 hmul_lt
  refine ⟨hsh_b.1, hsh_b.2, hself.1.wf, hself.1.nonempty, hself.2.2.2.1, hdp'_le0, ?_⟩
  have hge_rat := decSeq_rat_ge_pow10_pred hwf hne
  simp only [show ¬(ds.dp.toInt - 1 ≥ 0) by omega, ↓reduceIte] at hge_rat
  have hlt_ten' :
      if ds'.dp.toInt ≥ 0 then ds.rat.1 * 2 ^ sh < ds.rat.2 * 10 ^ ds'.dp.toInt.toNat
      else ds.rat.1 * 2 ^ sh * 10 ^ (-ds'.dp.toInt).toNat < ds.rat.2 :=
    hself.1.lt_ten_dp
  by_cases hlt19 : negDp < 19
  · have hsh_eq : sh = (shiftTable negDp).toNat := by dsimp only [sh]; simp only [hlt19, ↓reduceIte]
    have hb := shiftTable_bounds hnegDp_pos (by omega)
    dsimp only at hb
    rw [← hsh_eq] at hb
    have h20 : ds.rat.2 < ds.rat.1 * 2 ^ sh * 20 := by
      have hstep : ds.rat.2 * 10 ^ negDp < ds.rat.1 * 10 ^ (negDp + 1) * (2 * 2 ^ sh) := by
        calc ds.rat.2 * 10 ^ negDp
            < ds.rat.2 * (2 * 2 ^ sh) := Nat.mul_lt_mul_of_pos_left hb.2.2.2 hrpos.2
          _ ≤ ds.rat.1 * 10 ^ (negDp + 1) * (2 * 2 ^ sh) := by
              rw [show (1 - ds.dp.toInt).toNat = negDp + 1 by omega] at hge_rat
              exact Nat.mul_le_mul_right _ hge_rat
      rw [Nat.pow_succ] at hstep
      have hlhs : ds.rat.2 * 10 ^ negDp < ds.rat.1 * 2 ^ sh * 20 * 10 ^ negDp := by
        have hr : ds.rat.1 * 2 ^ sh * 20 * 10 ^ negDp = ds.rat.1 * (10 ^ negDp * 10) * (2 * 2 ^ sh) := by
          rw [show (20 : Nat) = 10 * 2 by decide]; ac_rfl
        rw [hr]; exact hstep
      exact Nat.lt_of_mul_lt_mul_right hlhs
    have hdp'_ge_m1 : -1 ≤ ds'.dp.toInt := by
      apply int_le_of_not_lt; intro hltm1
      simp only [show ¬(ds'.dp.toInt ≥ 0) by omega, ↓reduceIte] at hlt_ten'
      have h100_le : 100 ≤ 10 ^ (-ds'.dp.toInt).toNat := by
        calc 100 = 10 ^ 2 := by decide
          _ ≤ 10 ^ (-ds'.dp.toInt).toNat := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : ds.rat.1 * 2 ^ sh * 100 ≤ ds.rat.1 * 2 ^ sh * 10 ^ (-ds'.dp.toInt).toNat :=
        Nat.mul_le_mul_left _ h100_le
      omega
    have hm'_le3 : decLoop2Measure ds' ≤ 3 := by
      by_cases h0 : ds'.dp.toInt = 0
      · exact Nat.le_trans (decLoop2Measure_le2_of_dp0 h0) (by decide)
      · have hm1 : ds'.dp.toInt = -1 := by omega
        have hd0'_ge2 : 2 ≤ ds'.digits.getD 0 0 := by
          apply decSeqApprox_head_ge (ds := ds') hself.1 (by omega)
          rw [hm1, show (1 - (-1 : Int)).toNat = 2 by decide]; omega
        rw [decLoop2Measure_eq_of_dp_m1 hm1]; simp only [hd0'_ge2, ↓reduceIte]; exact Nat.le_refl _
    by_cases hneg1 : negDp = 1
    · have hdp_m1 : ds.dp.toInt = -1 := by omega
      have hsh3 : sh = 3 := by rw [hsh_eq, hneg1]; decide
      by_cases hd0_ge2 : ds.digits.getD 0 0 ≥ 2
      · have hhh_ge := decSeq_rat_ge_head hne
        simp only [hdp_m1, show ¬((-1 : Int) - 1 ≥ 0) by decide, ↓reduceIte,
          show (1 - (-1 : Int)).toNat = 2 by decide] at hhh_ge
        have hdp'_eq0 : ds'.dp.toInt = 0 := by
          by_cases h0 : ds'.dp.toInt = 0
          · exact h0
          · have hm1 : ds'.dp.toInt = -1 := by omega
            simp only [hm1, show ¬((-1 : Int) ≥ 0) by decide, ↓reduceIte,
              show (-(-1 : Int)).toNat = 1 by decide, Nat.pow_one] at hlt_ten'
            rw [hsh3] at hlt_ten'
            have h1 : ds.rat.2 * 2 * 8 ≤ ds.rat.1 * 100 * 8 :=
              Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left _ hd0_ge2) hhh_ge)
            omega
        have hm' : decLoop2Measure ds' ≤ 2 := decLoop2Measure_le2_of_dp0 hdp'_eq0
        have hm : decLoop2Measure ds = 3 := by
          rw [decLoop2Measure_eq_of_dp_m1 hdp_m1]; simp only [hd0_ge2, ↓reduceIte]
        omega
      · have hm : decLoop2Measure ds = 4 := by
          rw [decLoop2Measure_eq_of_dp_m1 hdp_m1]; simp only [hd0_ge2, ↓reduceIte]
        omega
    · have hm : decLoop2Measure ds = 5 := by
        rw [decLoop2Measure_eq_of_dp_le_m2 (by omega)]; omega
      omega
  · have hsh60 : sh = 60 := by dsimp only [sh]; simp only [hlt19, ↓reduceIte]
    have h18_lt_60 : 10 ^ 18 < 2 ^ 60 := by decide
    have hdp'_ge : ds.dp.toInt + 18 ≤ ds'.dp.toInt := by
      apply int_le_of_not_lt; intro hlt
      simp only [show ¬(ds'.dp.toInt ≥ 0) by omega, ↓reduceIte] at hlt_ten'
      rw [hsh60] at hlt_ten'
      have hpow_ge : 10 ^ (1 - ds.dp.toInt).toNat ≤ 10 ^ (-ds'.dp.toInt).toNat * 10 ^ 18 := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : ds.rat.2 < ds.rat.1 * 2 ^ 60 * 10 ^ (-ds'.dp.toInt).toNat := by
        calc ds.rat.2 ≤ ds.rat.1 * 10 ^ (1 - ds.dp.toInt).toNat := hge_rat
          _ ≤ ds.rat.1 * (10 ^ (-ds'.dp.toInt).toNat * 10 ^ 18) := Nat.mul_le_mul_left _ hpow_ge
          _ < ds.rat.1 * (10 ^ (-ds'.dp.toInt).toNat * 2 ^ 60) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_pos_left h18_lt_60 (Nat.pow_pos (by decide))) hrpos.1
          _ = ds.rat.1 * 2 ^ 60 * 10 ^ (-ds'.dp.toInt).toNat := by
              rw [← Nat.mul_assoc, Nat.mul_right_comm]
      omega
    have hm_old : decLoop2Measure ds = ((-ds.dp.toInt).toNat - 2) / 18 + 5 :=
      decLoop2Measure_eq_of_dp_le_m2 (by omega)
    rw [hm_old]
    by_cases h0 : ds'.dp.toInt = 0
    · have := decLoop2Measure_le2_of_dp0 h0; omega
    · by_cases hm1 : ds'.dp.toInt = -1
      · rw [decLoop2Measure_eq_of_dp_m1 hm1]; split <;> omega
      · rw [decLoop2Measure_eq_of_dp_le_m2 (by omega)]; omega

private theorem decLoop2_step_measure {ds : PureDecSeq}
    (hwf : ds.WF) (hne : ds.digits ≠ [])
    (hdp_lo : -324 ≤ ds.dp.toInt) (hdp_le0 : ds.dp.toInt ≤ 0)
    (hnot_done : ¬(ds.dp = 0#32 ∧ ds.digits.getD 0 0 > 4)) :
    let sh :=
      if ds.dp == 0#32 then (if ds.digits.getD 0 0 < 2 then 2 else 1)
      else let negDp := (-ds.dp).toNat; if negDp < 19 then (shiftTable negDp).toNat else 60
    let ds' := pureDecimalLeftShift ds sh
    1 ≤ sh ∧ sh ≤ 60 ∧
    ds'.WF ∧ ds'.digits ≠ [] ∧
    ds.dp.toInt ≤ ds'.dp.toInt ∧ ds'.dp.toInt ≤ 0 ∧
    decLoop2Measure ds' < decLoop2Measure ds := by
  by_cases hdp0 : ds.dp = 0#32
  · have hd0_le4 : ds.digits.getD 0 0 ≤ 4 := by
      have : ¬(ds.digits.getD 0 0 > 4) := fun h => hnot_done ⟨hdp0, h⟩
      omega
    have hbeq0 : (ds.dp == 0#32) = true := by simp [hdp0]
    dsimp only; simp only [hbeq0, ↓reduceIte]
    exact decLoop2_step_measure_dp0 hwf hne hdp0 hd0_le4
  · have hdp_neg : ds.dp.toInt < 0 := by
      have hne0 : ds.dp.toInt ≠ 0 := fun h => hdp0 (by
        have h1 : ds.dp = BitVec.ofInt 32 ds.dp.toInt := (BitVec.ofInt_toInt).symm
        rw [h1, h]; rfl)
      omega
    have hbeq0 : (ds.dp == 0#32) = false := beq_false_of_ne hdp0
    dsimp only; simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
    exact decLoop2_step_measure_neg hwf hne hdp_lo hdp_neg

/-- Unconditional termination & `WF` preservation of `decToF64Loop2` on any well-formed `ds`
    with `ds.digits ≠ []` and `-324 ≤ ds.dp.toInt ≤ 0`. -/
theorem decToF64Loop2_uncond :
    ∀ (fuel : Nat) (ds : PureDecSeq) (exp2 : BitVec 32),
      ds.WF → ds.digits ≠ [] →
      -324 ≤ ds.dp.toInt → ds.dp.toInt ≤ 0 →
      -100000 + 60 * (decLoop2Measure ds : Int) ≤ exp2.toInt → exp2.toInt ≤ 100000 →
      decLoop2Measure ds ≤ fuel →
      ∃ ds2 e2,
        decToF64Loop2 fuel ds exp2 = some (ds2, e2) ∧
        ds2.WF ∧ ds2.digits ≠ [] ∧
        ds2.dp = 0#32 ∧ ds2.digits.getD 0 0 > 4 ∧
        exp2.toInt - 60 * (decLoop2Measure ds : Int) ≤ e2.toInt ∧ e2.toInt ≤ exp2.toInt
  | 0, ds, exp2, hwf, hne, _, hhi, _, _, hmeas => by
    have hdone : ds.dp = 0#32 ∧ ds.digits.getD 0 0 > 4 := by
      unfold decLoop2Measure at hmeas
      by_cases hc : ds.dp.toInt > 0 ∨ (ds.dp.toInt = 0 ∧ ds.digits.getD 0 0 > 4)
      · rcases hc with hgt | ⟨h0, hd⟩
        · omega
        · refine ⟨?_, hd⟩
          have h1 : ds.dp = BitVec.ofInt 32 ds.dp.toInt := (BitVec.ofInt_toInt).symm
          rw [h1, h0]; rfl
      · simp only [hc, ↓reduceIte] at hmeas
        split at hmeas
        · split at hmeas <;> omega
        · split at hmeas
          · split at hmeas <;> omega
          · omega
    exact ⟨ds, exp2, rfl, hwf, hne, hdone.1, hdone.2, by omega, Int.le_refl _⟩
  | fuel + 1, ds, exp2, hwf, hne, hlo, hhi, helo, hehi, hmeas => by
    unfold decToF64Loop2
    have hlt1 : ds.dp.toInt < 1 := by omega
    simp only [hlt1, ↓reduceIte]
    by_cases hdone : ds.dp = 0#32 ∧ ds.digits.getD 0 0 > 4
    · have hbeq0 : (ds.dp == 0#32) = true := by simp [hdone.1]
      simp only [hbeq0, ↓reduceIte, hdone.2]
      exact ⟨ds, exp2, rfl, hwf, hne, hdone.1, hdone.2, by omega, Int.le_refl _⟩
    · have hstep := decLoop2_step_measure hwf hne hlo hhi hdone
      dsimp only at hstep
      have hrun : ∀ (sh : Nat), 1 ≤ sh → sh ≤ 60 →
          let ds' := pureDecimalLeftShift ds sh
          ds'.WF → ds'.digits ≠ [] →
          ds.dp.toInt ≤ ds'.dp.toInt → ds'.dp.toInt ≤ 0 →
          decLoop2Measure ds' < decLoop2Measure ds →
          ∃ ds2 e2,
            (if ds'.dp.toInt > 2047 then none
             else decToF64Loop2 fuel ds' (exp2 - BitVec.ofNat 32 sh)) = some (ds2, e2) ∧
            ds2.WF ∧ ds2.digits ≠ [] ∧
            ds2.dp = 0#32 ∧ ds2.digits.getD 0 0 > 4 ∧
            exp2.toInt - 60 * (decLoop2Measure ds : Int) ≤ e2.toInt ∧ e2.toInt ≤ exp2.toInt := by
        intro sh hs1 hs60 ds' hwf' hne' hdplo' hdphi' hmeas'
        have hnot_ovf : ¬(ds'.dp.toInt > 2047) := by omega
        simp only [hnot_ovf, ↓reduceIte]
        have hexp' : (exp2 - BitVec.ofNat 32 sh).toInt = exp2.toInt - (sh : Int) :=
          bv32_sub_ofNat_toInt_small exp2 sh (by omega) (by omega)
        have ih := decToF64Loop2_uncond fuel ds' (exp2 - BitVec.ofNat 32 sh)
          hwf' hne' (by omega) hdphi' (by omega) (by omega) (by omega)
        rcases ih with ⟨ds2, e2, hres, hwf2, hne2, hdp2, hd02, helo2, hehi2⟩
        exact ⟨ds2, e2, hres, hwf2, hne2, hdp2, hd02, by omega, by omega⟩
      by_cases hdp0 : ds.dp = 0#32
      · have hbeq0 : (ds.dp == 0#32) = true := by simp [hdp0]
        have hnot_gt4 : ¬(ds.digits.getD 0 0 > 4) := fun h => hdone ⟨hdp0, h⟩
        simp only [hbeq0, ↓reduceIte, hnot_gt4] at hstep ⊢
        exact hrun _ hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1
          hstep.2.2.2.2.1 hstep.2.2.2.2.2.1 hstep.2.2.2.2.2.2
      · have hbeq0 : (ds.dp == 0#32) = false := beq_false_of_ne hdp0
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        exact hrun _ hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1
          hstep.2.2.2.2.1 hstep.2.2.2.2.2.1 hstep.2.2.2.2.2.2

/-- Unconditional termination & `WF` preservation of `decToF64Loop3`. -/
theorem decToF64Loop3_uncond :
    ∀ (fuel : Nat) (ds : PureDecSeq) (e2 : BitVec 32),
      ds.WF → ds.digits ≠ [] →
      -2028 ≤ ds.dp.toInt → ds.dp.toInt ≤ 0 →
      -2000 ≤ e2.toInt → e2.toInt ≤ 2000 →
      e2.toInt + 60 * (fuel : Int) ≥ -1022 →
      ds.dp.toInt - 19 * (fuel : Int) ≥ -2028 →
      let res := decToF64Loop3 fuel ds e2
      res.1.WF ∧ res.1.digits ≠ [] ∧
      res.1.dp.toInt ≤ 0 ∧
      res.2.toInt = max (-1022) e2.toInt
  | 0, ds, e2, hwf, hne, _, hdp_hi, _, _, hfuel, _ => by
    dsimp only [decToF64Loop3]
    exact ⟨hwf, hne, hdp_hi, by omega⟩
  | fuel + 1, ds, e2, hwf, hne, hdp_lo, hdp_hi, helo, hehi, hfuel, hdp_room => by
    dsimp only [decToF64Loop3]
    by_cases hlt : e2.toInt < -1022
    · simp only [hlt, ↓reduceIte]
      have hdiff_toNat : ((-1022 : BitVec 32) - e2).toNat = (-1022 - e2.toInt).toNat := by
        have h1 : (-1022 : BitVec 32) - e2 = BitVec.ofInt 32 (-1022 - e2.toInt) := by
          have ha : (-1022 : BitVec 32) = BitVec.ofInt 32 (-1022) := rfl
          have hb : -e2 = BitVec.ofInt 32 (-e2.toInt) := by
            apply BitVec.eq_of_toInt_eq
            rw [BitVec.toInt_neg_of_ne_intMin, BitVec.toInt_ofInt,
              Int.bmod_eq_of_le (by omega) (by omega)]
            intro heq
            have := congrArg BitVec.toInt heq
            have hmin : (BitVec.intMin 32).toInt = -2147483648 := by decide
            omega
          rw [BitVec.sub_eq_add_neg, ha, hb]
          apply BitVec.eq_of_toInt_eq
          rw [bv32_toInt_add_small (-1022) (-e2.toInt) (by omega) (by omega),
            BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
          omega
        rw [h1]
        have h2 : BitVec.ofInt 32 (-1022 - e2.toInt) = BitVec.ofNat 32 (-1022 - e2.toInt).toNat := by
          have heq : -1022 - e2.toInt = ((-1022 - e2.toInt).toNat : Int) := by omega
          rw [heq]; rfl
        rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      let diff := ((-1022 : BitVec 32) - e2).toNat
      let sh := if diff < 60 then diff else 60
      have hsh_def : sh = if diff < 60 then diff else 60 := rfl
      have hsh_b : 1 ≤ sh ∧ sh ≤ 60 := by rw [hsh_def]; dsimp only [diff]; split <;> omega
      have hself := pureDecimalRightShift_approx_self hwf hne hsh_b.1 hsh_b.2 (by omega) (by omega)
      have hdp'_lo : ds.dp.toInt - 19 ≤ (pureDecimalRightShift ds sh).dp.toInt := hself.2.2.2.1
      have hdp'_hi : (pureDecimalRightShift ds sh).dp.toInt ≤ ds.dp.toInt := hself.2.2.2.2
      have he' : (e2 + BitVec.ofNat 32 sh).toInt = e2.toInt + (sh : Int) :=
        bv32_add_ofNat_toInt_small e2 sh (by omega) (by omega)
      have he'_le : e2.toInt + (sh : Int) ≤ -1022 := by
        rw [hsh_def]; dsimp only [diff]; split <;> omega
      have hfuel' : (e2 + BitVec.ofNat 32 sh).toInt + 60 * (fuel : Int) ≥ -1022 := by
        rw [he', hsh_def]; dsimp only [diff]; split <;> omega
      have ih := decToF64Loop3_uncond fuel (pureDecimalRightShift ds sh) (e2 + BitVec.ofNat 32 sh)
        hself.1.wf hself.1.nonempty (by omega) (by omega) (by omega) (by omega)
        hfuel' (by omega)
      change (decToF64Loop3 fuel (pureDecimalRightShift ds sh) (e2 + BitVec.ofNat 32 sh)).1.WF ∧
        (decToF64Loop3 fuel (pureDecimalRightShift ds sh) (e2 + BitVec.ofNat 32 sh)).1.digits ≠ [] ∧
        (decToF64Loop3 fuel (pureDecimalRightShift ds sh) (e2 + BitVec.ofNat 32 sh)).1.dp.toInt ≤ 0 ∧
        (decToF64Loop3 fuel (pureDecimalRightShift ds sh) (e2 + BitVec.ofNat 32 sh)).2.toInt = max (-1022) e2.toInt
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
      rw [ih.2.2.2, he']; omega
    · simp only [hlt, ↓reduceIte]
      exact ⟨hwf, hne, hdp_hi, by omega⟩

/-! ## 6. End-to-End Decimal Fallback Soundness (`pureDecimalToF64_sound`) -/

private theorem decToF64Loop1_faithful :
    ∀ (fuel : Nat) (ds : PureDecSeq) (exp2 : BitVec 32) (num0 den0 : Nat) (kOrig : Int),
      0 < num0 → 0 < den0 →
      (let sc := scaleByPow2 num0 den0 exp2.toInt
       DecSeqFaithful ds sc.1 sc.2 (kOrig - exp2.toInt)) →
      -324 ≤ ds.dp.toInt → ds.dp.toInt ≤ 309 →
      -100000 ≤ exp2.toInt → exp2.toInt + 60 * (decLoop1Measure ds : Int) ≤ 100000 →
      decLoop1Measure ds ≤ fuel →
      (∀ e : Int, IsRatLog2 num0 den0 e → e - 53 ≤ kOrig) →
      ds.dp.toInt - (kOrig - exp2.toInt) ≤ 768 →
      ∃ ds1 e1,
        decToF64Loop1 fuel ds exp2 = some (ds1, e1) ∧
        (let sc1 := scaleByPow2 num0 den0 e1.toInt
         DecSeqFaithful ds1 sc1.1 sc1.2 (kOrig - e1.toInt)) ∧
        ds1.dp.toInt - (kOrig - e1.toInt) ≤ 768 ∧
        -324 ≤ ds1.dp.toInt ∧ ds1.dp.toInt ≤ 0 ∧
        exp2.toInt ≤ e1.toInt ∧ e1.toInt ≤ exp2.toInt + 60 * (decLoop1Measure ds : Int)
  | 0, ds, exp2, num0, den0, kOrig, _, _, hF, hlo, _, _, _, hmeas, _, hdk => by
    have hdp_le0 : ds.dp.toInt ≤ 0 := by
      unfold decLoop1Measure at hmeas
      by_cases h0 : ds.dp.toInt ≤ 0
      · exact h0
      · simp only [h0, ↓reduceIte] at hmeas; split at hmeas <;> (try split at hmeas) <;> omega
    exact ⟨ds, exp2, rfl, hF, hdk, hlo, hdp_le0, Int.le_refl _, by omega⟩
  | fuel + 1, ds, exp2, num0, den0, kOrig, hnp0, hdp0, hF, hlo, hhi, helo, hehi, hmeas, hkOrig, hdk => by
    unfold decToF64Loop1
    by_cases hpos : ds.dp.toInt > 0
    · simp only [hpos, ↓reduceIte]
      have hstep := decLoop1_step_measure hF.wf hF.nonempty hpos hhi
      dsimp only at hstep
      let sh := if ds.dp.toInt < 19 then (shiftTable ds.dp.toNat).toNat else 60
      let ds' := pureDecimalRightShift ds sh
      change ∃ ds1 e1,
        (if ds'.dp.toInt ≤ -2048 then none else decToF64Loop1 fuel ds' (exp2 + BitVec.ofNat 32 sh)) = some (ds1, e1) ∧
        (let sc1 := scaleByPow2 num0 den0 e1.toInt
         DecSeqFaithful ds1 sc1.1 sc1.2 (kOrig - e1.toInt)) ∧
        ds1.dp.toInt - (kOrig - e1.toInt) ≤ 768 ∧
        -324 ≤ ds1.dp.toInt ∧ ds1.dp.toInt ≤ 0 ∧
        exp2.toInt ≤ e1.toInt ∧ e1.toInt ≤ exp2.toInt + 60 * (decLoop1Measure ds : Int)
      have hnot_under : ¬(ds'.dp.toInt ≤ -2048) := by dsimp only [ds', sh]; omega
      simp only [hnot_under, ↓reduceIte]
      have hexp' : (exp2 + BitVec.ofNat 32 sh).toInt = exp2.toInt + (sh : Int) := by
        have hsh_b : 1 ≤ sh ∧ sh ≤ 60 := ⟨hstep.1, hstep.2.1⟩
        exact bv32_add_toInt_small exp2 (sh : Int) (by omega) (by omega)
      -- Since `ds.dp ≥ 1`, `val(ds) ≥ 1`, so `sc.1 / sc.2 ≥ 1`, so `e0 ≥ exp2.toInt`, so `kOrig - exp2.toInt ≥ -53`!
      have hk_ge_m53 : -53 ≤ kOrig - exp2.toInt := by
        have hge1 : ds.rat.2 ≤ ds.rat.1 := by
          have h := decSeq_rat_ge_pow10_pred hF.wf hF.nonempty
          simp only [show ds.dp.toInt - 1 ≥ 0 by omega, ↓reduceIte] at h
          have hp := Nat.pow_pos (a := 10) (n := (ds.dp.toInt - 1).toNat) (by decide)
          have := Nat.mul_le_mul_left ds.rat.2 hp
          omega
        have hsc_ge : (scaleByPow2 num0 den0 exp2.toInt).2 ≤ (scaleByPow2 num0 den0 exp2.toInt).1 := by
          have h1 : (scaleByPow2 num0 den0 exp2.toInt).2 * ds.rat.2 ≤
              (scaleByPow2 num0 den0 exp2.toInt).1 * ds.rat.2 := by
            calc (scaleByPow2 num0 den0 exp2.toInt).2 * ds.rat.2
                = ds.rat.2 * (scaleByPow2 num0 den0 exp2.toInt).2 := by ac_rfl
              _ ≤ ds.rat.1 * (scaleByPow2 num0 den0 exp2.toInt).2 := Nat.mul_le_mul_right _ hge1
              _ ≤ (scaleByPow2 num0 den0 exp2.toInt).1 * ds.rat.2 := hF.val_le
          exact Nat.le_of_mul_le_mul_right h1 (decSeq_rat_pos hF.wf hF.nonempty).2
        have he0 := isRatLog2_ratLog2 hnp0 hdp0
        have hk0 := hkOrig (ratLog2 num0 den0) he0
        -- Show `exp2.toInt ≤ ratLog2 num0 den0`.
        have he_ge : exp2.toInt ≤ ratLog2 num0 den0 := by
          unfold scaleByPow2 at hsc_ge
          unfold IsRatLog2 at he0
          by_cases he : exp2.toInt ≥ 0
          · simp only [he, ↓reduceIte, Nat.shiftLeft_eq] at hsc_ge
            by_cases hr : ratLog2 num0 den0 ≥ 0
            · simp only [hr, ↓reduceIte] at he0
              apply int_le_of_not_lt; intro hlt
              have hle_p : 2 ^ ((ratLog2 num0 den0).toNat + 1) ≤ 2 ^ exp2.toInt.toNat :=
                Nat.pow_le_pow_right (by decide) (by omega)
              have := Nat.mul_le_mul_left den0 hle_p
              omega
            · simp only [hr, ↓reduceIte] at he0
              have h1 : den0 ≤ den0 * 2 ^ exp2.toInt.toNat :=
                Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
              have h2 : num0 * 1 ≤ num0 * 2 ^ ((-ratLog2 num0 den0).toNat - 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_pos (by decide))
              omega
          · simp only [he, ↓reduceIte, Nat.shiftLeft_eq] at hsc_ge
            by_cases hr : ratLog2 num0 den0 ≥ 0
            · omega
            · simp only [hr, ↓reduceIte] at he0
              apply int_le_of_not_lt; intro hlt
              have hle_p : 2 ^ (-exp2.toInt).toNat ≤ 2 ^ ((-ratLog2 num0 den0).toNat - 1) :=
                Nat.pow_le_pow_right (by decide) (by omega)
              have := Nat.mul_le_mul_left num0 hle_p
              omega
        omega
      have hdk' : ds'.dp.toInt - (kOrig - exp2.toInt - (sh : Int)) ≤ 768 := by dsimp only [ds', sh] at hstep ⊢; omega
      have hF' := pureDecimalRightShift_faithful hF hstep.1 hstep.2.1 (by omega) hdk'
      dsimp only at hF'
      -- Reconcile `(sc.1, sc.2 * 2^sh)` with `scaleByPow2 num0 den0 (exp2 + sh).toInt`!
      have hF'_sc :
          let sc' := scaleByPow2 num0 den0 (exp2 + BitVec.ofNat 32 sh).toInt
          DecSeqFaithful ds' sc'.1 sc'.2 (kOrig - (exp2 + BitVec.ofNat 32 sh).toInt) := by
        rw [hexp', show kOrig - (exp2.toInt + (sh : Int)) = kOrig - exp2.toInt - (sh : Int) by omega]
        let k' := kOrig - exp2.toInt - (sh : Int)
        have hF1 : DecSeqFaithful ds' (scaleByPow2 num0 den0 exp2.toInt).1
            ((scaleByPow2 num0 den0 exp2.toInt).2 * 2 ^ sh) k' := hF'.1
        change DecSeqFaithful ds' (scaleByPow2 num0 den0 (exp2.toInt + (sh : Int))).1
          (scaleByPow2 num0 den0 (exp2.toInt + (sh : Int))).2 k'
        -- Both `(sc.1, sc.2 * 2^sh)` and `scaleByPow2 num0 den0 (exp2.toInt + sh)` represent the SAME rational!
        have hrat_eq : ∀ (a b c d : Nat), 0 < a → 0 < b → 0 < c → 0 < d →
            a * d = c * b → DecSeqFaithful ds' a b k' → DecSeqFaithful ds' c d k' := by
          intro a b c d ha hb hc hd heq hFa
          refine
            { wf := hFa.wf, nonempty := hFa.nonempty, dp_range := hFa.dp_range
              num_pos := hc, den_pos := hd
              val_le := ?_, exact_of_not_trunc := ?_, strict_of_trunc := ?_, dyadic_le := ?_ }
          · have h1 : ds'.rat.1 * d * b ≤ c * ds'.rat.2 * b := by
              calc ds'.rat.1 * d * b = ds'.rat.1 * b * d := by ac_rfl
                _ ≤ a * ds'.rat.2 * d := Nat.mul_le_mul_right _ hFa.val_le
                _ = (a * d) * ds'.rat.2 := by ac_rfl
                _ = (c * b) * ds'.rat.2 := by rw [heq]
                _ = c * ds'.rat.2 * b := by ac_rfl
            exact Nat.le_of_mul_le_mul_right h1 hb
          · intro ht
            have h1 : ds'.rat.1 * d * b = c * ds'.rat.2 * b := by
              calc ds'.rat.1 * d * b = ds'.rat.1 * b * d := by ac_rfl
                _ = a * ds'.rat.2 * d := by rw [hFa.exact_of_not_trunc ht]
                _ = (a * d) * ds'.rat.2 := by ac_rfl
                _ = (c * b) * ds'.rat.2 := by rw [heq]
                _ = c * ds'.rat.2 * b := by ac_rfl
            exact Nat.eq_of_mul_eq_mul_right hb h1
          · intro ht
            have h1 : ds'.rat.1 * d * b < c * ds'.rat.2 * b := by
              calc ds'.rat.1 * d * b = ds'.rat.1 * b * d := by ac_rfl
                _ < a * ds'.rat.2 * d := Nat.mul_lt_mul_of_pos_right (hFa.strict_of_trunc ht) hd
                _ = (a * d) * ds'.rat.2 := by ac_rfl
                _ = (c * b) * ds'.rat.2 := by rw [heq]
                _ = c * ds'.rat.2 * b := by ac_rfl
            exact Nat.lt_of_mul_lt_mul_right h1
          · intro m hm
            apply hFa.dyadic_le m
            by_cases hk : k' ≥ 0
            · simp only [hk, ↓reduceIte] at hm ⊢
              have h1 : m * 2 ^ k'.toNat * b * d ≤ a * d := by
                calc m * 2 ^ k'.toNat * b * d = m * 2 ^ k'.toNat * d * b := by ac_rfl
                  _ ≤ c * b := Nat.mul_le_mul_right _ hm
                  _ = a * d := heq.symm
              exact Nat.le_of_mul_le_mul_right h1 hd
            · simp only [hk, ↓reduceIte] at hm ⊢
              have h1 : m * b * d ≤ a * 2 ^ (-k').toNat * d := by
                calc m * b * d = m * d * b := by ac_rfl
                  _ ≤ c * 2 ^ (-k').toNat * b := Nat.mul_le_mul_right _ hm
                  _ = (c * b) * 2 ^ (-k').toNat := by ac_rfl
                  _ = (a * d) * 2 ^ (-k').toNat := by rw [heq]
                  _ = a * 2 ^ (-k').toNat * d := by ac_rfl
              exact Nat.le_of_mul_le_mul_right h1 hd
        apply hrat_eq _ _ _ _ hF1.num_pos hF1.den_pos
        · unfold scaleByPow2; split <;> simp [Nat.shiftLeft_eq]
          · exact hnp0
          · exact Nat.mul_pos hnp0 (Nat.pow_pos (by decide))
        · unfold scaleByPow2; split <;> simp [Nat.shiftLeft_eq]
          · exact Nat.mul_pos hdp0 (Nat.pow_pos (by decide))
          · exact hdp0
        · unfold scaleByPow2
          by_cases h1 : exp2.toInt ≥ 0
          · have h2 : exp2.toInt + (sh : Int) ≥ 0 := by omega
            simp only [h1, h2, ↓reduceIte, Nat.shiftLeft_eq]
            have hexp_eq : (exp2.toInt + (sh : Int)).toNat = exp2.toInt.toNat + sh := by omega
            rw [hexp_eq, Nat.pow_add]; ac_rfl
          · by_cases h2 : exp2.toInt + (sh : Int) ≥ 0
            · simp only [h1, h2, ↓reduceIte, Nat.shiftLeft_eq]
              have hp : 2 ^ sh = 2 ^ (-exp2.toInt).toNat * 2 ^ (exp2.toInt + (sh : Int)).toNat := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [hp]; ac_rfl
            · simp only [h1, h2, ↓reduceIte, Nat.shiftLeft_eq]
              have hp : 2 ^ (-exp2.toInt).toNat = 2 ^ (-(exp2.toInt + (sh : Int))).toNat * 2 ^ sh := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [hp]; ac_rfl
        · exact hF1
      have hsh_b : 1 ≤ sh ∧ sh ≤ 60 := ⟨hstep.1, hstep.2.1⟩
      have hdp'_lo : ds.dp.toInt - 19 ≤ ds'.dp.toInt := hstep.2.2.2.2.1
      have hdp'_hi : ds'.dp.toInt ≤ ds.dp.toInt := hstep.2.2.2.2.2.1
      have hmeas' : decLoop1Measure ds' < decLoop1Measure ds := hstep.2.2.2.2.2.2
      have ih := decToF64Loop1_faithful fuel ds' (exp2 + BitVec.ofNat 32 sh) num0 den0 kOrig
        hnp0 hdp0 hF'_sc (by omega) (by omega)
        (by omega) (by rw [hexp']; omega)
        (by omega) hkOrig (by rw [hexp']; omega)
      rcases ih with ⟨ds1, e1, hres, hF1, hdk1, hlo1, hhi1, helo1, hehi1⟩
      exact ⟨ds1, e1, hres, hF1, hdk1, hlo1, hhi1, by omega, by omega⟩
    · simp only [hpos, ↓reduceIte]
      exact ⟨ds, exp2, rfl, hF, hdk, hlo, by omega, Int.le_refl _, by omega⟩

private theorem decSeqFaithful_equiv {ds : PureDecSeq} {a b c d : Nat} {k : Int}
    (hc : 0 < c) (hd : 0 < d) (heq : a * d = c * b)
    (hFa : DecSeqFaithful ds a b k) : DecSeqFaithful ds c d k := by
  have hb := hFa.den_pos
  refine
    { wf := hFa.wf, nonempty := hFa.nonempty, dp_range := hFa.dp_range
      num_pos := hc, den_pos := hd
      val_le := ?_, exact_of_not_trunc := ?_, strict_of_trunc := ?_, dyadic_le := ?_ }
  · have h1 : ds.rat.1 * d * b ≤ c * ds.rat.2 * b := by
      calc ds.rat.1 * d * b = ds.rat.1 * b * d := by ac_rfl
        _ ≤ a * ds.rat.2 * d := Nat.mul_le_mul_right _ hFa.val_le
        _ = (a * d) * ds.rat.2 := by ac_rfl
        _ = (c * b) * ds.rat.2 := by rw [heq]
        _ = c * ds.rat.2 * b := by ac_rfl
    exact Nat.le_of_mul_le_mul_right h1 hb
  · intro ht
    have h1 : ds.rat.1 * d * b = c * ds.rat.2 * b := by
      calc ds.rat.1 * d * b = ds.rat.1 * b * d := by ac_rfl
        _ = a * ds.rat.2 * d := by rw [hFa.exact_of_not_trunc ht]
        _ = (a * d) * ds.rat.2 := by ac_rfl
        _ = (c * b) * ds.rat.2 := by rw [heq]
        _ = c * ds.rat.2 * b := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_right hb h1
  · intro ht
    have h1 : ds.rat.1 * d * b < c * ds.rat.2 * b := by
      calc ds.rat.1 * d * b = ds.rat.1 * b * d := by ac_rfl
        _ < a * ds.rat.2 * d := Nat.mul_lt_mul_of_pos_right (hFa.strict_of_trunc ht) hd
        _ = (a * d) * ds.rat.2 := by ac_rfl
        _ = (c * b) * ds.rat.2 := by rw [heq]
        _ = c * ds.rat.2 * b := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right h1
  · intro m hm
    apply hFa.dyadic_le m
    by_cases hk : k ≥ 0
    · simp only [hk, ↓reduceIte] at hm ⊢
      have h1 : m * 2 ^ k.toNat * b * d ≤ a * d := by
        calc m * 2 ^ k.toNat * b * d = m * 2 ^ k.toNat * d * b := by ac_rfl
          _ ≤ c * b := Nat.mul_le_mul_right _ hm
          _ = a * d := heq.symm
      exact Nat.le_of_mul_le_mul_right h1 hd
    · simp only [hk, ↓reduceIte] at hm ⊢
      have h1 : m * b * d ≤ a * 2 ^ (-k).toNat * d := by
        calc m * b * d = m * d * b := by ac_rfl
          _ ≤ c * 2 ^ (-k).toNat * b := Nat.mul_le_mul_right _ hm
          _ = (c * b) * 2 ^ (-k).toNat := by ac_rfl
          _ = (a * d) * 2 ^ (-k).toNat := by rw [heq]
          _ = a * 2 ^ (-k).toNat * d := by ac_rfl
      exact Nat.le_of_mul_le_mul_right h1 hd

private theorem scaleByPow2_pos {num0 den0 : Nat} (hn : 0 < num0) (hd : 0 < den0) (e : Int) :
    0 < (scaleByPow2 num0 den0 e).1 ∧ 0 < (scaleByPow2 num0 den0 e).2 := by
  unfold scaleByPow2; split <;> simp [Nat.shiftLeft_eq]
  · exact ⟨hn, Nat.mul_pos hd (Nat.pow_pos (by decide))⟩
  · exact ⟨Nat.mul_pos hn (Nat.pow_pos (by decide)), hd⟩

private theorem scaleByPow2_shift_left (num0 den0 : Nat) (e : Int) (sh : Nat) :
    (scaleByPow2 num0 den0 e).1 * 2 ^ sh * (scaleByPow2 num0 den0 (e - (sh : Int))).2 =
      (scaleByPow2 num0 den0 (e - (sh : Int))).1 * (scaleByPow2 num0 den0 e).2 := by
  unfold scaleByPow2
  by_cases h1 : e ≥ 0
  · by_cases h2 : e - (sh : Int) ≥ 0
    · simp only [h1, h2, ↓reduceIte, Nat.shiftLeft_eq]
      have hp : 2 ^ e.toNat = 2 ^ (e - (sh : Int)).toNat * 2 ^ sh := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hp]; ac_rfl
    · simp only [h1, h2, ↓reduceIte, Nat.shiftLeft_eq]
      have hp : 2 ^ sh = 2 ^ (-(e - (sh : Int))).toNat * 2 ^ e.toNat := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hp]; ac_rfl
  · have h2 : ¬(e - (sh : Int) ≥ 0) := by omega
    simp only [h1, h2, ↓reduceIte, Nat.shiftLeft_eq]
    have hp : 2 ^ (-(e - (sh : Int))).toNat = 2 ^ (-e).toNat * 2 ^ sh := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hp]; ac_rfl

private theorem scaleByPow2_shift_right (num0 den0 : Nat) (e : Int) (sh : Nat) :
    (scaleByPow2 num0 den0 e).1 * (scaleByPow2 num0 den0 (e + (sh : Int))).2 =
      (scaleByPow2 num0 den0 (e + (sh : Int))).1 * ((scaleByPow2 num0 den0 e).2 * 2 ^ sh) := by
  unfold scaleByPow2
  by_cases h1 : e ≥ 0
  · have h2 : e + (sh : Int) ≥ 0 := by omega
    simp only [h1, h2, ↓reduceIte, Nat.shiftLeft_eq]
    have hp : 2 ^ (e + (sh : Int)).toNat = 2 ^ e.toNat * 2 ^ sh := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hp]; ac_rfl
  · by_cases h2 : e + (sh : Int) ≥ 0
    · simp only [h1, h2, ↓reduceIte, Nat.shiftLeft_eq]
      have hp : 2 ^ sh = 2 ^ (-e).toNat * 2 ^ (e + (sh : Int)).toNat := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hp]; ac_rfl
    · simp only [h1, h2, ↓reduceIte, Nat.shiftLeft_eq]
      have hp : 2 ^ (-e).toNat = 2 ^ (-(e + (sh : Int))).toNat * 2 ^ sh := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hp]; ac_rfl

private theorem decToF64Loop2_faithful :
    ∀ (fuel : Nat) (ds : PureDecSeq) (exp2 : BitVec 32) (num0 den0 : Nat) (kOrig : Int),
      0 < num0 → 0 < den0 →
      (let sc := scaleByPow2 num0 den0 exp2.toInt
       DecSeqFaithful ds sc.1 sc.2 (kOrig - exp2.toInt)) →
      -324 ≤ ds.dp.toInt → ds.dp.toInt ≤ 0 →
      -100000 + 60 * (decLoop2Measure ds : Int) ≤ exp2.toInt → exp2.toInt ≤ 100000 →
      decLoop2Measure ds ≤ fuel →
      ds.dp.toInt - (kOrig - exp2.toInt) ≤ 768 →
      ∃ ds2 e2,
        decToF64Loop2 fuel ds exp2 = some (ds2, e2) ∧
        (let sc2 := scaleByPow2 num0 den0 e2.toInt
         DecSeqFaithful ds2 sc2.1 sc2.2 (kOrig - e2.toInt)) ∧
        ds2.dp = 0#32 ∧ ds2.digits.getD 0 0 > 4 ∧
        exp2.toInt - 60 * (decLoop2Measure ds : Int) ≤ e2.toInt ∧ e2.toInt ≤ exp2.toInt
  | 0, ds, exp2, _, _, _, _, _, hF, _, hhi, _, _, hmeas, _ => by
    have hdone : ds.dp = 0#32 ∧ ds.digits.getD 0 0 > 4 := by
      unfold decLoop2Measure at hmeas
      by_cases hc : ds.dp.toInt > 0 ∨ (ds.dp.toInt = 0 ∧ ds.digits.getD 0 0 > 4)
      · rcases hc with hgt | ⟨h0, hd⟩
        · omega
        · refine ⟨?_, hd⟩
          have h1 : ds.dp = BitVec.ofInt 32 ds.dp.toInt := (BitVec.ofInt_toInt).symm
          rw [h1, h0]; rfl
      · simp only [hc, ↓reduceIte] at hmeas
        split at hmeas
        · split at hmeas <;> omega
        · split at hmeas
          · split at hmeas <;> omega
          · omega
    exact ⟨ds, exp2, rfl, hF, hdone.1, hdone.2, by omega, Int.le_refl _⟩
  | fuel + 1, ds, exp2, num0, den0, kOrig, hnp0, hdp0, hF, hlo, hhi, helo, hehi, hmeas, hdk => by
    unfold decToF64Loop2
    have hlt1 : ds.dp.toInt < 1 := by omega
    simp only [hlt1, ↓reduceIte]
    by_cases hdone : ds.dp = 0#32 ∧ ds.digits.getD 0 0 > 4
    · have hbeq0 : (ds.dp == 0#32) = true := by simp [hdone.1]
      simp only [hbeq0, ↓reduceIte, hdone.2]
      exact ⟨ds, exp2, rfl, hF, hdone.1, hdone.2, by omega, Int.le_refl _⟩
    · have hstep := decLoop2_step_measure hF.wf hF.nonempty hlo hhi hdone
      dsimp only at hstep
      have hstep_run : ∀ (sh : Nat), 1 ≤ sh → sh ≤ 60 →
          let ds' := pureDecimalLeftShift ds sh
          ds.dp.toInt ≤ ds'.dp.toInt → ds'.dp.toInt ≤ 0 →
          decLoop2Measure ds' < decLoop2Measure ds →
          ∃ ds2 e2,
            (if ds'.dp.toInt > 2047 then none
             else decToF64Loop2 fuel ds' (exp2 - BitVec.ofNat 32 sh)) = some (ds2, e2) ∧
            (let sc2 := scaleByPow2 num0 den0 e2.toInt
             DecSeqFaithful ds2 sc2.1 sc2.2 (kOrig - e2.toInt)) ∧
            ds2.dp = 0#32 ∧ ds2.digits.getD 0 0 > 4 ∧
            exp2.toInt - 60 * (decLoop2Measure ds : Int) ≤ e2.toInt ∧ e2.toInt ≤ exp2.toInt := by
        intro sh hs1 hs60 ds' hdplo' hdphi' hmeas'
        have hnot_ovf : ¬(ds'.dp.toInt > 2047) := by omega
        simp only [hnot_ovf, ↓reduceIte]
        have hself := pureDecimalLeftShift_approx_self hF.wf hF.nonempty hs1 hs60 (by omega) (by omega)
        dsimp only at hself
        have hdk' : ds'.dp.toInt - (kOrig - exp2.toInt + (sh : Int)) ≤ 768 := by dsimp only [ds']; omega
        have hF' := pureDecimalLeftShift_faithful hF hs1 hs60 (by omega) hdk'
        dsimp only at hF'
        have hexp' : (exp2 - BitVec.ofNat 32 sh).toInt = exp2.toInt - (sh : Int) :=
          bv32_sub_ofNat_toInt_small exp2 sh (by omega) (by omega)
        have hF'_sc :
            let sc' := scaleByPow2 num0 den0 (exp2 - BitVec.ofNat 32 sh).toInt
            DecSeqFaithful ds' sc'.1 sc'.2 (kOrig - (exp2 - BitVec.ofNat 32 sh).toInt) := by
          rw [hexp', show kOrig - (exp2.toInt - (sh : Int)) = kOrig - exp2.toInt + (sh : Int) by omega]
          have hp := scaleByPow2_pos hnp0 hdp0 (exp2.toInt - (sh : Int))
          exact decSeqFaithful_equiv hp.1 hp.2 (scaleByPow2_shift_left num0 den0 exp2.toInt sh) hF'.1
        have ih := decToF64Loop2_faithful fuel ds' (exp2 - BitVec.ofNat 32 sh) num0 den0 kOrig
          hnp0 hdp0 hF'_sc (by omega) hdphi' (by omega) (by omega) (by omega) (by rw [hexp']; omega)
        rcases ih with ⟨ds2, e2, hres, hF2, hdp2, hd02, helo2, hehi2⟩
        exact ⟨ds2, e2, hres, hF2, hdp2, hd02, by omega, by omega⟩
      by_cases hdp0_eq : ds.dp = 0#32
      · have hbeq0 : (ds.dp == 0#32) = true := by simp [hdp0_eq]
        have hnot_gt4 : ¬(ds.digits.getD 0 0 > 4) := fun h => hdone ⟨hdp0_eq, h⟩
        simp only [hbeq0, ↓reduceIte, hnot_gt4] at hstep ⊢
        exact hstep_run _ hstep.1 hstep.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2.1 hstep.2.2.2.2.2.2
      · have hbeq0 : (ds.dp == 0#32) = false := beq_false_of_ne hdp0_eq
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        exact hstep_run _ hstep.1 hstep.2.1 hstep.2.2.2.2.1 hstep.2.2.2.2.2.1 hstep.2.2.2.2.2.2

private theorem decToF64Loop3_faithful (num0 den0 : Nat) (kOrig : Int)
    (hnp0 : 0 < num0) (hdp0 : 0 < den0) (hkOrig : -1075 ≤ kOrig) :
    ∀ (fuel : Nat) (ds : PureDecSeq) (e2 : BitVec 32),
      (let sc := scaleByPow2 num0 den0 (e2.toInt + 1)
       DecSeqFaithful ds sc.1 sc.2 (kOrig - (e2.toInt + 1))) →
      -2028 ≤ ds.dp.toInt → ds.dp.toInt ≤ 0 →
      -2000 ≤ e2.toInt → e2.toInt ≤ 2000 →
      e2.toInt + 60 * (fuel : Int) ≥ -1022 →
      ds.dp.toInt - 19 * (fuel : Int) ≥ -2028 →
      let res := decToF64Loop3 fuel ds e2
      (let sc3 := scaleByPow2 num0 den0 (res.2.toInt + 1)
       DecSeqFaithful res.1 sc3.1 sc3.2 (kOrig - (res.2.toInt + 1))) ∧
      res.1.dp.toInt ≤ 0 ∧
      res.2.toInt = max (-1022) e2.toInt := by
  intro fuel
  induction fuel with
  | zero =>
    intro ds e2 hF _ hdp_hi _ _ hfuel _
    dsimp only [decToF64Loop3]
    exact ⟨hF, hdp_hi, by omega⟩
  | succ fuel ih_rec =>
    intro ds e2 hF hdp_lo hdp_hi helo hehi hfuel hdp_room
    by_cases hlt : e2.toInt < -1022
    · have hdiff_toNat : ((-1022 : BitVec 32) - e2).toNat = (-1022 - e2.toInt).toNat := by
        have h1 : (-1022 : BitVec 32) - e2 = BitVec.ofInt 32 (-1022 - e2.toInt) := by
          have ha : (-1022 : BitVec 32) = BitVec.ofInt 32 (-1022) := rfl
          have hb : -e2 = BitVec.ofInt 32 (-e2.toInt) := by
            apply BitVec.eq_of_toInt_eq
            rw [BitVec.toInt_neg_of_ne_intMin, BitVec.toInt_ofInt,
              Int.bmod_eq_of_le (by omega) (by omega)]
            intro heq
            have := congrArg BitVec.toInt heq
            have hmin : (BitVec.intMin 32).toInt = -2147483648 := by decide
            omega
          rw [BitVec.sub_eq_add_neg, ha, hb]
          apply BitVec.eq_of_toInt_eq
          rw [bv32_toInt_add_small (-1022) (-e2.toInt) (by omega) (by omega),
            BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
          omega
        rw [h1]
        have h2 : BitVec.ofInt 32 (-1022 - e2.toInt) = BitVec.ofNat 32 (-1022 - e2.toInt).toNat := by
          have heq : -1022 - e2.toInt = ((-1022 - e2.toInt).toNat : Int) := by omega
          rw [heq]; rfl
        rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨sh, hsh_eq⟩ : ∃ sh : Nat,
          sh = (if ((-1022 : BitVec 32) - e2).toNat < 60 then ((-1022 : BitVec 32) - e2).toNat else 60) :=
        ⟨_, rfl⟩
      have hsh_cases :
          (sh = (-1022 - e2.toInt).toNat ∧ (-1022 - e2.toInt).toNat < 60) ∨
          (sh = 60 ∧ 60 ≤ (-1022 - e2.toInt).toNat) := by
        by_cases h60 : ((-1022 : BitVec 32) - e2).toNat < 60
        · left; refine ⟨?_, by omega⟩; rw [hsh_eq]; simp only [h60, ↓reduceIte]; exact hdiff_toNat
        · right; refine ⟨?_, by omega⟩; rw [hsh_eq]; simp only [h60, ↓reduceIte]
      have hsh_b : 1 ≤ sh ∧ sh ≤ 60 := by
        rcases hsh_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have he'_le : e2.toInt + (sh : Int) ≤ -1022 := by
        rcases hsh_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      obtain ⟨ds', hds'_eq⟩ : ∃ ds' : PureDecSeq, ds' = pureDecimalRightShift ds sh := ⟨_, rfl⟩
      obtain ⟨e2', he2'_eq⟩ : ∃ e2' : BitVec 32, e2' = e2 + BitVec.ofNat 32 sh := ⟨_, rfl⟩
      have hstep : decToF64Loop3 (fuel + 1) ds e2 = decToF64Loop3 fuel ds' e2' := by
        simp only [decToF64Loop3, hlt, ↓reduceIte]
        rw [← hsh_eq, ← hds'_eq, ← he2'_eq]
      have hself := pureDecimalRightShift_approx_self hF.wf hF.nonempty hsh_b.1 hsh_b.2 (by omega) (by omega)
      have hdp'_lo : ds.dp.toInt - 19 ≤ ds'.dp.toInt := by rw [hds'_eq]; exact hself.2.2.2.1
      have hdp'_hi : ds'.dp.toInt ≤ ds.dp.toInt := by rw [hds'_eq]; exact hself.2.2.2.2
      clear hself
      have he' : e2'.toInt = e2.toInt + (sh : Int) := by
        rw [he2'_eq]; exact bv32_add_ofNat_toInt_small e2 sh (by omega) (by omega)
      have hdk' : (pureDecimalRightShift ds sh).dp.toInt - (kOrig - (e2.toInt + 1) - (sh : Int)) ≤ 768 := by
        rw [← hds'_eq]; omega
      have hF' := pureDecimalRightShift_faithful hF hsh_b.1 hsh_b.2 (by omega) hdk'
      have hF'_1 : DecSeqFaithful ds' (scaleByPow2 num0 den0 (e2.toInt + 1)).1
          ((scaleByPow2 num0 den0 (e2.toInt + 1)).2 * 2 ^ sh) (kOrig - (e2.toInt + 1) - (sh : Int)) := by
        rw [hds'_eq]; exact hF'.1
      clear hF'
      have hF'_sc :
          DecSeqFaithful ds' (scaleByPow2 num0 den0 (e2'.toInt + 1)).1
            (scaleByPow2 num0 den0 (e2'.toInt + 1)).2 (kOrig - (e2'.toInt + 1)) := by
        rw [he', show e2.toInt + (sh : Int) + 1 = (e2.toInt + 1) + (sh : Int) by omega,
          show kOrig - ((e2.toInt + 1) + (sh : Int)) = kOrig - (e2.toInt + 1) - (sh : Int) by omega]
        have hp := scaleByPow2_pos hnp0 hdp0 ((e2.toInt + 1) + (sh : Int))
        exact decSeqFaithful_equiv hp.1 hp.2 (scaleByPow2_shift_right num0 den0 (e2.toInt + 1) sh) hF'_1
      have hfuel' : e2'.toInt + 60 * (fuel : Int) ≥ -1022 := by
        rw [he']; rcases hsh_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have ih := ih_rec ds' e2' hF'_sc (by omega) (by omega) (by omega) (by omega) hfuel' (by omega)
      dsimp only at ih ⊢
      rw [hstep]
      refine ⟨ih.1, ih.2.1, ?_⟩
      rw [ih.2.2, he']; omega
    · have hstep : decToF64Loop3 (fuel + 1) ds e2 = (ds, e2) := by
        simp only [decToF64Loop3, hlt, ↓reduceIte]
      dsimp only
      rw [hstep]
      dsimp only
      exact ⟨hF, hdp_hi, by omega⟩

private theorem decToF64_e2_bounds {num0 den0 : Nat} {e0 kOrig : Int}
    {ds2 : PureDecSeq} {e2Raw e2 : BitVec 32}
    (hnp0 : 0 < num0) (hdp0 : 0 < den0)
    (he0 : IsRatLog2 num0 den0 e0)
    (hkOrig : kOrig = max (-1075) (e0 - 53))
    (hF2 : DecSeqFaithful ds2 (scaleByPow2 num0 den0 e2Raw.toInt).1
      (scaleByPow2 num0 den0 e2Raw.toInt).2 (kOrig - e2Raw.toInt))
    (hdp2 : ds2.dp = 0#32)
    (hd02 : 5 ≤ ds2.digits.getD 0 0)
    (he2_toInt : e2.toInt = e2Raw.toInt - 1) :
    e2.toInt ≤ e0 ∧ (e2.toInt = e0 ∨ (e2.toInt < -1022 ∧ e0 < -1022)) := by
  have he2_le_e0 : e2.toInt ≤ e0 := by
    have hhd := decSeq_rat_ge_head hF2.nonempty
    have hdp2_int : ds2.dp.toInt = 0 := by rw [hdp2]; rfl
    simp only [hdp2_int, show ¬((0 : Int) - 1 ≥ 0) by decide, ↓reduceIte,
      show (1 - (0 : Int)).toNat = 1 by decide, Nat.pow_one] at hhd
    have hhalf : ds2.rat.2 ≤ 2 * ds2.rat.1 := by
      have h1 : ds2.rat.2 * 5 ≤ ds2.rat.2 * ds2.digits.getD 0 0 := Nat.mul_le_mul_left _ hd02
      omega
    have hsc_half : (scaleByPow2 num0 den0 e2Raw.toInt).2 ≤
        2 * (scaleByPow2 num0 den0 e2Raw.toInt).1 := by
      have h1 : (scaleByPow2 num0 den0 e2Raw.toInt).2 * ds2.rat.2 ≤
          2 * (scaleByPow2 num0 den0 e2Raw.toInt).1 * ds2.rat.2 := by
        calc (scaleByPow2 num0 den0 e2Raw.toInt).2 * ds2.rat.2
            = ds2.rat.2 * (scaleByPow2 num0 den0 e2Raw.toInt).2 := Nat.mul_comm _ _
          _ ≤ 2 * ds2.rat.1 * (scaleByPow2 num0 den0 e2Raw.toInt).2 := Nat.mul_le_mul_right _ hhalf
          _ = 2 * (ds2.rat.1 * (scaleByPow2 num0 den0 e2Raw.toInt).2) := Nat.mul_assoc _ _ _
          _ ≤ 2 * ((scaleByPow2 num0 den0 e2Raw.toInt).1 * ds2.rat.2) := Nat.mul_le_mul_left 2 hF2.val_le
          _ = 2 * (scaleByPow2 num0 den0 e2Raw.toInt).1 * ds2.rat.2 := (Nat.mul_assoc _ _ _).symm
      exact Nat.le_of_mul_le_mul_right h1 (decSeq_rat_pos hF2.wf hF2.nonempty).2
    have hge_e2 : if e2.toInt ≥ 0 then den0 * 2 ^ e2.toInt.toNat ≤ num0
        else den0 ≤ num0 * 2 ^ (-e2.toInt).toNat := by
      unfold scaleByPow2 at hsc_half
      by_cases hr : e2Raw.toInt ≥ 0
      · simp only [hr, ↓reduceIte, Nat.shiftLeft_eq] at hsc_half
        by_cases he : e2.toInt ≥ 0
        · simp only [he, ↓reduceIte]
          rw [show e2Raw.toInt.toNat = e2.toInt.toNat + 1 by omega, Nat.pow_succ] at hsc_half
          have h1 : den0 * 2 ^ e2.toInt.toNat * 2 ≤ num0 * 2 := by
            rw [Nat.mul_assoc] at *; omega
          exact Nat.le_of_mul_le_mul_right h1 (by decide)
        · simp only [he, ↓reduceIte]
          rw [show e2Raw.toInt = 0 by omega] at hsc_half
          simp only [show (0 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at hsc_half
          rw [show (-e2.toInt).toNat = 1 by omega, Nat.pow_one, Nat.mul_comm]
          exact hsc_half
      · have he : ¬(e2.toInt ≥ 0) := by omega
        simp only [hr, ↓reduceIte, Nat.shiftLeft_eq] at hsc_half
        simp only [he, ↓reduceIte]
        rw [show (-e2.toInt).toNat = (-e2Raw.toInt).toNat + 1 by omega, Nat.pow_succ,
          ← Nat.mul_assoc, Nat.mul_comm _ 2]
        exact hsc_half
    unfold IsRatLog2 at he0
    apply int_le_of_not_lt; intro hlt
    by_cases hr : e0 ≥ 0
    · have he : e2.toInt ≥ 0 := by omega
      simp only [hr, ↓reduceIte] at he0
      simp only [he, ↓reduceIte] at hge_e2
      have := Nat.mul_le_mul_left den0 (Nat.pow_le_pow_right (n := 2) (by decide) (show e0.toNat + 1 ≤ e2.toInt.toNat by omega))
      omega
    · simp only [hr, ↓reduceIte] at he0
      by_cases he : e2.toInt ≥ 0
      · simp only [he, ↓reduceIte] at hge_e2
        have h1 : den0 ≤ den0 * 2 ^ e2.toInt.toNat := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        have h2 : num0 ≤ num0 * 2 ^ ((-e0).toNat - 1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        omega
      · simp only [he, ↓reduceIte] at hge_e2
        have := Nat.mul_le_mul_left num0 (Nat.pow_le_pow_right (n := 2) (by decide) (show (-e2.toInt).toNat ≤ (-e0).toNat - 1 by omega))
        omega
  refine ⟨he2_le_e0, ?_⟩
  have hds2_lt1 : ds2.rat.1 < ds2.rat.2 := by
    have h := decSeq_rat_lt_pow10 hF2.wf
    have hdp2_int : ds2.dp.toInt = 0 := by rw [hdp2]; rfl
    simp only [hdp2_int, show (0 : Int) ≥ 0 by decide, ↓reduceIte,
      show (0 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at h
    exact h
  by_cases hk2 : kOrig - e2Raw.toInt ≤ 0
  · left
    have hF2_0 := decSeqFaithful_weaken_k hF2 hk2
    have hsc_lt1 : (scaleByPow2 num0 den0 e2Raw.toInt).1 < (scaleByPow2 num0 den0 e2Raw.toInt).2 := by
      apply Nat.lt_of_not_ge; intro hge
      have h := hF2_0.dyadic_le 1
      simp only [show (0 : Int) ≥ 0 by decide, ↓reduceIte,
        show (0 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one, Nat.one_mul] at h
      have := h hge; omega
    have he0_le_e2 : e0 ≤ e2.toInt := by
      unfold scaleByPow2 at hsc_lt1
      unfold IsRatLog2 at he0
      apply int_le_of_not_lt; intro hlt
      by_cases hr : e2Raw.toInt ≥ 0
      · have he0p : e0 ≥ 0 := by omega
        simp only [hr, ↓reduceIte, Nat.shiftLeft_eq] at hsc_lt1
        simp only [he0p, ↓reduceIte] at he0
        have := Nat.mul_le_mul_left den0 (Nat.pow_le_pow_right (n := 2) (by decide) (show e2Raw.toInt.toNat ≤ e0.toNat by omega))
        omega
      · simp only [hr, ↓reduceIte, Nat.shiftLeft_eq] at hsc_lt1
        by_cases he0p : e0 ≥ 0
        · simp only [he0p, ↓reduceIte] at he0
          have h1 : den0 ≤ den0 * 2 ^ e0.toNat := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
          have h2 : num0 ≤ num0 * 2 ^ (-e2Raw.toInt).toNat := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
          omega
        · simp only [he0p, ↓reduceIte] at he0
          have := Nat.mul_le_mul_left num0 (Nat.pow_le_pow_right (n := 2) (by decide) (show (-e0).toNat ≤ (-e2Raw.toInt).toNat by omega))
          omega
    omega
  · right
    have hk_pos : kOrig - e2Raw.toInt ≥ 0 := by omega
    have hsc_lt : (scaleByPow2 num0 den0 e2Raw.toInt).1 <
        (scaleByPow2 num0 den0 e2Raw.toInt).2 * 2 ^ (kOrig - e2Raw.toInt).toNat := by
      apply Nat.lt_of_not_ge; intro hge
      have h := hF2.dyadic_le 1
      simp only [hk_pos, ↓reduceIte, Nat.one_mul] at h
      have h1 := h (by rw [Nat.mul_comm]; exact hge)
      have h2 : ds2.rat.2 ≤ 2 ^ (kOrig - e2Raw.toInt).toNat * ds2.rat.2 := by
        rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      omega
    have he0_lt_k : e0 < kOrig := by
      have hrel := scaleByPow2_shift_right num0 den0 e2Raw.toInt (kOrig - e2Raw.toInt).toNat
      rw [show e2Raw.toInt + ((kOrig - e2Raw.toInt).toNat : Int) = kOrig by omega] at hrel
      have hsc_k_lt : (scaleByPow2 num0 den0 kOrig).1 < (scaleByPow2 num0 den0 kOrig).2 := by
        have h1 : (scaleByPow2 num0 den0 kOrig).1 * ((scaleByPow2 num0 den0 e2Raw.toInt).2 * 2 ^ (kOrig - e2Raw.toInt).toNat) <
            (scaleByPow2 num0 den0 kOrig).2 * ((scaleByPow2 num0 den0 e2Raw.toInt).2 * 2 ^ (kOrig - e2Raw.toInt).toNat) := by
          rw [← hrel, Nat.mul_comm (scaleByPow2 num0 den0 kOrig).2]
          exact Nat.mul_lt_mul_of_pos_right hsc_lt (scaleByPow2_pos hnp0 hdp0 kOrig).2
        exact Nat.lt_of_mul_lt_mul_right h1
      unfold scaleByPow2 at hsc_k_lt
      unfold IsRatLog2 at he0
      apply int_lt_of_not_ge; intro hge
      by_cases hk0 : kOrig ≥ 0
      · have he0p : e0 ≥ 0 := by omega
        simp only [hk0, ↓reduceIte, Nat.shiftLeft_eq] at hsc_k_lt
        simp only [he0p, ↓reduceIte] at he0
        have := Nat.mul_le_mul_left den0 (Nat.pow_le_pow_right (n := 2) (by decide) (show kOrig.toNat ≤ e0.toNat by omega))
        omega
      · simp only [hk0, ↓reduceIte, Nat.shiftLeft_eq] at hsc_k_lt
        by_cases he0p : e0 ≥ 0
        · simp only [he0p, ↓reduceIte] at he0
          have h1 : den0 ≤ den0 * 2 ^ e0.toNat := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
          have h2 : num0 ≤ num0 * 2 ^ (-kOrig).toNat := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
          omega
        · simp only [he0p, ↓reduceIte] at he0
          have := Nat.mul_le_mul_left num0 (Nat.pow_le_pow_right (n := 2) (by decide) (show (-e0).toNat ≤ (-kOrig).toNat by omega))
          omega
    omega

private theorem decToF64_dp4_le16 {ds3 : PureDecSeq}
    (hwf3 : ds3.WF)
    (hdp3_le0 : ds3.dp.toInt ≤ 0)
    (happrox4 : DecSeqApprox (pureDecimalLeftShift ds3 53) (ds3.rat.1 * 2 ^ 53) ds3.rat.2) :
    (pureDecimalLeftShift ds3 53).dp.toInt ≤ 16 := by
  let ds4 := pureDecimalLeftShift ds3 53
  have hlt3 := decSeq_rat_lt_pow10 hwf3
  have h3_lt1 : ds3.rat.1 < ds3.rat.2 := by
    by_cases h0 : ds3.dp.toInt ≥ 0
    · have hdp0 : ds3.dp.toInt = 0 := by omega
      simp only [hdp0, show (0 : Int) ≥ 0 by decide, ↓reduceIte,
        show (0 : Int).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one] at hlt3
      exact hlt3
    · simp only [h0, ↓reduceIte] at hlt3
      have h1 : ds3.rat.1 ≤ ds3.rat.1 * 10 ^ (-ds3.dp.toInt).toNat :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      omega
  have h253_lt : 2 ^ 53 < 10 ^ 16 := by decide
  apply int_le_of_not_lt; intro hgt16
  have hge4 := decSeq_rat_ge_pow10_pred happrox4.wf happrox4.nonempty
  simp only [show (pureDecimalLeftShift ds3 53).dp.toInt - 1 ≥ 0 by omega, ↓reduceIte] at hge4
  have h16_le : 10 ^ 16 ≤ 10 ^ (ds4.dp.toInt - 1).toNat :=
    Nat.pow_le_pow_right (by decide) (by dsimp only [ds4]; omega)
  have hrpos4 := decSeq_rat_pos happrox4.wf happrox4.nonempty
  have h1 : ds4.rat.2 * 10 ^ 16 * ds3.rat.2 ≤ ds3.rat.1 * 2 ^ 53 * ds4.rat.2 := by
    calc ds4.rat.2 * 10 ^ 16 * ds3.rat.2
        ≤ ds4.rat.2 * 10 ^ (ds4.dp.toInt - 1).toNat * ds3.rat.2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16_le)
      _ ≤ ds4.rat.1 * ds3.rat.2 := Nat.mul_le_mul_right _ hge4
      _ ≤ ds3.rat.1 * 2 ^ 53 * ds4.rat.2 := happrox4.val_le
  have h2 : ds3.rat.1 * 2 ^ 53 * ds4.rat.2 < ds3.rat.2 * 10 ^ 16 * ds4.rat.2 :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h3_lt1 h253_lt) hrpos4.2
  have ha : ds4.rat.2 * 10 ^ 16 * ds3.rat.2 = ds3.rat.2 * 10 ^ 16 * ds4.rat.2 := by
    rw [Nat.mul_comm ds4.rat.2, Nat.mul_right_comm, Nat.mul_comm ds3.rat.2]
  omega

private theorem bv32_bexp_add1_zeroExtend {e3 : BitVec 32} {e0 : Int}
    (he3 : e3.toInt = e0) (hlo : -1022 ≤ e0) (hhi : e0 ≤ 1023) :
    (e3 + 1024#32).toInt = e0 + 1024 ∧
    BitVec.zeroExtend 64 (1023#32 + (e3 + 1#32)) = BitVec.ofNat 64 (e0 + 1024).toNat := by
  have he3_1024 : (e3 + 1024#32).toInt = e0 + 1024 := by
    rw [← he3]; exact bv32_add_ofNat_toInt_small e3 1024 (by omega) (by decide)
  refine ⟨he3_1024, ?_⟩
  have hsum : (1023#32 + (e3 + 1#32)) = BitVec.ofNat 32 (e0 + 1024).toNat := by
    apply BitVec.eq_of_toInt_eq
    have h1 : (e3 + 1#32).toInt = e0 + 1 := by
      rw [← he3]; exact bv32_add_ofNat_toInt_small e3 1 (by omega) (by decide)
    have h2 : (1023#32 + (e3 + 1#32)).toInt = e0 + 1024 := by
      rw [BitVec.add_comm]
      have := bv32_add_ofNat_toInt_small (e3 + 1#32) 1023 (by omega) (by decide)
      rw [h1] at this; omega
    rw [h2, bv32_ofNat_eq_ofInt, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  rw [hsum]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : (e0 + 1024).toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : (e0 + 1024).toNat < 2 ^ 64)]

private theorem bv32_bexp_zeroExtend {e3 : BitVec 32} {e0 : Int}
    (he3 : e3.toInt = e0) (he3_1023 : (e3 + 1023#32).toInt = e3.toInt + 1023)
    (hlo : -1022 ≤ e0) (hhi : e0 ≤ 1023) :
    BitVec.zeroExtend 64 (1023#32 + e3) = BitVec.ofNat 64 (e0 + 1023).toNat := by
  have hsum : (1023#32 + e3) = BitVec.ofNat 32 (e0 + 1023).toNat := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.add_comm, he3_1023, he3, bv32_ofNat_eq_ofInt, BitVec.toInt_ofInt,
      Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  rw [hsum]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : (e0 + 1023).toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : (e0 + 1023).toNat < 2 ^ 64)]

private theorem decToF64_pack_tail {e0 : Int} {e3 : BitVec 32} {ds3 ds4 : PureDecSeq}
    {sc4 : Nat × Nat} {q : Nat}
    (hF4 : DecSeqFaithful ds4 sc4.1 sc4.2 (-1))
    (hsc4_pos : 0 < sc4.1 ∧ 0 < sc4.2)
    (hq_def : q = rneQuot sc4.1 sc4.2)
    (hround4_eq : pureDecimalRound ds4 = BitVec.ofNat 64 q)
    (hdp4_le16 : ds4.dp.toInt ≤ 16)
    (hds3_le_ds4 : ds3.dp.toInt ≤ ds4.dp.toInt)
    (hds3_dp0_of_ge : ¬(e0 < -1022) → ds3.dp.toInt = 0)
    (he3_eq : e3.toInt = max (-1022) e0)
    (he3_1023 : (e3 + 1023#32).toInt = e3.toInt + 1023)
    (he0_le1023 : e0 ≤ 1023)
    (hqb : (e0 < -1022 → q ≤ 2 ^ 52) ∧ (¬(e0 < -1022) → 2 ^ 52 ≤ q ∧ q ≤ 2 ^ 53)) :
    (let m0 := pureDecimalRound ds4
     if (m0 >>> 53) != 0#64 then
       let ds5 := pureDecimalRightShift ds4 1
       let m1 := pureDecimalRound ds5
       if (e3 + 1024#32).toInt > 2046 then f64PosInf
       else
         let e4 := e3 + 1#32
         let mantLow := m1 &&& 0xfffffffffffff#64
         let bexp : BitVec 32 := (if (m1 >>> 52) != 0#64 then 1023#32 else 1022#32) + e4
         (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
     else
       let mantLow := m0 &&& 0xfffffffffffff#64
       let bexp : BitVec 32 := (if (m0 >>> 52) != 0#64 then 1023#32 else 1022#32) + e3
       (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow) = packF64FromRounded false e0 q := by
  dsimp only
  have hq_le_pow53 : q ≤ 2 ^ 53 := by
    by_cases hsub : e0 < -1022
    · have := hqb.1 hsub; omega
    · exact (hqb.2 hsub).2
  have hq_lt_64 : q < 2 ^ 64 := by omega
  rw [hround4_eq]
  have hm0_shr53 : (BitVec.ofNat 64 q >>> 53) = BitVec.ofNat 64 (q / 2 ^ 53) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hq_lt_64, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : q / 2 ^ 53 < 2 ^ 64)]
  by_cases hq_eq53 : q = 2 ^ 53
  · have hnot_sub : ¬(e0 < -1022) := by intro hsub; have := hqb.1 hsub; omega
    have he3_e0 : e3.toInt = e0 := by omega
    have hds3_dp0 : ds3.dp.toInt = 0 := hds3_dp0_of_ge hnot_sub
    have hds4_dp_ge0 : 0 ≤ ds4.dp.toInt := by omega
    have hne_shr53 : ((BitVec.ofNat 64 q >>> 53) != 0#64) = true := by
      rw [hm0_shr53, hq_eq53]; decide
    simp only [hne_shr53, ↓reduceIte]
    have hF5_raw := pureDecimalRightShift_faithful (shift := 1) hF4 (by decide) (by decide)
      (by omega)
      (by have hself5 := pureDecimalRightShift_approx_self (shift := 1) hF4.wf hF4.nonempty (by decide) (by decide)
            (by omega) (by omega)
          have hle5 : (pureDecimalRightShift ds4 1).dp.toInt ≤ ds4.dp.toInt := hself5.2.2.2.2
          omega)
    dsimp only at hF5_raw
    have hF5 : DecSeqFaithful (pureDecimalRightShift ds4 1) sc4.1 (sc4.2 * 2) (-1) :=
      decSeqFaithful_weaken_k (by simpa only [Nat.pow_one] using hF5_raw.1) (by decide)
    have hround5 := pureDecimalRound_spec hF5 (by omega)
    have hrne5 : rneQuot sc4.1 (sc4.2 * 2) = 2 ^ 52 := by
      have hir := isRneQuot_rneQuot hsc4_pos.2 (p := sc4.1)
      rw [← hq_def, hq_eq53] at hir
      unfold IsRneQuot at hir
      simp only [show (2 ^ 53 : Nat) ≠ 0 by decide, ↓reduceIte,
        show (2 ^ 53 : Nat) % 2 = 0 by decide] at hir
      apply rneQuot_eq_of_isRneQuot (Nat.mul_pos hsc4_pos.2 (by decide))
      unfold IsRneQuot
      simp only [show (2 ^ 52 : Nat) ≠ 0 by decide, ↓reduceIte,
        show (2 ^ 52 : Nat) % 2 = 0 by decide]
      omega
    rw [hround5.1, hrne5]
    obtain ⟨he3_1024, hbexp⟩ := bv32_bexp_add1_zeroExtend he3_e0 (by omega) he0_le1023
    unfold packF64FromRounded
    simp only [hnot_sub, ↓reduceIte, hq_eq53, show (1 <<< 53 : Nat) = 2 ^ 53 by decide,
      beq_self_eq_true]
    by_cases hovf1 : (e3 + 1024#32).toInt > 2046
    · have hge2047 : (e0 + 1024).toNat ≥ 2047 := by clear hqb hq_le_pow53 hq_lt_64 hq_eq53; omega
      simp only [hovf1, ↓reduceIte, hge2047]; decide
    · have hlt2047 : ¬((e0 + 1024).toNat ≥ 2047) := by clear hqb hq_le_pow53 hq_lt_64 hq_eq53; omega
      simp only [hovf1, ↓reduceIte, hlt2047, Bool.false_eq_true, BitVec.zero_or]
      have hm1_shr52 : ((BitVec.ofNat 64 (2 ^ 52) >>> 52) != 0#64) = true := by decide
      have hm1_and : (BitVec.ofNat 64 (2 ^ 52) &&& 0xfffffffffffff#64) = 0#64 := by decide
      rw [hm1_shr52, hm1_and]
      simp only [↓reduceIte]
      rw [hbexp]
  · have hq_lt53 : q < 2 ^ 53 := by omega
    have hshr53_0 : ((BitVec.ofNat 64 q >>> 53) != 0#64) = false := by
      rw [hm0_shr53, Nat.div_eq_of_lt hq_lt53]; decide
    simp only [hshr53_0, Bool.false_eq_true, ↓reduceIte]
    have hm0_shr52 : (BitVec.ofNat 64 q >>> 52) = BitVec.ofNat 64 (q / 2 ^ 52) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hq_lt_64, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (by omega : q / 2 ^ 52 < 2 ^ 64)]
    have hm0_and : (BitVec.ofNat 64 q &&& 0xfffffffffffff#64) = BitVec.ofNat 64 (q % 2 ^ 52) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt_64,
        show (4503599627370495 : Nat) % 2 ^ 64 = 2 ^ 52 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt q (by decide : 0 < 2 ^ 52)) (by decide : 2 ^ 52 < 2 ^ 64))]
    rw [hm0_and]
    unfold packF64FromRounded
    by_cases hsub : e0 < -1022
    · have he3_m1022 : e3 = (-1022 : BitVec 32) := by
        apply BitVec.eq_of_toInt_eq
        have h1 : (-1022 : BitVec 32).toInt = -1022 := by decide
        omega
      have hq_le52 := hqb.1 hsub
      simp only [hsub, ↓reduceIte]
      by_cases hq_eq52 : q = 2 ^ 52
      · have hshr52_1 : ((BitVec.ofNat 64 q >>> 52) != 0#64) = true := by
          rw [hm0_shr52, hq_eq52]; decide
        rw [hshr52_1, he3_m1022, hq_eq52]; decide
      · have hq_lt52 : q < 2 ^ 52 := by omega
        have hshr52_0 : ((BitVec.ofNat 64 q >>> 52) != 0#64) = false := by
          rw [hm0_shr52, Nat.div_eq_of_lt hq_lt52]; decide
        have hbeq52 : (q == (1 <<< 52)) = false := by
          rw [show (1 <<< 52 : Nat) = 2 ^ 52 by decide]; exact beq_false_of_ne hq_eq52
        rw [hshr52_0, hbeq52, he3_m1022, Nat.mod_eq_of_lt hq_lt52]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hz : (1022#32 + (-1022 : BitVec 32)) = 0#32 := by decide
        rw [hz]; simp
    · have he3_e0 : e3.toInt = e0 := by omega
      have hq_ge52 := (hqb.2 hsub).1
      have hdiv52 : q / 2 ^ 52 = 1 := by omega
      have hshr52_1 : ((BitVec.ofNat 64 q >>> 52) != 0#64) = true := by
        rw [hm0_shr52, hdiv52]; decide
      have hmod52 : q % 2 ^ 52 = q - 2 ^ 52 := by omega
      have hbeq53 : (q == (1 <<< 53)) = false := by
        rw [show (1 <<< 53 : Nat) = 2 ^ 53 by decide]; exact beq_false_of_ne hq_eq53
      have hlt2047 : ¬((e0 + 1023).toNat ≥ 2047) := by clear hqb hq_le_pow53 hq_lt_64 hq_lt53 hq_ge52 hdiv52 hmod52; omega
      simp only [hsub, ↓reduceIte, hbeq53, Bool.false_eq_true, hlt2047, hshr52_1,
        hmod52, show (1 <<< 52 : Nat) = 2 ^ 52 by decide, BitVec.zero_or]
      rw [bv32_bexp_zeroExtend he3_e0 he3_1023 (by clear hqb hq_le_pow53 hq_lt_64 hq_lt53 hq_ge52 hdiv52 hmod52; omega) he0_le1023]

/-- **End-to-end decimal-fallback soundness**: for every valid finite decimal literal `lit`,
    `pureDecimalToF64 (pureParseDecimalSeq lit.unsignedBytes)` equals the exact IEEE-754 RNE
    unsigned binary64 value `decToF64 false lit.sig lit.decExp`. -/
theorem pureDecimalToF64_sound {lit : DecFloatLit} (hv : lit.Valid) :
    pureDecimalToF64 (pureParseDecimalSeq lit.unsignedBytes) =
      decToF64 false lit.sig lit.decExp := by
  have hparse := pureParseDecimalSeq_decFloatLit hv
  let ds := pureParseDecimalSeq lit.unsignedBytes
  change pureDecimalToF64 ds = decToF64 false lit.sig lit.decExp
  unfold pureDecimalToF64
  by_cases hsig0 : lit.sig = 0
  · have hemp : ds.digits = [] := hparse.2.1.mpr hsig0
    rw [hemp, hsig0, decToF64_zero]; rfl
  · have hsig_pos : 0 < lit.sig := by omega
    have hne : ds.digits ≠ [] := fun h => hsig0 (hparse.2.1.mp h)
    have hemp : ds.digits.isEmpty = false := by
      cases h : ds.digits with | nil => exact absurd h hne | cons _ _ => rfl
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hcases := hparse.2.2 hsig_pos
    by_cases hlt_m324 : ds.dp.toInt < -324
    · simp only [hlt_m324, ↓reduceIte]
      exact (hcases.1 hlt_m324).symm
    · simp only [hlt_m324, ↓reduceIte]
      by_cases hgt_309 : ds.dp.toInt > 309
      · simp only [hgt_309, ↓reduceIte]
        exact (hcases.2.1 hgt_309).symm
      · simp only [hgt_309, ↓reduceIte]
        have hmid := hcases.2.2 (by dsimp only [ds] at hlt_m324; omega) (by dsimp only [ds] at hgt_309; omega)
        dsimp only at hmid
        let num0 : Nat := if lit.decExp ≥ 0 then lit.sig * 10 ^ lit.decExp.toNat else lit.sig
        let den0 : Nat := if lit.decExp ≥ 0 then 1 else 10 ^ (-lit.decExp).toNat
        have hnp0 : 0 < num0 := by
          dsimp only [num0]; split
          · exact Nat.mul_pos hsig_pos (Nat.pow_pos (by decide))
          · exact hsig_pos
        have hdp0 : 0 < den0 := by
          dsimp only [den0]; split
          · decide
          · exact Nat.pow_pos (by decide)
        have hdec_eq : decToF64 false lit.sig lit.decExp = ratToF64 false num0 den0 := by
          rw [decToF64_eq_ratToF64 false hsig_pos lit.decExp]
          dsimp only [num0, den0]; split <;> rfl
        rw [hdec_eq]
        let e0 : Int := ratLog2 num0 den0
        have he0 : IsRatLog2 num0 den0 e0 := isRatLog2_ratLog2 hnp0 hdp0
        let kOrig : Int := max (-1075) (e0 - 53)
        have hkOrig_lo : -1075 ≤ kOrig := by dsimp only [kOrig]; omega
        have hlt_k54 : if kOrig + 54 ≥ 0 then num0 < den0 * 2 ^ (kOrig + 54).toNat
            else num0 * 2 ^ (-(kOrig + 54)).toNat < den0 := by
          unfold IsRatLog2 at he0
          by_cases he : e0 ≥ 0
          · have hk54 : kOrig + 54 ≥ 0 := by omega
            simp only [he, hk54, ↓reduceIte] at he0 ⊢
            exact Nat.lt_of_lt_of_le he0.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
          · simp only [he, ↓reduceIte] at he0
            by_cases hk54 : kOrig + 54 ≥ 0
            · simp only [hk54, ↓reduceIte]
              have h1 : num0 ≤ num0 * 2 ^ ((-e0).toNat - 1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
              have h2 : den0 ≤ den0 * 2 ^ (kOrig + 54).toNat := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
              omega
            · simp only [hk54, ↓reduceIte]
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) he0.2
        have hdk0 : ds.dp.toInt - kOrig ≤ 768 :=
          dp_sub_k_le_768 hmid.1.wf hmid.1.nonempty hdp0 hmid.1.val_le hkOrig_lo hlt_k54
        have hF0 : let sc := scaleByPow2 num0 den0 (0#32 : BitVec 32).toInt
            DecSeqFaithful ds sc.1 sc.2 (kOrig - (0#32 : BitVec 32).toInt) := by
          have hsc0 : scaleByPow2 num0 den0 (0#32 : BitVec 32).toInt = (num0, den0) := by simp [scaleByPow2]
          rw [hsc0, show (0#32 : BitVec 32).toInt = 0 by decide, Int.sub_zero]
          exact decSeqFaithful_of_approx hmid.1 hmid.2.1 hdk0
        have hm1_20 := decLoop1Measure_le_20 (ds := ds) (by omega)
        have hL1 := decToF64Loop1_faithful 64 ds 0#32 num0 den0 kOrig hnp0 hdp0 hF0
          (by omega) (by omega) (by decide)
          (by have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
              omega)
          (Nat.le_trans hm1_20 (by decide))
          (fun e he => by have := isRatLog2_unique he he0; dsimp only [kOrig]; omega)
          (by simpa [show (0#32 : BitVec 32).toInt = 0 by decide] using hdk0)
        rcases hL1 with ⟨ds1, e1, hres1, hF1, hdk1, hlo1, hhi1, he1_lo, he1_hi⟩
        rw [hres1]; dsimp only
        have he1_range : 0 ≤ e1.toInt ∧ e1.toInt ≤ 1200 := by
          have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
          omega
        have hm2_22 := decLoop2Measure_le_22 (ds := ds1) hlo1
        have hL2 := decToF64Loop2_faithful 64 ds1 e1 num0 den0 kOrig hnp0 hdp0 hF1
          hlo1 hhi1 (by omega) (by omega) (Nat.le_trans hm2_22 (by decide)) hdk1
        rcases hL2 with ⟨ds2, e2Raw, hres2, hF2, hdp2, hd02, he2R_lo, he2R_hi⟩
        rw [hres2]; dsimp only
        have he2R_range : -1320 ≤ e2Raw.toInt ∧ e2Raw.toInt ≤ 1200 := by omega
        let e2 : BitVec 32 := e2Raw - 1#32
        have he2_toInt : e2.toInt = e2Raw.toInt - 1 :=
          bv32_sub_ofNat_toInt_small e2Raw 1 (by omega) (by decide)
        obtain ⟨he2_le_e0, he2_or_sub⟩ :=
          decToF64_e2_bounds hnp0 hdp0 he0 rfl hF2 hdp2 hd02 he2_toInt
        have hL3 :
            let p := if e2.toInt < -1022 then decToF64Loop3 64 ds2 e2 else (ds2, e2)
            (let sc3 := scaleByPow2 num0 den0 (p.2.toInt + 1)
             DecSeqFaithful p.1 sc3.1 sc3.2 (kOrig - (p.2.toInt + 1))) ∧
            p.1.dp.toInt ≤ 0 ∧
            p.2.toInt = max (-1022) e0 := by
          have hF2_e2 :
              let sc := scaleByPow2 num0 den0 (e2.toInt + 1)
              DecSeqFaithful ds2 sc.1 sc.2 (kOrig - (e2.toInt + 1)) := by
            rw [show e2.toInt + 1 = e2Raw.toInt by omega]; exact hF2
          have hdp2_int : ds2.dp.toInt = 0 := by rw [hdp2]; rfl
          by_cases hsub : e2.toInt < -1022
          · simp only [hsub, ↓reduceIte]
            have h3 := decToF64Loop3_faithful num0 den0 kOrig hnp0 hdp0 hkOrig_lo 64 ds2 e2 hF2_e2
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            dsimp only at h3
            refine ⟨h3.1, h3.2.1, ?_⟩
            rw [h3.2.2]
            rcases he2_or_sub with heq | ⟨_, he0_sub⟩ <;> omega
          · simp only [hsub, ↓reduceIte]
            refine ⟨hF2_e2, by omega, ?_⟩
            rcases he2_or_sub with heq | ⟨he2_sub, _⟩ <;> omega
        dsimp only at hL3
        let p3 := if e2.toInt < -1022 then decToF64Loop3 64 ds2 e2 else (ds2, e2)
        let ds3 := p3.1
        let e3 := p3.2
        have hF3 := hL3.1
        have hdp3_le0 : ds3.dp.toInt ≤ 0 := hL3.2.1
        have he3_eq : e3.toInt = max (-1022) e0 := hL3.2.2
        have he3_range : -1022 ≤ e3.toInt ∧ e3.toInt ≤ 1200 := by
          have h1 : e3.toInt = max (-1022) e2.toInt := by rcases he2_or_sub with heq | ⟨_, _⟩ <;> omega
          omega
        have he3_1023 : (e3 + 1023#32).toInt = e3.toInt + 1023 :=
          bv32_add_ofNat_toInt_small e3 1023 (by omega) (by decide)
        change (if (e3 + 1023#32).toInt > 2046 then f64PosInf
                else
                  let ds4 := pureDecimalLeftShift ds3 53
                  let m0 := pureDecimalRound ds4
                  if (m0 >>> 53) != 0#64 then
                    let ds5 := pureDecimalRightShift ds4 1
                    let m1 := pureDecimalRound ds5
                    if (e3 + 1024#32).toInt > 2046 then f64PosInf
                    else
                      let e4 := e3 + 1#32
                      let mantLow := m1 &&& 0xfffffffffffff#64
                      let bexp : BitVec 32 := (if (m1 >>> 52) != 0#64 then 1023#32 else 1022#32) + e4
                      (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow
                  else
                    let mantLow := m0 &&& 0xfffffffffffff#64
                    let bexp : BitVec 32 := (if (m0 >>> 52) != 0#64 then 1023#32 else 1022#32) + e3
                    (BitVec.zeroExtend 64 bexp <<< 52) ||| mantLow) = ratToF64 false num0 den0
        by_cases hovf0 : (e3 + 1023#32).toInt > 2046
        · simp only [hovf0, ↓reduceIte]
          have he0_ge : 1024 ≤ e0 := by omega
          unfold ratToF64; dsimp only
          change f64PosInf = packF64FromRounded false e0 _
          unfold packF64FromRounded
          have hnot_sub : ¬(e0 < -1022) := by omega
          simp only [hnot_sub, ↓reduceIte]
          split <;>
            (simp only [show (e0 + 1024).toNat ≥ 2047 by omega, show (e0 + 1023).toNat ≥ 2047 by omega, ↓reduceIte];
             decide)
        · simp only [hovf0, ↓reduceIte]
          have he0_le1023 : e0 ≤ 1023 := by omega
          have hk3_eq : kOrig - (e3.toInt + 1) = -54 := by dsimp only [kOrig]; rw [he3_eq]; omega
          have hself4 := pureDecimalLeftShift_approx_self (shift := 53) hF3.wf hF3.nonempty
            (by decide) (by decide) hF3.dp_range.1 (by dsimp only [ds3, p3] at hdp3_le0 ⊢; omega)
          dsimp only at hself4
          let ds4 := pureDecimalLeftShift ds3 53
          have hdp4_le16 : ds4.dp.toInt ≤ 16 :=
            decToF64_dp4_le16 hF3.wf hdp3_le0 hself4.1
          have hF3' : DecSeqFaithful ds3 (scaleByPow2 num0 den0 (e3.toInt + 1)).1
              (scaleByPow2 num0 den0 (e3.toInt + 1)).2 (-54) := by rw [← hk3_eq]; exact hF3
          have hF4_raw := pureDecimalLeftShift_faithful (shift := 53) hF3' (by decide) (by decide)
            (by dsimp only [ds3, p3] at hdp3_le0 ⊢; omega) (by dsimp only [ds4] at hdp4_le16; omega)
          dsimp only at hF4_raw
          let shift0 : Int := max (-1074) (e0 - 52)
          have hshift0_eq : (e3.toInt + 1) - ((53 : Nat) : Int) = shift0 := by
            dsimp only [shift0]; rw [he3_eq]; omega
          have hF4 :
              let sc4 := scaleByPow2 num0 den0 shift0
              DecSeqFaithful ds4 sc4.1 sc4.2 (-1) := by
            have hp4 := scaleByPow2_pos hnp0 hdp0 shift0
            have hrel := scaleByPow2_shift_left num0 den0 (e3.toInt + 1) 53
            rw [hshift0_eq] at hrel
            have hF4_m1 : DecSeqFaithful ds4 ((scaleByPow2 num0 den0 (e3.toInt + 1)).1 * 2 ^ 53)
                (scaleByPow2 num0 den0 (e3.toInt + 1)).2 (-1) := by
              simpa only [show (-54 : Int) + ((53 : Nat) : Int) = -1 by decide] using hF4_raw.1
            exact decSeqFaithful_equiv hp4.1 hp4.2 hrel hF4_m1
          let sc4 := scaleByPow2 num0 den0 shift0
          let q : Nat := rneQuot sc4.1 sc4.2
          have hround4 := pureDecimalRound_spec hF4 (by omega)
          have hds3_dp0_of_ge : ¬(e0 < -1022) → ds3.dp.toInt = 0 := by
            intro hnot_sub
            have hnot_e2 : ¬(e2.toInt < -1022) := by rcases he2_or_sub with heq | ⟨_, he0_sub⟩ <;> omega
            have h1 : ds3 = ds2 := by dsimp only [ds3, p3]; simp only [hnot_e2, ↓reduceIte]
            rw [h1, hdp2]; rfl
          unfold ratToF64; dsimp only
          exact decToF64_pack_tail hF4 (scaleByPow2_pos hnp0 hdp0 shift0) rfl hround4.1
            hdp4_le16 hself4.2.2.2.1 hds3_dp0_of_ge he3_eq he3_1023 he0_le1023
            (ratToF64_q_bounds hnp0 hdp0)

end VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

end
