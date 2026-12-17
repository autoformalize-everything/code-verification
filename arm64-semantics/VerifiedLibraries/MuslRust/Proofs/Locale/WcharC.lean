/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleC
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes

/-!
# Musl C-Locale Wide-Character Conversions (`wcrtomb`, `wctomb`, `mbrtowc`, `mbrtoc32`)

Placement-generic AtomSep `AbiCallOk` proofs for musl 1.2.5's C-locale
(`mb_cur_max == 1`, i.e. `cat[0] == 0`) wide-character conversion routines in
`MuslRustAtoms`:

* `wcrtomb` (complete C-locale behavior: `s = NULL`, ASCII `wc ≤ 0x7f`,
  musl byte-encoding `0xdf80 ≤ wc ≤ 0xdfff`, and invalid `wc` setting
  `errno = EILSEQ = 84` and returning `(size_t)-1`).
* `wctomb` (non-NULL `s` wrapper calling `wcrtomb`; the `s = NULL` case is
  proved in `LocaleC.lean`).
* `mbrtowc` (complete C-locale behavior from initial shift state `st = 0`:
  `s = NULL`, `n = 0`, ASCII `< 0x80`, and raw byte `≥ 0x80` decoded to
  `0xdf00 | b`, for both `wc = NULL` and `wc ≠ NULL`, and both `st = NULL`
  and `st ≠ NULL`).
* `mbrtoc32` (non-NULL `s` via `mbrtowc` under C locale).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Pure C-Locale Wide-Character Models & Specs -/

public section

/-- Whether `wc` is a valid C-locale wide character in musl (`≤ 0x7f` or `0xdf80..0xdfff`). -/
@[expose] def cLocaleWcValid (wc : BitVec 32) : Bool :=
  decide (wc.toNat ≤ 0x7f) || decide (0xdf80 ≤ wc.toNat ∧ wc.toNat ≤ 0xdfff)

/-- C-locale `mbrtowc` decoded wide character for raw byte `b`:
    ASCII `b < 0x80` maps to `b`; high byte `b ≥ 0x80` maps to `0xdf00 | b`. -/
@[expose] def cLocaleByteToWc (b : BitVec 8) : BitVec 32 :=
  if b.toNat < 0x80 then BitVec.zeroExtend 32 b
  else 0xdf00#32 ||| BitVec.zeroExtend 32 b

/-- Contract for C-locale `wcrtomb(char *s, wchar_t wc, mbstate_t *st)`.
    Valid C-locale `wc` (or `s == NULL`) returns `1` without modifying `errno`;
    invalid `wc` with `s ≠ NULL` sets `errno = EILSEQ (84)` and returns `-1`. -/
@[expose] def wcrtombCLocaleSpec (tp locPtr : BitVec 64) (dq : Dfrac)
    (c1 c2 c3 c4 c5 : BitVec 64)
    (s : BitVec 64) (oldByte : BitVec 8) (oldErrno : BitVec 32) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = s⌝ ∗
    muslTlsLocalePtsTo tp locPtr dq 0#64 c1 c2 c3 c4 c5 ∗
    (if s = 0#64 then emp else ptsTo s .full [oldByte]) ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno)
  post := fun rb rb' =>
    let wc := BitVec.truncate 32 rb.x1
    muslTlsLocalePtsTo tp locPtr dq 0#64 c1 c2 c3 c4 c5 ∗
    (if s = 0#64 then
       ⌜rb'.x0 = 1#64⌝ ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno)
     else if cLocaleWcValid wc then
       ⌜rb'.x0 = 1#64⌝ ∗
       ptsTo s .full [BitVec.truncate 8 wc] ∗
       ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno)
     else
       ⌜rb'.x0 = 0xffffffffffffffff#64⌝ ∗
       ptsTo s .full [oldByte] ∗
       ptsTo (tp - 0xa4#64) .full (leBytes32 84#32))

/-- Contract for non-NULL C-locale `wctomb(char *s, wchar_t wc)`. -/
@[expose] def wctombNonNullCLocaleSpec (tp locPtr : BitVec 64) (dq : Dfrac)
    (c1 c2 c3 c4 c5 : BitVec 64)
    (s : BitVec 64) (oldByte : BitVec 8) (oldErrno : BitVec 32) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = s ∧ s ≠ 0#64⌝ ∗
    muslTlsLocalePtsTo tp locPtr dq 0#64 c1 c2 c3 c4 c5 ∗
    ptsTo s .full [oldByte] ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno)
  post := fun rb rb' =>
    let wc := BitVec.truncate 32 rb.x1
    muslTlsLocalePtsTo tp locPtr dq 0#64 c1 c2 c3 c4 c5 ∗
    (if cLocaleWcValid wc then
       ⌜rb'.x0 = 1#64⌝ ∗
       ptsTo s .full [BitVec.truncate 8 wc] ∗
       ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno)
     else
       ⌜rb'.x0 = 0xffffffffffffffff#64⌝ ∗
       ptsTo s .full [oldByte] ∗
       ptsTo (tp - 0xa4#64) .full (leBytes32 84#32))

/-- Contract for C-locale `mbrtowc(wchar_t *wc, const char *s, size_t n, mbstate_t *st)`
    from an initial (zero) shift state.
    `defaultSt` is `mbrtowc`'s internal static state address; `stEff` is
    `if st = 0 then defaultSt else st`. -/
@[expose] def mbrtowcCLocaleSpec (tp locPtr : BitVec 64) (dq dqSt dqS : Dfrac)
    (c1 c2 c3 c4 c5 : BitVec 64)
    (defaultSt wcPtr sPtr stEff : BitVec 64) (oldWc : BitVec 32) (b0 : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = wcPtr ∧ rb.x1 = sPtr ∧ (if rb.x3 = 0#64 then defaultSt else rb.x3) = stEff⌝ ∗
    muslTlsLocalePtsTo tp locPtr dq 0#64 c1 c2 c3 c4 c5 ∗
    ptsTo stEff dqSt (leBytes32 0#32) ∗
    (if wcPtr = 0#64 then emp else ptsTo wcPtr .full (leBytes32 oldWc)) ∗
    (if sPtr = 0#64 ∨ rb.x2 = 0#64 then emp else ptsTo sPtr dqS [b0])
  post := fun rb rb' =>
    muslTlsLocalePtsTo tp locPtr dq 0#64 c1 c2 c3 c4 c5 ∗
    ptsTo stEff dqSt (leBytes32 0#32) ∗
    (if sPtr = 0#64 ∨ rb.x2 = 0#64 then emp else ptsTo sPtr dqS [b0]) ∗
    (if sPtr = 0#64 then
       ⌜rb'.x0 = 0#64⌝ ∗
       (if wcPtr = 0#64 then emp else ptsTo wcPtr .full (leBytes32 oldWc))
     else if rb.x2 = 0#64 then
       ⌜rb'.x0 = 0xfffffffffffffffe#64⌝ ∗
       (if wcPtr = 0#64 then emp else ptsTo wcPtr .full (leBytes32 oldWc))
     else
       ⌜rb'.x0 = if b0 = 0#8 then 0#64 else 1#64⌝ ∗
       (if wcPtr = 0#64 then emp else ptsTo wcPtr .full (leBytes32 (cLocaleByteToWc b0))))

/-- Contract for C-locale `mbrtoc32(char32_t *pc32, const char *s, size_t n, mbstate_t *ps)`
    for non-NULL `s` from an initial (zero) shift state.
    `defaultSt` is `mbrtoc32`'s internal static state address; `stEff ≠ 0`. -/
@[expose] def mbrtoc32NonNullCLocaleSpec (tp locPtr : BitVec 64) (dq dqSt dqS : Dfrac)
    (c1 c2 c3 c4 c5 : BitVec 64)
    (defaultSt pc32 sPtr stEff : BitVec 64) (oldC32 : BitVec 32) (b0 : BitVec 8) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = pc32 ∧ rb.x1 = sPtr ∧ sPtr ≠ 0#64 ∧
      (if rb.x3 = 0#64 then defaultSt else rb.x3) = stEff ∧ stEff ≠ 0#64⌝ ∗
    muslTlsLocalePtsTo tp locPtr dq 0#64 c1 c2 c3 c4 c5 ∗
    ptsTo stEff dqSt (leBytes32 0#32) ∗
    (if pc32 = 0#64 then emp else ptsTo pc32 .full (leBytes32 oldC32)) ∗
    (if rb.x2 = 0#64 then emp else ptsTo sPtr dqS [b0])
  post := fun rb rb' =>
    muslTlsLocalePtsTo tp locPtr dq 0#64 c1 c2 c3 c4 c5 ∗
    ptsTo stEff dqSt (leBytes32 0#32) ∗
    (if rb.x2 = 0#64 then emp else ptsTo sPtr dqS [b0]) ∗
    (if rb.x2 = 0#64 then
       ⌜rb'.x0 = 0xfffffffffffffffe#64⌝ ∗
       (if pc32 = 0#64 then emp else ptsTo pc32 .full (leBytes32 oldC32))
     else
       ⌜rb'.x0 = if b0 = 0#8 then 0#64 else 1#64⌝ ∗
       (if pc32 = 0#64 then emp else ptsTo pc32 .full (leBytes32 (cLocaleByteToWc b0))))

end

/-! ## 2. Private Helpers -/

private theorem word32OfBytesLE_leBytes32_0 (w : BitVec 32) :
    word32OfBytesLE (leBytes32 w) 0 = w :=
  word32OfBytesLE_leBytes32 w

private theorem leBytes32_len (w : BitVec 32) : (leBytes32 w).length = 4 := by
  simp [leBytes32]

private theorem leBytes64_len_w (w : BitVec 64) : (leBytes64 w).length = 8 := by
  simp [leBytes64]

private theorem localeStruct_len (c0 c1 c2 c3 c4 c5 : BitVec 64) :
    (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
     leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 c5).length = 48 := by
  simp [leBytes64]

private theorem readSlice_locale_cat0 (c0 c1 c2 c3 c4 c5 : BitVec 64) :
    word64OfBytesLE (readSlice
      (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
       leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 c5) 0 8) 0 = c0 := by
  have htake : readSlice
      (leBytes64 c0 ++ leBytes64 c1 ++ leBytes64 c2 ++
       leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 c5) 0 8 = leBytes64 c0 := by
    simp only [readSlice, List.drop_zero, List.append_assoc]
    have h8 : (leBytes64 c0).length = 8 := leBytes64_len_w c0
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [htake]
  exact word64OfBytesLE_leBytes64 c0

private theorem wcrtomb_add_cond (w1 : BitVec 32) :
    (w1 + BitVec.truncate 32 (BitVec.zeroExtend 64 0xffff2080#32)).toNat ≤ 0x7f ↔
      0xdf80 ≤ w1.toNat ∧ w1.toNat ≤ 0xdfff := by
  have hc : BitVec.truncate 32 (BitVec.zeroExtend 64 0xffff2080#32) = 0xffff2080#32 := rfl
  rw [hc]
  have h0 : (0xffff2080#32 : BitVec 32).toNat = 2 ^ 32 - 0xdf80 := by decide
  rw [BitVec.toNat_add, h0]
  have hw := w1.isLt
  omega

private theorem cLocaleWcValid_iff (w : BitVec 32) :
    cLocaleWcValid w = true ↔ w.toNat ≤ 0x7f ∨ (0xdf80 ≤ w.toNat ∧ w.toNat ≤ 0xdfff) := by
  simp [cLocaleWcValid]

private theorem sxtb_and_dfff (b : BitVec 8) (hhi : ¬ b.toNat < 0x80) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) |||
              (if b.getLsbD 7 = true then 18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1))) &&&
        BitVec.zeroExtend 64 (BitVec.truncate 32 57343#64)) =
    cLocaleByteToWc b := by
  revert b hhi
  decide

private theorem mbrtowc_b_zeroExtend_eq (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend,
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 32))]

/-! ## 3. `wcrtomb` Atom Proof -/

private theorem wcrtomb_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErrno : SepProp} [SepPersistent ctxErrno]
    (tp locPtr : BitVec 64) (dq : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
    (s : BitVec 64) (oldByte : BitVec 8) (oldErrno : BitVec 32)
    (hVeneer : pl.veneerAt wcrtombAtom.id 88 = none)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErrno (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.atomAddr wcrtombAtom.id)
      (CodeAtomLoaded wcrtombAtom pl ∗ ctxErrno)
      (wcrtombCLocaleSpec tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [wcrtombCLocaleSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = s⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  by_cases hs0 : s = 0#64
  · simp only [hs0, ↓reduceIte]
    rw [hs0] at hx0
    sym_branch
    · sym_steps
      sym_ret
    · simp [hx0] at hbr
  · simp only [hs0, ↓reduceIte]
    sym_branch
    · simp [hx0, hs0] at hbr
    · clear hbr
      sym_steps
      sym_branch
      · have hle : (BitVec.truncate 32 rb0.x1).toNat ≤ 0x7f := by
          simp only [decide_eq_true_eq] at hbr; bv_omega
        have hval : cLocaleWcValid (BitVec.truncate 32 rb0.x1) = true :=
          (cLocaleWcValid_iff _).2 (Or.inl hle)
        rw [hx0]
        sym_steps
        simp only [hval, ↓reduceIte]
        have htr8 : BitVec.truncate 8 (BitVec.truncate 32 rb0.x1) = BitVec.truncate 8 rb0.x1 := by
          bv_omega
        rw [htr8]
        sym_ret
      · have hgt : 0x7f < (BitVec.truncate 32 rb0.x1).toNat := by
          simp only [decide_eq_false_iff_not] at hbr; bv_omega
        clear hbr
        dsimp only [muslTlsLocalePtsTo, muslLocaleStructPtsTo]
        have hloc_len : (leBytes64 locPtr).length = 8 := leBytes64_len_w locPtr
        have hcat_len : (leBytes64 0#64 ++ leBytes64 c1 ++ leBytes64 c2 ++
            leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 c5).length = 48 :=
          localeStruct_len 0#64 c1 c2 c3 c4 c5
        sym_stack_alloc 16
        sym_steps
        have hcat0 := readSlice_locale_cat0 0#64 c1 c2 c3 c4 c5
        sym_branch
        · clear hbr
          sym_steps
          sym_branch
          · have hnot_surr : ¬ (0xdf80 ≤ (BitVec.truncate 32 rb0.x1).toNat ∧
                (BitVec.truncate 32 rb0.x1).toNat ≤ 0xdfff) := by
              rw [← wcrtomb_add_cond]
              simp only [decide_eq_true_eq] at hbr
              bv_omega
            have hval : cLocaleWcValid (BitVec.truncate 32 rb0.x1) = false := by
              cases hv : cLocaleWcValid (BitVec.truncate 32 rb0.x1) with
              | false => rfl
              | true =>
                rcases (cLocaleWcValid_iff _).1 hv with h1 | h2
                · omega
                · exact absurd h2 hnot_surr
            clear hbr
            have herr_len : (leBytes32 oldErrno).length = 4 := leBytes32_len oldErrno
            sym_call hErrno
            refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = tp - 0xa4#64⌝ ∗ _) (by sep_perm)
              (Reaches.pure_left fun herr => ?_)
            rw [herr]
            sym_steps
            sym_stack_free
            simp only [hval, Bool.false_eq_true, ↓reduceIte]
            have h84 : BitVec.truncate 32 (84#64) = 84#32 := rfl
            rw [h84]
            sym_ret
          · have hsurr : 0xdf80 ≤ (BitVec.truncate 32 rb0.x1).toNat ∧
                (BitVec.truncate 32 rb0.x1).toNat ≤ 0xdfff := by
              rw [← wcrtomb_add_cond]
              simp only [decide_eq_false_iff_not] at hbr
              bv_omega
            have hval : cLocaleWcValid (BitVec.truncate 32 rb0.x1) = true :=
              (cLocaleWcValid_iff _).2 (Or.inr hsurr)
            clear hbr
            rw [hx0]
            sym_steps
            sym_stack_free
            simp only [hval, ↓reduceIte]
            have htr8 : BitVec.truncate 8 (BitVec.truncate 32 rb0.x1) = BitVec.truncate 8 rb0.x1 := by
              bv_omega
            rw [htr8]
            sym_ret
        · simp at hbr

/-! ## 4. `wctomb` Non-NULL Atom Proof -/

private theorem wctomb_nonnull_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxWcrtomb : SepProp} [SepPersistent ctxWcrtomb]
    (tp locPtr : BitVec 64) (dq : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
    (s : BitVec 64) (oldByte : BitVec 8) (oldErrno : BitVec 32)
    (hVeneer : pl.veneerAt wctombAtom.id 16 = none)
    (hWcrtomb : AbiCallOk onExit (pl.symAddr "wcrtomb") ctxWcrtomb
      (wcrtombCLocaleSpec tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno)) :
    AbiCallOk onExit (pl.atomAddr wctombAtom.id)
      (CodeAtomLoaded wctombAtom pl ∗ ctxWcrtomb)
      (wctombNonNullCLocaleSpec tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [wctombNonNullCLocaleSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = s ∧ s ≠ 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hs0⟩ => ?_)
  sym_branch
  · simp [hx0, hs0] at hbr
  · clear hbr
    sym_stack_alloc 16
    sym_steps
    have hpts_if : ptsTo s .full [oldByte] = (if s = 0#64 then emp else ptsTo s .full [oldByte]) := by
      simp [hs0]
    rw [hpts_if]
    sym_call hWcrtomb
    simp only [hs0, ↓reduceIte]
    cases hv : cLocaleWcValid (BitVec.truncate 32 rb0.x1) with
    | true =>
      simp only [↓reduceIte]
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 1#64⌝ ∗ _) (by sep_perm)
        (Reaches.pure_left fun hret => ?_)
      sym_steps
      sym_stack_free
      sym_ret
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0xffffffffffffffff#64⌝ ∗ _) (by sep_perm)
        (Reaches.pure_left fun hret => ?_)
      sym_steps
      sym_stack_free
      sym_ret

/-! ## 5. `mbrtowc` Atom Proof -/

private theorem mbrtowc_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp locPtr : BitVec 64) (dq dqSt dqS : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
    (wcPtr sPtr stEff : BitVec 64) (oldWc : BitVec 32) (b0 : BitVec 8) :
    AbiCallOk onExit (pl.atomAddr mbrtowcAtom.id)
      (CodeAtomLoaded mbrtowcAtom pl)
      (mbrtowcCLocaleSpec tp locPtr dq dqSt dqS c1 c2 c3 c4 c5
        (pl.atomAddr internal_state_5016AtomId) wcPtr sPtr stEff oldWc b0) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [mbrtowcCLocaleSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = wcPtr ∧ rb0.x1 = sPtr ∧
      (if rb0.x3 = 0#64 then pl.atomAddr internal_state_5016AtomId else rb0.x3) = stEff⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hwc, hs, hst_eff⟩ => ?_)
  have hst_len : (leBytes32 0#32).length = 4 := leBytes32_len 0#32
  sym_step; sym_step
  sym_stack_alloc 32
  sym_step; sym_step
  have hcsel_st : (if (rb0.x3 == 0#64) = true
      then pl.atomAddr internal_state_5016AtomId else rb0.x3) = stEff := by
    simpa using hst_eff
  rw [hcsel_st]
  sym_step; sym_step
  have hw6_zero : BitVec.zeroExtend 64 (word32OfBytesLE (readSlice (leBytes32 0#32) 0 4) 0) = 0#64 := by
    decide
  try rw [hw6_zero]
  by_cases hs0 : sPtr = 0#64
  · simp only [hs0, true_or, ↓reduceIte]
    rw [hs0] at hs
    sym_branch
    · clear hbr
      sym_steps
      sym_stack_free
      sym_ret
    · simp [hs] at hbr
  · simp only [hs0, false_or, ↓reduceIte]
    sym_branch
    · simp [hs, hs0] at hbr
    · clear hbr
      sym_steps
      by_cases hn0 : rb0.x2 = 0#64
      · simp only [hn0, ↓reduceIte]
        sym_branch
        sym_steps; sym_stack_free; sym_ret
      · simp only [hn0, ↓reduceIte]
        sym_branch
        · simp [hn0] at hbr
        · clear hbr
          rw [hs]
          have hb_len : ([b0] : List (BitVec 8)).length = 1 := rfl
          sym_step
          sym_branch
          · have hb_read : (readSlice [b0] 0 1).getD 0 0#8 = b0 := rfl
            sym_step
            sym_branch
            · have hlt80 : b0.toNat < 0x80 := by
                have hb' : (BitVec.zeroExtend 64 b0).getLsbD 7 = false := by
                  simpa [hb_read] using hbr
                have : b0.getLsbD 7 = false := by
                  simpa [BitVec.zeroExtend, BitVec.getLsbD_setWidth] using hb'
                have hlt := b0.isLt
                have hdiv : b0.toNat / 128 % 2 = 0 := by
                  simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] using this
                omega
              clear hbr
              by_cases hwc0 : wcPtr = 0#64
              · simp only [hwc0, ↓reduceIte]
                have hcsel_wc : (if (rb0.x0 == 0#64) = true
                    then rb0.sp - 32#64 + 28#64 else rb0.x0) = rb0.sp - 32#64 + 28#64 := by
                  simp [hwc, hwc0]
                rw [hcsel_wc]
                sym_steps
                sym_stack_free
                sym_ret
                by_cases hb0 : b0 = 0#8
                · simp [hb0]
                · have hne32 : BitVec.setWidth 32 b0 ≠ 0#32 := by intro h; apply hb0; bv_omega
                  simp [hb0, hne32]
              · simp only [hwc0, ↓reduceIte]
                have hcsel_wc : (if (rb0.x0 == 0#64) = true
                    then rb0.sp - 32#64 + 28#64 else rb0.x0) = wcPtr := by
                  simp [hwc, hwc0]
                rw [hcsel_wc]
                have hwc_len : (leBytes32 oldWc).length = 4 := leBytes32_len oldWc
                sym_steps
                sym_stack_free
                have hwc_eq : cLocaleByteToWc b0 = BitVec.zeroExtend 32 b0 := by
                  simp [cLocaleByteToWc, hlt80]
                rw [hwc_eq]
                sym_ret
                by_cases hb0 : b0 = 0#8
                · simp [hb0]
                · have hne32 : BitVec.setWidth 32 b0 ≠ 0#32 := by intro h; apply hb0; bv_omega
                  simp [hb0, hne32]
            · have hge80 : ¬ b0.toNat < 0x80 := by
                have hb' : (BitVec.zeroExtend 64 b0).getLsbD 7 = true := by
                  simpa [hb_read] using hbr
                have : b0.getLsbD 7 = true := by
                  simpa [BitVec.zeroExtend, BitVec.getLsbD_setWidth] using hb'
                have hlt := b0.isLt
                have hdiv : b0.toNat / 128 % 2 = 1 := by
                  simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] using this
                omega
              have hbne0 : b0 ≠ 0#8 := by
                intro h; rw [h] at hge80; exact hge80 (by decide)
              clear hbr
              dsimp only [muslTlsLocalePtsTo, muslLocaleStructPtsTo]
              have hloc_len : (leBytes64 locPtr).length = 8 := leBytes64_len_w locPtr
              have hcat_len : (leBytes64 0#64 ++ leBytes64 c1 ++ leBytes64 c2 ++
                  leBytes64 c3 ++ leBytes64 c4 ++ leBytes64 c5).length = 48 :=
                localeStruct_len 0#64 c1 c2 c3 c4 c5
              have hcat0 := readSlice_locale_cat0 0#64 c1 c2 c3 c4 c5
              sym_steps
              sym_branch
              · clear hbr
                by_cases hwc0 : wcPtr = 0#64
                · simp only [hwc0, ↓reduceIte]
                  have hcsel_wc : (if (rb0.x0 == 0#64) = true
                      then rb0.sp - 32#64 + 28#64 else rb0.x0) = rb0.sp - 32#64 + 28#64 := by
                    simp [hwc, hwc0]
                  rw [hcsel_wc]
                  sym_steps
                  sym_stack_free
                  simp only [hbne0, ↓reduceIte]
                  sym_ret
                · simp only [hwc0, ↓reduceIte]
                  have hcsel_wc : (if (rb0.x0 == 0#64) = true
                      then rb0.sp - 32#64 + 28#64 else rb0.x0) = wcPtr := by
                    simp [hwc, hwc0]
                  rw [hcsel_wc]
                  have hwc_len : (leBytes32 oldWc).length = 4 := leBytes32_len oldWc
                  sym_steps
                  sym_stack_free
                  simp only [hbne0, ↓reduceIte]
                  rw [sxtb_and_dfff b0 hge80]
                  sym_ret
              · simp at hbr

/-! ## 6. `mbrtoc32` Non-NULL Atom Proof -/

private theorem mbrtoc32_nonnull_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMbrtowc : SepProp} [SepPersistent ctxMbrtowc]
    (tp locPtr : BitVec 64) (dq dqSt dqS : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
    (pc32 sPtr stEff : BitVec 64) (oldC32 : BitVec 32) (b0 : BitVec 8)
    (hVeneer : pl.veneerAt mbrtoc32Atom.id 40 = none)
    (hMbrtowc : ∀ (wcSlot : BitVec 64) (oldSlot : BitVec 32),
      AbiCallOk onExit (pl.symAddr "mbrtowc") ctxMbrtowc
        (mbrtowcCLocaleSpec tp locPtr dq dqSt dqS c1 c2 c3 c4 c5
          (pl.atomAddr internal_state_5016AtomId) wcSlot sPtr stEff oldSlot b0)) :
    AbiCallOk onExit (pl.atomAddr mbrtoc32Atom.id)
      (CodeAtomLoaded mbrtoc32Atom pl ∗ ctxMbrtowc)
      (mbrtoc32NonNullCLocaleSpec tp locPtr dq dqSt dqS c1 c2 c3 c4 c5
        (pl.atomAddr internal_state_3250AtomId) pc32 sPtr stEff oldC32 b0) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [mbrtoc32NonNullCLocaleSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = pc32 ∧ rb0.x1 = sPtr ∧ sPtr ≠ 0#64 ∧
      (if rb0.x3 = 0#64 then pl.atomAddr internal_state_3250AtomId else rb0.x3) = stEff ∧
      stEff ≠ 0#64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hpc, hs, hs0, hst_eff, hstNe0⟩ => ?_)
  sym_stack_alloc 48
  sym_steps
  have hpg : Add.add (Obj.pageOf (pl.atomAddr internal_state_3250AtomId))
      (Obj.lo12Of (pl.atomAddr internal_state_3250AtomId)) = pl.atomAddr internal_state_3250AtomId :=
    AtomSep.Pure.pageOf_add_lo12Of (pl.atomAddr internal_state_3250AtomId)
  rw [hpg]
  have hcsel_st : (if (rb0.x3 == 0#64) = true
      then pl.atomAddr internal_state_3250AtomId else rb0.x3) = stEff := by
    simpa using hst_eff
  rw [hcsel_st]
  sym_branch
  · simp [hs, hs0] at hbr
  · clear hbr
    sym_steps
    have hslot_ne0 : rb0.sp - 48#64 + 44#64 ≠ 0#64 := by bv_omega
    have haddr20 : rb0.sp - 48#64 + 16#64 + 8#64 + BitVec.ofNat 64 20 = rb0.sp - 48#64 + 44#64 := by
      bv_omega
    have hsp_split : ptsToUninit (rb0.sp - 48#64 + 16#64 + 8#64) 24 =
        (ptsToUninit (rb0.sp - 48#64 + 16#64 + 8#64) 20 ∗ ptsToUninit (rb0.sp - 48#64 + 44#64) 4) := by
      simpa [haddr20] using ptsToUninit_split (rb0.sp - 48#64 + 16#64 + 8#64) 20 4 (by decide)
    rw [hsp_split]
    refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 48#64 + 44#64) 4 ∗ _) (by sep_perm)
      (Reaches.materialize_uninit _ 4 fun slotBs hslot_len => ?_)
    have hslot_eq : slotBs = leBytes32 (word32OfBytesLE slotBs 0) := by
      rw [leBytes32_word32OfBytesLE (by omega : 0 + 4 ≤ slotBs.length)]
      simp [List.take_of_length_le (by omega : slotBs.length ≤ 4)]
    rw [hslot_eq]
    have hcal' := hMbrtowc (rb0.sp - 48#64 + 44#64) (word32OfBytesLE slotBs 0)
    dsimp only [mbrtowcCLocaleSpec] at hcal'
    simp only [hs0, hslot_ne0, false_or, ↓reduceIte] at hcal'
    have hst_call : (if stEff = 0#64 then pl.atomAddr internal_state_5016AtomId else stEff) = stEff := by
      simp [hstNe0]
    sym_call hcal'
    by_cases hn0 : rb0.x2 = 0#64
    · simp only [hn0, ↓reduceIte]
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0xfffffffffffffffe#64⌝ ∗ _) (by sep_perm)
        (Reaches.pure_left fun hret => ?_)
      sym_steps
      sym_step
      sym_branch
      · clear hbr
        sym_steps
        refine Reaches.bupd_in_pre_left
          (A := ptsTo (rb0.sp - 48#64 + 44#64) .full (leBytes32 (word32OfBytesLE slotBs 0)))
          (B := ptsToUninit (rb0.sp - 48#64 + 44#64) 4)
          (by sep_perm)
          (by simpa [leBytes32_len] using ptsTo_uninit_of_full (rb0.sp - 48#64 + 44#64) (leBytes32 (word32OfBytesLE slotBs 0))) ?_
        refine Reaches.mono_pre
          (P' := ptsToUninit (rb0.sp - 48#64 + 16#64 + 8#64) 24 ∗ _)
          (by rw [hsp_split]; sep_perm) ?_
        sym_stack_free
        sym_ret
      · by_cases hpc0 : rb0.x0 = 0#64 <;>
          simp [hpc0, hret, ConditionHolds, PState.ofBits4, subPState_c, subPState_z] at hbr
    · simp only [hn0, ↓reduceIte]
      refine Reaches.mono_pre
        (P' := ⌜rb_ret.x0 = if b0 = 0#8 then 0#64 else 1#64⌝ ∗ _) (by sep_perm)
        (Reaches.pure_left fun hret => ?_)
      sym_steps
      sym_step
      by_cases hpc0 : pc32 = 0#64
      · simp only [hpc0, ↓reduceIte]
        rw [hpc0] at hpc
        sym_branch
        · clear hbr
          sym_steps
          refine Reaches.bupd_in_pre_left
            (A := ptsTo (rb0.sp - 48#64 + 44#64) .full (leBytes32 (cLocaleByteToWc b0)))
            (B := ptsToUninit (rb0.sp - 48#64 + 44#64) 4)
            (by sep_perm)
            (by simpa [leBytes32_len] using ptsTo_uninit_of_full (rb0.sp - 48#64 + 44#64) (leBytes32 (cLocaleByteToWc b0))) ?_
          refine Reaches.mono_pre
            (P' := ptsToUninit (rb0.sp - 48#64 + 16#64 + 8#64) 24 ∗ _)
            (by rw [hsp_split]; sep_perm) ?_
          sym_stack_free
          sym_ret
        · simp [hpc, ConditionHolds, PState.ofBits4] at hbr
      · simp only [hpc0, ↓reduceIte]
        sym_branch
        · by_cases hb0 : b0 = 0#8 <;>
            simp [hret, hpc, hpc0, hb0, ConditionHolds, subPState_c, subPState_z] at hbr
        · clear hbr
          have hslot4 : (leBytes32 (cLocaleByteToWc b0)).length = 4 := leBytes32_len _
          have hpc4 : (leBytes32 oldC32).length = 4 := leBytes32_len _
          rw [hpc]
          sym_steps
          refine Reaches.bupd_in_pre_left
            (A := ptsTo (rb0.sp - 48#64 + 44#64) .full (leBytes32 (cLocaleByteToWc b0)))
            (B := ptsToUninit (rb0.sp - 48#64 + 44#64) 4)
            (by sep_perm)
            (by simpa [leBytes32_len] using ptsTo_uninit_of_full (rb0.sp - 48#64 + 44#64) (leBytes32 (cLocaleByteToWc b0))) ?_
          refine Reaches.mono_pre
            (P' := ptsToUninit (rb0.sp - 48#64 + 16#64 + 8#64) 24 ∗ _)
            (by rw [hsp_split]; sep_perm) ?_
          sym_stack_free
          sym_ret

/-! ## 7. Public Interface -/

public section

/-- Persistent code context for `wcrtomb`, `wctomb`, `mbrtowc`, and `mbrtoc32`. -/
@[expose] def wcharCCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded wcrtombAtom pl ∗
  CodeAtomLoaded wctombAtom pl ∗
  CodeAtomLoaded mbrtowcAtom pl ∗
  CodeAtomLoaded mbrtoc32Atom pl

instance instSepPersistentWcharCCodeCtx (pl : LinkPlacement) :
    SepPersistent (wcharCCodeCtx pl) := by
  unfold wcharCCodeCtx; infer_instance

/-- Placement & veneer obligations for C-locale wide-character functions in `MuslRustAtoms`. -/
@[expose] def WcharCPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "wcrtomb" = pl.atomAddr wcrtombAtom.id ∧
  pl.symAddr "wctomb" = pl.atomAddr wctombAtom.id ∧
  pl.symAddr "mbrtowc" = pl.atomAddr mbrtowcAtom.id ∧
  pl.symAddr "mbrtoc32" = pl.atomAddr mbrtoc32Atom.id ∧
  pl.veneerAt wcrtombAtom.id 88 = none ∧
  pl.veneerAt wctombAtom.id 16 = none ∧
  pl.veneerAt mbrtoc32Atom.id 40 = none

/-- Address of `mbrtowc`'s static `internal_state` BSS atom. -/
@[expose] def mbrtowcInternalStateAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr internal_state_5016AtomId

/-- Address of `mbrtoc32`'s static `internal_state` BSS atom. -/
@[expose] def mbrtoc32InternalStateAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr internal_state_3250AtomId

/-- Bundled C-locale wide-character contracts (`wcrtomb`, `wctomb`, `mbrtowc`, `mbrtoc32`). -/
structure WcharCIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  ctx : SepProp
  [ctxPersistent : SepPersistent ctx]
  wcrtomb_ok : ∀ (tp locPtr : BitVec 64) (dq : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
      (s : BitVec 64) (oldByte : BitVec 8) (oldErrno : BitVec 32),
      AbiCallOk onExit (pl.symAddr "wcrtomb") ctx
        (wcrtombCLocaleSpec tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno)
  wctomb_nonnull_ok : ∀ (tp locPtr : BitVec 64) (dq : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
      (s : BitVec 64) (oldByte : BitVec 8) (oldErrno : BitVec 32),
      AbiCallOk onExit (pl.symAddr "wctomb") ctx
        (wctombNonNullCLocaleSpec tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno)
  mbrtowc_ok : ∀ (tp locPtr : BitVec 64) (dq dqSt dqS : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
      (wcPtr sPtr stEff : BitVec 64) (oldWc : BitVec 32) (b0 : BitVec 8),
      AbiCallOk onExit (pl.symAddr "mbrtowc") ctx
        (mbrtowcCLocaleSpec tp locPtr dq dqSt dqS c1 c2 c3 c4 c5
          (mbrtowcInternalStateAddr pl) wcPtr sPtr stEff oldWc b0)
  mbrtoc32_nonnull_ok : ∀ (tp locPtr : BitVec 64) (dq dqSt dqS : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
      (pc32 sPtr stEff : BitVec 64) (oldC32 : BitVec 32) (b0 : BitVec 8),
      AbiCallOk onExit (pl.symAddr "mbrtoc32") ctx
        (mbrtoc32NonNullCLocaleSpec tp locPtr dq dqSt dqS c1 c2 c3 c4 c5
          (mbrtoc32InternalStateAddr pl) pc32 sPtr stEff oldC32 b0)

attribute [instance] WcharCIface.ctxPersistent

/-- Construct `WcharCIface` from placement obligations and `___errno_location`. -/
def mkWcharCIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErrno : SepProp} [SepPersistent ctxErrno]
    (hPl : WcharCPlacement pl)
    (hErrno : ∀ tp, AbiCallOk onExit (pl.symAddr "___errno_location") ctxErrno (errnoLocationSpec tp)) :
    WcharCIface onExit pl where
  ctx := wcharCCodeCtx pl ∗ ctxErrno
  wcrtomb_ok := fun tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno => by
    rw [hPl.1]
    exact AbiCallOk.mono_ctx (by unfold wcharCCodeCtx; sep_cancel)
      (wcrtomb_atom_ok onExit pl tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno hPl.2.2.2.2.1 (hErrno tp))
  wctomb_nonnull_ok := fun tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno => by
    have hwcrt : AbiCallOk onExit (pl.symAddr "wcrtomb")
        (CodeAtomLoaded wcrtombAtom pl ∗ ctxErrno)
        (wcrtombCLocaleSpec tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno) := by
      rw [hPl.1]
      exact wcrtomb_atom_ok onExit pl tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno hPl.2.2.2.2.1 (hErrno tp)
    rw [hPl.2.1]
    exact AbiCallOk.mono_ctx (by unfold wcharCCodeCtx; sep_cancel)
      (wctomb_nonnull_atom_ok onExit pl tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno hPl.2.2.2.2.2.1 hwcrt)
  mbrtowc_ok := fun tp locPtr dq dqSt dqS c1 c2 c3 c4 c5 wcPtr sPtr stEff oldWc b0 => by
    rw [hPl.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold wcharCCodeCtx; sep_cancel)
      (mbrtowc_atom_ok onExit pl tp locPtr dq dqSt dqS c1 c2 c3 c4 c5 wcPtr sPtr stEff oldWc b0)
  mbrtoc32_nonnull_ok := fun tp locPtr dq dqSt dqS c1 c2 c3 c4 c5 pc32 sPtr stEff oldC32 b0 => by
    have hmbr : ∀ wcSlot oldSlot, AbiCallOk onExit (pl.symAddr "mbrtowc")
        (CodeAtomLoaded mbrtowcAtom pl)
        (mbrtowcCLocaleSpec tp locPtr dq dqSt dqS c1 c2 c3 c4 c5
          (pl.atomAddr internal_state_5016AtomId) wcSlot sPtr stEff oldSlot b0) := fun wcSlot oldSlot => by
      rw [hPl.2.2.1]
      exact mbrtowc_atom_ok onExit pl tp locPtr dq dqSt dqS c1 c2 c3 c4 c5 wcSlot sPtr stEff oldSlot b0
    rw [hPl.2.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold wcharCCodeCtx; sep_cancel)
      (mbrtoc32_nonnull_atom_ok onExit pl tp locPtr dq dqSt dqS c1 c2 c3 c4 c5 pc32 sPtr stEff oldC32 b0
        hPl.2.2.2.2.2.2 hmbr)

theorem mkWcharCIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErrno : SepProp} [SepPersistent ctxErrno]
    (hPl : WcharCPlacement pl)
    (hErrno : ∀ tp, AbiCallOk onExit (pl.symAddr "___errno_location") ctxErrno (errnoLocationSpec tp)) :
    (mkWcharCIface onExit pl hPl hErrno).ctx = wcharCCodeCtx pl ∗ ctxErrno := by
  rfl

@[fn_spec "wcrtomb"]
theorem wcrtomb_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxErrno : SepProp} [SepPersistent ctxErrno]
    (tp locPtr : BitVec 64) (dq : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
    (s : BitVec 64) (oldByte : BitVec 8) (oldErrno : BitVec 32)
    (hsym : pl.symAddr "wcrtomb" = pl.atomAddr wcrtombAtom.id)
    (hVeneer : pl.veneerAt wcrtombAtom.id 88 = none)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErrno (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.symAddr "wcrtomb")
      (CodeAtomLoaded wcrtombAtom pl ∗ ctxErrno)
      (wcrtombCLocaleSpec tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno) := by
  rw [hsym]
  exact wcrtomb_atom_ok onExit pl tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno hVeneer hErrno

@[fn_spec "wctomb"]
theorem wctomb_nonnull_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxWcrtomb : SepProp} [SepPersistent ctxWcrtomb]
    (tp locPtr : BitVec 64) (dq : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
    (s : BitVec 64) (oldByte : BitVec 8) (oldErrno : BitVec 32)
    (hsym : pl.symAddr "wctomb" = pl.atomAddr wctombAtom.id)
    (hVeneer : pl.veneerAt wctombAtom.id 16 = none)
    (hWcrtomb : AbiCallOk onExit (pl.symAddr "wcrtomb") ctxWcrtomb
      (wcrtombCLocaleSpec tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno)) :
    AbiCallOk onExit (pl.symAddr "wctomb")
      (CodeAtomLoaded wctombAtom pl ∗ ctxWcrtomb)
      (wctombNonNullCLocaleSpec tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno) := by
  rw [hsym]
  exact wctomb_nonnull_atom_ok onExit pl tp locPtr dq c1 c2 c3 c4 c5 s oldByte oldErrno hVeneer hWcrtomb

@[fn_spec "mbrtowc"]
theorem mbrtowc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp locPtr : BitVec 64) (dq dqSt dqS : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
    (wcPtr sPtr stEff : BitVec 64) (oldWc : BitVec 32) (b0 : BitVec 8)
    (hsym : pl.symAddr "mbrtowc" = pl.atomAddr mbrtowcAtom.id) :
    AbiCallOk onExit (pl.symAddr "mbrtowc")
      (CodeAtomLoaded mbrtowcAtom pl)
      (mbrtowcCLocaleSpec tp locPtr dq dqSt dqS c1 c2 c3 c4 c5
        (pl.atomAddr internal_state_5016AtomId) wcPtr sPtr stEff oldWc b0) := by
  rw [hsym]
  exact mbrtowc_atom_ok onExit pl tp locPtr dq dqSt dqS c1 c2 c3 c4 c5 wcPtr sPtr stEff oldWc b0

@[fn_spec "mbrtoc32"]
theorem mbrtoc32_nonnull_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMbrtowc : SepProp} [SepPersistent ctxMbrtowc]
    (tp locPtr : BitVec 64) (dq dqSt dqS : Dfrac) (c1 c2 c3 c4 c5 : BitVec 64)
    (pc32 sPtr stEff : BitVec 64) (oldC32 : BitVec 32) (b0 : BitVec 8)
    (hsym : pl.symAddr "mbrtoc32" = pl.atomAddr mbrtoc32Atom.id)
    (hVeneer : pl.veneerAt mbrtoc32Atom.id 40 = none)
    (hMbrtowc : ∀ (wcSlot : BitVec 64) (oldSlot : BitVec 32),
      AbiCallOk onExit (pl.symAddr "mbrtowc") ctxMbrtowc
        (mbrtowcCLocaleSpec tp locPtr dq dqSt dqS c1 c2 c3 c4 c5
          (pl.atomAddr internal_state_5016AtomId) wcSlot sPtr stEff oldSlot b0)) :
    AbiCallOk onExit (pl.symAddr "mbrtoc32")
      (CodeAtomLoaded mbrtoc32Atom pl ∗ ctxMbrtowc)
      (mbrtoc32NonNullCLocaleSpec tp locPtr dq dqSt dqS c1 c2 c3 c4 c5
        (pl.atomAddr internal_state_3250AtomId) pc32 sPtr stEff oldC32 b0) := by
  rw [hsym]
  exact mbrtoc32_nonnull_atom_ok onExit pl tp locPtr dq dqSt dqS c1 c2 c3 c4 c5
    pc32 sPtr stEff oldC32 b0 hVeneer hMbrtowc

end

end VerifiedLibraries.MuslRust
