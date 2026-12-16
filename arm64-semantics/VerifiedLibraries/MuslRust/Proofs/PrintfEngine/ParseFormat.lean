/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Pure
public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Atoms

/-!
# Literal Scanning & Conversion Specifier Parsing (`PrintfEngine.ParseFormat`)

- **Layer / Role**: Untrusted machine-code proof (`Role::Proof`, zero TCB cost).
- **Purpose**: Proves the format-string scanning loops (`+00a0..+00c0`, `+0048..+0090`,
  `+00c4..+00dc`) and conversion-specifier parsing (`+00e0..+0410`: non-positional prefix,
  flags loop, inline & `*` width, inline & `.*` precision, and `states` DFA loop).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Format-String Byte Focus & Arithmetic Helpers -/

/-- Equality splitting a single byte `i` out of `ptsTo fmtPtr dq (fmt ++ [0#8])`. -/
theorem fmt_byte_eq {fmtPtr : BitVec 64} {dq : Dfrac} {fmt : List (BitVec 8)}
    {i : Nat} (hi : i < (fmt ++ [0#8]).length) :
    ptsTo fmtPtr dq (fmt ++ [0#8]) =
      ptsTo (fmtPtr + BitVec.ofNat 64 i) dq [(fmt ++ [0#8])[i]'hi] ∗
      PtsToFocusedRest fmtPtr dq (fmt ++ [0#8]) i 1 := by
  have hlen : i + 1 ≤ (fmt ++ [0#8]).length := by omega
  have htake : AtomSep.Pure.readSlice (fmt ++ [0#8]) i 1 = [(fmt ++ [0#8])[i]'hi] := by
    unfold AtomSep.Pure.readSlice
    have h1 : ∀ (xs : List (BitVec 8)) (k : Nat) (hk : k < xs.length),
        (xs.drop k).take 1 = [xs[k]'hk] := by
      intro xs; induction xs with
      | nil => intro k hk; simp at hk
      | cons x rest ih =>
        intro k hk; cases k with
        | zero => simp
        | succ m => simp [ih m (by simpa using hk)]
    exact h1 (fmt ++ [0#8]) i hi
  exact AtomSep.ptsTo_focus_eq_simplified (base := fmtPtr) (addr := fmtPtr + BitVec.ofNat 64 i)
    (dq := dq) (fullBs := fmt ++ [0#8]) (off := i) (len := 1) rfl hlen htake

/-- Equality splitting a contiguous sub-slice `[off, off + len)` out of `ptsTo fmtPtr dq (fmt ++ [0#8])`. -/
theorem fmt_slice_eq {fmtPtr : BitVec 64} {dq : Dfrac} {fmt : List (BitVec 8)}
    {off len : Nat} (hle : off + len ≤ (fmt ++ [0#8]).length) :
    ptsTo fmtPtr dq (fmt ++ [0#8]) =
      ptsTo (fmtPtr + BitVec.ofNat 64 off) dq (((fmt ++ [0#8]).drop off).take len) ∗
      PtsToFocusedRest fmtPtr dq (fmt ++ [0#8]) off len :=
  AtomSep.ptsTo_focus_eq_simplified (base := fmtPtr) (addr := fmtPtr + BitVec.ofNat 64 off)
    (dq := dq) (fullBs := fmt ++ [0#8]) (off := off) (len := len) rfl hle rfl

/-- Index arithmetic of the `states` DFA (`+03d8..+03f0`): `(((ps << 3) - ps) << 2 + ps) << 1 = 58 * ps`. -/
theorem states_row_offset_eq (ps : Nat) (hps : ps < 8) :
    let x11 : BitVec 64 := BitVec.ofNat 64 ps
    let x5_0 := (x11 &&& 0xff#64) <<< 3
    let x5_1 := x5_0 - (x11 &&& 0xff#64)
    let x5_2 := x5_1 <<< 2
    let x5_3 := x5_2 + (x11 &&& 0xff#64)
    x5_3 <<< 1 = BitVec.ofNat 64 (58 * ps) := by
  have hall : ∀ p : Fin 8,
      let x11 : BitVec 64 := BitVec.ofNat 64 p.val
      ((((x11 &&& 0xff#64) <<< 3 - (x11 &&& 0xff#64)) <<< 2 + (x11 &&& 0xff#64)) <<< 1) =
        BitVec.ofNat 64 (58 * p.val) := by
    decide
  exact hall ⟨ps, hps⟩

private theorem states_x5_offset_eq (x11 : BitVec 64) (ps : Nat) (hps : ps < 8)
    (hx11 : x11.truncate 32 = BitVec.ofNat 32 ps) :
    (((x11 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)) <<< 3 -
        BitVec.zeroExtend 64 (BitVec.truncate 8 x11)) <<< 2 +
        BitVec.zeroExtend 64 (BitVec.truncate 8 x11)) <<< 1 =
      BitVec.ofNat 64 (58 * ps) := by
  have h1 : x11 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) =
      (x11.truncate 32).zeroExtend 64 &&& 0xff#64 := by bv_solve
  have h2 : BitVec.zeroExtend 64 (BitVec.truncate 8 x11) =
      (x11.truncate 32).zeroExtend 64 &&& 0xff#64 := by bv_solve
  have h3 : (BitVec.ofNat 32 ps).zeroExtend 64 = BitVec.ofNat 64 ps := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, h2, hx11, h3]
  exact states_row_offset_eq ps hps

private theorem trunc32_zext64_eq (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_solve

private theorem trunc32_or_zext64 (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b) = a ||| b := by bv_solve

private theorem subPState_zero_z (a : BitVec 32) :
    (subPState a 0#32).z = (a == 0#32) := by bv_solve

theorem parseFlags_length_le (fl : BitVec 32) (rem : List (BitVec 8)) :
    (parseFlags fl rem).2.length ≤ rem.length := by
  induction rem generalizing fl with
  | nil => simp [parseFlags]
  | cons b bs ih =>
    simp only [parseFlags]; split
    · have := ih (fl ||| flagBitOf b); simp at this ⊢; omega
    · simp

theorem parseStateDfa_length_le {ps psOut : Nat} {rem rest : List (BitVec 8)}
    {st : BitVec 32} {convChar : BitVec 8}
    (h : parseStateDfa ps rem = some (psOut, st, convChar, rest)) :
    rest.length < rem.length := by
  induction rem generalizing ps with
  | nil => simp [parseStateDfa] at h
  | cons x xs ih =>
    simp only [parseStateDfa] at h
    split at h
    · split at h
      · have := ih h; simp; omega
      · split at h
        · cases h
        · cases h; simp
    · cases h

private theorem flag_lsr_lsb0 (b : BitVec 8) (hle : b.zeroExtend 32 - 0x20#32 ≤ 0x1f#32) :
    (FLAG_MASK >>> ((b.zeroExtend 32 - 0x20#32).toNat % 32)).getLsbD 0 = isFlagByte b := by
  have hall : ∀ k : Fin 256,
      let b : BitVec 8 := BitVec.ofNat 8 k.val
      b.zeroExtend 32 - 0x20#32 ≤ 0x1f#32 →
      (FLAG_MASK >>> ((b.zeroExtend 32 - 0x20#32).toNat % 32)).getLsbD 0 = isFlagByte b := by
    decide +kernel
  have hb : BitVec.ofNat 8 b.toNat = b := by apply BitVec.eq_of_toNat_eq; simp
  simpa [hb] using hall ⟨b.toNat, b.isLt⟩ (by simpa [hb] using hle)

private theorem flag_lsl_eq (b : BitVec 8) (hle : b.zeroExtend 32 - 0x20#32 ≤ 0x1f#32) :
    (1#32 <<< ((b.zeroExtend 32 - 0x20#32).toNat % 32)) = flagBitOf b := by
  unfold flagBitOf
  have hlt : (b.zeroExtend 32 - 0x20#32).toNat < 32 := by bv_omega
  rw [Nat.mod_eq_of_lt hlt]

private theorem bv8_zext32_eq_ofNat (x : BitVec 8) :
    x.zeroExtend 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem bv8_sub1_not_gt7 {x : BitVec 8} (h1 : 1#8 ≤ x) (h2 : x ≤ 8#8) :
    ¬(7#32 < x.zeroExtend 32 - 1#32) := by bv_omega

private theorem bv8_sub1_gt7 {x : BitVec 8} (h : 8#8 < x) :
    7#32 < x.zeroExtend 32 - 1#32 := by bv_omega

private theorem bv8_col_se64 {ch : BitVec 8} (hle : ch.zeroExtend 32 - 0x41#32 ≤ 0x39#32) :
    (ch.zeroExtend 32 - 0x41#32).signExtend 64 =
      BitVec.ofNat 64 (ch.zeroExtend 32 - 0x41#32).toNat := by
  have hall : ∀ k : Fin 256,
      let ch : BitVec 8 := BitVec.ofNat 8 k.val
      ch.zeroExtend 32 - 0x41#32 ≤ 0x39#32 →
      (ch.zeroExtend 32 - 0x41#32).signExtend 64 =
        BitVec.ofNat 64 (ch.zeroExtend 32 - 0x41#32).toNat := by
    decide +kernel
  have hch : BitVec.ofNat 8 ch.toNat = ch := by apply BitVec.eq_of_toNat_eq; simp
  simpa [hch] using hall ⟨ch.toNat, ch.isLt⟩ (by simpa [hch] using hle)

/-- Whether the remaining format string starts with a positional arg prefix `d$` (`'0'..'9'` followed by `'$'`). -/
@[expose] def startsWithPosArg : List (BitVec 8) → Bool
  | b0 :: 0x24#8 :: _ => isAsciiDigit b0
  | _ => false

/-! ## 2. Inner Literal-Scan Loop (`+00b0..+00c0`) & `%%` Pair Loop (`+0048..+0068`) -/

/-- Literal scan loop (`+00b0..+00c0`): starting at `x2 = fmtPtr + idx` with `w5 = (fmt ++ [0])[idx]`,
    advances `x2` by `scanLitLen (fmt.drop idx)` and reaches `+0048`. -/
theorem scanLit_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (_hnoNul : 0#8 ∉ fmt)
    (hfmtBound : fmt.length < 2 ^ 31) :
    ∀ (k : Nat) (idx : Nat) (rb : MachineRegs)
      (hidx : idx ≤ fmt.length)
      (hlen : scanLitLen (fmt.drop idx) = k),
      rb.x2 = fmtPtr + BitVec.ofNat 64 idx →
      rb.x5.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32 →
      (∀ rb' : MachineRegs,
        let endIdx := idx + k
        rb'.sp = rb.sp →
        rb'.x2 = fmtPtr + BitVec.ofNat 64 endIdx →
        rb'.x5.truncate 32 = ((fmt ++ [0#8])[endIdx]'(by
          have hle := scanLitLen_le (fmt.drop idx)
          rw [hlen, List.length_drop] at hle; simp; omega)).zeroExtend 32 →
        rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x24 = rb.x24 →
        rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb' →
        Reaches onExit (printfCoreAddr pl + 0x48#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
          post) →
      Reaches onExit (printfCoreAddr pl + 0xb0#64)
        (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro k
  induction k with
  | zero =>
    intro idx rb hidx hlen hx2 hw5 hcont
    have hstop : (fmt ++ [0#8])[idx]'(by simp; omega) = 0x25#8 ∨
        (fmt ++ [0#8])[idx]'(by simp; omega) = 0#8 := by
      by_cases hlt : idx < fmt.length
      · have hdrop : fmt.drop idx = (fmt[idx]'hlt) :: fmt.drop (idx + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hdrop] at hlen
        simp only [scanLitLen] at hlen
        split at hlen
        · rename_i hc
          rw [List.getElem_append_left hlt]
          simp only [Bool.or_eq_true, beq_iff_eq] at hc
          exact hc
        · omega
      · have heq : idx = fmt.length := by omega
        subst heq; right; simp
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps! to 0xb8
    sym_branch hbr
    · sym_bind_regs rb1
      exact reaches_pre (by sep_cancel)
        (hcont rb1 rfl hx2 hw5 rfl rfl rfl rfl rfl (simdCalleeSavedEq_refl rb))
    · exfalso
      unfold ConditionHolds at hbr
      rw [hw5] at hbr
      rcases hstop with h | h <;> rw [h] at hbr <;> simp [PState.ofBits4] at hbr
  | succ k' ih =>
    intro idx rb hidx hlen hx2 hw5 hcont
    have hlt : idx < fmt.length := by
      cases Nat.lt_or_ge idx fmt.length with
      | inl h => exact h
      | inr hge =>
        have heq : idx = fmt.length := by omega
        subst heq; simp [scanLitLen] at hlen
    have hdrop : fmt.drop idx = (fmt[idx]'hlt) :: fmt.drop (idx + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop] at hlen
    simp only [scanLitLen] at hlen
    have hne : fmt[idx]'hlt ≠ 0x25#8 ∧ fmt[idx]'hlt ≠ 0#8 := by
      split at hlen
      · omega
      · rename_i hc; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc; exact hc
    have hlen' : scanLitLen (fmt.drop (idx + 1)) = k' := by
      split at hlen
      · omega
      · omega
    have hbyteEq : (fmt ++ [0#8])[idx]'(by simp; omega) = fmt[idx]'hlt :=
      List.getElem_append_left hlt
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps! to 0xb8
    sym_branch hbr
    · exfalso
      unfold ConditionHolds at hbr
      rw [hw5, hbyteEq] at hbr
      have hne1 : ((fmt[idx]'hlt).zeroExtend 32 != BitVec.truncate 32 37#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq; apply hne.1
        have := congrArg (BitVec.truncate 8) heq; simpa using this
      have hne2 : (fmt[idx]'hlt).zeroExtend 32 ≠ 0#32 := by
        intro heq; apply hne.2
        have := congrArg (BitVec.truncate 8) heq; simpa using this
      have h0 : BitVec.truncate 32 0#64 = 0#32 := by decide
      rw [hne1, h0] at hbr
      simp only [↓reduceIte] at hbr
      rw [subPState_zero_z, beq_false_of_ne hne2] at hbr; cases hbr
    · -- Fallthrough to `+00bc`: `ldrb w5, [x2, #1]!; b +00b0`
      have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
      have haddr : rb.x2 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by
        rw [hx2]; bv_omega
      rw [fmt_byte_eq hi1, ← haddr]
      sym_steps to 0xb0
      sym_bind_regs rb1
      rw [haddr]
      refine reaches_pre ?_
        (ih (idx + 1) rb1 (by omega) hlen' (by simp [rb1, haddr]) (by simp [rb1]) ?_)
      · rw [fmt_byte_eq hi1]; sep_cancel
      intro rb2; dsimp only; intro hsp2 hx2_2 hw5_2 hx20_2 hx21_2 hx24_2 hx28_2 hx29_2 hsimd2
      have hend : idx + 1 + k' = idx + (k' + 1) := by omega
      exact hcont rb2 hsp2 (by simpa [hend] using hx2_2) (by simpa [hend] using hw5_2)
        hx20_2 hx21_2 hx24_2 hx28_2 hx29_2 hsimd2

/-- `%%` pair-scanning loop (`+0058..+0068`, `+0050..+0054`): advances `x19` by `2 * k` and `x2` by `k`,
    reaching `+006c`. -/
theorem scanPercentPairs_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31) :
    ∀ (k : Nat) (idx zIdx : Nat) (rb : MachineRegs)
      (hidx : idx ≤ fmt.length),
      countPercentPairs (fmt.drop idx) = k →
      rb.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb.x2 = fmtPtr + BitVec.ofNat 64 zIdx →
      rb.x5.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32 →
      (∀ rb' : MachineRegs,
        rb'.sp = rb.sp →
        rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + 2 * k) →
        rb'.x2 = fmtPtr + BitVec.ofNat 64 (zIdx + k) →
        rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x24 = rb.x24 →
        rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb' →
        Reaches onExit (printfCoreAddr pl + 0x6c#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
          post) →
      Reaches onExit (printfCoreAddr pl + 0x58#64)
        (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro k
  induction k with
  | zero =>
    intro idx zIdx rb hidx hcnt hx19 hx2 hw5 hcont
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x5c
    sym_branch hbrNe
    · -- `*x19 ≠ '%'` -> exits directly to `+006c`
      sym_bind_regs rb1
      exact reaches_pre (by sep_cancel)
        (hcont rb1 rfl (by simpa using hx19) (by simpa using hx2) rfl rfl rfl rfl rfl (simdCalleeSavedEq_refl rb))
    · -- `*x19 = '%'`, so `idx < fmt.length`, inspect `x19[1]`
      have hch0 : (fmt ++ [0#8])[idx]'(by simp; omega) = 0x25#8 := by
        rw [hw5] at hbrNe
        simp only [bne_eq_false_iff_eq] at hbrNe
        have := congrArg (BitVec.truncate 8) hbrNe; simpa using this
      have hlt : idx < fmt.length := by
        cases Nat.lt_or_ge idx fmt.length with
        | inl h => exact h
        | inr hge =>
          have heq : idx = fmt.length := by omega
          subst heq; simp at hch0
      have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
      have hne1 : (fmt ++ [0#8])[idx + 1]'hi1 ≠ 0x25#8 := by
        intro heq1
        by_cases hlt1 : idx + 1 < fmt.length
        · have hdrop0 : fmt.drop idx = (fmt[idx]'hlt) :: (fmt[idx + 1]'hlt1) :: fmt.drop (idx + 2) := by
            rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hlt1]
          have h0' : fmt[idx]'hlt = 0x25#8 := by simpa [List.getElem_append_left hlt] using hch0
          have h1' : fmt[idx + 1]'hlt1 = 0x25#8 := by simpa [List.getElem_append_left hlt1] using heq1
          rw [hdrop0, h0', h1'] at hcnt
          simp [countPercentPairs] at hcnt
        · have heq : idx + 1 = fmt.length := by omega
          simp [heq] at heq1
      have haddr : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by rw [hx19]; bv_omega
      rw [fmt_byte_eq hi1, ← haddr]
      sym_steps to 0x68
      sym_branch hbrEq
      · exfalso
        have heq : ((fmt ++ [0#8])[idx + 1]'hi1).zeroExtend 32 = 0x25#32 := by simpa using hbrEq
        have := congrArg (BitVec.truncate 8) heq
        exact hne1 (by simpa using this)
      · sym_bind_regs rb1
        rw [haddr]
        refine reaches_pre ?_
          (hcont rb1 rfl (by simpa using hx19) (by simpa using hx2) rfl rfl rfl rfl rfl (simdCalleeSavedEq_refl rb))
        rw [fmt_byte_eq hi1]; sep_cancel
  | succ k' ih =>
    intro idx zIdx rb hidx hcnt hx19 hx2 hw5 hcont
    have hlt2 : idx + 2 ≤ fmt.length := by
      have := countPercentPairs_double_le (fmt.drop idx)
      rw [hcnt, List.length_drop] at this; omega
    have hdrop : fmt.drop idx = (fmt[idx]'(by omega)) :: (fmt[idx + 1]'(by omega)) :: fmt.drop (idx + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    have hpairs : fmt[idx]'(by omega) = 0x25#8 ∧ fmt[idx + 1]'(by omega) = 0x25#8 ∧
        countPercentPairs (fmt.drop (idx + 2)) = k' := by
      rw [hdrop] at hcnt
      unfold countPercentPairs at hcnt
      split at hcnt
      · rename_i r heq
        have h0 := (List.cons.inj heq).1
        have h12 := List.cons.inj (List.cons.inj heq).2
        exact ⟨h0, h12.1, by rw [h12.2]; omega⟩
      · omega
    have hch0 : (fmt ++ [0#8])[idx]'(by simp; omega) = 0x25#8 := by
      rw [List.getElem_append_left (by omega)]; exact hpairs.1
    have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
    have hi2 : idx + 2 < (fmt ++ [0#8]).length := by simp; omega
    have hch1 : (fmt ++ [0#8])[idx + 1]'hi1 = 0x25#8 := by
      rw [List.getElem_append_left (by omega)]; exact hpairs.2.1
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x5c
    sym_branch hbrNe
    · exfalso; rw [hw5, hch0] at hbrNe; simp at hbrNe
    · have haddr1 : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by rw [hx19]; bv_omega
      rw [fmt_byte_eq hi1, ← haddr1]
      sym_steps to 0x68
      sym_branch hbrEq
      · -- `b.eq 0x50` taken! Restore `idx + 1` byte, focus `idx + 2` byte, step `+0050..+0054`
        rw [haddr1]
        sym_bind_regs rb0
        have haddr2 : rb.x19 + 2#64 = fmtPtr + BitVec.ofNat 64 (idx + 2) := by rw [hx19]; bv_omega
        refine reaches_pre
          (P' := ctx ∗ regsOwn rb0 ∗ CodeAtomLoaded printf_coreAtom pl ∗
                 ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
          (by rw [fmt_byte_eq hi1]; sep_perm) ?_
        rw [fmt_byte_eq hi2, ← haddr2]
        sym_steps to 0x58
        sym_bind_regs rb1
        rw [haddr2]
        have hx2_1 : rb1.x2 = fmtPtr + BitVec.ofNat 64 (zIdx + 1) := by
          simp only [rb1, hx2]; bv_omega
        refine reaches_pre ?_
          (ih (idx + 2) (zIdx + 1) rb1 (by omega) hpairs.2.2 (by simp [rb1, haddr2])
            hx2_1 (by simp [rb1]) ?_)
        · rw [fmt_byte_eq hi2]; sep_cancel
        intro rb2 hsp2 hx19_2 hx2_2 hx20_2 hx21_2 hx24_2 hx28_2 hx29_2 hsimd2
        have he1 : idx + 2 + 2 * k' = idx + 2 * (k' + 1) := by omega
        have he2 : zIdx + 1 + k' = zIdx + (k' + 1) := by omega
        exact hcont rb2 hsp2 (by simpa [he1] using hx19_2) (by simpa [he2] using hx2_2)
          hx20_2 hx21_2 hx24_2 hx28_2 hx29_2 hsimd2
      · exfalso; rw [hch1] at hbrEq; simp at hbrEq

/-! ## 3. Flag Loop (`+012c..+0148`) & `getint` Loops (`+022c..+027c`, `+0364..+03bc`) -/

/-- Flag parsing loop (`+0138..+0148`, `+012c..+0134`): consumes all leading flag bytes and
    reaches `+014c` with accumulated `w25 = (parseFlags fl (fmt.drop idx)).1`. -/
theorem parseFlags_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    {fmtPtr : BitVec 64} {dqFmt : Dfrac} {fmt : List (BitVec 8)}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    (hfmtBound : fmt.length < 2 ^ 31) :
    ∀ (rem : List (BitVec 8)) (idx : Nat) (fl : BitVec 32) (rb : MachineRegs)
      (hidx : idx ≤ fmt.length)
      (hdrop : fmt.drop idx = rem),
      rb.x19 = fmtPtr + BitVec.ofNat 64 idx →
      rb.x0.truncate 32 = ((fmt ++ [0#8])[idx]'(by simp; omega)).zeroExtend 32 →
      rb.x5.truncate 32 = FLAG_MASK →
      rb.x11.truncate 32 = 1#32 →
      rb.x25.truncate 32 = fl →
      (∀ rb' : MachineRegs,
        let res := parseFlags fl rem
        let consumed := rem.length - res.2.length
        rb'.sp = rb.sp →
        rb'.x19 = fmtPtr + BitVec.ofNat 64 (idx + consumed) →
        rb'.x0.truncate 32 = ((fmt ++ [0#8])[idx + consumed]'(by
          have hremLen : rem.length = fmt.length - idx := by rw [← hdrop, List.length_drop]
          have _hle := parseFlags_length_le fl rem
          simp; omega)).zeroExtend 32 →
        rb'.x2.truncate 32 = rb.x2.truncate 32 →
        rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
        rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
        rb'.x25.truncate 32 = res.1 →
        rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
        SimdCalleeSavedEq rb rb' →
        Reaches onExit (printfCoreAddr pl + 0x14c#64)
          (ctx ∗ regsOwn rb' ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
          post) →
      Reaches onExit (printfCoreAddr pl + 0x138#64)
        (ctx ∗ regsOwn rb ∗ ptsTo fmtPtr dqFmt (fmt ++ [0#8]) ∗ R)
        post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  intro rem
  induction rem with
  | nil =>
    intro idx fl rb hidx hdrop hx19 hw0 hw5 hw11 hw25 hcont
    have heq : idx = fmt.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hch : (fmt ++ [0#8])[idx]'(by simp; omega) = 0#8 := by subst heq; simp
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x140
    sym_branch hbrHi
    · sym_bind_regs rb1
      exact reaches_pre (by sep_cancel)
        (hcont rb1 rfl (by simpa [parseFlags] using hx19) (by simpa [parseFlags] using hw0)
          rfl rfl rfl rfl rfl rfl hw25 rfl rfl (simdCalleeSavedEq_refl rb))
    · exfalso; rw [hw0, hch] at hbrHi; simp at hbrHi
  | cons b bs ih =>
    intro idx fl rb hidx hdrop hx19 hw0 hw5 hw11 hw25 hcont
    have hlt : idx < fmt.length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hch : (fmt ++ [0#8])[idx]'(by simp; omega) = b := by
      rw [List.getElem_append_left hlt]
      have h1 := List.drop_eq_getElem_cons hlt
      rw [hdrop] at h1; exact (List.cons.inj h1).1.symm
    have hdrop' : fmt.drop (idx + 1) = bs := by
      have h1 := List.drop_eq_getElem_cons hlt
      rw [hdrop] at h1; exact (List.cons.inj h1).2.symm
    have hlenBs : bs.length = fmt.length - (idx + 1) := by
      rw [← hdrop', List.length_drop]
    unfold printfCoreAddr
    refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
    sym_steps to 0x140
    by_cases hflag : isFlagByte b = true
    · -- `b` IS a flag byte -> `b.hi` not taken, `tbnz w4, #0, 0x12c` taken!
      have hdLe : (b.zeroExtend 32 - 0x20#32) ≤ 0x1f#32 := by
        unfold isFlagByte at hflag; simp only [Bool.and_eq_true, decide_eq_true_eq] at hflag; exact hflag.1
      have hbit : (((FLAG_MASK >>> (b.zeroExtend 32 - 0x20#32).toNat) &&& 1#32) == 1#32) = true := by
        unfold isFlagByte at hflag; simp only [Bool.and_eq_true] at hflag; exact hflag.2
      sym_branch hbrHi
      · exfalso
        rw [hw0, hch] at hbrHi
        have : ¬(0x1f#32 < b.zeroExtend 32 - 0x20#32) := by bv_omega
        simp [this] at hbrHi
      · sym_steps to 0x148
        sym_branch hbrTbnz
        · -- Taken to `+012c`: read `x19[1]`, update `w25`, loop to `+0138`!
          have hi1 : idx + 1 < (fmt ++ [0#8]).length := by simp; omega
          have haddr : rb.x19 + 1#64 = fmtPtr + BitVec.ofNat 64 (idx + 1) := by rw [hx19]; bv_omega
          rw [fmt_byte_eq hi1, ← haddr]
          sym_steps to 0x138
          sym_bind_regs rb1
          rw [haddr]
          have hw25_1 : rb1.x25.truncate 32 = fl ||| flagBitOf b := by
            have hsh := flag_lsl_eq b hdLe
            have h32 : BitVec.truncate 32 32#64 = 0x20#32 := by decide
            simp only [rb1, hw25, hw11, hw0, hch, h32]
            rw [trunc32_zext64_eq, trunc32_or_zext64, hsh]
          refine reaches_pre ?_
            (ih (idx + 1) (fl ||| flagBitOf b) rb1 (by omega) hdrop' (by simp [rb1, haddr])
              (by simp [rb1]) hw5 hw11 hw25_1 ?_)
          · rw [fmt_byte_eq hi1]; sep_cancel
          intro rb2; dsimp only; intro hsp2 hx19_2 hw0_2 hw2_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hw25_2 hx28_2 hx29_2 hsimd2
          have hparse : parseFlags fl (b :: bs) = parseFlags (fl ||| flagBitOf b) bs := by
            simp [parseFlags, hflag]
          have hle2 := parseFlags_length_le (fl ||| flagBitOf b) bs
          have hcons : idx + 1 + (bs.length - (parseFlags (fl ||| flagBitOf b) bs).2.length) =
              idx + ((b :: bs).length - (parseFlags fl (b :: bs)).2.length) := by
            rw [hparse, List.length_cons]; omega
          exact hcont rb2 hsp2 (by simpa [hcons] using hx19_2) (by simpa [hcons] using hw0_2)
            hw2_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 (by simpa [hparse] using hw25_2)
            hx28_2 hx29_2 hsimd2
        · exfalso
          have h32 : BitVec.truncate 32 32#64 = 0x20#32 := by decide
          rw [hw5, hw0, hch, h32] at hbrTbnz
          have hsh := flag_lsr_lsb0 b hdLe
          rw [hflag] at hsh
          rw [hsh] at hbrTbnz; cases hbrTbnz
    · -- `b` is NOT a flag byte -> exits to `+014c`!
      have hflagF : isFlagByte b = false := by
        cases h : isFlagByte b
        · rfl
        · exact absurd h hflag
      have hparse : parseFlags fl (b :: bs) = (fl, b :: bs) := by
        simp [parseFlags, hflagF]
      sym_branch hbrHi
      · sym_bind_regs rb1
        exact reaches_pre (by sep_cancel)
          (hcont rb1 rfl (by simpa [hparse] using hx19) (by simpa [hparse] using hw0)
            rfl rfl rfl rfl rfl rfl (by simpa [hparse] using hw25) rfl rfl (simdCalleeSavedEq_refl rb))
      · sym_steps to 0x148
        sym_branch hbrTbnz
        · exfalso
          have h32 : BitVec.truncate 32 32#64 = 0x20#32 := by decide
          have h31 : BitVec.truncate 32 31#64 = 0x1f#32 := by decide
          rw [hw0, hch, h32] at hbrHi hbrTbnz
          rw [h31] at hbrHi
          rw [hw5] at hbrTbnz
          have hdLe : (b.zeroExtend 32 - 0x20#32) ≤ 0x1f#32 := by
            have hnotGt : ¬(0x1f#32 < b.zeroExtend 32 - 0x20#32) := by
              simpa using hbrHi
            bv_omega
          have hsh := flag_lsr_lsb0 b hdLe
          rw [hflagF] at hsh
          rw [hsh] at hbrTbnz; cases hbrTbnz
        · sym_bind_regs rb1
          exact reaches_pre (by sep_cancel)
            (hcont rb1 rfl (by simpa [hparse] using hx19) (by simpa [hparse] using hw0)
              rfl rfl rfl rfl rfl rfl (by simpa [hparse] using hw25) rfl rfl (simdCalleeSavedEq_refl rb))

end VerifiedLibraries.MuslRust.PrintfEngine
