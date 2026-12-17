/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# Parametric `core::fmt::num` Foundation, `usize::__fmt`, & `<u8 as Octal>::fmt` (`VerifiedLibraries.RustStd.Proofs.Fmt.FmtNumParam`)

Pure octal digit formatting model, parametric `core::fmt::Formatter::pad_integral` callee
contract (`padIntegralParamSpec`, supporting both unpadded and width/zero-padded formats
such as `:03o`, `:02x`, `:06o`, `:08x`), and placement-generic `AtomSep` proofs for:
- `core::fmt::num::imp::usize::__fmt` (`44 B`, ICF-shared with `u64::__fmt`)
- `<u8 as core::fmt::Octal>::fmt` (`116 B`)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

public section

/-! ## Pure Octal Digit Model -/

/-- ASCII octal digit for `n < 8` (`'0'..'7'`). -/
@[expose] def octalDigit (n : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (48 + n)

/-- Fuel-indexed big-endian octal digit list for `n : Nat` (non-empty: `"0"` for `0`). -/
@[expose] def formatOctalAux : Nat → Nat → List (BitVec 8)
  | 0, n => [octalDigit (n % 8)]
  | fuel + 1, n =>
    if n < 8 then [octalDigit n]
    else formatOctalAux fuel (n / 8) ++ [octalDigit (n % 8)]

/-- Big-endian ASCII octal digits of `n : Nat` (non-empty). -/
@[expose] def formatOctalNat (n : Nat) : List (BitVec 8) :=
  formatOctalAux n n

theorem formatOctalAux_fuel_irrel {f1 f2 n : Nat} (h1 : n ≤ f1) (h2 : n ≤ f2) :
    formatOctalAux f1 n = formatOctalAux f2 n := by
  induction n using Nat.strongRecOn generalizing f1 f2 with
  | ind n ih =>
    cases f1 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn; cases f2 <;> simp [formatOctalAux]
    | succ f1' =>
      cases f2 with
      | zero =>
        have hn : n = 0 := by omega
        subst hn; simp [formatOctalAux]
      | succ f2' =>
        simp only [formatOctalAux]
        by_cases hlt : n < 8
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          have hdiv : n / 8 < n := Nat.div_lt_self (by omega) (by omega)
          rw [ih (n / 8) hdiv (f1 := f1') (f2 := f2') (by omega) (by omega)]

theorem formatOctalNat_lt8 {n : Nat} (h : n < 8) :
    formatOctalNat n = [octalDigit n] := by
  unfold formatOctalNat
  cases n with
  | zero => rfl
  | succ k => simp [formatOctalAux, h]

theorem formatOctalNat_ge8 {n : Nat} (h : 8 ≤ n) :
    formatOctalNat n = formatOctalNat (n / 8) ++ [octalDigit (n % 8)] := by
  unfold formatOctalNat
  cases hn : n with
  | zero => omega
  | succ k =>
    have hnot : ¬(k + 1 < 8) := by omega
    simp only [formatOctalAux, hnot, ↓reduceIte]
    rw [formatOctalAux_fuel_irrel (f1 := k) (f2 := (k + 1) / 8) (by omega) (Nat.le_refl _)]

theorem formatOctalNat_length_pos (n : Nat) : 1 ≤ (formatOctalNat n).length := by
  by_cases h : n < 8
  · rw [formatOctalNat_lt8 h]; simp
  · rw [formatOctalNat_ge8 (by omega)]; simp

theorem formatOctalNat_length_le {n k : Nat} (h : n < 8 ^ k) (hk : 1 ≤ k) :
    (formatOctalNat n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hlt : n < 8
    · rw [formatOctalNat_lt8 hlt]; simp
    · rw [formatOctalNat_ge8 (by omega), List.length_append, List.length_singleton]
      have hk' : 1 ≤ k := by
        cases k with
        | zero => simp at h; omega
        | succ _ => omega
      have hdiv : n / 8 < 8 ^ k := by
        have hpow : 8 ^ (k + 1) = 8 ^ k * 8 := Nat.pow_succ 8 k
        omega
      have := ih hdiv hk'
      omega

end

private theorem octal_lut_byte_nat (k : Nat) (hk : k < 8) :
    cst8_off40Atom.bytes[k]'(by
      have : cst8_off40Atom.bytes.length = 8 := by decide
      omega) = octalDigit k := by
  match k with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | n + 8 => omega

private theorem octal_lut_byte (d : BitVec 64) (hd : d.toNat < 8) :
    cst8_off40Atom.bytes[d.toNat]'(by
      have : cst8_off40Atom.bytes.length = 8 := by decide
      omega) = octalDigit d.toNat :=
  octal_lut_byte_nat d.toNat hd

private theorem roData_octal_byte (pl : LinkPlacement) (d : BitVec 64) (hd : d.toNat < 8) :
    RODataAtomLoaded cst8_off40Atom pl ⊢
      ptsToU8 (pl.atomAddr cst8_off40AtomId + d) .discarded (octalDigit d.toNat) := by
  have hlen8 : cst8_off40Atom.bytes.length = 8 := by decide
  have hsize8 : cst8_off40Atom.size = 8 := by decide
  have hslice := RODataAtomLoaded.to_ptsTo_slice (atom := cst8_off40Atom) (pl := pl)
    (off := d.toNat) (len := 1) (hnorel := rfl) (hlen := by decide) (hsub := by omega)
  have haddr : BitVec.ofNat 64 d.toNat = d := by simp
  have hlist : (cst8_off40Atom.bytes.drop d.toNat).take 1 = [octalDigit d.toNat] := by
    rw [List.drop_eq_getElem_cons (by omega : d.toNat < cst8_off40Atom.bytes.length)]
    change [cst8_off40Atom.bytes[d.toNat]'(by omega)] = [octalDigit d.toNat]
    exact congrArg (· :: []) (octal_lut_byte d hd)
  rw [haddr, hlist] at hslice
  exact hslice

public section

/-! ## Common Parametric `pad_integral` Callee Contract -/

/-- Callee contract expected of `core::fmt::Formatter::pad_integral(fmt, 1, prefix, 2, digitsPtr, digits.length)`
    where `digits` lives on the caller's stack frame and is preserved unchanged across the call. -/
@[expose] def padIntegralParamSpec (padStack : Nat) (fmtPtr prefixAddr : BitVec 64)
    (digits : List (BitVec 8)) (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp) : AbiSpec where
  stackNeed := padStack
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x2 = prefixAddr ∧
      rb.x3.truncate 32 = 2#32 ∧ rb.x5 = BitVec.ofNat 64 digits.length⌝ ∗
    ptsTo rb.x4 .full digits ∗
    preFmt
  post := fun rb rb' =>
    ⌜rb'.x0.truncate 8 = retBool⌝ ∗
    ptsTo rb.x4 .full digits ∗
    postFmt

#derive_abi_frames padIntegralParamSpec

/-! ## 1. `core::fmt::num::imp::usize::__fmt` (`44 B`) -/

/-- Contract for `core::fmt::num::imp::usize::__fmt(val, bufPtr, bufLen)` wrapping `__fmt_inner`:
    returns `(bufPtr + idx, bufLen - idx)` where `idx` is the offset returned by `__fmt_inner`. -/
@[expose] def usizeFmtShimSpec (innerStack : Nat) (val bufPtr bufLen idx : BitVec 64)
    (preBuf postBuf : SepProp) : AbiSpec where
  stackNeed := 32 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = val ∧ rb.x1 = bufPtr ∧ rb.x2 = bufLen⌝ ∗ preBuf
  post := fun _ rb' =>
    ⌜rb'.x0 = bufPtr + idx ∧ rb'.x1 = bufLen - idx⌝ ∗ postBuf

#derive_abi_frames usizeFmtShimSpec

theorem usize_fmt_shim_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (val bufPtr bufLen idx : BitVec 64)
    (preBuf postBuf : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4_fmtAtom pl)
    (hinner : AbiCallOk onExit
      (pl.atomAddr core_fmt_extra_rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id) ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = val ∧ rb.x1 = bufPtr ∧ rb.x2 = bufLen⌝ ∗ preBuf
        post := fun _ rb' => ⌜rb'.x0 = idx⌝ ∗ postBuf })
    (hven14 : pl.veneerAt rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4_fmtAtom.id 0x14 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4_fmtAtom.id)
      ctx
      (usizeFmtShimSpec innerStack val bufPtr bufLen idx preBuf postBuf) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [usizeFmtShimSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = val ∧ rb0.x1 = bufPtr ∧ rb0.x2 = bufLen⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + innerStack) ∗ preBuf))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  sym_stack_alloc 32
  sym_steps
  sym_call (hinner)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = idx⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun h_ret => ?_)
  sym_steps
  sym_stack_free
  sym_ret!

@[fn_spec "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4__fmt"]
theorem usize_fmt_shim_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (val bufPtr bufLen idx : BitVec 64)
    (preBuf postBuf : SepProp)
    (hsym : pl.symAddr "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4__fmt" =
      pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4_fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4_fmtAtom pl)
    (hinner : AbiCallOk onExit
      (pl.atomAddr core_fmt_extra_rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id) ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = val ∧ rb.x1 = bufPtr ∧ rb.x2 = bufLen⌝ ∗ preBuf
        post := fun _ rb' => ⌜rb'.x0 = idx⌝ ∗ postBuf })
    (hven14 : pl.veneerAt rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4_fmtAtom.id 0x14 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4__fmt")
      ctx
      (usizeFmtShimSpec innerStack val bufPtr bufLen idx preBuf postBuf) := by
  rw [hsym]
  exact usize_fmt_shim_atom_ok innerStack val bufPtr bufLen idx preBuf postBuf hcode hinner hven14

@[fn_spec "_RNvMsk_NtNtNtCs2kXltWtc1W_4core3fmt3num3impj4__fmt"]
theorem u64_fmt_shim_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (val bufPtr bufLen idx : BitVec 64)
    (preBuf postBuf : SepProp)
    (hsym : pl.symAddr "_RNvMsk_NtNtNtCs2kXltWtc1W_4core3fmt3num3impj4__fmt" =
      pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4_fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4_fmtAtom pl)
    (hinner : AbiCallOk onExit
      (pl.atomAddr core_fmt_extra_rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id) ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = val ∧ rb.x1 = bufPtr ∧ rb.x2 = bufLen⌝ ∗ preBuf
        post := fun _ rb' => ⌜rb'.x0 = idx⌝ ∗ postBuf })
    (hven14 : pl.veneerAt rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy4_fmtAtom.id 0x14 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsk_NtNtNtCs2kXltWtc1W_4core3fmt3num3impj4__fmt")
      ctx
      (usizeFmtShimSpec innerStack val bufPtr bufLen idx preBuf postBuf) := by
  rw [hsym]
  exact usize_fmt_shim_atom_ok innerStack val bufPtr bufLen idx preBuf postBuf hcode hinner hven14

end

/-! ## 2. `<u8 as core::fmt::Octal>::fmt` (`116 B`) -/

private theorem u8_octal_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded cst8_off40Atom pl)
    (bufBase : BitVec 64) :
    ∀ (steps : Nat) (n : Nat) (acc : List (BitVec 8)) (rb : MachineRegs),
      n < 8 ^ steps →
      1 ≤ steps →
      acc.length + steps ≤ 3 →
      rb.x9 = bufBase →
      rb.x10 = pl.atomAddr cst8_off40AtomId →
      rb.x11 = BitVec.ofNat 64 n →
      rb.x8 = -(BitVec.ofNat 64 acc.length) →
      Reaches onExit
        (pl.atomAddr rNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmtAtom.id + 0x20#64)
        (ctx ∗ regsOwn rb ∗
          ptsToUninit bufBase (3 - acc.length) ∗
          ptsTo (bufBase + BitVec.ofNat 64 (3 - acc.length)) .full acc)
        (fun pc' =>
          ⌜pc' = pl.atomAddr rNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmtAtom.id + 0x40#64⌝ ∗
          ∃ₛ rb',
            ⌜CalleeSavedPreserved rb rb' ∧ rb'.x1 = rb.x1 ∧ rb'.x30 = rb.x30 ∧
              rb'.x8 = -(BitVec.ofNat 64 (formatOctalNat n ++ acc).length)⌝ ∗
            regsOwn rb' ∗
            ptsToUninit bufBase (3 - (formatOctalNat n ++ acc).length) ∗
            ptsTo (bufBase + BitVec.ofNat 64 (3 - (formatOctalNat n ++ acc).length)) .full
              (formatOctalNat n ++ acc)) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ h1; omega
  | succ k ih =>
    intro n acc rb hlt _ hlen hx9 hx10 hx11 hx8
    have hrem_pos : 1 ≤ 3 - acc.length := by omega
    have hsplit_u : ptsToUninit bufBase (3 - acc.length) =
        ptsToUninit bufBase (3 - acc.length - 1) ∗
          ptsToUninit (bufBase + BitVec.ofNat 64 (3 - acc.length - 1)) 1 := by
      have htmp := ptsToUninit_split bufBase (3 - acc.length - 1) 1 (by omega)
      rwa [show 3 - acc.length - 1 + 1 = 3 - acc.length by omega] at htmp
    rw [hsplit_u]
    have hslot : bufBase + BitVec.ofNat 64 (3 - acc.length - 1) = rb.x9 + rb.x8 + 2#64 := by
      rw [hx9, hx8]
      have hle : acc.length + 1 ≤ 3 := by omega
      have hsub : BitVec.ofNat 64 (3 - acc.length - 1) = -(BitVec.ofNat 64 acc.length) + 2#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
        omega
      rw [hsub, BitVec.add_assoc]
    have hmod_lt : (BitVec.ofNat 64 n &&& 7#64).toNat < 8 := by
      have : (BitVec.ofNat 64 n &&& 7#64).toNat = n % 8 := by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have hn : n < 2 ^ 64 := by
          have : 8 ^ (k + 1) ≤ 8 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.mod_eq_of_lt hn]; change (n &&& 7) = n % 8; exact Nat.and_two_pow_sub_one_eq_mod n 3
      omega
    have hmod_eq : (BitVec.ofNat 64 n &&& 7#64).toNat = n % 8 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hn : n < 2 ^ 64 := by
        have : 8 ^ (k + 1) ≤ 8 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [Nat.mod_eq_of_lt hn]; change (n &&& 7) = n % 8; exact Nat.and_two_pow_sub_one_eq_mod n 3
    have hdiv_eq : (BitVec.truncate 32 (BitVec.ofNat 64 n) >>> 3).toNat = n / 8 := by
      have hn : n < 2 ^ 32 := by
        have : 8 ^ (k + 1) ≤ 8 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hn64 : n < 2 ^ 64 := by omega
      simp only [BitVec.toNat_ushiftRight, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt hn]
      exact Nat.shiftRight_eq_div_pow n 3
    rw [hslot]
    have hdup_byte : ctx ⊢ ctx ∗
        ptsToU8 (pl.atomAddr cst8_off40AtomId + (BitVec.ofNat 64 n &&& 7#64))
          .discarded (octalDigit (n % 8)) := by
      refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl (Entails.trans hlut ?_))
      have hro := roData_octal_byte pl (BitVec.ofNat 64 n &&& 7#64) hmod_lt
      rwa [hmod_eq] at hro
    refine Reaches.mono_pre (Entails.trans (sepConj_mono hdup_byte Entails.rfl) (by sep_perm)) ?_
    sym_step
    sym_step
    rw [hx10, hx11]
    sym_steps
    have hubfm :
        (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) >>> 3))
        else
          if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
            BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 n)).sshiftRight 3)
          else
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) >>> 3 &&&
                  BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)))) =
        BitVec.ofNat 64 (n / 8) := by
      have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
      simp only [hcond, ↓reduceIte]
      have hn32 : n < 2 ^ 32 := by
        have : 8 ^ (k + 1) ≤ 8 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have htr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (octalDigit (n % 8))) = octalDigit (n % 8) := by
      bv_omega
    rw [hubfm, htr8]
    have hjoin :
        (ptsTo (rb.x9 + rb.x8 + 2#64) .full [octalDigit (n % 8)] ∗
          ptsTo (bufBase + BitVec.ofNat 64 (3 - acc.length)) .full acc) =
        ptsTo (bufBase + BitVec.ofNat 64 (3 - (octalDigit (n % 8) :: acc).length)) .full
          (octalDigit (n % 8) :: acc) := by
      have hcons : octalDigit (n % 8) :: acc = [octalDigit (n % 8)] ++ acc := rfl
      rw [hcons, ptsTo_append (by simp; omega)]
      simp only [List.length_singleton, List.singleton_append]
      have ha1 : bufBase + BitVec.ofNat 64 (3 - (octalDigit (n % 8) :: acc).length) =
          rb.x9 + rb.x8 + 2#64 := by
        simp only [List.length_cons]; exact hslot
      have ha2 : bufBase + BitVec.ofNat 64 (3 - (octalDigit (n % 8) :: acc).length) + 1#64 =
          bufBase + BitVec.ofNat 64 (3 - acc.length) := by
        rw [BitVec.add_assoc]
        congr 1
        simp only [List.length_cons]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [ha2, ha1]
    have hsub1 : rb.x8 - 1#64 = -(BitVec.ofNat 64 (octalDigit (n % 8) :: acc).length) := by
      rw [hx8]; simp only [List.length_cons]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_ofNat]
      omega
    have htrunc_div : (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))).toNat = n / 8 := by
      have hn32 : n < 2 ^ 32 := by
        have : 8 ^ (k + 1) ≤ 8 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    sym_branch hnz
    · -- Taken (`n / 8 ≠ 0`): loop with `k`
      have hge8 : 8 ≤ n := by
        have hnz' : n / 8 ≠ 0 := by
          intro hz; apply (bne_iff_ne.mp hnz)
          apply BitVec.eq_of_toNat_eq
          rw [htrunc_div, hz]; rfl
        omega
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => simp at hlt; omega
        | succ _ => omega
      have hlt' : n / 8 < 8 ^ k := by rw [Nat.pow_succ] at hlt; omega
      rw [formatOctalNat_ge8 hge8, List.append_assoc, List.singleton_append]
      let rbNext : MachineRegs :=
        { rb with
          x8 := rb.x8 - 1#64
          x10 := pl.atomAddr cst8_off40AtomId
          x11 :=
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                  BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8)))))
          x12 := rb.x9 + rb.x8
          x13 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))) }
      have hsimd_eq :
          (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
            rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
            rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) =
          rb.simd := rfl
      have hx11_next : rbNext.x11 = BitVec.ofNat 64 (n / 8) := by
        apply BitVec.eq_of_toNat_eq
        have hn32 : n < 2 ^ 32 := by
          have : 8 ^ (k + 1) ≤ 8 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp only [rbNext, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_or,
          BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or]
        omega
      have hstep := ih (n / 8) (octalDigit (n % 8) :: acc) rbNext hlt' hk1 (by simp; omega)
        hx9 rfl hx11_next hsub1
      rw [hsimd_eq]
      refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hstep)
      · have hlen' : 3 - (octalDigit (n % 8) :: acc).length = 3 - acc.length - 1 := by simp; omega
        refine Entails.trans (by sep_perm : _ ⊢
            (ctx ∗ regsOwn rbNext ∗ ptsToUninit bufBase (3 - acc.length - 1) ∗
              (ptsTo (rb.x9 + rb.x8 + 2#64) .full [octalDigit (n % 8)] ∗
                ptsTo (bufBase + BitVec.ofNat 64 (3 - acc.length)) .full acc)) ∗ _) ?_
        rw [hjoin, hlen']
        exact sepConj_elim_left _ _
      · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
        exact sepConj_mono (pure_elim fun ⟨hcs, hx1', hx30', hx8'⟩ =>
          pure_intro ⟨CalleeSavedPreserved.trans (by constructor <;> rfl) hcs, hx1', hx30', hx8'⟩)
          Entails.rfl
    · -- Fallthrough (`n / 8 == 0`): exit to `+0x40`
      have hlt8 : n < 8 := by
        have hbz : (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))).toNat = 0 := by
          have hz : BitVec.truncate 32 (BitVec.ofNat 64 (n / 8)) = 0#32 := by
            simpa [bne_iff_ne] using hnz
          simpa using congrArg BitVec.toNat hz
        rw [htrunc_div] at hbz
        omega
      rw [formatOctalNat_lt8 hlt8, List.singleton_append]
      have hmod_n : n % 8 = n := Nat.mod_eq_of_lt hlt8
      rw [hmod_n] at hjoin hsub1
      let rbExit : MachineRegs :=
        { rb with
          x8 := rb.x8 - 1#64
          x10 := pl.atomAddr cst8_off40AtomId
          x11 :=
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                  BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8)))))
          x12 := rb.x9 + rb.x8
          x13 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (n / 8))) }
      have hsimd_eq :
          (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
            rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
            rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
            rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31) =
          rb.simd := rfl
      rw [hsimd_eq]
      refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro rfl) ?_)
      refine Entails.trans ?_ (sepExists_intro _ rbExit)
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ regsOwn rbExit ∗ _)
        (sepConj_mono (pure_intro ⟨by constructor <;> rfl, rfl, rfl, hsub1⟩)
          (sepConj_mono Entails.rfl ?_))
      have hlen' : 3 - (octalDigit n :: acc).length = 3 - acc.length - 1 := by simp; omega
      rw [hmod_n]
      refine Entails.trans (by sep_perm : _ ⊢
          (ptsToUninit bufBase (3 - acc.length - 1) ∗
            (ptsTo (rb.x9 + rb.x8 + 2#64) .full [octalDigit n] ∗
              ptsTo (bufBase + BitVec.ofNat 64 (3 - acc.length)) .full acc)) ∗ _) ?_
      rw [hjoin, hlen']
      exact sepConj_elim_left _ _

public section

/-- `<u8 as core::fmt::Octal>::fmt` (`116 B`), parametric over `Formatter::pad_integral`. -/
@[expose] def fmtU8OctalSpec (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp) : AbiSpec where
  stackNeed := 32 + padStack
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
    ptsToU8 valPtr vdq v ∗
    preFmt
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 8 = retBool⌝ ∗
    ptsToU8 valPtr vdq v ∗
    postFmt

#derive_abi_frames fmtU8OctalSpec

theorem fmt_u8_octal_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded cst8_off40Atom pl)
    (hpad : AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_387AtomId)
        (formatOctalNat v.toNat) preFmt retBool postFmt))
    (hven64 : pl.veneerAt rNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmtAtom.id 0x64 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmtAtom.id)
      ctx
      (fmtU8OctalSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fmtU8OctalSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = valPtr ∧ rb0.x1 = fmtPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + padStack) ∗ ptsToU8 valPtr vdq v ∗ preFmt))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  rw [← hx0]
  sym_stack_alloc 32
  sym_steps 7
  -- Split the 16-byte scratch region `[sp .. sp+16)` to isolate `[sp+13 .. sp+16)` (3 bytes)
  have hsplit16 : ptsToUninit (rb0.sp - 32#64) 16 =
      ptsToUninit (rb0.sp - 32#64) 13 ∗ ptsToUninit (rb0.sp - 32#64 + 13#64) 3 :=
    ptsToUninit_split (rb0.sp - 32#64) 13 3 (by omega)
  rw [hsplit16]
  have hbufAddr : rb0.sp - 32#64 + 13#64 = (rb0.sp - 32#64 + 16#64) - 3#64 := by bv_omega
  rw [hbufAddr]
  have hemp : ptsTo (((rb0.sp - 32#64 + 16#64) - 3#64) + BitVec.ofNat 64 3) .full [] = emp :=
    ptsTo_nil _ _
  let rbLoop : MachineRegs :=
    { rb0 with
      x8 := 0#64
      x9 := (rb0.sp - 32#64 + 16#64) - 3#64
      x10 := pl.atomAddr cst8_off40AtomId
      x11 := BitVec.zeroExtend 64 v
      x29 := rb0.sp - 32#64 + 16#64
      sp := rb0.sp - 32#64 }
  have hloop := u8_octal_loop (onExit := onExit) hcode hlut ((rb0.sp - 32#64 + 16#64) - 3#64)
    3 v.toNat [] rbLoop
    (by have := v.isLt; omega) (by omega) (by simp)
    rfl rfl (by apply BitVec.eq_of_toNat_eq; simp [rbLoop, BitVec.zeroExtend]) rfl
  simp only [List.append_nil, List.length_nil, Nat.sub_zero] at hloop
  have hsimd_eq :
      (SimdRegs.mk rb0.simd.v0 rb0.simd.v1 rb0.simd.v2 rb0.simd.v3 rb0.simd.v4 rb0.simd.v5 rb0.simd.v6 rb0.simd.v7
        rb0.simd.v8 rb0.simd.v9 rb0.simd.v10 rb0.simd.v11 rb0.simd.v12 rb0.simd.v13 rb0.simd.v14 rb0.simd.v15
        rb0.simd.v16 rb0.simd.v17 rb0.simd.v18 rb0.simd.v19 rb0.simd.v20 rb0.simd.v21 rb0.simd.v22 rb0.simd.v23
        rb0.simd.v24 rb0.simd.v25 rb0.simd.v26 rb0.simd.v27 rb0.simd.v28 rb0.simd.v29 rb0.simd.v30 rb0.simd.v31) =
      rb0.simd := rfl
  rw [hsimd_eq]
  have hrb_eq :
      (MachineRegs.mk rb0.x0 rb0.x1 rb0.x2 rb0.x3 rb0.x4 rb0.x5 rb0.x6 rb0.x7 0#64
        ((rb0.sp - 32#64 + 16#64) - 3#64) (pl.atomAddr cst8_off40AtomId) (BitVec.zeroExtend 64 v)
        rb0.x12 rb0.x13 rb0.x14 rb0.x15 rb0.x16 rb0.x17 rb0.x18 rb0.x19 rb0.x20 rb0.x21 rb0.x22 rb0.x23
        rb0.x24 rb0.x25 rb0.x26 rb0.x27 rb0.x28 (rb0.sp - 32#64 + 16#64) rb0.x30 (rb0.sp - 32#64)
        rb0.pstate rb0.fpsr rb0.simd) = rbLoop := rfl
  rw [hrb_eq, Nat.add_sub_cancel_left]
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq hemp.symm) Entails.rfl) (by sep_perm)))
    (Reaches.bind (Reaches.frame
      (ctx ∗ StackBelow (rb0.sp - 32#64) padStack ∗
        ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (rb0.sp - 32#64) 13 ∗
        ptsToU8 rb0.x0 vdq v ∗ preFmt)
      hloop) ?_)
  intro pc1
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr rNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmtAtom.id + 0x40#64⌝ ∗
      (∃ₛ rb1,
        ⌜CalleeSavedPreserved rbLoop rb1 ∧ rb1.x1 = rbLoop.x1 ∧ rb1.x30 = rbLoop.x30 ∧
          rb1.x8 = -(BitVec.ofNat 64 (formatOctalNat v.toNat).length)⌝ ∗
        ctx ∗ regsOwn rb1 ∗
        ptsToUninit ((rb0.sp - 32#64 + 16#64) - 3#64) (3 - (formatOctalNat v.toNat).length) ∗
        ptsTo (((rb0.sp - 32#64 + 16#64) - 3#64) + BitVec.ofNat 64 (3 - (formatOctalNat v.toNat).length)) .full
          (formatOctalNat v.toNat) ∗
        StackBelow (rb0.sp - 32#64) padStack ∗
        ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (rb0.sp - 32#64) 13 ∗
        ptsToU8 rb0.x0 vdq v ∗ preFmt))
    (by
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
      refine sepConj_mono Entails.rfl ?_
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb1 => by sep_perm))
    (Reaches.pure_left fun hpc1 => Reaches.exists_left fun rb1 => Reaches.pure_left fun ⟨hcs1, hx1', hx30', hx8'⟩ => ?_)
  subst hpc1
  have hsp1 : rb1.sp = rb0.sp - 32#64 := hcs1.sp_eq
  have hx29_1 : rb1.x29 = rb0.sp - 32#64 + 16#64 := hcs1.x29_eq
  have hsp1_align : rb1.sp.toNat % 16 = 0 := by rw [hsp1]; bv_omega
  sym_steps
  dsimp only [padIntegralParamSpec] at hpad
  have hdigits_addr :
      ((rb1.x29 - 3#64) + rb1.x8) + 3#64 =
      ((rb0.sp - 32#64 + 16#64) - 3#64) + BitVec.ofNat 64 (3 - (formatOctalNat v.toNat).length) := by
    rw [hx29_1, hx8']
    have hle : (formatOctalNat v.toNat).length ≤ 3 :=
      formatOctalNat_length_le (by have := v.isLt; omega) (by omega)
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
    omega
  have hx1_fmt : rb1.x1 = fmtPtr := hx1'.trans hx1
  have hx8_neg : 0#64 - rb1.x8 = BitVec.ofNat 64 (formatOctalNat v.toNat).length := by rw [hx8']; simp
  rw [← hdigits_addr, ← hsp1, hx1_fmt, hx8_neg]
  sym_call (hpad)
  sym_step
  -- Merge `[sp .. sp+13)`, `[sp+13 .. sp+16-len)`, and `[sp+16-len .. sp+16)` back into `ptsToUninit (rb0.sp - 32#64) 16`
  have hmerge3 :
      ptsToUninit ((rb0.sp - 32#64 + 16#64) - 3#64) (3 - (formatOctalNat v.toNat).length) ∗
      ptsTo (((rb1.x29 - 3#64) + rb1.x8) + 3#64) .full (formatOctalNat v.toNat) ⊢
      |==> ptsToUninit ((rb0.sp - 32#64 + 16#64) - 3#64) 3 := by
    rw [hdigits_addr]
    refine Entails.trans (sepConj_mono Entails.rfl (ptsTo_uninit_of_full _ _)) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    have hle : (formatOctalNat v.toNat).length ≤ 3 :=
      formatOctalNat_length_le (by have := v.isLt; omega) (by omega)
    have hsp3 := ptsToUninit_split ((rb0.sp - 32#64 + 16#64) - 3#64)
      (3 - (formatOctalNat v.toNat).length) (formatOctalNat v.toNat).length (by omega)
    rw [show 3 - (formatOctalNat v.toNat).length + (formatOctalNat v.toNat).length = 3 by omega] at hsp3
    exact Entails.of_eq hsp3.symm
  have hmerge16 :
      ptsToUninit (rb0.sp - 32#64) 13 ∗ ptsToUninit ((rb0.sp - 32#64 + 16#64) - 3#64) 3 ⊢
      ptsToUninit (rb0.sp - 32#64) 16 := by
    rw [← hbufAddr]; exact Entails.of_eq hsplit16.symm
  have hmergeAll :
      ptsToUninit (rb0.sp - 32#64) 13 ∗
      ptsToUninit ((rb0.sp - 32#64 + 16#64) - 3#64) (3 - (formatOctalNat v.toNat).length) ∗
      ptsTo (((rb1.x29 - 3#64) + rb1.x8) + 3#64) .full (formatOctalNat v.toNat) ⊢
      |==> ptsToUninit (rb0.sp - 32#64) 16 :=
    Entails.trans (sepConj_mono Entails.rfl hmerge3) (Entails.trans (bupd_frame_l _ _) (bupd_mono hmerge16))
  rw [hsp1]
  let rbPost : MachineRegs :=
    { rb_ret with
      x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x22 := rb1.x22,
      x23 := rb1.x23, x24 := rb1.x24, x25 := rb1.x25, x26 := rb1.x26,
      x27 := rb1.x27, x28 := rb1.x28, x29 := rb0.x29, x30 := rb0.x30,
      sp := rb0.sp - 32#64 }
  have hsimd_post :
      (SimdRegs.mk rb_ret.simd.v0 rb_ret.simd.v1 rb_ret.simd.v2 rb_ret.simd.v3 rb_ret.simd.v4 rb_ret.simd.v5 rb_ret.simd.v6 rb_ret.simd.v7
        rb_ret.simd.v8 rb_ret.simd.v9 rb_ret.simd.v10 rb_ret.simd.v11 rb_ret.simd.v12 rb_ret.simd.v13 rb_ret.simd.v14 rb_ret.simd.v15
        rb_ret.simd.v16 rb_ret.simd.v17 rb_ret.simd.v18 rb_ret.simd.v19 rb_ret.simd.v20 rb_ret.simd.v21 rb_ret.simd.v22 rb_ret.simd.v23
        rb_ret.simd.v24 rb_ret.simd.v25 rb_ret.simd.v26 rb_ret.simd.v27 rb_ret.simd.v28 rb_ret.simd.v29 rb_ret.simd.v30 rb_ret.simd.v31) =
      rb_ret.simd := rfl
  rw [hsimd_post]
  refine Reaches.bupd_left
    (Entails.trans (by sep_perm : _ ⊢
        (ctx ∗ regsOwn rbPost ∗
          ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          StackBelow (rb0.sp - 32#64) padStack ∗
          ⌜BitVec.truncate 8 rb_ret.x0 = retBool⌝ ∗
          postFmt ∗ ptsToU8 rb0.x0 vdq v) ∗
        (ptsToUninit (rb0.sp - 32#64) 13 ∗
          ptsToUninit ((rb0.sp - 32#64 + 16#64) - 3#64) (3 - (formatOctalNat v.toNat).length) ∗
          ptsTo (((rb1.x29 - 3#64) + rb1.x8) + 3#64) .full (formatOctalNat v.toNat)))
      (Entails.trans (sepConj_mono Entails.rfl hmergeAll) (bupd_frame_l _ _)))
    ?_
  sym_stack_free
  rw [Nat.add_comm padStack 32]
  sym_steps
  sym_ret!

@[fn_spec "_RNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmt"]
theorem fmt_u8_octal_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (padStack : Nat) (valPtr fmtPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 8)
    (preFmt : SepProp) (retBool : BitVec 8) (postFmt : SepProp)
    (hsym : pl.symAddr "_RNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmt" =
      pl.atomAddr rNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded cst8_off40Atom pl)
    (hpad : AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral") ctx
      (padIntegralParamSpec padStack fmtPtr
        (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_387AtomId)
        (formatOctalNat v.toNat) preFmt retBool postFmt))
    (hven64 : pl.veneerAt rNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmtAtom.id 0x64 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsc_NtNtCs2kXltWtc1W_4core3fmt3numhNtB7_5Octal3fmt")
      ctx
      (fmtU8OctalSpec padStack valPtr fmtPtr vdq v preFmt retBool postFmt) := by
  rw [hsym]
  exact fmt_u8_octal_atom_ok padStack valPtr fmtPtr vdq v preFmt retBool postFmt hcode hlut hpad hven64

end

end VerifiedLibraries.RustStd
