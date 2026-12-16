/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.FloatscanHex
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Musl `__floatscan` Hexfloat Mantissa Parsing (`+0404..+06b0`, `+073c..+0790`, `+09b4..+09f4`)

Placement-generic AtomSep machine proof for the entry and mantissa-parsing half of the inlined
`hexfloat` branch inside `__floatscan`, connecting directly into `floatscan_hex_post_6b4_ok`
(and `floatscan_hex_ret_ok`) from `FloatscanHex.lean`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Context & Placement, Rodata Extraction, & Standalone BitVec Helpers -/

public section

/-- Persistent code + rodata context for the hexfloat parsing half of `__floatscan`. -/
@[expose] def floatscanHexParseCodeCtx (pl : LinkPlacement) : SepProp :=
  floatscanHexCodeCtx pl ∗
  floatscanCodeOnlyCtx pl ∗
  CodeAtomLoaded floatscanAtom pl ∗
  RODataAtomLoaded cst16_off30Atom pl ∗
  RODataAtomLoaded cst16_off50Atom pl ∗
  RODataAtomLoaded cst16_off90Atom pl

instance instSepPersistentFloatscanHexParseCodeCtx (pl : LinkPlacement) :
    SepPersistent (floatscanHexParseCodeCtx pl) := by
  unfold floatscanHexParseCodeCtx; infer_instance

/-- Placement obligations for the hexfloat parsing half of `__floatscan`. -/
@[expose] def FloatscanHexParsePlacement (pl : LinkPlacement) : Prop :=
  FloatscanHexPlacement pl ∧
  pl.symAddr "__floatscan" = pl.atomAddr floatscanAtom.id ∧
  pl.veneerAt floatscanAtom.id 0x5c0 = none ∧
  pl.veneerAt floatscanAtom.id 0x5cc = none ∧
  pl.veneerAt floatscanAtom.id 0x5d4 = none ∧
  pl.veneerAt floatscanAtom.id 0x5e0 = none ∧
  pl.veneerAt floatscanAtom.id 0x60c = none ∧
  pl.veneerAt floatscanAtom.id 0x618 = none ∧
  pl.veneerAt floatscanAtom.id 0x76c = none ∧
  pl.veneerAt floatscanAtom.id 0x77c = none

end

private theorem cst16_off30_ro_hp :
    cst16_off30Atom.relocs = [] ∧ cst16_off30Atom.bytes = leBytes128 f128One := by
  decide +kernel

private theorem cst16_off50_ro_hp :
    cst16_off50Atom.relocs = [] ∧ cst16_off50Atom.bytes = leBytes128 f128Half := by
  decide +kernel

private theorem cst16_off90_ro_hp :
    cst16_off90Atom.relocs = [] ∧ cst16_off90Atom.bytes = leBytes128 f128Sixteenth := by
  decide +kernel

private def hexParseRodataPts (pl : LinkPlacement) : SepProp :=
  floatscanCodeOnlyCtx pl ∗
  CodeAtomLoaded floatscanAtom pl ∗
  ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) ∗
  ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) ∗
  ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth)

private instance instSepPersistentHexParseRodataPts (pl : LinkPlacement) :
    SepPersistent (hexParseRodataPts pl) := by
  unfold hexParseRodataPts; infer_instance

private theorem hexParseCodeCtx_entails_pts (pl : LinkPlacement) :
    floatscanHexParseCodeCtx pl ⊢ floatscanHexCodeCtx pl ∗ hexParseRodataPts pl := by
  unfold floatscanHexParseCodeCtx hexParseRodataPts
  have h30 : RODataAtomLoaded cst16_off30Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) := by
    rw [← cst16_off30_ro_hp.2]; exact roDataAtomLoaded_noRelocs cst16_off30_ro_hp.1 rfl
  have h50 : RODataAtomLoaded cst16_off50Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) := by
    rw [← cst16_off50_ro_hp.2]; exact roDataAtomLoaded_noRelocs cst16_off50_ro_hp.1 rfl
  have h90 : RODataAtomLoaded cst16_off90Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth) := by
    rw [← cst16_off90_ro_hp.2]; exact roDataAtomLoaded_noRelocs cst16_off90_ro_hp.1 rfl
  exact sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono h30 (sepConj_mono h50 h90))))

private theorem sp_sub_0xb0_align16_hp {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) :
    (sp - 0xb0#64).toNat % 16 = 0 := by bv_omega

private theorem truncate32_zext64_hp (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_omega

private theorem extractLsb64_zext128_hp (v : BitVec 64) :
    BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 v) = v := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb']; exact v.isLt

private theorem leBytes64_zero_pair_hp :
    leBytes64 0#64 ++ leBytes64 0#64 = leBytes128 0#128 := by decide

private theorem rpos_add_one_hp (rpos : BitVec 64) (n : Nat) :
    rpos + BitVec.ofNat 64 n + 1#64 = rpos + BitVec.ofNat 64 (n + 1) := by bv_omega

private theorem rpos_sub_k_hp (rpos : BitVec 64) (a b k : Nat) (hk : k ≤ b) :
    rpos + BitVec.ofNat 64 (a + b) - BitVec.ofNat 64 k =
    rpos + BitVec.ofNat 64 (a + (b - k)) := by
  have : a + (b - k) + k = a + b := by omega
  bv_omega

private theorem mem_zero_drop_lt_hp (bs : List (BitVec 8)) (idx : Nat) (h : 0#8 ∈ bs.drop idx) :
    idx < bs.length := by
  by_cases hlt : idx < bs.length
  · exact hlt
  · have hnil : bs.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at h; cases h

private theorem mem_zero_drop_succ_hp {bs : List (BitVec 8)} {idx : Nat}
    (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx) (hne : bs[idx]'hlt ≠ 0#8) :
    0#8 ∈ bs.drop (idx + 1) := by
  rw [List.drop_eq_getElem_cons hlt] at hZero
  rcases List.mem_cons.mp hZero with h0 | htail
  · exact absurd h0.symm hne
  · exact htail

private theorem ptsTo_focus_byte_hp (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (idx : Nat) (hlt : idx < bs.length) (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗
      sepExists fun R => R ∗
        ⌜ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗ R ⊢ ptsTo base dq bs⌝ := by
  have hSplit : bs = bs.take idx ++ ([bs[idx]'hlt] ++ bs.drop (idx + 1)) := by
    have h1 := (List.take_append_drop idx bs).symm
    rw [List.drop_eq_getElem_cons hlt] at h1; exact h1
  have hLenTake : (bs.take idx).length = idx := by simp [List.length_take]; omega
  have hLenRest : (bs.drop (idx + 1)).length = bs.length - (idx + 1) := by simp [List.length_drop]
  have h1 : ptsTo base dq bs =
      ptsTo base dq (bs.take idx) ∗
      ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗
      ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) := by
    rw [show ptsTo base dq bs = ptsTo base dq (bs.take idx ++ ([bs[idx]'hlt] ++ bs.drop (idx + 1))) from
      congrArg (ptsTo base dq) hSplit]
    rw [ptsTo_append (by simp only [List.length_append, List.length_singleton, hLenTake, hLenRest]; omega), hLenTake,
        ptsTo_append (by simp only [List.length_singleton, hLenRest]; bv_omega)]
    rw [List.length_singleton, show base + BitVec.ofNat 64 idx + BitVec.ofNat 64 1 =
        base + BitVec.ofNat 64 (idx + 1) by bv_omega]
  rw [h1]
  let R := ptsTo base dq (bs.take idx) ∗ ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1))
  refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗ R)
    (sepConj_mono (Entails.refl _) (Entails.trans ?_ (sepExists_intro _ R)))
  refine Entails.trans (by sep_perm : _ ⊢ R ∗ emp)
    (sepConj_mono (Entails.refl _) (pure_intro (by dsimp only [R]; sep_perm)))

private theorem ubfm_beq_self_hp :
    (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl

private theorem ubfm_lsl_k_hp (x : BitVec 32) (k : Nat) (_hk : k < 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x <<< k) = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 32 ≤ 64))]

private theorem trunc32_zext64_byte_hp (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hb := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ubfm_lsl4_hp (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 x <<< 4))))) = x <<< 4 := by
  rw [truncate32_zext64_hp, truncate32_zext64_hp, ubfm_lsl_k_hp x 4 (by omega)]

private theorem ubfm_lsl_shift_hp (x : BitVec 32) (k : Nat) (hk : k < 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 x <<< k))))) = x <<< k := by
  rw [truncate32_zext64_hp, truncate32_zext64_hp, ubfm_lsl_k_hp x k hk]

private def hexPostFromShifted (ops : F128Ops) (bsAfter : List (BitVec 8))
    (bits emin sign pok : BitVec 32) (stCons : Nat) (cLast : BitVec 8)
    (rp1 : BitVec 64) (mantSh : BitVec 32) (frac : BitVec 128) : FloatscanResult :=
  let (expVal, consAfter, abortShlim) :=
    if (cLast ||| 0x20#8) = 0x70#8 then
      let (e, ec) := scanexpPure bsAfter pok
      if e = 0x8000000000000000#64 then
        if pok ≠ 0#32 then (0#64, stCons + ec - 1, false)
        else (0#64, stCons + ec, true)
      else (e, stCons + ec, false)
    else (0#64, stCons - 1, false)
  if abortShlim then
    { retVal := 0#128, consumed := consAfter, errnoOpt := none, didResetShlim := true }
  else if mantSh = 0#32 then
    { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
      errnoOpt := none, didResetShlim := false }
  else
    let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
    if (-emin.toInt) < e2Init.toInt then
      let sF := f128OfInt32 sign
      { retVal := ops.mulFn (ops.mulFn sF f128LdblMax) f128LdblMax,
        consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
    else if e2Init.toInt < emin.toInt - 226 then
      let sF := f128OfInt32 sign
      { retVal := ops.mulFn (ops.mulFn sF f128LdblMin) f128LdblMin,
        consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
    else
      let (mantN, fracN, e2N) := floatscanHexNorm ops mantSh frac e2Init 32
      let bitsSub := e2N.toInt + 32 - emin.toInt
      let bits' : BitVec 32 :=
        if bits.toInt ≤ bitsSub then bits
        else if bitsSub < 0 then 0#32
        else BitVec.ofInt 32 bitsSub
      let roundTerm :=
        if 112 < bits'.toInt then 0#128
        else
          let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
          f128Copysign r1 (f128OfInt32 sign)
      let (mantR, fracR) :=
        if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
          (mantN + 1#32, 0#128)
        else (mantN, fracN)
      let signF := f128OfInt32 sign
      let yFrac := ops.mulFn signF fracR
      let yMant := ops.mulFn (f128OfUInt32 mantR) signF
      let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
      let isErr := f128CmpLe yFinal 0#128 = 0#32
      { retVal := scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N),
        consumed := consAfter,
        errnoOpt := if isErr then some 34#32 else none,
        didResetShlim := false }

private def hexPostFromDigits (ops : F128Ops) (bs : List (BitVec 8))
    (bits emin sign pok : BitVec 32) (baseCons : Nat) (stF : HexParseState) : FloatscanResult :=
  if !stF.gotdig then
    let consErr :=
      if pok ≠ 0#32 then
        if stF.gotrad then stF.consumed - 3 else stF.consumed - 2
      else stF.consumed - 1
    { retVal := f128SignMulF64 sign 0#64, consumed := consErr,
      errnoOpt := none, didResetShlim := pok = 0#32 }
  else
    let rp1 := if stF.gotrad then stF.rp else stF.dcount
    let mantSh :=
      if stF.dcount.toInt ≤ 7 then stF.mant <<< (4 * (8 - stF.dcount.toNat))
      else stF.mant
    hexPostFromShifted ops (bs.drop (baseCons + stF.consumed)) bits emin sign pok
      stF.consumed stF.c rp1 mantSh stF.frac

private theorem byte_zext32_eq_iff_hp (a b : BitVec 8) :
    BitVec.zeroExtend 32 a = BitVec.zeroExtend 32 b ↔ a = b := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by have := b.isLt; omega : b.toNat < 2 ^ 32)] at h1
    exact h1
  · intro h; rw [h]

private theorem hex_byte_forall_of_fin (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ i : Fin 256, P (BitVec.ofNat 8 i.val)) (c : BitVec 8) : P c := by
  have h1 := h ⟨c.toNat, c.isLt⟩
  simpa [BitVec.ofNat_toNat] using h1

private theorem byte_or20_zext32_hp (c : BitVec 8) :
    BitVec.zeroExtend 32 c ||| 0x20#32 = BitVec.zeroExtend 32 (c ||| 0x20#8) := by
  revert c; apply hex_byte_forall_of_fin; decide +kernel

private theorem trunc32_or_imm20_hp (c : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 c) ||| 0x2000000020#64) =
    BitVec.zeroExtend 32 (c ||| 0x20#8) := by
  revert c; apply hex_byte_forall_of_fin; decide +kernel

private theorem hex_is_dec_digit_iff (c : BitVec 8) :
    ((BitVec.zeroExtend 32 c - 0x30#32).ule 9#32 = true) ↔
    (0x30#8 ≤ c ∧ c ≤ 0x39#8) := by
  revert c; apply hex_byte_forall_of_fin; decide +kernel

private theorem hex_is_alpha_iff (c : BitVec 8) :
    (((BitVec.zeroExtend 32 c ||| 0x20#32) - 0x61#32).ule 5#32 = true) ↔
    ((0x41#8 ≤ c ∧ c ≤ 0x46#8) ∨ (0x61#8 ≤ c ∧ c ≤ 0x66#8)) := by
  revert c; apply hex_byte_forall_of_fin; decide +kernel

private theorem hex_not_dot_of_hex (c : BitVec 8) :
    isAsciiHexByte c = true → c ≠ 0x2e#8 := by
  revert c; apply hex_byte_forall_of_fin; decide +kernel

private theorem hex_not_zero_of_hex (c : BitVec 8) :
    isAsciiHexByte c = true → c ≠ 0#8 := by
  revert c; apply hex_byte_forall_of_fin; decide +kernel

private theorem hex_isAscii_of_dec (c : BitVec 8) :
    ((BitVec.zeroExtend 32 c - 0x30#32).ule 9#32 = true) → isAsciiHexByte c = true := by
  revert c; apply hex_byte_forall_of_fin; decide +kernel

private theorem hex_isAscii_of_alpha (c : BitVec 8) :
    (((BitVec.zeroExtend 32 c ||| 0x20#32) - 0x61#32).ule 5#32 = true) → isAsciiHexByte c = true := by
  revert c; apply hex_byte_forall_of_fin; decide +kernel

private theorem hex_not_isAscii_of_neither (c : BitVec 8) :
    ((BitVec.zeroExtend 32 c - 0x30#32).ule 9#32 = false) →
    (((BitVec.zeroExtend 32 c ||| 0x20#32) - 0x61#32).ule 5#32 = false) →
    isAsciiHexByte c = false := by
  revert c; apply hex_byte_forall_of_fin; decide +kernel

private theorem hex_val_csel_eq (c : BitVec 8) :
    isAsciiHexByte c = true →
    (if (0x39#32 : BitVec 32).slt (BitVec.zeroExtend 32 c) then
      (BitVec.zeroExtend 32 c ||| 0x20#32) - 0x57#32
    else BitVec.zeroExtend 32 c - 0x30#32) = asciiHexVal c := by
  revert c; apply hex_byte_forall_of_fin; decide +kernel

private theorem dcount_toInt_eq_toNat_hp (d : BitVec 64) (h : d.toNat < 2 ^ 62) :
    d.toInt = (d.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

private theorem dcount_add1_toNat_hp (d : BitVec 64) (h : d.toNat < 2 ^ 62) :
    (d + 1#64).toNat = d.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem add_lsl4_eq_hp (m d : BitVec 32) :
    d + (m <<< 4) = (m <<< 4) + d := BitVec.add_comm _ _

private theorem shl4_shift_combine_hp (m : BitVec 32) (a b : Nat) :
    (m <<< a) <<< b = m <<< (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add]

private theorem shl_zero_32_hp (n : Nat) : (0#32 : BitVec 32) <<< n = 0#32 := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## 2. `gotdig = 0` Error Return (`+073c..+0788`, `+09dc..+09f4`) -/

private theorem hex_gotdig_zero_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : FloatscanHexParsePlacement pl)
    (C : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (sign pok : BitVec 32) (oldErrno : BitVec 32)
    (hshlim : shlim.msb = false)
    (rb0 rbE : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (hCap : hexCalleeStk addStk subStk mulStk shStk ≤ cap)
    (PSh QSh P : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh })
    (baseCons stCons : Nat) (gotrad : Bool)
    (hConsGe : (if gotrad then 3 else 2) ≤ stCons)
    (from9dc : Bool) (h9dc : from9dc = true → gotrad = true)
    (hsp : rbE.sp = rb0.sp - 0xb0#64)
    (hx19 : rbE.x19 = f)
    (hx20 : BitVec.truncate 32 rbE.x20 = pok)
    (hx25 : BitVec.truncate 32 rbE.x25 = if gotrad then 1#32 else 0#32)
    (hx27 : BitVec.truncate 32 rbE.x27 = sign)
    (hcs : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp }) :
    let consErr :=
      if pok ≠ 0#32 then
        if gotrad then stCons - 3 else stCons - 2
      else stCons - 1
    let res : FloatscanResult :=
      { retVal := f128SignMulF64 sign 0#64, consumed := consErr,
        errnoOpt := none, didResetShlim := pok = 0#32 }
    Reaches onExit (pl.atomAddr floatscanAtom.id + if from9dc then 0x9dc#64 else 0x73c#64)
      (floatscanHexCodeCtx pl ∗ hexParseRodataPts pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 80 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + stCons))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
          hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res PSh QSh P := by
  have ⟨hPlHex, hSym, _, _, _, _, _, _, hv76c, hv77c⟩ := hPl
  have hsp16 : (rb0.sp - 0xb0#64).toNat % 16 = 0 := sp_sub_0xb0_align16_hp hsp0
  have hCapGe : hexCalleeStk addStk subStk mulStk shStk ≤ cap := hCap
  dsimp only [hexCalleeStk] at hCapGe
  have hCtxC : (floatscanHexCodeCtx pl ∗ hexParseRodataPts pl ∗ C.ctx ∗ ctxSh) ⊢ C.ctx := by sep_perm
  have hCtxSh : (floatscanHexCodeCtx pl ∗ hexParseRodataPts pl ∗ C.ctx ∗ ctxSh) ⊢ ctxSh := by sep_perm
  -- Shared `+0770` signed-zero return helper (with arbitrary frame `RFile` for file slots or `QSh`)
  have hAt770 : ∀ (rbZ : MachineRegs) (didReset : Bool) (consOut : Nat) (RFile : SepProp),
      rbZ.sp = rb0.sp - 0xb0#64 →
      BitVec.truncate 32 rbZ.x27 = sign →
      CalleeSavedPreserved rb0 { rbZ with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      (RFile ⊢ if didReset then QSh
        else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + consOut))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) →
      Reaches onExit (pl.atomAddr floatscanAtom.id + 0x770#64)
        (floatscanHexCodeCtx pl ∗ hexParseRodataPts pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbZ ∗
          StackBelow (rb0.sp - 0xb0#64) cap ∗
          ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsToUninit (rb0.sp - 0x50#64) 80 ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RFile ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = f128SignMulF64 sign 0#64⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons
              { retVal := f128SignMulF64 sign 0#64, consumed := consOut,
                errnoOpt := none, didResetShlim := didReset } PSh QSh P := by
    intro rbZ didReset consOut RFile hspZ hx27Z hcsZ hRFile
    have hrbZ : rbZ = { rbZ with sp := rb0.sp - 0xb0#64 } := by
      cases rbZ; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspZ
    sep_apply (Entails.of_eq (congrArg regsOwn hrbZ))
    unfold hexParseRodataPts
    sym_steps 3
    have hCtxC' : (floatscanHexCodeCtx pl ∗ floatscanCodeOnlyCtx pl ∗ CodeAtomLoaded floatscanAtom pl ∗
        ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) ∗
        ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) ∗
        ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth) ∗
        C.ctx ∗ ctxSh) ⊢ C.ctx := by sep_perm
    sym_call (AbiCallOk.mono_ctx hCtxC' C.hExtend)
    have hcsE : CalleeSavedPreserved _ rb_ret := hcs
    sym_open_inv as ⟨hExtRet⟩
    have hV0 : rb_ret.simd.v0 = f128SignMulF64 sign 0#64 := by
      rw [hExtRet, hx27Z, extractLsb64_zext128_hp]; rfl
    sym_bind_regs rbRet
    have hPc780 : pl.atomAddr floatscanAtom.id + 0x780#64 = pl.symAddr "__floatscan" + 0x780#64 := by rw [hSym]
    rw [hPc780]
    exact Reaches.mono_pre (by sep_frame)
      (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
        unfold hexPostPred; simp only [Option.getD]
        refine Entails.trans (by sep_perm : _ ⊢ RFile ∗ _)
          (Entails.trans (sepConj_mono hRFile (Entails.refl _)) (by sep_frame))))
      (floatscan_hex_ret_ok onExit pl hPlHex 0x780#64 (Or.inr (Or.inl rfl)) rb0 rbRet
        (f128SignMulF64 sign 0#64) hsp0 hsp_le rfl hV0
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcsE.d8_eq.trans hcsZ.d8_eq, d9_eq := hcsE.d9_eq.trans hcsZ.d9_eq,
          d10_eq := hcsE.d10_eq.trans hcsZ.d10_eq, d11_eq := hcsE.d11_eq.trans hcsZ.d11_eq,
          d12_eq := hcsE.d12_eq.trans hcsZ.d12_eq, d13_eq := hcsE.d13_eq.trans hcsZ.d13_eq,
          d14_eq := hcsE.d14_eq.trans hcsZ.d14_eq, d15_eq := hcsE.d15_eq.trans hcsZ.d15_eq }
        cap (ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RFile ∗ P)))
  -- Shared `+075c` (`pok = 0`: unget 1 + `__shlim(f, 0)` + fall through to `+0770`)
  have hAt75c : ∀ (rbP0 : MachineRegs),
      pok = 0#32 →
      rbP0.sp = rb0.sp - 0xb0#64 →
      rbP0.x0 = rpos + BitVec.ofNat 64 (baseCons + stCons) →
      rbP0.x19 = f →
      BitVec.truncate 32 rbP0.x27 = sign →
      CalleeSavedPreserved rb0 { rbP0 with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      Reaches onExit (pl.atomAddr floatscanAtom.id + 0x75c#64)
        (floatscanHexCodeCtx pl ∗ hexParseRodataPts pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbP0 ∗
          StackBelow (rb0.sp - 0xb0#64) cap ∗
          ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsToUninit (rb0.sp - 0x50#64) 80 ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + stCons))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = f128SignMulF64 sign 0#64⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons
              { retVal := f128SignMulF64 sign 0#64, consumed := stCons - 1,
                errnoOpt := none, didResetShlim := true } PSh QSh P := by
    intro rbP0 _ hspP hx0P hx19P hx27P hcsP
    have hrbP0 : rbP0 =
        { rbP0 with x0 := rpos + BitVec.ofNat 64 (baseCons + stCons), x19 := f, sp := rb0.sp - 0xb0#64 } := by
      cases rbP0; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx0P, hx19P, hspP⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbP0))
    unfold hexParseRodataPts
    sym_steps 4
    have hSub1 : rpos + BitVec.ofNat 64 (baseCons + stCons) - 1#64 =
        rpos + BitVec.ofNat 64 (baseCons + (stCons - 1)) :=
      rpos_sub_k_hp rpos baseCons stCons 1 (by split at hConsGe <;> omega)
    rw [hSub1]
    have hCtxSh' : (floatscanHexCodeCtx pl ∗ floatscanCodeOnlyCtx pl ∗ CodeAtomLoaded floatscanAtom pl ∗
        ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) ∗
        ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) ∗
        ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth) ∗
        C.ctx ∗ ctxSh) ⊢ ctxSh := by sep_perm
    sym_call (AbiCallOk.mono_ctx hCtxSh' (hShlim (baseCons + (stCons - 1))))
    have hcsSh : CalleeSavedPreserved _ rb_ret := hcs
    sym_bind_regs rbZ
    exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
      (hAt770 rbZ true (stCons - 1) QSh rfl hx27P
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcsSh.d8_eq.trans hcsP.d8_eq, d9_eq := hcsSh.d9_eq.trans hcsP.d9_eq,
          d10_eq := hcsSh.d10_eq.trans hcsP.d10_eq, d11_eq := hcsSh.d11_eq.trans hcsP.d11_eq,
          d12_eq := hcsSh.d12_eq.trans hcsP.d12_eq, d13_eq := hcsSh.d13_eq.trans hcsP.d13_eq,
          d14_eq := hcsSh.d14_eq.trans hcsP.d14_eq, d15_eq := hcsSh.d15_eq.trans hcsP.d15_eq }
        (by simp only [↓reduceIte]; exact Entails.refl _))
  -- Entry `+073c` or `+09dc`
  have hrbE : rbE = { rbE with x19 := f, sp := rb0.sp - 0xb0#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19, hsp⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  cases from9dc with
  | true =>
    have hGrT : gotrad = true := h9dc rfl
    subst hGrT
    unfold hexParseRodataPts
    sym_steps 1
    sym_branch hShNeg
    · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
    · sym_steps 1
      sym_branch hPokZ
      · have hPok0 : pok = 0#32 := by rw [← hx20]; simpa using hPokZ
        subst hPok0
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, decide_true]
        sym_bind_regs rbP0
        exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
          (hAt75c rbP0 rfl rfl rfl rfl hx27
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
              d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
      · have hPokNe : pok ≠ 0#32 := by rw [← hx20]; simpa using hPokZ
        simp only [ne_eq, hPokNe, not_false_eq_true, ↓reduceIte]
        sym_steps 3
        have hSub3 : rpos + BitVec.ofNat 64 (baseCons + stCons) - 3#64 =
            rpos + BitVec.ofNat 64 (baseCons + (stCons - 3)) :=
          rpos_sub_k_hp rpos baseCons stCons 3 (by simpa using hConsGe)
        rw [hSub3]
        sym_bind_regs rbZ
        exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
          (hAt770 rbZ false (stCons - 3)
            (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + (stCons - 3)))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh)
            rfl hx27
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
              d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
            (by simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.refl _))
  | false =>
    unfold hexParseRodataPts
    sym_steps 1
    sym_branch hShNeg
    · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
    · sym_steps 1
      sym_branch hPokZ
      · have hPok0 : pok = 0#32 := by rw [← hx20]; simpa using hPokZ
        subst hPok0
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, decide_true]
        sym_bind_regs rbP0
        exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
          (hAt75c rbP0 rfl rfl rfl rfl hx27
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
              d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
      · have hPokNe : pok ≠ 0#32 := by rw [← hx20]; simpa using hPokZ
        simp only [ne_eq, hPokNe, not_false_eq_true, ↓reduceIte]
        sym_branch hGrNz
        · have hGrT : gotrad = true := by
            cases gotrad with
            | true => rfl
            | false => rw [hx25] at hGrNz; exact absurd hGrNz (by decide)
          subst hGrT
          simp only [↓reduceIte]
          sym_steps 3
          have hSub3 : rpos + BitVec.ofNat 64 (baseCons + stCons) - 3#64 =
              rpos + BitVec.ofNat 64 (baseCons + (stCons - 3)) :=
            rpos_sub_k_hp rpos baseCons stCons 3 (by simpa using hConsGe)
          rw [hSub3]
          sym_bind_regs rbZ
          exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
            (hAt770 rbZ false (stCons - 3)
              (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + (stCons - 3)))) ∗
                ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh)
              rfl hx27
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
              (by simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.refl _))
        · have hGrF : gotrad = false := by
            cases gotrad with
            | false => rfl
            | true => rw [hx25] at hGrNz; exact absurd hGrNz (by decide)
          subst hGrF
          simp only [Bool.false_eq_true, ↓reduceIte]
          sym_steps 3
          have hSub2 : rpos + BitVec.ofNat 64 (baseCons + stCons) - 2#64 =
              rpos + BitVec.ofNat 64 (baseCons + (stCons - 2)) :=
            rpos_sub_k_hp rpos baseCons stCons 2 (by simpa using hConsGe)
          rw [hSub2]
          sym_bind_regs rbZ
          exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
            (hAt770 rbZ false (stCons - 2)
              (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + (stCons - 2)))) ∗
                ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh)
              rfl hx27
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
                d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
              (by simp only [Bool.false_eq_true, ↓reduceIte]; exact Entails.refl _))

/-! ## 3. Mantissa Shift-Left Tail (`+0644..+06b0`, `+078c..+0790`, `+09bc..+09d8`) -/

private theorem hex_shift_664_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : FloatscanHexParsePlacement pl)
    (C : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (bits emin sign pok : BitVec 32) (oldErrno : BitVec 32)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (rb0 rbS : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (hCap : hexCalleeStk addStk subStk mulStk shStk ≤ cap)
    (PSh QSh P : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh })
    (baseCons stCons : Nat) (hConsGe : 1 ≤ stCons) (hConsLe : baseCons + stCons ≤ bs.length)
    (cLast : BitVec 8)
    (hZeroAfter : (cLast ||| 0x20#8) = 0x70#8 → 0#8 ∈ bs.drop (baseCons + stCons))
    (rp1 : BitVec 64) (dcount : BitVec 64) (mant : BitVec 32) (frac : BitVec 128)
    (hDLe : dcount.toNat ≤ 6)
    (hD0 : dcount = 0#64 → mant = 0#32)
    (hsp : rbS.sp = rb0.sp - 0xb0#64)
    (hx0 : BitVec.truncate 32 rbS.x0 = BitVec.zeroExtend 32 (cLast ||| 0x20#8))
    (hx19 : rbS.x19 = f)
    (hx20 : BitVec.truncate 32 rbS.x20 = pok)
    (hx21 : BitVec.truncate 32 rbS.x21 = bits)
    (hx22 : BitVec.truncate 32 rbS.x22 = emin)
    (hx24 : rbS.x24 = rp1)
    (hx26 : BitVec.truncate 32 rbS.x26 = mant <<< 4)
    (hx27 : BitVec.truncate 32 rbS.x27 = sign)
    (hx28 : rbS.x28 = dcount + 1#64)
    (hcs : CalleeSavedPreserved rb0 { rbS with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp }) :
    let res : FloatscanResult :=
      hexPostFromShifted ops (bs.drop (baseCons + stCons)) bits emin sign pok stCons cLast rp1
        (mant <<< (4 * (8 - dcount.toNat))) frac
    Reaches onExit (pl.atomAddr floatscanAtom.id + 0x664#64)
      (floatscanHexCodeCtx pl ∗ hexParseRodataPts pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbS ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 16 ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes128 frac) ∗
        ptsToUninit (rb0.sp - 0x30#64) 48 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + stCons))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
          hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res PSh QSh P := by
  have hPc6b4 : pl.atomAddr floatscanAtom.id + 0x6b4#64 = pl.symAddr "__floatscan" + 0x6b4#64 := by
    rw [hPl.2.1]
  have finish : ∀ (rbP : MachineRegs),
      rbP.sp = rb0.sp - 0xb0#64 →
      BitVec.truncate 32 rbP.x0 = BitVec.zeroExtend 32 (cLast ||| 0x20#8) →
      rbP.x19 = f →
      BitVec.truncate 32 rbP.x20 = pok →
      BitVec.truncate 32 rbP.x21 = bits →
      BitVec.truncate 32 rbP.x22 = emin →
      rbP.x24 = rp1 →
      BitVec.truncate 32 rbP.x26 = mant <<< (4 * (8 - dcount.toNat)) →
      BitVec.truncate 32 rbP.x27 = sign →
      CalleeSavedPreserved rb0 { rbP with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      Reaches onExit (pl.atomAddr floatscanAtom.id + 0x6b4#64)
        (floatscanHexCodeCtx pl ∗ floatscanCodeOnlyCtx pl ∗ CodeAtomLoaded floatscanAtom pl ∗
          ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) ∗
          ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) ∗
          ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth) ∗
          C.ctx ∗ ctxSh ∗ regsOwn rbP ∗
          StackBelow (rb0.sp - 0xb0#64) cap ∗
          ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsToUninit (rb0.sp - 0x50#64) 16 ∗
          ptsTo (rb0.sp - 0x40#64) .full (leBytes128 frac) ∗
          ptsToUninit (rb0.sp - 0x30#64) 48 ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + stCons))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            let res := hexPostFromShifted ops (bs.drop (baseCons + stCons)) bits emin sign pok
              stCons cLast rp1 (mant <<< (4 * (8 - dcount.toNat))) frac
            ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res PSh QSh P := by
    intro rbP hspP hx0P hx19P hx20P hx21P hx22P hx24P hx26P hx27P hcsP
    rw [hPc6b4]
    dsimp only [hexPostFromShifted]
    exact Reaches.mono_pre (by sep_frame)
      (floatscan_hex_post_6b4_ok onExit pl hPl.1 C f rpos shend shlim tp dqBuf dqShend dqShlim bs
        bits emin sign pok oldErrno hEmin hshlim hbd hNoShend rb0 rbP hsp0 hsp_le cap hCap
        PSh QSh P hShlim baseCons stCons hConsGe hConsLe cLast hZeroAfter rp1
        (mant <<< (4 * (8 - dcount.toNat))) frac false (fun h => nomatch h)
        hspP (fun _ => hx0P) hx19P hx20P hx21P hx22P hx24P hx26P hx27P hcsP)
  have hrbS : rbS = { rbS with x28 := dcount + 1#64 } := by
    cases rbS; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hx28
  sep_apply (Entails.of_eq (congrArg regsOwn hrbS))
  unfold hexParseRodataPts
  have hCases : dcount = 6#64 ∨ dcount = 5#64 ∨ dcount = 4#64 ∨ dcount = 3#64 ∨
      dcount = 2#64 ∨ dcount = 1#64 ∨ dcount = 0#64 := by
    have hNat : dcount.toNat = 6 ∨ dcount.toNat = 5 ∨ dcount.toNat = 4 ∨ dcount.toNat = 3 ∨
        dcount.toNat = 2 ∨ dcount.toNat = 1 ∨ dcount.toNat = 0 := by omega
    rcases hNat with h | h | h | h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq (by simpa using h)
    · right; left; exact BitVec.eq_of_toNat_eq (by simpa using h)
    · right; right; left; exact BitVec.eq_of_toNat_eq (by simpa using h)
    · right; right; right; left; exact BitVec.eq_of_toNat_eq (by simpa using h)
    · right; right; right; right; left; exact BitVec.eq_of_toNat_eq (by simpa using h)
    · right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq (by simpa using h)
    · right; right; right; right; right; right; exact BitVec.eq_of_toNat_eq (by simpa using h)
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- dcount = 6 -> x28 = 7
    sym_steps 5
    sym_bind_regs rbP
    refine Reaches.mono_pre (by sep_perm) (finish rbP hsp hx0 hx19 hx20 hx21 hx22 hx24 ?_ hx27
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
    dsimp only [rbP]
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
      truncate32_zext64_hp, truncate32_zext64_hp]
    simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26]
    rw [ubfm_lsl_k_hp _ 4 (by omega), truncate32_zext64_hp, shl4_shift_combine_hp]; rfl
  · -- dcount = 5 -> x28 = 6
    sym_steps 8
    sym_bind_regs rbP
    refine Reaches.mono_pre (by sep_perm) (finish rbP hsp hx0 hx19 hx20 hx21 hx22 hx24 ?_ hx27
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
    dsimp only [rbP]
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
      truncate32_zext64_hp, truncate32_zext64_hp]
    simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26]
    rw [ubfm_lsl_k_hp _ 8 (by omega), truncate32_zext64_hp, shl4_shift_combine_hp]; rfl
  · -- dcount = 4 -> x28 = 5
    sym_steps 11
    sym_bind_regs rbP
    refine Reaches.mono_pre (by sep_perm) (finish rbP hsp hx0 hx19 hx20 hx21 hx22 hx24 ?_ hx27
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
    dsimp only [rbP]
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
      truncate32_zext64_hp, truncate32_zext64_hp]
    simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26]
    rw [ubfm_lsl_k_hp _ 12 (by omega), truncate32_zext64_hp, shl4_shift_combine_hp]; rfl
  · -- dcount = 3 -> x28 = 4
    sym_steps 14
    sym_bind_regs rbP
    refine Reaches.mono_pre (by sep_perm) (finish rbP hsp hx0 hx19 hx20 hx21 hx22 hx24 ?_ hx27
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
    dsimp only [rbP]
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
      truncate32_zext64_hp, truncate32_zext64_hp]
    simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26]
    rw [ubfm_lsl_k_hp _ 16 (by omega), truncate32_zext64_hp, shl4_shift_combine_hp]; rfl
  · -- dcount = 2 -> x28 = 3
    sym_steps 18
    sym_bind_regs rbP
    refine Reaches.mono_pre (by sep_perm) (finish rbP hsp hx0 hx19 hx20 hx21 hx22 hx24 ?_ hx27
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
    dsimp only [rbP]
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
      truncate32_zext64_hp, truncate32_zext64_hp]
    simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26]
    rw [ubfm_lsl_k_hp _ 20 (by omega), truncate32_zext64_hp, shl4_shift_combine_hp]; rfl
  · -- dcount = 1 -> x28 = 2, +5 = 7 ≠ 6 -> lsl 24
    sym_steps 20
    sym_bind_regs rbP
    refine Reaches.mono_pre (by sep_perm) (finish rbP hsp hx0 hx19 hx20 hx21 hx22 hx24 ?_ hx27
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
    dsimp only [rbP]
    simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26]
    rw [ubfm_lsl_shift_hp _ 24 (by omega), shl4_shift_combine_hp]; rfl
  · -- dcount = 0 -> mant = 0, x28 = 1, +5 = 6 = 6 -> lsl 28
    have hM0 : mant = 0#32 := hD0 rfl
    subst hM0
    sym_steps 20
    sym_bind_regs rbP
    refine Reaches.mono_pre (by sep_perm) (finish rbP hsp hx0 hx19 hx20 hx21 hx22 hx24 ?_ hx27
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })
    dsimp only [rbP]
    simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26, shl_zero_32_hp]
    rw [ubfm_lsl_shift_hp _ 28 (by omega), shl_zero_32_hp]

/-! ## 4. Loop Exit (`+0644` / `+09bc`) & Main Hex Digit Loop (`+0574`) -/

private theorem hex_digits_574_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : FloatscanHexParsePlacement pl)
    (C : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (bits emin sign pok : BitVec 32) (oldErrno : BitVec 32)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hLen : bs.length < 2 ^ 62)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (hCap : hexCalleeStk addStk subStk mulStk shStk ≤ cap)
    (PSh QSh P : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh })
    (baseCons : Nat) :
    ∀ (rem : Nat) (st : HexParseState),
      bs.length - (baseCons + st.consumed) = rem →
      3 ≤ st.consumed →
      (st.gotrad = true → st.gotdig = false → 4 ≤ st.consumed) →
      baseCons + st.consumed ≤ bs.length →
      (st.c ≠ 0#8 → 0#8 ∈ bs.drop (baseCons + st.consumed)) →
      st.dcount.toNat ≤ st.consumed →
      (st.dcount = 0#64 → st.mant = 0#32) →
      ∀ (rbL : MachineRegs),
        rbL.sp = rb0.sp - 0xb0#64 →
        BitVec.truncate 32 rbL.x1 = BitVec.zeroExtend 32 st.c →
        BitVec.truncate 32 rbL.x3 = (if st.gotdig then 1#32 else 0#32) →
        rbL.x19 = f →
        BitVec.truncate 32 rbL.x20 = pok →
        BitVec.truncate 32 rbL.x21 = bits →
        BitVec.truncate 32 rbL.x22 = emin →
        rbL.x24 = st.rp →
        BitVec.truncate 32 rbL.x25 = (if st.gotrad then 1#32 else 0#32) →
        BitVec.truncate 32 rbL.x26 = st.mant →
        BitVec.truncate 32 rbL.x27 = sign →
        rbL.x28 = st.dcount →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        let stF := floatscanHexDigits ops st (bs.drop (baseCons + st.consumed))
        let res : FloatscanResult := hexPostFromDigits ops bs bits emin sign pok baseCons stF
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x574#64)
          (floatscanHexCodeCtx pl ∗ hexParseRodataPts pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0xb0#64) cap ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 16 ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes128 st.frac) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes128 st.scale) ∗
            ptsToUninit (rb0.sp - 0x20#64) 28 ∗
            ptsTo (rb0.sp - 0x04#64) .full (leBytes32 (if st.inexact then 1#32 else 0#32)) ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + st.consumed))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
              hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res PSh QSh P := by
  have ⟨hPlHex, hSym, hv5c0, hv5cc, hv5d4, hv5e0, hv60c, hv618, _, _⟩ := hPl
  have hsp16 : (rb0.sp - 0xb0#64).toNat % 16 = 0 := sp_sub_0xb0_align16_hp hsp0
  have hCapGe : hexCalleeStk addStk subStk mulStk shStk ≤ cap := hCap
  dsimp only [hexCalleeStk] at hCapGe
  have hJoin48 : ptsToUninit (rb0.sp - 0x30#64) 16 ∗ ptsToUninit (rb0.sp - 0x20#64) 28 ∗
      ptsToUninit (rb0.sp - 0x04#64) 4 = ptsToUninit (rb0.sp - 0x30#64) 48 := by
    have h1 := ptsToUninit_split (rb0.sp - 0x30#64) 16 32 (by bv_omega)
    have h2 := ptsToUninit_split (rb0.sp - 0x20#64) 28 4 (by bv_omega)
    rw [show rb0.sp - 0x30#64 + BitVec.ofNat 64 16 = rb0.sp - 0x20#64 by bv_omega] at h1
    rw [show rb0.sp - 0x20#64 + BitVec.ofNat 64 28 = rb0.sp - 0x04#64 by bv_omega] at h2
    rw [h1, h2]
  have hJoin80 : ptsToUninit (rb0.sp - 0x50#64) 16 ∗ ptsToUninit (rb0.sp - 0x40#64) 16 ∗
      ptsToUninit (rb0.sp - 0x30#64) 48 = ptsToUninit (rb0.sp - 0x50#64) 80 := by
    have h1 := ptsToUninit_split (rb0.sp - 0x50#64) 16 64 (by bv_omega)
    have h2 := ptsToUninit_split (rb0.sp - 0x40#64) 16 48 (by bv_omega)
    rw [show rb0.sp - 0x50#64 + BitVec.ofNat 64 16 = rb0.sp - 0x40#64 by bv_omega] at h1
    rw [show rb0.sp - 0x40#64 + BitVec.ofNat 64 16 = rb0.sp - 0x30#64 by bv_omega] at h2
    rw [h1, h2]
  have hPc6b4 : pl.atomAddr floatscanAtom.id + 0x6b4#64 = pl.symAddr "__floatscan" + 0x6b4#64 := by rw [hSym]
  have hPc6bc : pl.atomAddr floatscanAtom.id + 0x6bc#64 = pl.symAddr "__floatscan" + 0x6bc#64 := by rw [hSym]
  intro rem
  induction rem with
  | zero =>
    -- When `rem = 0`, `bs.drop (baseCons + st.consumed) = []`, so `st.c` MUST be `0#8`!
    intro st hRem hConsGe3 hConsGr hConsLe hZero hDLe hD0 rbL
      hspL hx1L hx3L hx19L hx20L hx21L hx22L hx24L hx25L hx26L hx27L hx28L hcsL
    have hDropNil : bs.drop (baseCons + st.consumed) = [] := List.drop_eq_nil_of_le (by omega)
    have hC0 : st.c = 0#8 := by
      refine Classical.byContradiction fun hne => ?_
      have hz := hZero hne; rw [hDropNil] at hz; cases hz
    rw [hDropNil]; dsimp only [floatscanHexDigits]
    have hrbL : rbL = { rbL with x19 := f, x24 := st.rp, x28 := st.dcount, sp := rb0.sp - 0xb0#64 } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19L, hx24L, hx28L, hspL⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    have hX1Zero : BitVec.truncate 32 rbL.x1 = 0#32 := by rw [hx1L, hC0]; rfl
    have hDInt : st.dcount.toInt = (st.dcount.toNat : Int) := dcount_toInt_eq_toNat_hp st.dcount (by omega)
    unfold hexParseRodataPts
    sym_steps 2
    sym_branch hDec
    · exfalso; rw [hX1Zero] at hDec; exact absurd hDec (by decide)
    · sym_steps 3
      sym_branch hAlp
      · exfalso; rw [hX1Zero] at hAlp; exact absurd hAlp (by decide)
      · sym_steps 1
        sym_branch hNotDot
        · -- `+0644`
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
            (bs := leBytes128 st.scale) (len := 16) (by simp))
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x04#64)
            (bs := leBytes32 (if st.inexact then 1#32 else 0#32)) (len := 4) (by simp [leBytes32]))
          dsimp only [hexPostFromDigits]
          sym_branch hGot0
          · have hGdF : st.gotdig = false := by
              cases hgd : st.gotdig with
              | false => rfl
              | true => rw [hx3L, hgd] at hGot0; exact absurd hGot0 (by decide)
            simp only [hGdF, Bool.not_false, ↓reduceIte]
            sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
              (bs := leBytes128 st.frac) (len := 16) (by simp))
            sym_bind_regs rbErr
            exact Reaches.mono_pre (by unfold hexParseRodataPts; rw [← hJoin80, ← hJoin48]; sep_perm)
              (hex_gotdig_zero_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim
                bs sign pok oldErrno hshlim rb0 rbErr hsp0 hsp_le cap hCap PSh QSh P hShlim
                baseCons st.consumed st.gotrad (by split <;> omega) false (fun h => nomatch h)
                rfl rfl hx20L hx25L hx27L
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                  d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
          · have hGdT : st.gotdig = true := by
              cases hgd : st.gotdig with
              | true => rfl
              | false => rw [hx3L, hgd] at hGot0; exact absurd hGot0 (by decide)
            simp only [hGdT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            sym_steps 3
            have hRp1 : (if (BitVec.truncate 32 rbL.x25 != BitVec.truncate 32 0#64) = true then st.rp else st.dcount) =
                (if st.gotrad then st.rp else st.dcount) := by
              rw [hx25L]; cases st.gotrad <;> rfl
            sym_branch hGt7
            · have hGt : 7 < st.dcount.toInt := by
                have h1 := BitVec.slt_iff_toInt_lt.mp hGt7
                have h7 : (7#64 : BitVec 64).toInt = 7 := rfl; omega
              simp only [show ¬ (st.dcount.toInt ≤ 7) by omega, ↓reduceIte]
              sym_bind_regs rbP
              rw [hPc6b4]
              dsimp only [hexPostFromShifted]
              exact Reaches.mono_pre (by rw [← hJoin48]; sep_frame)
                (floatscan_hex_post_6b4_ok onExit pl hPlHex C f rpos shend shlim tp dqBuf dqShend dqShlim bs
                  bits emin sign pok oldErrno hEmin hshlim hbd hNoShend rb0 rbP hsp0 hsp_le cap hCap
                  PSh QSh P hShlim baseCons st.consumed (by omega) hConsLe st.c
                  (by rw [hC0]; intro h; exact absurd h (by decide))
                  (if st.gotrad then st.rp else st.dcount) st.mant st.frac false (fun h => nomatch h)
                  rfl (fun _ => by dsimp only [rbP]; rw [truncate32_zext64_hp, hx1L, trunc32_or_imm20_hp])
                  rfl hx20L hx21L hx22L (by dsimp only [rbP]; exact hRp1) hx26L hx27L
                  { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                    x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                    x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                    d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
            · have hLe7 : st.dcount.toInt ≤ 7 := by
                have h1 : ¬ (7#64 : BitVec 64).toInt < st.dcount.toInt := by
                  intro hlt; have ht := BitVec.slt_iff_toInt_lt.mpr hlt; rw [hGt7] at ht; cases ht
                have h7 : (7#64 : BitVec 64).toInt = 7 := rfl; omega
              simp only [hLe7, ↓reduceIte]
              sym_steps 2
              sym_branch hEq7
              · have hD7 : st.dcount = 7#64 := by simpa using hEq7
                have hShift4 : st.mant <<< (4 * (8 - st.dcount.toNat)) = st.mant <<< 4 := by rw [hD7]; rfl
                sym_bind_regs rbP
                rw [hPc6b4]
                dsimp only [hexPostFromShifted]
                exact Reaches.mono_pre (by rw [← hJoin48]; sep_frame)
                  (floatscan_hex_post_6b4_ok onExit pl hPlHex C f rpos shend shlim tp dqBuf dqShend dqShlim bs
                    bits emin sign pok oldErrno hEmin hshlim hbd hNoShend rb0 rbP hsp0 hsp_le cap hCap
                    PSh QSh P hShlim baseCons st.consumed (by omega) hConsLe st.c
                    (by rw [hC0]; intro h; exact absurd h (by decide))
                    (if st.gotrad then st.rp else st.dcount)
                    (st.mant <<< (4 * (8 - st.dcount.toNat))) st.frac false (fun h => nomatch h)
                    rfl (fun _ => by dsimp only [rbP]; rw [truncate32_zext64_hp, hx1L, trunc32_or_imm20_hp])
                    rfl hx20L hx21L hx22L (by dsimp only [rbP]; exact hRp1)
                    (by dsimp only [rbP]; simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26L, hShift4]; exact ubfm_lsl4_hp st.mant)
                    hx27L
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                      d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
              · have hDNe7 : st.dcount ≠ 7#64 := by simpa using hEq7
                have hDLe6 : st.dcount.toNat ≤ 6 := by
                  have hne : st.dcount.toNat ≠ 7 := fun h => hDNe7 (BitVec.eq_of_toNat_eq (by simpa using h))
                  omega
                sym_bind_regs rbS
                exact Reaches.mono_pre (by unfold hexParseRodataPts; rw [← hJoin48]; sep_perm)
                  (hex_shift_664_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs
                    bits emin sign pok oldErrno hEmin hshlim hbd hNoShend rb0 rbS hsp0 hsp_le cap hCap
                    PSh QSh P hShlim baseCons st.consumed (by omega) hConsLe st.c
                    (by rw [hC0]; intro h; exact absurd h (by decide))
                    (if st.gotrad then st.rp else st.dcount) st.dcount st.mant st.frac hDLe6 hD0
                    rfl (by dsimp only [rbS]; rw [truncate32_zext64_hp, hx1L, trunc32_or_imm20_hp])
                    rfl hx20L hx21L hx22L (by dsimp only [rbS]; exact hRp1)
                    (by dsimp only [rbS]; simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26L]; exact ubfm_lsl4_hp st.mant)
                    hx27L rfl
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                      d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
        · exfalso; rw [hX1Zero] at hNotDot; exact absurd hNotDot (by decide)
  | succ rem ih =>
    intro st hRem hConsGe3 hConsGr hConsLe hZero hDLe hD0 rbL
      hspL hx1L hx3L hx19L hx20L hx21L hx22L hx24L hx25L hx26L hx27L hx28L hcsL
    have hLt : baseCons + st.consumed < bs.length := by omega
    have hDropCons : bs.drop (baseCons + st.consumed) =
        (bs[baseCons + st.consumed]'hLt) :: bs.drop (baseCons + st.consumed + 1) :=
      List.drop_eq_getElem_cons hLt
    let bNext := bs[baseCons + st.consumed]'hLt
    rw [hDropCons]; dsimp only [floatscanHexDigits]
    have hrbL : rbL = { rbL with x19 := f, x24 := st.rp, x28 := st.dcount, sp := rb0.sp - 0xb0#64 } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19L, hx24L, hx28L, hspL⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    have hDInt : st.dcount.toInt = (st.dcount.toNat : Int) := dcount_toInt_eq_toNat_hp st.dcount (by omega)
    -- Shared step-back-to-`+0558` helper (reads `bNext`, recurses via `ih`)
    have hReadNext : ∀ (st' : HexParseState) (rbR : MachineRegs),
        st'.consumed = st.consumed + 1 →
        st'.c = bNext →
        (st'.gotrad = true → st'.gotdig = false → 4 ≤ st'.consumed) →
        (st.c ≠ 0#8) →
        st'.dcount.toNat ≤ st'.consumed →
        (st'.dcount = 0#64 → st'.mant = 0#32) →
        rbR.sp = rb0.sp - 0xb0#64 →
        BitVec.truncate 32 rbR.x3 = (if st'.gotdig then 1#32 else 0#32) →
        rbR.x19 = f →
        BitVec.truncate 32 rbR.x20 = pok →
        BitVec.truncate 32 rbR.x21 = bits →
        BitVec.truncate 32 rbR.x22 = emin →
        rbR.x24 = st'.rp →
        BitVec.truncate 32 rbR.x25 = (if st'.gotrad then 1#32 else 0#32) →
        BitVec.truncate 32 rbR.x26 = st'.mant →
        BitVec.truncate 32 rbR.x27 = sign →
        rbR.x28 = st'.dcount →
        CalleeSavedPreserved rb0 { rbR with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x558#64)
          (floatscanHexCodeCtx pl ∗ floatscanCodeOnlyCtx pl ∗ CodeAtomLoaded floatscanAtom pl ∗
            ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) ∗
            ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) ∗
            ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth) ∗
            C.ctx ∗ ctxSh ∗ regsOwn rbR ∗
            StackBelow (rb0.sp - 0xb0#64) cap ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 16 ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes128 st'.frac) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes128 st'.scale) ∗
            ptsToUninit (rb0.sp - 0x20#64) 28 ∗
            ptsTo (rb0.sp - 0x04#64) .full (leBytes32 (if st'.inexact then 1#32 else 0#32)) ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + st.consumed))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              let res' := hexPostFromDigits ops bs bits emin sign pok baseCons
                (floatscanHexDigits ops st' (bs.drop (baseCons + st.consumed + 1)))
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res'.retVal⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
              hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res' PSh QSh P := by
      intro st' rbR hCons' hC' hGr' hCNe0 hDLe' hD0' hspR hx3R hx19R hx20R hx21R hx22R hx24R hx25R hx26R hx27R hx28R hcsR
      have hrbR : rbR = { rbR with x19 := f, sp := rb0.sp - 0xb0#64 } := by
        cases rbR; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19R, hspR⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbR))
      sym_steps 3
      sym_branch hEqShend
      · exfalso; exact hNoShend (baseCons + st.consumed) hLt (by simpa using hEqShend)
      · sep_apply (ptsTo_focus_byte_hp rpos dqBuf bs (baseCons + st.consumed) hLt hbd)
        sym_open_inv as ⟨Rbuf, hRestoreBuf⟩
        sym_steps 3
        sep_apply hRestoreBuf
        have hConsEq : baseCons + st.consumed + 1 = baseCons + st'.consumed := by omega
        rw [hConsEq]
        have hZero' : st'.c ≠ 0#8 → 0#8 ∈ bs.drop (baseCons + st'.consumed) := by
          intro hne; rw [← hConsEq]
          exact mem_zero_drop_succ_hp hLt (hZero hCNe0) (by rw [hC'] at hne; exact hne)
        sym_bind_regs rbNext
        have hIh := ih st' (by omega) (by omega) hGr' (by omega) hZero' hDLe' hD0'
          rbNext rfl (by dsimp only [rbNext]; rw [hC']; exact trunc32_zext64_byte_hp _)
          hx3R rfl hx20R hx21R hx22R hx24R hx25R hx26R hx27R hx28R
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsR.d8_eq, d9_eq := hcsR.d9_eq, d10_eq := hcsR.d10_eq, d11_eq := hcsR.d11_eq,
            d12_eq := hcsR.d12_eq, d13_eq := hcsR.d13_eq, d14_eq := hcsR.d14_eq, d15_eq := hcsR.d15_eq }
        exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm) hIh
    -- Shared hex-digit body at `+052c` (given `isAsciiHexByte st.c = true`, `w23 = c - '0'`)
    have hHexBody : ∀ (rbH : MachineRegs),
        isAsciiHexByte st.c = true →
        rbH.sp = rb0.sp - 0xb0#64 →
        BitVec.truncate 32 rbH.x1 = BitVec.zeroExtend 32 st.c →
        BitVec.truncate 32 rbH.x3 = (if st.gotdig then 1#32 else 0#32) →
        rbH.x19 = f →
        BitVec.truncate 32 rbH.x20 = pok →
        BitVec.truncate 32 rbH.x21 = bits →
        BitVec.truncate 32 rbH.x22 = emin →
        BitVec.truncate 32 rbH.x23 = BitVec.zeroExtend 32 st.c - 0x30#32 →
        rbH.x24 = st.rp →
        BitVec.truncate 32 rbH.x25 = (if st.gotrad then 1#32 else 0#32) →
        BitVec.truncate 32 rbH.x26 = st.mant →
        BitVec.truncate 32 rbH.x27 = sign →
        rbH.x28 = st.dcount →
        CalleeSavedPreserved rb0 { rbH with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x52c#64)
          (floatscanHexCodeCtx pl ∗ floatscanCodeOnlyCtx pl ∗ CodeAtomLoaded floatscanAtom pl ∗
            ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) ∗
            ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) ∗
            ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth) ∗
            C.ctx ∗ ctxSh ∗ regsOwn rbH ∗
            StackBelow (rb0.sp - 0xb0#64) cap ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 16 ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes128 st.frac) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes128 st.scale) ∗
            ptsToUninit (rb0.sp - 0x20#64) 28 ∗
            ptsTo (rb0.sp - 0x04#64) .full (leBytes32 (if st.inexact then 1#32 else 0#32)) ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + st.consumed))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              let resH := hexPostFromDigits ops bs bits emin sign pok baseCons
                (floatscanHexDigits ops st (bNext :: bs.drop (baseCons + st.consumed + 1)))
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = resH.retVal⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
              hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons resH PSh QSh P := by
      intro rbH hIsHex hspH hx1H _ hx19H hx20H hx21H hx22H hx23H hx24H hx25H hx26H hx27H hx28H hcsH
      have hNotDot : st.c ≠ 0x2e#8 := hex_not_dot_of_hex st.c hIsHex
      have hCNe0 : st.c ≠ 0#8 := hex_not_zero_of_hex st.c hIsHex
      dsimp only [floatscanHexDigits]
      simp only [hNotDot, hIsHex, ↓reduceIte]
      have hrbH : rbH = { rbH with x19 := f, x24 := st.rp, x28 := st.dcount, sp := rb0.sp - 0xb0#64 } := by
        cases rbH; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19H, hx24H, hx28H, hspH⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbH))
      sym_steps 1
      sym_branch hDot530
      · exfalso
        have h1 : BitVec.zeroExtend 32 st.c = BitVec.zeroExtend 32 0x2e#8 := by
          rw [← hx1H]; simpa using hDot530
        exact hNotDot ((byte_zext32_eq_iff_hp _ _).mp h1)
      · sym_steps 5
        have hDVal : BitVec.truncate 32 (if (BitVec.truncate 32 0x39#64).slt (BitVec.truncate 32 rbH.x1) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rbH.x1) ||| 0x2000000020#64) - BitVec.truncate 32 0x57#64)
          else BitVec.zeroExtend 64 (BitVec.truncate 32 rbH.x23)) = asciiHexVal st.c := by
          rw [hx1H, show BitVec.truncate 32 0x39#64 = 0x39#32 from rfl,
            show BitVec.truncate 32 0x57#64 = 0x57#32 from rfl]
          have hEq := hex_val_csel_eq st.c hIsHex
          split
          · rename_i hlt
            rw [truncate32_zext64_hp, trunc32_or_imm20_hp, ← byte_or20_zext32_hp]
            simp only [hlt, ↓reduceIte] at hEq; exact hEq
          · rename_i hge
            rw [truncate32_zext64_hp, hx23H]
            simp only [hge] at hEq; exact hEq
        rw [hDVal]
        have hDNextLt : (st.dcount + 1#64).toNat ≤ st.consumed + 1 := by
          rw [dcount_add1_toNat_hp st.dcount (by omega)]; omega
        have hDNextNe0 : st.dcount + 1#64 ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [dcount_add1_toNat_hp st.dcount (by omega)] at this; simp at this
        sym_branch hGt7
        · have hGt : 7 < st.dcount.toInt := by
            have h1 := BitVec.slt_iff_toInt_lt.mp hGt7
            have h7 : (7#64 : BitVec 64).toInt = 7 := rfl; omega
          simp only [show ¬ (st.dcount.toInt ≤ 7) by omega, ↓reduceIte]
          sym_steps 1
          sym_branch hGt28
          · have hGt28' : 28 < st.dcount.toInt := by
              have h1 := BitVec.slt_iff_toInt_lt.mp hGt28
              have h28 : (28#64 : BitVec 64).toInt = 28 := rfl; omega
            simp only [show ¬ (st.dcount.toInt ≤ 28) by omega, ↓reduceIte]
            sym_steps 3
            by_cases hDoSticky : asciiHexVal st.c ≠ 0#32 ∧ (!st.inexact) = true
            · have ⟨hdNe, hInexF⟩ := hDoSticky
              have hInexFalse : st.inexact = false := by cases h : st.inexact <;> simp [h] at hInexF ⊢
              simp only [eq_true hDoSticky, ↓reduceIte]
              have hInex0 : (if st.inexact = true then 1#64 else 0#64) = 0#64 := by rw [hInexFalse]; rfl
              rw [hInex0]
              sym_steps! 1
              rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, bne_iff_ne.mpr hdNe]
              simp only [↓reduceIte]
              sym_steps 5
              have hCtxC' : (floatscanHexCodeCtx pl ∗ floatscanCodeOnlyCtx pl ∗ CodeAtomLoaded floatscanAtom pl ∗
                  ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) ∗
                  ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) ∗
                  ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth) ∗
                  C.ctx ∗ ctxSh) ⊢ C.ctx := by sep_perm
              sym_call (AbiCallOk.mono_ctx hCtxC' C.hMul)
              have hcs1 := hcs
              sym_open_inv as ⟨hMRet⟩
              have hMVal : rb_ret.simd.v0 = ops.mulFn st.scale f128Half := hMRet
              sym_steps 2
              rw [hMVal]
              sym_call (AbiCallOk.mono_ctx hCtxC' C.hAdd)
              have hcs2 := hcs
              sym_open_inv as ⟨hARet⟩
              have hAVal : rb_ret.simd.v0 = ops.addFn st.frac (ops.mulFn st.scale f128Half) := by
                rw [hARet, BitVec.or_self]
              rw [hAVal]
              sym_steps 6
              sym_bind_regs rbR
              exact Reaches.mono_pre (by sep_perm)
                (hReadNext
                  { st with frac := ops.addFn st.frac (ops.mulFn st.scale f128Half), inexact := true,
                            dcount := st.dcount + 1#64, gotdig := true, c := bNext, consumed := st.consumed + 1 }
                  rbR rfl rfl (fun _ h => nomatch h) hCNe0 hDNextLt (fun h => absurd h hDNextNe0)
                  rfl rfl rfl hx20H hx21H hx22H rfl hx25H hx26H hx27H rfl
                  { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                    x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                    x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    d8_eq := hcs2.d8_eq.trans (hcs1.d8_eq.trans hcsH.d8_eq),
                    d9_eq := hcs2.d9_eq.trans (hcs1.d9_eq.trans hcsH.d9_eq),
                    d10_eq := hcs2.d10_eq.trans (hcs1.d10_eq.trans hcsH.d10_eq),
                    d11_eq := hcs2.d11_eq.trans (hcs1.d11_eq.trans hcsH.d11_eq),
                    d12_eq := hcs2.d12_eq.trans (hcs1.d12_eq.trans hcsH.d12_eq),
                    d13_eq := hcs2.d13_eq.trans (hcs1.d13_eq.trans hcsH.d13_eq),
                    d14_eq := hcs2.d14_eq.trans (hcs1.d14_eq.trans hcsH.d14_eq),
                    d15_eq := hcs2.d15_eq.trans (hcs1.d15_eq.trans hcsH.d15_eq) })
            · simp only [eq_false hDoSticky, ↓reduceIte]
              have hSkipOr : asciiHexVal st.c = 0#32 ∨ st.inexact = true := by
                cases hi : st.inexact with
                | true => right; rfl
                | false =>
                  left; exact Classical.byContradiction fun hne => hDoSticky ⟨hne, by simp [hi]⟩
              rcases hSkipOr with hd0 | hiT
              · rw [hd0]
                sym_steps! 1
                rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, show (0#32 != 0#32) = false from rfl]
                simp only [Bool.false_eq_true, ↓reduceIte]
                sym_steps 3
                sym_bind_regs rbR
                exact Reaches.mono_pre (by sep_perm)
                  (hReadNext
                    { st with dcount := st.dcount + 1#64, gotdig := true, c := bNext, consumed := st.consumed + 1 }
                    rbR rfl rfl (fun _ h => nomatch h) hCNe0 hDNextLt (fun h => absurd h hDNextNe0)
                    rfl rfl rfl hx20H hx21H hx22H rfl hx25H hx26H hx27H rfl
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcsH.d8_eq, d9_eq := hcsH.d9_eq, d10_eq := hcsH.d10_eq, d11_eq := hcsH.d11_eq,
                      d12_eq := hcsH.d12_eq, d13_eq := hcsH.d13_eq, d14_eq := hcsH.d14_eq, d15_eq := hcsH.d15_eq })
              · by_cases hd0 : asciiHexVal st.c = 0#32
                · rw [hd0]
                  sym_steps! 1
                  rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, show (0#32 != 0#32) = false from rfl]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  sym_steps 3
                  sym_bind_regs rbR
                  exact Reaches.mono_pre (by sep_perm)
                    (hReadNext
                      { st with dcount := st.dcount + 1#64, gotdig := true, c := bNext, consumed := st.consumed + 1 }
                      rbR rfl rfl (fun _ h => nomatch h) hCNe0 hDNextLt (fun h => absurd h hDNextNe0)
                      rfl rfl rfl hx20H hx21H hx22H rfl hx25H hx26H hx27H rfl
                      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                        d8_eq := hcsH.d8_eq, d9_eq := hcsH.d9_eq, d10_eq := hcsH.d10_eq, d11_eq := hcsH.d11_eq,
                        d12_eq := hcsH.d12_eq, d13_eq := hcsH.d13_eq, d14_eq := hcsH.d14_eq, d15_eq := hcsH.d15_eq })
                · have hInex1 : (if st.inexact = true then 1#64 else 0#64) = 1#64 := by rw [hiT]; rfl
                  rw [hInex1]
                  sym_steps! 1
                  rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, bne_iff_ne.mpr hd0]
                  simp only [↓reduceIte]
                  sym_steps 3
                  sym_bind_regs rbR
                  exact Reaches.mono_pre (by sep_perm)
                    (hReadNext
                      { st with dcount := st.dcount + 1#64, gotdig := true, c := bNext, consumed := st.consumed + 1 }
                      rbR rfl rfl (fun _ h => nomatch h) hCNe0 hDNextLt (fun h => absurd h hDNextNe0)
                      rfl rfl rfl hx20H hx21H hx22H rfl hx25H hx26H hx27H rfl
                      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                        d8_eq := hcsH.d8_eq, d9_eq := hcsH.d9_eq, d10_eq := hcsH.d10_eq, d11_eq := hcsH.d11_eq,
                        d12_eq := hcsH.d12_eq, d13_eq := hcsH.d13_eq, d14_eq := hcsH.d14_eq, d15_eq := hcsH.d15_eq })
          · have hLe28 : st.dcount.toInt ≤ 28 := by
              have h1 : ¬ (28#64 : BitVec 64).toInt < st.dcount.toInt := by
                intro hlt; have ht := BitVec.slt_iff_toInt_lt.mpr hlt; rw [hGt28] at ht; cases ht
              have h28 : (28#64 : BitVec 64).toInt = 28 := rfl; omega
            simp only [hLe28, ↓reduceIte]
            sym_steps 4
            have hCtxC' : (floatscanHexCodeCtx pl ∗ floatscanCodeOnlyCtx pl ∗ CodeAtomLoaded floatscanAtom pl ∗
                ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded (leBytes128 f128One) ∗
                ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded (leBytes128 f128Half) ∗
                ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded (leBytes128 f128Sixteenth) ∗
                C.ctx ∗ ctxSh) ⊢ C.ctx := by sep_perm
            sym_call (AbiCallOk.mono_ctx hCtxC' C.hMul)
            have hcs1 := hcs
            sym_open_inv as ⟨hScRet⟩
            have hScV : rb_ret.simd.v0 = ops.mulFn st.scale f128Sixteenth := hScRet
            rw [hScV]
            sym_steps 2
            sym_call (AbiCallOk.mono_ctx hCtxC' C.hFloatSi)
            have hcs2 := hcs
            sym_open_inv as ⟨hSiRet⟩
            have hSiV : rb_ret.simd.v0 = f128OfInt32 (asciiHexVal st.c) := by
              rw [hSiRet]
              rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                BitVec.zeroExtend 64 (asciiHexVal st.c)) = asciiHexVal st.c by
                rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
                  BitVec.zero_or, truncate32_zext64_hp]]
            rw [hSiV]
            sym_steps 1
            sym_call (AbiCallOk.mono_ctx hCtxC' C.hMul)
            have hcs3 := hcs
            sym_open_inv as ⟨hM2Ret⟩
            have hM2V : rb_ret.simd.v0 = ops.mulFn (f128OfInt32 (asciiHexVal st.c)) (ops.mulFn st.scale f128Sixteenth) := hM2Ret
            rw [hM2V]
            sym_steps 2
            sym_call (AbiCallOk.mono_ctx hCtxC' C.hAdd)
            have hcs4 := hcs
            sym_open_inv as ⟨hARet⟩
            have hAV : rb_ret.simd.v0 = ops.addFn st.frac
                (ops.mulFn (f128OfInt32 (asciiHexVal st.c)) (ops.mulFn st.scale f128Sixteenth)) := by
              rw [hARet, BitVec.or_self]
            rw [hAV]
            sym_steps 4
            sym_bind_regs rbR
            exact Reaches.mono_pre (by sep_perm)
              (hReadNext
                { st with frac := ops.addFn st.frac (ops.mulFn (f128OfInt32 (asciiHexVal st.c)) (ops.mulFn st.scale f128Sixteenth)),
                          scale := ops.mulFn st.scale f128Sixteenth,
                          dcount := st.dcount + 1#64, gotdig := true, c := bNext, consumed := st.consumed + 1 }
                rbR rfl rfl (fun _ h => nomatch h) hCNe0 hDNextLt (fun h => absurd h hDNextNe0)
                rfl rfl rfl hx20H hx21H hx22H rfl hx25H hx26H hx27H rfl
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcs4.d8_eq.trans (hcs3.d8_eq.trans (hcs2.d8_eq.trans (hcs1.d8_eq.trans hcsH.d8_eq))),
                  d9_eq := hcs4.d9_eq.trans (hcs3.d9_eq.trans (hcs2.d9_eq.trans (hcs1.d9_eq.trans hcsH.d9_eq))),
                  d10_eq := hcs4.d10_eq.trans (hcs3.d10_eq.trans (hcs2.d10_eq.trans (hcs1.d10_eq.trans hcsH.d10_eq))),
                  d11_eq := hcs4.d11_eq.trans (hcs3.d11_eq.trans (hcs2.d11_eq.trans (hcs1.d11_eq.trans hcsH.d11_eq))),
                  d12_eq := hcs4.d12_eq.trans (hcs3.d12_eq.trans (hcs2.d12_eq.trans (hcs1.d12_eq.trans hcsH.d12_eq))),
                  d13_eq := hcs4.d13_eq.trans (hcs3.d13_eq.trans (hcs2.d13_eq.trans (hcs1.d13_eq.trans hcsH.d13_eq))),
                  d14_eq := hcs4.d14_eq.trans (hcs3.d14_eq.trans (hcs2.d14_eq.trans (hcs1.d14_eq.trans hcsH.d14_eq))),
                  d15_eq := hcs4.d15_eq.trans (hcs3.d15_eq.trans (hcs2.d15_eq.trans (hcs1.d15_eq.trans hcsH.d15_eq))) })
        · have hLe7 : st.dcount.toInt ≤ 7 := by
            have h1 : ¬ (7#64 : BitVec 64).toInt < st.dcount.toInt := by
              intro hlt; have ht := BitVec.slt_iff_toInt_lt.mpr hlt; rw [hGt7] at ht; cases ht
            have h7 : (7#64 : BitVec 64).toInt = 7 := rfl; omega
          simp only [hLe7, ↓reduceIte]
          sym_steps 3
          sym_bind_regs rbR
          exact Reaches.mono_pre (by sep_perm)
            (hReadNext
              { st with mant := (st.mant <<< 4) + asciiHexVal st.c,
                        dcount := st.dcount + 1#64, gotdig := true, c := bNext, consumed := st.consumed + 1 }
              rbR rfl rfl (fun _ h => nomatch h) hCNe0 hDNextLt (fun h => absurd h hDNextNe0)
              rfl rfl rfl hx20H hx21H hx22H rfl hx25H
              (by dsimp only [rbR]; rw [truncate32_zext64_hp, hx26H, BitVec.add_comm])
              hx27H rfl
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsH.d8_eq, d9_eq := hcsH.d9_eq, d10_eq := hcsH.d10_eq, d11_eq := hcsH.d11_eq,
                d12_eq := hcsH.d12_eq, d13_eq := hcsH.d13_eq, d14_eq := hcsH.d14_eq, d15_eq := hcsH.d15_eq })
    -- Dispatch at `+0574`:
    unfold hexParseRodataPts
    sym_steps 2
    sym_branch hDec
    · have hIsDec : (BitVec.zeroExtend 32 st.c - 0x30#32).ule 9#32 = true := by
        rw [← hx1L]; exact BitVec.ule_iff_le.mpr (by simpa [BitVec.truncate] using hDec)
      sym_bind_regs rbH
      exact Reaches.mono_pre (by sep_perm)
        (hHexBody rbH (hex_isAscii_of_dec st.c hIsDec) rfl hx1L hx3L rfl hx20L hx21L hx22L
          (by dsimp only [rbH]; rw [truncate32_zext64_hp, hx1L]; rfl) rfl hx25L hx26L hx27L rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
            d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
    · have hNotDec : (BitVec.zeroExtend 32 st.c - 0x30#32).ule 9#32 = false := by
        rw [← hx1L]; exact Bool.eq_false_iff.mpr fun h => by
          have hle := BitVec.ule_iff_le.mp h
          have hgt : 9#32 < BitVec.truncate 32 rbL.x1 - 0x30#32 := by simpa [BitVec.truncate] using hDec
          exact BitVec.not_lt.mpr hle hgt
      sym_steps 3
      sym_branch hAlp
      · have hIsAlp : ((BitVec.zeroExtend 32 st.c ||| 0x20#32) - 0x61#32).ule 5#32 = true := by
          have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rbL.x1) ||| 0x2000000020#64) =
              BitVec.zeroExtend 32 st.c ||| 0x20#32 := by
            rw [hx1L, trunc32_or_imm20_hp, byte_or20_zext32_hp]
          rw [← h1]; exact BitVec.ule_iff_le.mpr (by simpa [BitVec.truncate] using hAlp)
        sym_bind_regs rbH
        exact Reaches.mono_pre (by sep_perm)
          (hHexBody rbH (hex_isAscii_of_alpha st.c hIsAlp) rfl hx1L hx3L rfl hx20L hx21L hx22L
            (by dsimp only [rbH]; rw [truncate32_zext64_hp, hx1L]; rfl) rfl hx25L hx26L hx27L rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
              d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
      · have hNotAlp : ((BitVec.zeroExtend 32 st.c ||| 0x20#32) - 0x61#32).ule 5#32 = false := by
          have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rbL.x1) ||| 0x2000000020#64) =
              BitVec.zeroExtend 32 st.c ||| 0x20#32 := by
            rw [hx1L, trunc32_or_imm20_hp, byte_or20_zext32_hp]
          rw [← h1]; exact Bool.eq_false_iff.mpr fun h => by
            have hle := BitVec.ule_iff_le.mp h
            have hgt : 5#32 < BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rbL.x1) ||| 0x2000000020#64) - 0x61#32 := by
              simpa [BitVec.truncate] using hAlp
            exact BitVec.not_lt.mpr hle hgt
        have hNotHex : isAsciiHexByte st.c = false := hex_not_isAscii_of_neither st.c hNotDec hNotAlp
        sym_steps 1
        sym_branch hNotDot
        · have hCNeDot : st.c ≠ 0x2e#8 := by
            intro heq; rw [hx1L, heq] at hNotDot; exact absurd hNotDot (by decide)
          simp only [hCNeDot, hNotHex, Bool.false_eq_true, ↓reduceIte]
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
            (bs := leBytes128 st.scale) (len := 16) (by simp))
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x04#64)
            (bs := leBytes32 (if st.inexact then 1#32 else 0#32)) (len := 4) (by simp [leBytes32]))
          dsimp only [hexPostFromDigits]
          sym_branch hGot0
          · have hGdF : st.gotdig = false := by
              cases hgd : st.gotdig with
              | false => rfl
              | true => rw [hx3L, hgd] at hGot0; exact absurd hGot0 (by decide)
            simp only [hGdF, Bool.not_false, ↓reduceIte]
            sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
              (bs := leBytes128 st.frac) (len := 16) (by simp))
            sym_bind_regs rbErr
            exact Reaches.mono_pre (by unfold hexParseRodataPts; rw [← hJoin80, ← hJoin48]; sep_perm)
              (hex_gotdig_zero_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim
                bs sign pok oldErrno hshlim rb0 rbErr hsp0 hsp_le cap hCap PSh QSh P hShlim
                baseCons st.consumed st.gotrad (by split <;> omega) false (fun h => nomatch h)
                rfl rfl hx20L hx25L hx27L
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                  d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
          · have hGdT : st.gotdig = true := by
              cases hgd : st.gotdig with
              | true => rfl
              | false => rw [hx3L, hgd] at hGot0; exact absurd hGot0 (by decide)
            simp only [hGdT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hZeroP : (st.c ||| 0x20#8) = 0x70#8 → 0#8 ∈ bs.drop (baseCons + st.consumed) := by
              intro hp; apply hZero; intro h0; rw [h0] at hp; exact absurd hp (by decide)
            sym_steps 3
            have hRp1 : (if (BitVec.truncate 32 rbL.x25 != BitVec.truncate 32 0#64) = true then st.rp else st.dcount) =
                (if st.gotrad then st.rp else st.dcount) := by
              rw [hx25L]; cases st.gotrad <;> rfl
            sym_branch hGt7
            · have hGt : 7 < st.dcount.toInt := by
                have h1 := BitVec.slt_iff_toInt_lt.mp hGt7
                have h7 : (7#64 : BitVec 64).toInt = 7 := rfl; omega
              simp only [show ¬ (st.dcount.toInt ≤ 7) by omega, ↓reduceIte]
              sym_bind_regs rbP
              rw [hPc6b4]
              dsimp only [hexPostFromShifted]
              exact Reaches.mono_pre (by rw [← hJoin48]; sep_frame)
                (floatscan_hex_post_6b4_ok onExit pl hPlHex C f rpos shend shlim tp dqBuf dqShend dqShlim bs
                  bits emin sign pok oldErrno hEmin hshlim hbd hNoShend rb0 rbP hsp0 hsp_le cap hCap
                  PSh QSh P hShlim baseCons st.consumed (by omega) hConsLe st.c hZeroP
                  (if st.gotrad then st.rp else st.dcount) st.mant st.frac false (fun h => nomatch h)
                  rfl (fun _ => by dsimp only [rbP]; rw [truncate32_zext64_hp, hx1L, trunc32_or_imm20_hp])
                  rfl hx20L hx21L hx22L (by dsimp only [rbP]; exact hRp1) hx26L hx27L
                  { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                    x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                    x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                    d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
            · have hLe7 : st.dcount.toInt ≤ 7 := by
                have h1 : ¬ (7#64 : BitVec 64).toInt < st.dcount.toInt := by
                  intro hlt; have ht := BitVec.slt_iff_toInt_lt.mpr hlt; rw [hGt7] at ht; cases ht
                have h7 : (7#64 : BitVec 64).toInt = 7 := rfl; omega
              simp only [hLe7, ↓reduceIte]
              sym_steps 2
              sym_branch hEq7
              · have hD7 : st.dcount = 7#64 := by simpa using hEq7
                have hShift4 : st.mant <<< (4 * (8 - st.dcount.toNat)) = st.mant <<< 4 := by rw [hD7]; rfl
                sym_bind_regs rbP
                rw [hPc6b4]
                dsimp only [hexPostFromShifted]
                exact Reaches.mono_pre (by rw [← hJoin48]; sep_frame)
                  (floatscan_hex_post_6b4_ok onExit pl hPlHex C f rpos shend shlim tp dqBuf dqShend dqShlim bs
                    bits emin sign pok oldErrno hEmin hshlim hbd hNoShend rb0 rbP hsp0 hsp_le cap hCap
                    PSh QSh P hShlim baseCons st.consumed (by omega) hConsLe st.c hZeroP
                    (if st.gotrad then st.rp else st.dcount)
                    (st.mant <<< (4 * (8 - st.dcount.toNat))) st.frac false (fun h => nomatch h)
                    rfl (fun _ => by dsimp only [rbP]; rw [truncate32_zext64_hp, hx1L, trunc32_or_imm20_hp])
                    rfl hx20L hx21L hx22L (by dsimp only [rbP]; exact hRp1)
                    (by dsimp only [rbP]; simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26L, hShift4]; exact ubfm_lsl4_hp st.mant)
                    hx27L
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                      d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
              · have hDNe7 : st.dcount ≠ 7#64 := by simpa using hEq7
                have hDLe6 : st.dcount.toNat ≤ 6 := by
                  have hne : st.dcount.toNat ≠ 7 := fun h => hDNe7 (BitVec.eq_of_toNat_eq (by simpa using h))
                  omega
                sym_bind_regs rbS
                exact Reaches.mono_pre (by unfold hexParseRodataPts; rw [← hJoin48]; sep_perm)
                  (hex_shift_664_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs
                    bits emin sign pok oldErrno hEmin hshlim hbd hNoShend rb0 rbS hsp0 hsp_le cap hCap
                    PSh QSh P hShlim baseCons st.consumed (by omega) hConsLe st.c hZeroP
                    (if st.gotrad then st.rp else st.dcount) st.dcount st.mant st.frac hDLe6 hD0
                    rfl (by dsimp only [rbS]; rw [truncate32_zext64_hp, hx1L, trunc32_or_imm20_hp])
                    rfl hx20L hx21L hx22L (by dsimp only [rbS]; exact hRp1)
                    (by dsimp only [rbS]; simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26L]; exact ubfm_lsl4_hp st.mant)
                    hx27L rfl
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                      d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
        · -- `st.c = 0x2e#8` (`+0598`)
          have hCEqDot : st.c = 0x2e#8 := by
            have h1 : BitVec.zeroExtend 32 st.c = BitVec.zeroExtend 32 0x2e#8 := by
              rw [← hx1L]; simpa using hNotDot
            exact (byte_zext32_eq_iff_hp _ _).mp h1
          simp only [hCEqDot, ↓reduceIte]
          sym_branch hGrNz
          · -- Second dot (`gotrad = true`, `+09bc`)
            have hGrT : st.gotrad = true := by
              cases hgr : st.gotrad with
              | true => rfl
              | false => rw [hx25L, hgr] at hGrNz; exact absurd hGrNz (by decide)
            simp only [hGrT, ↓reduceIte]
            sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
              (bs := leBytes128 st.scale) (len := 16) (by simp))
            sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x04#64)
              (bs := leBytes32 (if st.inexact then 1#32 else 0#32)) (len := 4) (by simp [leBytes32]))
            dsimp only [hexPostFromDigits]
            sym_branch hGot0
            · have hGdF : st.gotdig = false := by
                cases hgd : st.gotdig with
                | false => rfl
                | true => rw [hx3L, hgd] at hGot0; exact absurd hGot0 (by decide)
              simp only [hGrT, hGdF, Bool.not_false, ↓reduceIte]
              sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
                (bs := leBytes128 st.frac) (len := 16) (by simp))
              sym_bind_regs rbErr
              exact Reaches.mono_pre (by unfold hexParseRodataPts; rw [← hJoin80, ← hJoin48]; sep_perm)
                (hex_gotdig_zero_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim
                  bs sign pok oldErrno hshlim rb0 rbErr hsp0 hsp_le cap hCap PSh QSh P hShlim
                  baseCons st.consumed true (by simp; exact Nat.le_trans (by omega) (hConsGr hGrT hGdF))
                  true (fun _ => rfl) rfl rfl hx20L (by rw [hx25L, hGrT]) hx27L
                  { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                    x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                    x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                    d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
            · have hGdT : st.gotdig = true := by
                cases hgd : st.gotdig with
                | true => rfl
                | false => rw [hx3L, hgd] at hGot0; exact absurd hGot0 (by decide)
              simp only [hGrT, hGdT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              sym_steps 1
              sym_branch hGt7
              · have hGt : 7 < st.dcount.toInt := by
                  have h1 := BitVec.slt_iff_toInt_lt.mp hGt7
                  have h7 : (7#64 : BitVec 64).toInt = 7 := rfl; omega
                simp only [show ¬ (st.dcount.toInt ≤ 7) by omega, ↓reduceIte]
                sym_bind_regs rbP
                rw [hPc6bc]
                dsimp only [hexPostFromShifted]
                exact Reaches.mono_pre (by rw [← hJoin48]; sep_frame)
                  (floatscan_hex_post_6b4_ok onExit pl hPlHex C f rpos shend shlim tp dqBuf dqShend dqShlim bs
                    bits emin sign pok oldErrno hEmin hshlim hbd hNoShend rb0 rbP hsp0 hsp_le cap hCap
                    PSh QSh P hShlim baseCons st.consumed (by omega) hConsLe st.c
                    (by rw [hCEqDot]; intro h; exact absurd h (by decide))
                    st.rp st.mant st.frac true (by rw [hCEqDot]; intro _; decide)
                    rfl (fun h => nomatch h) rfl hx20L hx21L hx22L rfl hx26L hx27L
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                      d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
              · have hLe7 : st.dcount.toInt ≤ 7 := by
                  have h1 : ¬ (7#64 : BitVec 64).toInt < st.dcount.toInt := by
                    intro hlt; have ht := BitVec.slt_iff_toInt_lt.mpr hlt; rw [hGt7] at ht; cases ht
                  have h7 : (7#64 : BitVec 64).toInt = 7 := rfl; omega
                simp only [hLe7, ↓reduceIte]
                sym_steps 3
                sym_branch hNe7
                · have hDNe7 : st.dcount ≠ 7#64 := by simpa using hNe7
                  have hDLe6 : st.dcount.toNat ≤ 6 := by
                    have hne : st.dcount.toNat ≠ 7 := fun h => hDNe7 (BitVec.eq_of_toNat_eq (by simpa using h))
                    omega
                  sym_bind_regs rbS
                  exact Reaches.mono_pre (by unfold hexParseRodataPts; rw [← hJoin48]; sep_perm)
                    (hex_shift_664_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs
                      bits emin sign pok oldErrno hEmin hshlim hbd hNoShend rb0 rbS hsp0 hsp_le cap hCap
                      PSh QSh P hShlim baseCons st.consumed (by omega) hConsLe st.c
                      (by rw [hCEqDot]; intro h; exact absurd h (by decide))
                      st.rp st.dcount st.mant st.frac hDLe6 hD0
                      rfl (by dsimp only [rbS]; rw [hCEqDot]; decide)
                      rfl hx20L hx21L hx22L rfl
                      (by dsimp only [rbS]; simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26L]; exact ubfm_lsl4_hp st.mant)
                      hx27L rfl
                      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                        d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                        d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
                · have hD7 : st.dcount = 7#64 := by simpa using hNe7
                  have hShift4 : st.mant <<< (4 * (8 - st.dcount.toNat)) = st.mant <<< 4 := by rw [hD7]; rfl
                  sym_steps 1
                  sym_bind_regs rbP
                  rw [hPc6bc]
                  dsimp only [hexPostFromShifted]
                  exact Reaches.mono_pre (by rw [← hJoin48]; sep_frame)
                    (floatscan_hex_post_6b4_ok onExit pl hPlHex C f rpos shend shlim tp dqBuf dqShend dqShlim bs
                      bits emin sign pok oldErrno hEmin hshlim hbd hNoShend rb0 rbP hsp0 hsp_le cap hCap
                      PSh QSh P hShlim baseCons st.consumed (by omega) hConsLe st.c
                      (by rw [hCEqDot]; intro h; exact absurd h (by decide))
                      st.rp (st.mant <<< (4 * (8 - st.dcount.toNat))) st.frac true
                      (by rw [hCEqDot]; intro _; decide)
                      rfl (fun h => nomatch h) rfl hx20L hx21L hx22L rfl
                      (by dsimp only [rbP]; simp only [ubfm_beq_self_hp, decide_true, Bool.and_self, ↓reduceIte, hx26L, hShift4]; exact ubfm_lsl4_hp st.mant)
                      hx27L
                      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                        d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                        d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
          · -- First dot (`gotrad = false`, `+059c..+05a4` -> `+0558`)
            have hGrF : st.gotrad = false := by
              cases hgr : st.gotrad with
              | false => rfl
              | true => rw [hx25L, hgr] at hGrNz; exact absurd hGrNz (by decide)
            simp only [hGrF, Bool.false_eq_true, ↓reduceIte]
            sym_steps 3
            sym_bind_regs rbR
            exact Reaches.mono_pre (by sep_perm)
              (hReadNext
                { st with rp := st.dcount, gotrad := true, c := bNext, consumed := st.consumed + 1 }
                rbR rfl rfl (by intro _ _; dsimp only; omega) (by rw [hCEqDot]; decide) (by dsimp only; omega) hD0
                rfl hx3L rfl hx20L hx21L hx22L rfl rfl hx26L hx27L rfl
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                  d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })

/-! ## 5. Leading Zero Loops (`+0450`, `+04fc`) & Public Entry (`+0404`) -/

private theorem hex_init_488_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : FloatscanHexParsePlacement pl)
    (C : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (bits emin sign pok : BitVec 32) (oldErrno : BitVec 32)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hLen : bs.length < 2 ^ 62)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (rb0 rbI : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (hCap : hexCalleeStk addStk subStk mulStk shStk ≤ cap)
    (PSh QSh P : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh })
    (baseCons cons0 : Nat) (c2 : BitVec 8) (rp0 : BitVec 64) (gd2 gr2 : Bool)
    (hConsGe3 : 3 ≤ cons0)
    (hConsGr : gr2 = true → gd2 = false → 4 ≤ cons0)
    (hConsLe : baseCons + cons0 ≤ bs.length)
    (hZero : c2 ≠ 0#8 → 0#8 ∈ bs.drop (baseCons + cons0))
    (hsp : rbI.sp = rb0.sp - 0xb0#64)
    (hx1 : BitVec.truncate 32 rbI.x1 = BitVec.zeroExtend 32 c2)
    (hx3 : BitVec.truncate 32 rbI.x3 = if gd2 then 1#32 else 0#32)
    (hx19 : rbI.x19 = f)
    (hx20 : BitVec.truncate 32 rbI.x20 = pok)
    (hx21 : BitVec.truncate 32 rbI.x21 = bits)
    (hx22 : BitVec.truncate 32 rbI.x22 = emin)
    (hx24 : rbI.x24 = rp0)
    (hx25 : BitVec.truncate 32 rbI.x25 = if gr2 then 1#32 else 0#32)
    (hx27 : BitVec.truncate 32 rbI.x27 = sign)
    (hcs : CalleeSavedPreserved rb0 { rbI with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp }) :
    let st0 : HexParseState :=
      { mant := 0#32, frac := 0#128, scale := f128One, dcount := 0#64, rp := rp0,
        gotrad := gr2, gotdig := gd2, inexact := false, c := c2, consumed := cons0 }
    let stF := floatscanHexDigits ops st0 (bs.drop (baseCons + cons0))
    let res : FloatscanResult := hexPostFromDigits ops bs bits emin sign pok baseCons stF
    Reaches onExit (pl.atomAddr floatscanAtom.id + 0x488#64)
      (floatscanHexCodeCtx pl ∗ hexParseRodataPts pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbI ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 80 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + cons0))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
          hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res PSh QSh P := by
  have hrbI : rbI = { rbI with sp := rb0.sp - 0xb0#64 } := by
    cases rbI; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hsp
  sep_apply (Entails.of_eq (congrArg regsOwn hrbI))
  stack_frame split (rb0.sp - 0x50#64) [16, 16, 16, 28, 4]
  unfold hexParseRodataPts
  sym_steps 8
  sym_bind_regs rbL
  exact Reaches.mono_pre
    (by
      unfold hexParseRodataPts
      rw [leBytes64_zero_pair_hp,
        show rb0.sp - 0x50#64 + 16#64 = rb0.sp - 0x40#64 by bv_omega,
        show rb0.sp - 0x50#64 + 32#64 = rb0.sp - 0x30#64 by bv_omega,
        show rb0.sp - 0x50#64 + 48#64 = rb0.sp - 0x20#64 by bv_omega,
        show rb0.sp - 0x50#64 + 76#64 = rb0.sp - 0x04#64 by bv_omega,
        show BitVec.truncate 32 0#64 = 0#32 from rfl]
      sep_perm)
    (hex_digits_574_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs
      bits emin sign pok oldErrno hEmin hshlim hbd hLen hNoShend rb0 hsp0 hsp_le cap hCap
      PSh QSh P hShlim baseCons (bs.length - (baseCons + cons0))
      { mant := 0#32, frac := 0#128, scale := f128One, dcount := 0#64, rp := rp0,
        gotrad := gr2, gotdig := gd2, inexact := false, c := c2, consumed := cons0 }
      rfl hConsGe3 hConsGr hConsLe hZero (by simp) (fun _ => rfl)
      rbL rfl hx1 hx3 hx19 hx20 hx21 hx22 hx24 hx25 rfl hx27 rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq })

private theorem floatscanHexPure_eq_hexPostFromDigits (ops : F128Ops) (bs : List (BitVec 8))
    (bits emin sign pok : BitVec 32) (baseCons : Nat) (hLt0 : baseCons + 2 < bs.length) :
    floatscanHexPure ops ((bs[baseCons + 2]'hLt0) :: bs.drop (baseCons + 3)) bits emin sign pok =
    hexPostFromDigits ops bs bits emin sign pok baseCons
      (let (c1, n1, gd1) := decfloatSkipZeros (bs[baseCons + 2]'hLt0) false (bs.drop (baseCons + 3))
       let bs1 := (bs.drop (baseCons + 3)).drop n1
       let (c2, n2, rp0, gd2, gr2) :=
         if c1 = 0x2e#8 then
           match bs1 with
           | [] => (c1, 0, 0#64, gd1, true)
           | b :: rest =>
             let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
             (c', m + 1, rp', gd', true)
         else (c1, 0, 0#64, gd1, false)
       let bs2 := bs1.drop n2
       floatscanHexDigits ops
         { mant := 0#32, frac := 0#128, scale := f128One, dcount := 0#64, rp := rp0,
           gotrad := gr2, gotdig := gd2, inexact := false, c := c2, consumed := 3 + n1 + n2 }
         bs2) := by
  have hGe3_digits : ∀ (s : HexParseState) (l : List (BitVec 8)),
      3 ≤ s.consumed → 3 ≤ (floatscanHexDigits ops s l).consumed := by
    intro s l; induction l generalizing s with
    | nil => intro h; exact h
    | cons b rest ih =>
      intro h; dsimp only [floatscanHexDigits]
      split
      · split
        · exact h
        · exact ih _ (by simp; omega)
      · split
        · exact ih _ (by simp; omega)
        · exact h
  have hConsDrop : ∀ (k : Nat), 3 ≤ k →
      ((bs[baseCons + 2]'hLt0) :: bs.drop (baseCons + 3)).drop (k - 2) = bs.drop (baseCons + k) := by
    intro k hk
    have hk1 : k - 2 = (k - 3) + 1 := by omega
    rw [hk1, List.drop_succ_cons, List.drop_drop]; congr 1; omega
  have hDropEq : ∀ (stF : HexParseState), 3 ≤ stF.consumed →
      (if !stF.gotdig then
        let consErr :=
          if pok ≠ 0#32 then
            if stF.gotrad then stF.consumed - 3 else stF.consumed - 2
          else stF.consumed - 1
        { retVal := f128SignMulF64 sign 0#64, consumed := consErr,
          errnoOpt := none, didResetShlim := pok = 0#32 }
      else
        let rp1 := if stF.gotrad then stF.rp else stF.dcount
        let mantSh :=
          if stF.dcount.toInt ≤ 7 then stF.mant <<< (4 * (8 - stF.dcount.toNat))
          else stF.mant
        let bsAfter := ((bs[baseCons + 2]'hLt0) :: bs.drop (baseCons + 3)).drop (stF.consumed - 2)
        let (expVal, consAfter, abortShlim) :=
          if (stF.c ||| 0x20#8) = 0x70#8 then
            let (e, ec) := scanexpPure bsAfter pok
            if e = 0x8000000000000000#64 then
              if pok ≠ 0#32 then (0#64, stF.consumed + ec - 1, false)
              else (0#64, stF.consumed + ec, true)
            else (e, stF.consumed + ec, false)
          else (0#64, stF.consumed - 1, false)
        if abortShlim then
          { retVal := 0#128, consumed := consAfter, errnoOpt := none, didResetShlim := true }
        else if mantSh = 0#32 then
          { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
            errnoOpt := none, didResetShlim := false }
        else
          let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
          if (-emin.toInt) < e2Init.toInt then
            let sF := f128OfInt32 sign
            { retVal := ops.mulFn (ops.mulFn sF f128LdblMax) f128LdblMax,
              consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
          else if e2Init.toInt < emin.toInt - 226 then
            let sF := f128OfInt32 sign
            { retVal := ops.mulFn (ops.mulFn sF f128LdblMin) f128LdblMin,
              consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
          else
            let (mantN, fracN, e2N) := floatscanHexNorm ops mantSh stF.frac e2Init 32
            let bitsSub := e2N.toInt + 32 - emin.toInt
            let bits' : BitVec 32 :=
              if bits.toInt ≤ bitsSub then bits
              else if bitsSub < 0 then 0#32
              else BitVec.ofInt 32 bitsSub
            let roundTerm :=
              if 112 < bits'.toInt then 0#128
              else
                let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (144#32 - bits'))
                f128Copysign r1 (f128OfInt32 sign)
            let (mantR, fracR) :=
              if bits'.toInt ≤ 31 ∧ f128CmpLe fracN 0#128 ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
                (mantN + 1#32, 0#128)
              else (mantN, fracN)
            let signF := f128OfInt32 sign
            let yFrac := ops.mulFn signF fracR
            let yMant := ops.mulFn (f128OfUInt32 mantR) signF
            let yFinal := ops.subFn (ops.addFn (ops.addFn yMant roundTerm) yFrac) roundTerm
            let isErr := f128CmpLe yFinal 0#128 = 0#32
            { retVal := scalbnlModel ops.mulFn yFinal (BitVec.truncate 32 e2N),
              consumed := consAfter,
              errnoOpt := if isErr then some 34#32 else none,
              didResetShlim := false }) =
      hexPostFromDigits ops bs bits emin sign pok baseCons stF := by
    intro stF h3
    unfold hexPostFromDigits hexPostFromShifted
    rw [hConsDrop stF.consumed h3]
  unfold floatscanHexPure
  dsimp only
  apply hDropEq
  rcases decfloatSkipZeros (bs[baseCons + 2]'hLt0) false (bs.drop (baseCons + 3)) with ⟨c1, n1, gd1⟩
  dsimp only
  by_cases hc1 : c1 = 0x2e#8
  · simp only [hc1, ↓reduceIte]
    cases (bs.drop (baseCons + 3)).drop n1 with
    | nil => exact hGe3_digits _ _ (by simp)
    | cons b rest =>
      rcases decfloatSkipFracZeros b 0#64 gd1 rest with ⟨c', m, rp', gd'⟩
      exact hGe3_digits _ _ (by simp; omega)
  · simp only [hc1, ↓reduceIte]
    exact hGe3_digits _ _ (by simp)

/-- Public entry at `+0404` for `Floatscan.lean`: executes the complete inlined `hexfloat` branch
matching `floatscanHexPure`. -/
public theorem floatscan_hex_404_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : FloatscanHexParsePlacement pl)
    (C : FloatscanHexCallees onExit pl ops addStk subStk mulStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (bits emin sign pok : BitVec 32) (oldErrno : BitVec 32)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hLen : bs.length < 2 ^ 62)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (rb0 rbE : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (hCap : hexCalleeStk addStk subStk mulStk shStk ≤ cap)
    (PSh QSh P : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh })
    (baseCons : Nat) (hZeroAfter0x : 0#8 ∈ bs.drop (baseCons + 2))
    (hsp : rbE.sp = rb0.sp - 0xb0#64)
    (hx19 : rbE.x19 = f)
    (hx20 : BitVec.truncate 32 rbE.x20 = pok)
    (hx21 : BitVec.truncate 32 rbE.x21 = bits)
    (hx22 : BitVec.truncate 32 rbE.x22 = emin)
    (hx27 : BitVec.truncate 32 rbE.x27 = sign)
    (hcs : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp }) :
    let res := floatscanHexPure ops (bs.drop (baseCons + 2)) bits emin sign pok
    Reaches onExit (pl.symAddr "__floatscan" + 0x404#64)
      (floatscanHexParseCodeCtx pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsToUninit (rb0.sp - 0x80#64) 32 ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 80 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + 2))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
          hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res PSh QSh P := by
  rw [hPl.2.1]
  sep_apply (hexParseCodeCtx_entails_pts pl)
  have hLt0 : baseCons + 2 < bs.length := mem_zero_drop_lt_hp bs (baseCons + 2) hZeroAfter0x
  have hDrop0 : bs.drop (baseCons + 2) = (bs[baseCons + 2]'hLt0) :: bs.drop (baseCons + 3) :=
    List.drop_eq_getElem_cons hLt0
  rw [hDrop0]
  -- Helper: fractional leading-zero loop at `+04fc`
  have hFracLoop : ∀ (rem : Nat) (consCur : Nat) (c : BitVec 8) (rpCur : BitVec 64) (gdCur : Bool),
      bs.length - (baseCons + consCur) = rem →
      4 ≤ consCur → baseCons + consCur ≤ bs.length →
      (c ≠ 0#8 → 0#8 ∈ bs.drop (baseCons + consCur)) →
      ∀ (rbF : MachineRegs),
        rbF.sp = rb0.sp - 0xb0#64 →
        BitVec.truncate 32 rbF.x1 = BitVec.zeroExtend 32 c →
        BitVec.truncate 32 rbF.x3 = (if gdCur then 1#32 else 0#32) →
        rbF.x19 = f →
        BitVec.truncate 32 rbF.x20 = pok →
        BitVec.truncate 32 rbF.x21 = bits →
        BitVec.truncate 32 rbF.x22 = emin →
        rbF.x24 = rpCur →
        BitVec.truncate 32 rbF.x27 = sign →
        CalleeSavedPreserved rb0 { rbF with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        let (c2, m, rp0, gd2) := decfloatSkipFracZeros c rpCur gdCur (bs.drop (baseCons + consCur))
        let st0 : HexParseState :=
          { mant := 0#32, frac := 0#128, scale := f128One, dcount := 0#64, rp := rp0,
            gotrad := true, gotdig := gd2, inexact := false, c := c2, consumed := consCur + m }
        let stF := floatscanHexDigits ops st0 (bs.drop (baseCons + (consCur + m)))
        let res : FloatscanResult := hexPostFromDigits ops bs bits emin sign pok baseCons stF
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x4fc#64)
          (floatscanHexCodeCtx pl ∗ hexParseRodataPts pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbF ∗
            StackBelow (rb0.sp - 0xb0#64) cap ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + consCur))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
              hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res PSh QSh P := by
    intro rem
    induction rem with
    | zero =>
      intro consCur c rpCur gdCur hRem hGe4 hLe hZ rbF hspF hx1F hx3F hx19F hx20F hx21F hx22F hx24F hx27F hcsF
      have hNil : bs.drop (baseCons + consCur) = [] := List.drop_eq_nil_of_le (by omega)
      have hC0 : c = 0#8 := Classical.byContradiction fun hne => by have := hZ hne; rw [hNil] at this; cases this
      rw [hNil]; dsimp only [decfloatSkipFracZeros]
      have hrbF : rbF = { rbF with x19 := f, sp := rb0.sp - 0xb0#64 } := by
        cases rbF; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19F, hspF⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbF))
      unfold hexParseRodataPts
      sym_steps 1
      sym_branch hNe30
      · sym_steps 2
        sym_bind_regs rbI
        exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
          (hex_init_488_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs
            bits emin sign pok oldErrno hEmin hshlim hbd hLen hNoShend rb0 rbI hsp0 hsp_le cap hCap
            PSh QSh P hShlim baseCons consCur c rpCur gdCur true (by omega) (fun _ _ => hGe4) hLe hZ
            rfl hx1F hx3F rfl hx20F hx21F hx22F hx24F rfl hx27F
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsF.d8_eq, d9_eq := hcsF.d9_eq, d10_eq := hcsF.d10_eq, d11_eq := hcsF.d11_eq,
              d12_eq := hcsF.d12_eq, d13_eq := hcsF.d13_eq, d14_eq := hcsF.d14_eq, d15_eq := hcsF.d15_eq })
      · exfalso; rw [hx1F, hC0] at hNe30; exact absurd hNe30 (by decide)
    | succ rem ih =>
      intro consCur c rpCur gdCur hRem hGe4 hLe hZ rbF hspF hx1F hx3F hx19F hx20F hx21F hx22F hx24F hx27F hcsF
      have hLt : baseCons + consCur < bs.length := by omega
      have hCons : bs.drop (baseCons + consCur) = (bs[baseCons + consCur]'hLt) :: bs.drop (baseCons + consCur + 1) :=
        List.drop_eq_getElem_cons hLt
      rw [hCons]; dsimp only [decfloatSkipFracZeros]
      have hrbF : rbF = { rbF with x19 := f, x24 := rpCur, sp := rb0.sp - 0xb0#64 } := by
        cases rbF; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19F, hx24F, hspF⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbF))
      unfold hexParseRodataPts
      sym_steps 1
      sym_branch hNe30
      · have hCNe30 : c ≠ 0x30#8 := by intro heq; rw [hx1F, heq] at hNe30; exact absurd hNe30 (by decide)
        simp only [hCNe30, ↓reduceIte]
        sym_steps 2
        sym_bind_regs rbI
        exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
          (hex_init_488_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs
            bits emin sign pok oldErrno hEmin hshlim hbd hLen hNoShend rb0 rbI hsp0 hsp_le cap hCap
            PSh QSh P hShlim baseCons consCur c rpCur gdCur true (by omega) (fun _ _ => hGe4) hLe hZ
            rfl hx1F hx3F rfl hx20F hx21F hx22F rfl rfl hx27F
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsF.d8_eq, d9_eq := hcsF.d9_eq, d10_eq := hcsF.d10_eq, d11_eq := hcsF.d11_eq,
              d12_eq := hcsF.d12_eq, d13_eq := hcsF.d13_eq, d14_eq := hcsF.d14_eq, d15_eq := hcsF.d15_eq })
      · have hCEq30 : c = 0x30#8 := by
          have h1 : BitVec.zeroExtend 32 c = BitVec.zeroExtend 32 0x30#8 := by rw [← hx1F]; simpa using hNe30
          exact (byte_zext32_eq_iff_hp _ _).mp h1
        simp only [hCEq30, ↓reduceIte]
        sym_steps 4
        sym_branch hEqShend
        · exfalso; exact hNoShend (baseCons + consCur) hLt (by simpa using hEqShend)
        · sep_apply (ptsTo_focus_byte_hp rpos dqBuf bs (baseCons + consCur) hLt hbd)
          sym_open_inv as ⟨Rbuf, hRestoreBuf⟩
          sym_steps 5
          sep_apply hRestoreBuf
          rw [Nat.add_assoc]
          have hZ' : (bs[baseCons + consCur]'hLt) ≠ 0#8 → 0#8 ∈ bs.drop (baseCons + (consCur + 1)) := by
            intro hne; rw [← Nat.add_assoc]
            exact mem_zero_drop_succ_hp hLt (hZ (by rw [hCEq30]; decide)) hne
          sym_bind_regs rbF'
          have hIh := ih (consCur + 1) (bs[baseCons + consCur]'hLt) (rpCur - 1#64) true
            (by omega) (by omega) (by omega) hZ' rbF' rfl (trunc32_zext64_byte_hp _) rfl rfl hx20F hx21F hx22F rfl hx27F
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsF.d8_eq, d9_eq := hcsF.d9_eq, d10_eq := hcsF.d10_eq, d11_eq := hcsF.d11_eq,
              d12_eq := hcsF.d12_eq, d13_eq := hcsF.d13_eq, d14_eq := hcsF.d14_eq, d15_eq := hcsF.d15_eq }
          rw [← Nat.add_assoc baseCons consCur 1] at hIh
          have hAddComm : ∀ m : Nat, consCur + 1 + m = consCur + (m + 1) := fun m => by omega
          exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
              simp only [hAddComm]; sep_perm)) hIh)
  -- Helper: integer leading-zero loop at `+0450`
  have hIntLoop : ∀ (rem : Nat) (consCur : Nat) (c : BitVec 8) (gdCur : Bool),
      bs.length - (baseCons + consCur) = rem →
      3 ≤ consCur → baseCons + consCur ≤ bs.length →
      (c ≠ 0#8 → 0#8 ∈ bs.drop (baseCons + consCur)) →
      ∀ (rbZ : MachineRegs),
        rbZ.sp = rb0.sp - 0xb0#64 →
        BitVec.truncate 32 rbZ.x1 = BitVec.zeroExtend 32 c →
        BitVec.truncate 32 rbZ.x3 = (if gdCur then 1#32 else 0#32) →
        rbZ.x19 = f →
        BitVec.truncate 32 rbZ.x20 = pok →
        BitVec.truncate 32 rbZ.x21 = bits →
        BitVec.truncate 32 rbZ.x22 = emin →
        BitVec.truncate 32 rbZ.x27 = sign →
        CalleeSavedPreserved rb0 { rbZ with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        let bsRest := bs.drop (baseCons + consCur)
        let (c1, n1, gd1) := decfloatSkipZeros c gdCur bsRest
        let bs1 := bsRest.drop n1
        let (c2, n2, rp0, gd2, gr2) :=
          if c1 = 0x2e#8 then
            match bs1 with
            | [] => (c1, 0, 0#64, gd1, true)
            | b :: rest =>
              let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
              (c', m + 1, rp', gd', true)
          else (c1, 0, 0#64, gd1, false)
        let bs2 := bs1.drop n2
        let st0 : HexParseState :=
          { mant := 0#32, frac := 0#128, scale := f128One, dcount := 0#64, rp := rp0,
            gotrad := gr2, gotdig := gd2, inexact := false, c := c2, consumed := consCur + n1 + n2 }
        let stF := floatscanHexDigits ops st0 bs2
        let res : FloatscanResult := hexPostFromDigits ops bs bits emin sign pok baseCons stF
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x450#64)
          (floatscanHexCodeCtx pl ∗ hexParseRodataPts pl ∗ C.ctx ∗ ctxSh ∗ regsOwn rbZ ∗
            StackBelow (rb0.sp - 0xb0#64) cap ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (baseCons + consCur))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
              hexPostPred f rpos shend shlim tp dqBuf dqShend dqShlim bs oldErrno baseCons res PSh QSh P := by
    intro rem
    induction rem with
    | zero =>
      intro consCur c gdCur hRem hGe3 hLe hZ rbZ hspZ hx1Z hx3Z hx19Z hx20Z hx21Z hx22Z hx27Z hcsZ
      have hNil : bs.drop (baseCons + consCur) = [] := List.drop_eq_nil_of_le (by omega)
      have hC0 : c = 0#8 := Classical.byContradiction fun hne => by have := hZ hne; rw [hNil] at this; cases this
      rw [hNil]; dsimp only [decfloatSkipZeros]
      have hrbZ : rbZ = { rbZ with x19 := f, sp := rb0.sp - 0xb0#64 } := by
        cases rbZ; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19Z, hspZ⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbZ))
      unfold hexParseRodataPts
      sym_steps 1
      sym_branch hNe30
      · sym_steps 1
        sym_branch hEq2e
        · exfalso; rw [hx1Z, hC0] at hEq2e; exact absurd hEq2e (by decide)
        · simp only [hC0, show (0#8 : BitVec 8) ≠ 0x2e#8 by decide, ↓reduceIte, List.drop_zero, Nat.add_zero]
          sym_steps 2
          sym_bind_regs rbI
          have hInit := hex_init_488_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs
            bits emin sign pok oldErrno hEmin hshlim hbd hLen hNoShend rb0 rbI hsp0 hsp_le cap hCap
            PSh QSh P hShlim baseCons consCur 0#8 0#64 gdCur false hGe3 (fun h => nomatch h) hLe
            (fun h => absurd rfl h) rfl (by rw [hx1Z, hC0]) hx3Z rfl hx20Z hx21Z hx22Z rfl rfl hx27Z
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsZ.d8_eq, d9_eq := hcsZ.d9_eq, d10_eq := hcsZ.d10_eq, d11_eq := hcsZ.d11_eq,
              d12_eq := hcsZ.d12_eq, d13_eq := hcsZ.d13_eq, d14_eq := hcsZ.d14_eq, d15_eq := hcsZ.d15_eq }
          rw [hNil] at hInit
          exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm) hInit
      · exfalso; rw [hx1Z, hC0] at hNe30; exact absurd hNe30 (by decide)
    | succ rem ih =>
      intro consCur c gdCur hRem hGe3 hLe hZ rbZ hspZ hx1Z hx3Z hx19Z hx20Z hx21Z hx22Z hx27Z hcsZ
      have hLt : baseCons + consCur < bs.length := by omega
      have hCons : bs.drop (baseCons + consCur) = (bs[baseCons + consCur]'hLt) :: bs.drop (baseCons + consCur + 1) :=
        List.drop_eq_getElem_cons hLt
      have hrbZ : rbZ = { rbZ with x19 := f, sp := rb0.sp - 0xb0#64 } := by
        cases rbZ; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19Z, hspZ⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbZ))
      unfold hexParseRodataPts
      sym_steps 1
      sym_branch hNe30
      · have hCNe30 : c ≠ 0x30#8 := by intro heq; rw [hx1Z, heq] at hNe30; exact absurd hNe30 (by decide)
        rw [hCons]; dsimp only [decfloatSkipZeros]
        simp only [hCNe30, ↓reduceIte, List.drop_zero, Nat.add_zero]
        sym_steps 1
        sym_branch hEq2e
        · have hCEq2e : c = 0x2e#8 := by
            have h1 : BitVec.zeroExtend 32 c = BitVec.zeroExtend 32 0x2e#8 := by rw [← hx1Z]; simpa using hEq2e
            exact (byte_zext32_eq_iff_hp _ _).mp h1
          simp only [hCEq2e, ↓reduceIte]
          sym_steps 3
          sym_branch hEqShend
          · exfalso; exact hNoShend (baseCons + consCur) hLt (by simpa using hEqShend)
          · sep_apply (ptsTo_focus_byte_hp rpos dqBuf bs (baseCons + consCur) hLt hbd)
            sym_open_inv as ⟨Rbuf, hRestoreBuf⟩
            sym_steps 5
            sep_apply hRestoreBuf
            rw [Nat.add_assoc]
            have hZ' : (bs[baseCons + consCur]'hLt) ≠ 0#8 → 0#8 ∈ bs.drop (baseCons + (consCur + 1)) := by
              intro hne; rw [← Nat.add_assoc]
              exact mem_zero_drop_succ_hp hLt (hZ (by rw [hCEq2e]; decide)) hne
            sym_bind_regs rbF
            have hFl := hFracLoop rem (consCur + 1) (bs[baseCons + consCur]'hLt) 0#64 gdCur
              (by omega) (by omega) (by omega) hZ' rbF rfl (trunc32_zext64_byte_hp _) hx3Z rfl hx20Z hx21Z hx22Z rfl hx27Z
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsZ.d8_eq, d9_eq := hcsZ.d9_eq, d10_eq := hcsZ.d10_eq, d11_eq := hcsZ.d11_eq,
                d12_eq := hcsZ.d12_eq, d13_eq := hcsZ.d13_eq, d14_eq := hcsZ.d14_eq, d15_eq := hcsZ.d15_eq }
            have hDropEq : ∀ m : Nat,
                ((bs[baseCons + consCur]'hLt) :: bs.drop (baseCons + (consCur + 1))).drop (m + 1) =
                bs.drop (baseCons + (consCur + 1 + m)) := by
              intro m; simp only [List.drop_succ_cons, List.drop_drop]
              congr 1; omega
            have hAddEq : ∀ m : Nat, consCur + 1 + m = consCur + (m + 1) := fun m => by omega
            exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
              (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
                simp only [hDropEq, hAddEq]; sep_perm)) hFl)
        · have hCNe2e : c ≠ 0x2e#8 := by intro heq; rw [hx1Z, heq] at hEq2e; exact absurd hEq2e (by decide)
          simp only [hCNe2e, ↓reduceIte, List.drop_zero, Nat.add_zero]
          sym_steps 2
          sym_bind_regs rbI
          have hInit := hex_init_488_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs
            bits emin sign pok oldErrno hEmin hshlim hbd hLen hNoShend rb0 rbI hsp0 hsp_le cap hCap
            PSh QSh P hShlim baseCons consCur c 0#64 gdCur false hGe3 (fun h => nomatch h) hLe hZ
            rfl hx1Z hx3Z rfl hx20Z hx21Z hx22Z rfl rfl hx27Z
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsZ.d8_eq, d9_eq := hcsZ.d9_eq, d10_eq := hcsZ.d10_eq, d11_eq := hcsZ.d11_eq,
              d12_eq := hcsZ.d12_eq, d13_eq := hcsZ.d13_eq, d14_eq := hcsZ.d14_eq, d15_eq := hcsZ.d15_eq }
          rw [hCons] at hInit
          exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm) hInit
      · have hCEq30 : c = 0x30#8 := by
          have h1 : BitVec.zeroExtend 32 c = BitVec.zeroExtend 32 0x30#8 := by rw [← hx1Z]; simpa using hNe30
          exact (byte_zext32_eq_iff_hp _ _).mp h1
        rw [hCons]; dsimp only [decfloatSkipZeros]
        simp only [hCEq30, ↓reduceIte]
        sym_steps 4
        sym_branch hEqShend
        · exfalso; exact hNoShend (baseCons + consCur) hLt (by simpa using hEqShend)
        · sep_apply (ptsTo_focus_byte_hp rpos dqBuf bs (baseCons + consCur) hLt hbd)
          sym_open_inv as ⟨Rbuf, hRestoreBuf⟩
          sym_steps 4
          sep_apply hRestoreBuf
          rw [Nat.add_assoc]
          have hZ' : (bs[baseCons + consCur]'hLt) ≠ 0#8 → 0#8 ∈ bs.drop (baseCons + (consCur + 1)) := by
            intro hne; rw [← Nat.add_assoc]
            exact mem_zero_drop_succ_hp hLt (hZ (by rw [hCEq30]; decide)) hne
          sym_bind_regs rbZ'
          have hIh := ih (consCur + 1) (bs[baseCons + consCur]'hLt) true
            (by omega) (by omega) (by omega) hZ' rbZ' rfl (trunc32_zext64_byte_hp _) rfl rfl hx20Z hx21Z hx22Z hx27Z
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsZ.d8_eq, d9_eq := hcsZ.d9_eq, d10_eq := hcsZ.d10_eq, d11_eq := hcsZ.d11_eq,
              d12_eq := hcsZ.d12_eq, d13_eq := hcsZ.d13_eq, d14_eq := hcsZ.d14_eq, d15_eq := hcsZ.d15_eq }
          rcases hSk : decfloatSkipZeros (bs[baseCons + consCur]'hLt) true (bs.drop (baseCons + (consCur + 1))) with ⟨c1, n1, gd1⟩
          dsimp only at hIh
          rw [hSk] at hIh
          have hDrop1 :
              ((bs[baseCons + consCur]'hLt) :: bs.drop (baseCons + (consCur + 1))).drop (n1 + 1) =
              (bs.drop (baseCons + (consCur + 1))).drop n1 := List.drop_succ_cons
          have hAdd1 : ∀ n2 : Nat, consCur + 1 + n1 + n2 = consCur + (n1 + 1) + n2 := fun _ => by omega
          exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
              simp only [hDrop1, hAdd1]; sep_perm)) hIh)
  -- Entry `+0404..+042c`: save `x23..x26`, read first byte after `"0x"`, jump to `+0450`
  have hrbE : rbE =
      { rbE with x19 := f, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, sp := rb0.sp - 0xb0#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]
    exact ⟨hx19, hcs.x23_eq, hcs.x24_eq, hcs.x25_eq, hcs.x26_eq, hsp⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  stack_frame split (rb0.sp - 0x80#64) [16, 16]
  unfold hexParseRodataPts
  sym_steps 5
  sym_branch hEqShend
  · exfalso; exact hNoShend (baseCons + 2) hLt0 (by simpa using hEqShend)
  · sep_apply (ptsTo_focus_byte_hp rpos dqBuf bs (baseCons + 2) hLt0 hbd)
    sym_open_inv as ⟨Rbuf, hRestoreBuf⟩
    sym_steps 5
    sep_apply hRestoreBuf
    have hRpos3 : rpos + BitVec.ofNat 64 (baseCons + 2) + 1#64 = rpos + BitVec.ofNat 64 (baseCons + 3) := by
      rw [rpos_add_one_hp, Nat.add_assoc]
    try rw [hRpos3]
    try rw [Nat.add_assoc]
    have hZ3 : (bs[baseCons + 2]'hLt0) ≠ 0#8 → 0#8 ∈ bs.drop (baseCons + 3) := by
      intro hne; exact mem_zero_drop_succ_hp hLt0 hZeroAfter0x hne
    sym_bind_regs rbZ0
    have hInt := hIntLoop (bs.length - (baseCons + 3)) 3 (bs[baseCons + 2]'hLt0) false
      rfl (by omega) (by omega) hZ3 rbZ0 rfl (trunc32_zext64_byte_hp _) rfl rfl hx20 hx21 hx22 hx27
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
    have hResEq := floatscanHexPure_eq_hexPostFromDigits ops bs bits emin sign pok baseCons hLt0
    rw [hResEq]
    exact Reaches.mono_pre (by unfold hexParseRodataPts; sep_perm) hInt

end VerifiedLibraries.MuslRust
