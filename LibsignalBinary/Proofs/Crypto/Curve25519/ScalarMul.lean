/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase

/-!
# Verification of `<&Scalar as Mul>::mul` & `<Scalar as Mul>::mul` (`ScalarMul`)

Defines `scalarRefMulSym`, `scalarValMulSym`, `ScalarMulPlacement`, `ScalarMulLoadedCtx`,
the AAPCS64 `x8`-sret specification `scalarMulSpec` (`x0 = aPtr`, `x1 = bPtr`, `x8 = sretPtr`,
`stackNeed := 512`, computing `natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL)`),
and `AbiCallOk` contracts for `<&Scalar as Mul>::mul` (`156` instructions: unpack 32-byte scalars
`a, b` as `4 × u64` words into `wideLoW64 _ _ _ _ 0`, call `Scalar52::mul` at `+0x130`, repack
canonical 5×52-bit limbs to 32 bytes via 13-constant AdvSIMD `ushl.2d` + `uzp1` tree) and the
1-instruction tail-jump `<Scalar as Mul>::mul`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches ReachesAt
  SepProp SepPersistent StackBelow emp ptsTo ptsToU64 ptsToU128 ptsToUninit
  ptsTo_uninit_of_full regsOwn sepExists step_atom_tail_jump26_conseq
)
open AtomSep.ObjLink (
  AtomId CodeAtom LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  relocSiteAt step_atom_call26_frameX30
)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val scalar52Bytes length_scalar52Bytes scalar52PtsTo
  ptsTo_scalar52Bytes_eq Scalar52Limbs52 Scalar52Canonical bv64_and_mask52_toNat
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase (
  scalar52MulAtom Scalar52MulPlacement Scalar52MulLoadedCtx
  scalar52MulSpec scalar52MulSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul (scalar52_mul_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  Ro16Ok roData_u128_ent zext128_eq_append dup2d_lane0_append dup2d_lane1_append
  ins2d_1_append zip1_2d_append ext128_8_append
  ushl2d_sym_4_0 ushl2d_sym_0_44 ushl2d_sym_16_8 ushl2d_sym_36_28 ushl2d_sym_20_12
  ushl2d_sym_24_16 ushl2d_sym_8_0 ushl2d_sym_40_32 ushl2d_sym_0_40 ushl2d_sym_32_24
  ushl2d_sym_28_20 ushl2d_sym_12_4 ushl2d_sym_44_36
  scalar52PackedList wide_uzp1_trees_eq_packedList scalar52PackedList_eq_natToLeBytes32
  exists_u64x4_of_len32 len_leBytes64 ptsTo_pair64_split ptsTo_leBytes64_x4
  wideLoW64 wideLoW64_limbs52 leBytesToNat_leBytes64_x4_eq
  hwUnpack32_l0 hwUnpack32_l1 hwUnpack32_l2 hwUnpack32_l3 hwUnpack32_l4
  UpperCS20 apply_chunk close_chunk close_chunk_rb
)
open LibsignalBinary.Generated.Crypto (
  rNvXs5_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvXsv_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  curve25519_dalek_cst16_off0Atom curve25519_dalek_cst16_off10Atom
  curve25519_dalek_cst16_off20Atom curve25519_dalek_cst16_off30Atom
  curve25519_dalek_cst16_off40Atom curve25519_dalek_cst16_off50Atom
  curve25519_dalek_cst16_off60Atom curve25519_dalek_cst16_off70Atom
  curve25519_dalek_cst16_off80Atom curve25519_dalek_cst16_off90Atom
  curve25519_dalek_cst16_offa0Atom curve25519_dalek_cst16_offb0Atom
  curve25519_dalek_cst16_offc0Atom
  cst16_off5f0Atom cst16_off600Atom cst16_off610Atom cst16_off620Atom
  cst16_off630Atom cst16_off640Atom cst16_off650Atom cst16_off660Atom
  cst16_off670Atom cst16_off680Atom cst16_off690Atom cst16_off6a0Atom
  cst16_off6b0Atom
)

/-! ## 1. Symbols, Atoms, `SHF_MERGE` Table, Placement, & Loaded Context -/

/-- Mangled symbol of `<&Scalar as core::ops::arith::Mul>::mul`. -/
@[expose] def scalarRefMulSym : String :=
  "_RNvXs5_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul"

/-- Mangled symbol of `<Scalar as core::ops::arith::Mul>::mul`. -/
@[expose] def scalarValMulSym : String :=
  "_RNvXsv_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul"

abbrev scalarRefMulAtom : CodeAtom :=
  rNvXs5_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom

abbrev scalarValMulAtom : CodeAtom :=
  rNvXsv_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom

/-- Co-located `SHF_MERGE` `.rodata.cst16` `(secondary, primary)` pairs for `<&Scalar as Mul>::mul`
(`13/13` byte-identical reuse of `ScalarWideLoadedCtx`). -/
@[expose] def scalarMulRoMergePairs : List (AtomId × AtomId) :=
  [(cst16_off5f0Atom.id, curve25519_dalek_cst16_off50Atom.id),
   (cst16_off600Atom.id, curve25519_dalek_cst16_off60Atom.id),
   (cst16_off610Atom.id, curve25519_dalek_cst16_off0Atom.id),
   (cst16_off620Atom.id, curve25519_dalek_cst16_off70Atom.id),
   (cst16_off630Atom.id, curve25519_dalek_cst16_off10Atom.id),
   (cst16_off640Atom.id, curve25519_dalek_cst16_off20Atom.id),
   (cst16_off650Atom.id, curve25519_dalek_cst16_off30Atom.id),
   (cst16_off660Atom.id, curve25519_dalek_cst16_off40Atom.id),
   (cst16_off670Atom.id, curve25519_dalek_cst16_off80Atom.id),
   (cst16_off680Atom.id, curve25519_dalek_cst16_off90Atom.id),
   (cst16_off690Atom.id, curve25519_dalek_cst16_offa0Atom.id),
   (cst16_off6a0Atom.id, curve25519_dalek_cst16_offb0Atom.id),
   (cst16_off6b0Atom.id, curve25519_dalek_cst16_offc0Atom.id)]

/-- Static placement invariants for `<&Scalar as Mul>::mul` and `<Scalar as Mul>::mul`. -/
structure ScalarMulPlacement (pl : LinkPlacement) : Prop where
  sym_ref_mul : pl.symAddr scalarRefMulSym = pl.atomAddr scalarRefMulAtom.id := by decide
  sym_val_mul : pl.symAddr scalarValMulSym = pl.atomAddr scalarValMulAtom.id := by decide
  scalar52Mul : Scalar52MulPlacement pl := by exact {}
  ven_ref_mul : pl.veneerAt scalarRefMulAtom.id 0x0130 = none := by decide
  ven_val_mul : pl.veneerAt scalarValMulAtom.id 0x0000 = none := by decide

/-- Persistent loaded code and `.rodata.cst16` context for `<&Scalar as Mul>::mul` and
`<Scalar as Mul>::mul`. -/
@[expose] def ScalarMulLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded scalarRefMulAtom pl ∗
  CodeAtomLoaded scalarValMulAtom pl ∗
  Scalar52MulLoadedCtx pl ∗
  RODataAtomLoaded cst16_off5f0Atom pl ∗ RODataAtomLoaded cst16_off600Atom pl ∗
  RODataAtomLoaded cst16_off610Atom pl ∗ RODataAtomLoaded cst16_off620Atom pl ∗
  RODataAtomLoaded cst16_off630Atom pl ∗ RODataAtomLoaded cst16_off640Atom pl ∗
  RODataAtomLoaded cst16_off650Atom pl ∗ RODataAtomLoaded cst16_off660Atom pl ∗
  RODataAtomLoaded cst16_off670Atom pl ∗ RODataAtomLoaded cst16_off680Atom pl ∗
  RODataAtomLoaded cst16_off690Atom pl ∗ RODataAtomLoaded cst16_off6a0Atom pl ∗
  RODataAtomLoaded cst16_off6b0Atom pl

instance instSepPersistentScalarMulLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ScalarMulLoadedCtx pl) := by
  unfold ScalarMulLoadedCtx; infer_instance

/-! ## 2. AAPCS64 Specification (`scalarMulSpec`) -/

/-- AAPCS64 `x8`-sret contract for `<&Scalar as Mul>::mul(a @ x0, b @ x1, sret @ x8)` and
`<Scalar as Mul>::mul`: given canonical 32-byte scalars `a, b < edOrderL`, writes
`natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL)` to `sretPtr` (`stackNeed := 512`). -/
@[expose] def scalarMulSpec (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) : AbiSpec where
  stackNeed := 512
  pre := fun rb =>
    ⌜rb.x0 = aPtr ∧ rb.x1 = bPtr ∧ rb.x8 = sretPtr ∧
      a.length = 32 ∧ b.length = 32 ∧
      leBytesToNat a < edOrderL ∧ leBytesToNat b < edOrderL ∧
      aPtr.toNat + 32 ≤ 2 ^ 64 ∧ bPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗
    ptsTo sretPtr .full (natToLeBytes 32 ((leBytesToNat a * leBytesToNat b) % edOrderL))

#derive_abi_frames scalarMulSpec

/-! ## 3. Private Stack, `Scalar52` ReadSlice, & `.rodata.cst16` Helpers -/

private theorem ptsToUninit_24_u64 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  change ptsToUninit p (8 + (8 + 8)) = _
  rw [AtomSep.ptsToUninit_add (by decide), AtomSep.ptsToUninit_add (by decide)]
  simp [BitVec.add_assoc]

private theorem sp_sub160_mod16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (_hbnd : 160 ≤ sp.toNat) :
    (sp - 160#64).toNat % 16 = 0 := by
  have := sp.isLt
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 160 + sp.toNat) % 2 ^ 64 % 16 = 0
  omega

private theorem sp160_x29_sub40 (sp : BitVec 64) :
    sp - 160#64 + 128#64 - 40#64 = sp - 160#64 + 88#64 := by
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem limb52_top16_eq_and15 {v : BitVec 64} (hv : v.toNat < 2 ^ 52) :
    ((BitVec.extractLsb' 56 8 v ++ BitVec.extractLsb' 48 8 v : BitVec 16).zeroExtend 64) =
      (v >>> 48 &&& 15#64) := by
  have hm : v = v &&& 0x000f_ffff_ffff_ffff#64 :=
    BitVec.eq_of_toNat_eq (by rw [bv64_and_mask52_toNat, Nat.mod_eq_of_lt hv])
  conv => lhs; rw [hm]
  bv_bits

private theorem readSlice_scalar52_word64_8 (out : Scalar52) :
    Arm64.word64OfBytesLE (AtomSep.Pure.readSlice (scalar52Bytes out) 8 8) 0 = out.l1 := by
  change Arm64.word64OfBytesLE (Arm64.leBytes64 out.l1) 0 = out.l1
  exact AtomSep.word64OfBytesLE_leBytes64 _

private theorem readSlice_scalar52_word64_24 (out : Scalar52) :
    Arm64.word64OfBytesLE (AtomSep.Pure.readSlice (scalar52Bytes out) 24 8) 0 = out.l3 := by
  change Arm64.word64OfBytesLE (Arm64.leBytes64 out.l3) 0 = out.l3
  exact AtomSep.word64OfBytesLE_leBytes64 _

private theorem readSlice_scalar52_half_6 (out : Scalar52) (h0 : out.l0.toNat < 2 ^ 52) :
    (Arm64.word16OfBytesLE (AtomSep.Pure.readSlice (scalar52Bytes out) 6 2) 0).zeroExtend 64 =
      (out.l0 >>> 48 &&& 15#64) :=
  limb52_top16_eq_and15 h0

private theorem readSlice_scalar52_half_22 (out : Scalar52) (h2 : out.l2.toNat < 2 ^ 52) :
    (Arm64.word16OfBytesLE (AtomSep.Pure.readSlice (scalar52Bytes out) 22 2) 0).zeroExtend 64 =
      (out.l2 >>> 48 &&& 15#64) :=
  limb52_top16_eq_and15 h2

private theorem readSlice_scalar52_word128_0 (out : Scalar52) :
    Arm64.word128OfBytesLE (AtomSep.Pure.readSlice (scalar52Bytes out) 0 32) 0 =
      (out.l1 ++ out.l0) :=
  AtomSep.word128OfBytesLE_leBytes64_append_leBytes64_append _ _ _

private theorem readSlice_scalar52_word128_16 (out : Scalar52) :
    Arm64.word128OfBytesLE (AtomSep.Pure.readSlice (scalar52Bytes out) 0 32) 16 =
      (out.l3 ++ out.l2) := by
  have h1 : AtomSep.Pure.readSlice (scalar52Bytes out) 0 32 =
      Arm64.leBytes128 (out.l1 ++ out.l0) ++ (Arm64.leBytes64 out.l2 ++ Arm64.leBytes64 out.l3) := by
    have hlo : BitVec.extractLsb' 0 64 (out.l1 ++ out.l0) = out.l0 := by bv_bits
    have hhi : BitVec.extractLsb' 64 64 (out.l1 ++ out.l0) = out.l1 := by bv_bits
    change (Arm64.leBytes64 out.l0 ++ Arm64.leBytes64 out.l1) ++
      (Arm64.leBytes64 out.l2 ++ Arm64.leBytes64 out.l3) = _
    dsimp only [Arm64.leBytes128]; rw [hlo, hhi]
  rw [h1, AtomSep.word128OfBytesLE_append_leBytes128_sixteen,
      AtomSep.word128OfBytesLE_leBytes64_append_leBytes64]

private theorem readSlice_scalar52_word128_24 (out : Scalar52) :
    Arm64.word128OfBytesLE (AtomSep.Pure.readSlice (scalar52Bytes out) 24 16) 0 =
      (out.l4 ++ out.l3) :=
  AtomSep.word128OfBytesLE_leBytes64_append_leBytes64 _ _

private abbrev MulRoOk (pl : LinkPlacement) : Prop :=
  Ro16Ok pl cst16_off5f0Atom ∧ Ro16Ok pl cst16_off600Atom ∧ Ro16Ok pl cst16_off610Atom ∧
  Ro16Ok pl cst16_off620Atom ∧ Ro16Ok pl cst16_off630Atom ∧ Ro16Ok pl cst16_off640Atom ∧
  Ro16Ok pl cst16_off650Atom ∧ Ro16Ok pl cst16_off660Atom ∧ Ro16Ok pl cst16_off670Atom ∧
  Ro16Ok pl cst16_off680Atom ∧ Ro16Ok pl cst16_off690Atom ∧ Ro16Ok pl cst16_off6a0Atom ∧
  Ro16Ok pl cst16_off6b0Atom

private abbrev cst16PtsTo (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr cst16_off5f0Atom.id) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off600Atom.id) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off610Atom.id) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off620Atom.id) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off630Atom.id) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off640Atom.id) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off650Atom.id) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off660Atom.id) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off670Atom.id) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off680Atom.id) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off690Atom.id) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (pl.atomAddr cst16_off6a0Atom.id) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (pl.atomAddr cst16_off6b0Atom.id) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

private theorem ro_pair {P Q A B : SepProp} {p q : Prop}
    (h1 : P ⊢ ⌜p⌝ ∗ A) (h2 : Q ⊢ ⌜q⌝ ∗ B) : (P ∗ Q) ⊢ ⌜p ∧ q⌝ ∗ (A ∗ B) := by
  refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
  refine Entails.trans (by sep_perm : (⌜p⌝ ∗ A) ∗ (⌜q⌝ ∗ B) ⊢ ⌜p⌝ ∗ ⌜q⌝ ∗ (A ∗ B)) ?_
  apply AtomSep.pure_sepConj_elim_left; intro hp
  apply AtomSep.pure_sepConj_elim_left; intro hq
  exact AtomSep.pure_sepConj_intro_left ⟨hp, hq⟩ Entails.rfl

private theorem mul_ro_ent (pl : LinkPlacement) :
    ScalarMulLoadedCtx pl ⊢ ⌜MulRoOk pl⌝ ∗ cst16PtsTo pl := by
  have h := ro_pair (roData_u128_ent (pl := pl) cst16_off5f0Atom 0xffffffffffffffe8fffffffffffffff0#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off600Atom 0xfffffffffffffff80000000000000000#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off610Atom 0xfffffffffffffffc0000000000000000#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off620Atom 0xffffffffffffffd8ffffffffffffffe0#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off630Atom 0xfffffffffffffff0fffffffffffffff8#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off640Atom 0x0000000000000000ffffffffffffffd4#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off650Atom 0xffffffffffffffdcffffffffffffffe4#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off660Atom 0xffffffffffffffecfffffffffffffff4#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off670Atom 0x0000000000000000ffffffffffffffd8#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off680Atom 0xffffffffffffffe0ffffffffffffffe8#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off690Atom 0xffffffffffffffe4ffffffffffffffec#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off6a0Atom 0xfffffffffffffff4fffffffffffffffc#128)
             (roData_u128_ent (pl := pl) cst16_off6b0Atom 0xffffffffffffffd4ffffffffffffffdc#128))))))))))))
  refine Entails.trans ?_ h
  unfold ScalarMulLoadedCtx; sep_cancel

/-! ## 4. Chunk 1 (`0x010 -> 0x130`): 32-Byte Unpacking of `a` and `b` -/

private theorem mul_unpack_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 160 ≤ sp.toNat)
    (_ha_bnd : aPtr.toNat + 32 ≤ 2 ^ 64) (_hb_bnd : bPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 160#64) (hr29 : rb.x29 = sp - 160#64 + 128#64)
    (hr0 : rb.x0 = aPtr) (hr1 : rb.x1 = bPtr) (hr8 : rb.x8 = sretPtr) :
    ReachesAt onExit
      (pl.atomAddr scalarRefMulAtom.id + 0x010#64)
      (pl.atomAddr scalarRefMulAtom.id + 0x130#64)
      (CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb ∗
        ptsToUninit (sp - 160#64 + 48#64) 16 ∗ ptsToUninit (sp - 160#64 + 64#64) 16 ∗
        ptsToUninit (sp - 160#64 + 80#64) 8 ∗
        ptsToUninit (sp - 160#64 + 88#64) 16 ∗ ptsToUninit (sp - 160#64 + 104#64) 16 ∗
        ptsToUninit (sp - 160#64 + 120#64) 8 ∗
        ptsToU64 aPtr dqA a0 ∗ ptsToU64 (aPtr + 8#64) dqA a1 ∗
        ptsToU64 (aPtr + 16#64) dqA a2 ∗ ptsToU64 (aPtr + 24#64) dqA a3 ∗
        ptsToU64 bPtr dqB b0 ∗ ptsToU64 (bPtr + 8#64) dqB b1 ∗
        ptsToU64 (bPtr + 16#64) dqB b2 ∗ ptsToU64 (bPtr + 24#64) dqB b3)
      (sepExists fun rb1 : MachineRegs =>
        ⌜rb1.sp = sp - 160#64 ∧ rb1.x29 = sp - 160#64 + 128#64 ∧ rb1.x19 = sretPtr ∧
          rb1.x0 = sp - 160#64 ∧ rb1.x1 = sp - 160#64 + 48#64 ∧ rb1.x2 = sp - 160#64 + 88#64 ∧
          UpperCS20 rb rb1⌝ ∗
        CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb1 ∗
        ptsTo (sp - 160#64 + 48#64) .full (scalar52Bytes (wideLoW64 a0 a1 a2 a3 0#64)) ∗
        ptsTo (sp - 160#64 + 88#64) .full (scalar52Bytes (wideLoW64 b0 b1 b2 b3 0#64)) ∗
        ptsTo aPtr dqA (Arm64.leBytes64 a0 ++ (Arm64.leBytes64 a1 ++
          (Arm64.leBytes64 a2 ++ Arm64.leBytes64 a3))) ∗
        ptsTo bPtr dqB (Arm64.leBytes64 b0 ++ (Arm64.leBytes64 b1 ++
          (Arm64.leBytes64 b2 ++ Arm64.leBytes64 b3)))) := by
  dsimp only [ReachesAt]
  have hrb : rb = { rb with
      sp := sp - 160#64, x29 := sp - 160#64 + 128#64, x0 := aPtr, x1 := bPtr, x8 := sretPtr } := by
    cases rb; dsimp only at *; subst hr_sp hr29 hr0 hr1 hr8; rfl
  rw [hrb]
  sym_chunk_steps (chunk := 16, latch := false) to 0x0a0
  sym_chunk_steps (chunk := 16, latch := false) to 0x130
  rw [hwUnpack32_l0 a0 a1 a2 a3, hwUnpack32_l1 a0 a1 a2 a3, hwUnpack32_l2 a0 a1 a2 a3,
      hwUnpack32_l3 a0 a1 a2 a3, hwUnpack32_l4 a0 a1 a2 a3,
      hwUnpack32_l0 b0 b1 b2 b3, hwUnpack32_l1 b0 b1 b2 b3, hwUnpack32_l2 b0 b1 b2 b3,
      hwUnpack32_l3 b0 b1 b2 b3, hwUnpack32_l4 b0 b1 b2 b3]
  simp only [ptsTo_pair64_split, sp160_x29_sub40, BitVec.add_assoc]
  refine close_chunk ?_
  refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, {}⟩ ?_
  rw [ptsTo_leBytes64_x4, ptsTo_leBytes64_x4, ptsTo_scalar52Bytes_eq, ptsTo_scalar52Bytes_eq]
  dsimp only [scalar52PtsTo, ptsToU64]; simp only [BitVec.add_assoc]
  sep_cancel

/-! ## 5. Chunk 2 (`0x134 -> 0x224`): Load Canonical `out` & 13-Constant AdvSIMD `ushl.2d` -/

private theorem mul_pack_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr : BitVec 64) (out : Scalar52)
    (hout : Scalar52Canonical out)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 160 ≤ sp.toNat) (hro : MulRoOk pl)
    (hr_sp : rb.sp = sp - 160#64) (hr19 : rb.x19 = sretPtr) :
    let s0 := out.l0; let s1 := out.l1; let s2 := out.l2; let s3 := out.l3; let s4 := out.l4
    let seam01 := (s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)
    let seam23 := (s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)
    ReachesAt onExit
      (pl.atomAddr scalarRefMulAtom.id + 0x134#64)
      (pl.atomAddr scalarRefMulAtom.id + 0x224#64)
      (CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb ∗
        ptsTo (sp - 160#64) .full (scalar52Bytes out) ∗ cst16PtsTo pl)
      (sepExists fun rb2 : MachineRegs =>
        ⌜rb2.sp = sp - 160#64 ∧ rb2.x19 = sretPtr ∧
          rb2.simd.v0 = (s4 >>> 24) ++ (s4 >>> 16) ∧
          rb2.simd.v1 = (s4 >>> 8) ++ s4 ∧
          rb2.simd.v2 = seam23 ++ (s2 >>> 40) ∧
          rb2.simd.v3 = (s0 >>> 40) ++ (s0 >>> 32) ∧
          rb2.simd.v4 = (s1 >>> 20) ++ (s1 >>> 12) ∧
          rb2.simd.v5 = (s1 >>> 4) ++ seam01 ∧
          rb2.simd.v6 = (s2 >>> 16) ++ (s2 >>> 8) ∧
          rb2.simd.v7 = s2 ++ (s1 >>> 44) ∧
          rb2.simd.v16 = (s4 >>> 40) ++ (s4 >>> 32) ∧
          rb2.simd.v17 = (s2 >>> 32) ++ (s2 >>> 24) ∧
          rb2.simd.v18 = (s3 >>> 28) ++ (s3 >>> 20) ∧
          rb2.simd.v19 = (s3 >>> 12) ++ (s3 >>> 4) ∧
          rb2.simd.v20 = (s1 >>> 36) ++ (s1 >>> 28) ∧
          rb2.simd.v21 = (s3 >>> 44) ++ (s3 >>> 36) ∧
          rb2.simd.v23 = (s0 >>> 24) ++ (s0 >>> 16) ∧
          rb2.simd.v24 = (s0 >>> 8) ++ s0 ∧
          UpperCS20 rb rb2⌝ ∗
        CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb2 ∗
        ptsTo (sp - 160#64) .full (scalar52Bytes out) ∗ cst16PtsTo pl) := by
  intro s0 s1 s2 s3 s4 seam01 seam23; dsimp only [ReachesAt, cst16PtsTo]
  rcases hro with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩,
    ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  have hrb : rb = { rb with sp := sp - 160#64, x19 := sretPtr } := by
    cases rb; dsimp only at *; subst hr_sp hr19; rfl
  rw [hrb]
  have _ : (scalar52Bytes out).length = 40 := length_scalar52Bytes out
  sym_chunk_steps (chunk := 16, latch := false) to 0x160
  rw [readSlice_scalar52_word64_8 out, readSlice_scalar52_half_6 out hout.1.1,
      readSlice_scalar52_word128_0 out, readSlice_scalar52_word128_16 out,
      readSlice_scalar52_word64_24 out, readSlice_scalar52_half_22 out hout.1.2.2.1,
      readSlice_scalar52_word128_24 out]
  sym_chunk_steps (chunk := 16, latch := false) to 0x224
  simp only [AtomSep.evalSimdPermuteVal_zip1_2d, dup2d_lane0_append, dup2d_lane1_append,
    ins2d_1_append, zext128_eq_append, zip1_2d_append]
  rw [ext128_8_append s1 s1 seam01 s0]
  simp only [ushl2d_sym_16_8, ushl2d_sym_0_44, ushl2d_sym_4_0, ushl2d_sym_36_28,
    ushl2d_sym_20_12, ushl2d_sym_0_40, ushl2d_sym_32_24, ushl2d_sym_24_16,
    ushl2d_sym_8_0, ushl2d_sym_40_32, ushl2d_sym_28_20, ushl2d_sym_12_4, ushl2d_sym_44_36]
  refine close_chunk (AtomSep.pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩
    (by sep_cancel))

/-! ## 6. Chunk 3 (`0x224 -> 0x26c`): AdvSIMD `uzp1` Tree, Store `sret`, & Epilogue -/

private theorem mul_epilogue_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr : BitVec 64) (s0 s1 s2 s3 s4 : BitVec 64)
    {x19 x29 x30 : BitVec 64}
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 160 ≤ sp.toNat) (_hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 160#64) (hr19 : rb.x19 = sretPtr)
    (hv0 : rb.simd.v0 = (s4 >>> 24) ++ (s4 >>> 16))
    (hv1 : rb.simd.v1 = (s4 >>> 8) ++ s4)
    (hv2 : rb.simd.v2 = ((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)) ++ (s2 >>> 40))
    (hv3 : rb.simd.v3 = (s0 >>> 40) ++ (s0 >>> 32))
    (hv4 : rb.simd.v4 = (s1 >>> 20) ++ (s1 >>> 12))
    (hv5 : rb.simd.v5 = (s1 >>> 4) ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)))
    (hv6 : rb.simd.v6 = (s2 >>> 16) ++ (s2 >>> 8))
    (hv7 : rb.simd.v7 = s2 ++ (s1 >>> 44))
    (hv16 : rb.simd.v16 = (s4 >>> 40) ++ (s4 >>> 32))
    (hv17 : rb.simd.v17 = (s2 >>> 32) ++ (s2 >>> 24))
    (hv18 : rb.simd.v18 = (s3 >>> 28) ++ (s3 >>> 20))
    (hv19 : rb.simd.v19 = (s3 >>> 12) ++ (s3 >>> 4))
    (hv20 : rb.simd.v20 = (s1 >>> 36) ++ (s1 >>> 28))
    (hv21 : rb.simd.v21 = (s3 >>> 44) ++ (s3 >>> 36))
    (hv23 : rb.simd.v23 = (s0 >>> 24) ++ (s0 >>> 16))
    (hv24 : rb.simd.v24 = (s0 >>> 8) ++ s0) :
    ReachesAt onExit
      (pl.atomAddr scalarRefMulAtom.id + 0x224#64)
      (pl.atomAddr scalarRefMulAtom.id + 0x26c#64)
      (CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb ∗ ptsToUninit sretPtr 32 ∗
        ptsToU64 (sp - 160#64 + 128#64) .full x29 ∗
        ptsToU64 (sp - 160#64 + 136#64) .full x30 ∗
        ptsToU64 (sp - 160#64 + 144#64) .full x19)
      (sepExists fun rb_end : MachineRegs =>
        ⌜rb_end.sp = sp ∧ rb_end.x29 = x29 ∧ rb_end.x30 = x30 ∧ rb_end.x19 = x19 ∧
          UpperCS20 rb rb_end⌝ ∗
        CodeAtomLoaded scalarRefMulAtom pl ∗ regsOwn rb_end ∗
        ptsTo sretPtr .full (scalar52PackedList ⟨s0, s1, s2, s3, s4⟩) ∗
        ptsToUninit (sp - 160#64 + 128#64) 24) := by
  dsimp only [ReachesAt]
  have hrb : rb = { rb with
      sp := sp - 160#64, x19 := sretPtr,
      simd := { rb.simd with
        v0 := (s4 >>> 24) ++ (s4 >>> 16), v1 := (s4 >>> 8) ++ s4,
        v2 := ((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)) ++ (s2 >>> 40),
        v3 := (s0 >>> 40) ++ (s0 >>> 32), v4 := (s1 >>> 20) ++ (s1 >>> 12),
        v5 := (s1 >>> 4) ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)),
        v6 := (s2 >>> 16) ++ (s2 >>> 8), v7 := s2 ++ (s1 >>> 44),
        v16 := (s4 >>> 40) ++ (s4 >>> 32), v17 := (s2 >>> 32) ++ (s2 >>> 24),
        v18 := (s3 >>> 28) ++ (s3 >>> 20), v19 := (s3 >>> 12) ++ (s3 >>> 4),
        v20 := (s1 >>> 36) ++ (s1 >>> 28), v21 := (s3 >>> 44) ++ (s3 >>> 36),
        v23 := (s0 >>> 24) ++ (s0 >>> 16), v24 := (s0 >>> 8) ++ s0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
    rcases simd; dsimp only at *
    subst hr_sp hr19 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18 hv19 hv20 hv21 hv23 hv24; rfl
  rw [hrb]
  sym_chunk_steps (chunk := 16, latch := false) to 0x26c
  dsimp only [ptsToU64]
  sep_rw [ptsTo_uninit_of_full (sp - 160#64 + 128#64) (Arm64.leBytes64 x29),
          ptsTo_uninit_of_full (sp - 160#64 + 136#64) (Arm64.leBytes64 x30),
          ptsTo_uninit_of_full (sp - 160#64 + 144#64) (Arm64.leBytes64 x19)]
  simp only [len_leBytes64, AtomSep.evalSimdPermuteVal_uzp1_16b,
    AtomSep.evalSimdPermuteVal_uzp1_8h, AtomSep.evalSimdPermuteVal_uzp1_4s]
  generalize hrb_out :
    (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, {}⟩ ?_
  rw [← wide_uzp1_trees_eq_packedList s0 s1 s2 s3 s4, ptsToUninit_24_u64 (sp - 160#64 + 128#64)]
  simp only [BitVec.add_assoc]; sep_cancel

/-! ## 7. Contracts -/

private theorem call_scalar52_mul {onExit : ProcessOutcome → Prop} {Pre R : SepProp}
    {pl : LinkPlacement} {rb : MachineRegs} {spSub : BitVec 64}
    {post : BitVec 64 → SepProp} (outP aP bP : BitVec 64) (a b : Scalar52)
    (hpl : ScalarMulPlacement pl)
    (hrel : relocSiteAt scalarRefMulAtom.relocs 0x130 =
      some { offset := 0x130, kind := .call26,
             target := .atom Generated.Crypto.rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mulAtomId 0,
             addend := 0 } := by rfl)
    (hw0 : (Arm64.word32OfBytesLE scalarRefMulAtom.bytes 0x130) &&& 0xfc000000#32 = 0x94000000#32 := by rfl)
    (hsp_eq : rb.sp = spSub) (hsp_al : spSub.toNat % 16 = 0)
    (hx0 : rb.x0 = outP) (hx1 : rb.x1 = aP) (hx2 : rb.x2 = bP)
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    (hmul : scalar52Val a * scalar52Val b < pow2_260 * edOrderL)
    (hpre : Pre ⊢ ScalarMulLoadedCtx pl ∗ regsOwn rb ∗ StackBelow spSub 352 ∗
      (ptsToUninit outP 40 ∗ ptsTo aP .full (scalar52Bytes a) ∗ ptsTo bP .full (scalar52Bytes b)) ∗ R)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr scalarRefMulAtom.id + 0x134#64)
        (ScalarMulLoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spSub 352 ∗
          ((sepExists fun out : Scalar52 =>
              ⌜Scalar52Canonical out ∧
                scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
              ptsTo outP .full (scalar52Bytes out)) ∗
            ptsTo aP .full (scalar52Bytes a) ∗ ptsTo bP .full (scalar52Bytes b)) ∗ R) post) :
    Reaches onExit (pl.atomAddr scalarRefMulAtom.id + 0x130#64) Pre post := by
  have hc_ref : ScalarMulLoadedCtx pl ⊢ CodeAtomLoaded scalarRefMulAtom pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  have hc_s52 : ScalarMulLoadedCtx pl ⊢ Scalar52MulLoadedCtx pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  have hid : scalar52MulAtom.id =
      Generated.Crypto.rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mulAtomId := rfl
  have hok : AbiCallOk onExit
      (pl.callTarget scalarRefMulAtom.id 0x130
        (.atom Generated.Crypto.rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar523mulAtomId 0))
      (ScalarMulLoadedCtx pl) (scalar52MulSpec outP aP bP .full .full a b) := by
    have h := AbiCallOk.mono_ctx hc_s52
      (scalar52_mul_atom_ok (onExit := onExit) hpl.scalar52Mul outP aP bP .full .full a b)
    rw [hid] at h
    simpa [LinkPlacement.callTarget, hpl.ven_ref_mul, LinkPlacement.targetBase] using h
  have hpre' : Pre ⊢ ScalarMulLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 352 ∗
      (scalar52MulSpec outP aP bP .full .full a b).pre rb ∗ R := by
    rw [hsp_eq]; refine Entails.trans hpre ?_; dsimp only [scalar52MulSpec]
    exact AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ⟨hx0, hx1, hx2, ha, hb, hmul⟩ Entails.rfl))))
  refine Reaches.mono_pre hpre' (step_atom_call26_frameX30
    (scalar52MulSpec_frameX30 outP aP bP .full .full a b) hc_ref hrel rfl rfl rfl hw0 rfl
    (hsp_eq ▸ hsp_al) (by decide : 288 ≤ 352) hok fun rb' hcs => ?_)
  rw [BitVec.add_assoc, show (0x130#64 : BitVec 64) + 4#64 = 0x134#64 by rfl, hsp_eq]
  exact hcont rb' hcs

/-- Atom-addressed `AbiCallOk` contract for `<&Scalar as Mul>::mul`. -/
theorem scalar_ref_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : ScalarMulPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scalarRefMulAtom.id)
      (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) := by
  have hc_ref : ScalarMulLoadedCtx pl ⊢ CodeAtomLoaded scalarRefMulAtom pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [scalarMulSpec]
  sym_open_inv as ⟨hx0, hx1, hx8, ha_len, hb_len, ha_lt, hb_lt, ha_bnd, hb_bnd, hsret_bnd⟩
  obtain ⟨a0, a1, a2, a3, rfl⟩ := exists_u64x4_of_len32 ha_len
  obtain ⟨b0, b1, b2, b3, rfl⟩ := exists_u64x4_of_len32 hb_len
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx1 hx8 hsp; subst x0 x1 x8
  let rbInit : MachineRegs :=
    { x0 := aPtr, x1 := bPtr, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7, x8 := sretPtr,
      x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14, x15 := x15, x16 := x16,
      x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21, x22 := x22, x23 := x23, x24 := x24,
      x25 := x25, x26 := x26, x27 := x27, x28 := x28, x29 := x29, x30 := x30, sp := sp,
      pstate := pstate, fpsr := fpsr, simd := simd }
  have hctx_all : ScalarMulLoadedCtx pl ⊢
      ⌜MulRoOk pl⌝ ∗ ScalarMulLoadedCtx pl ∗
      CodeAtomLoaded scalarRefMulAtom pl ∗ cst16PtsTo pl :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup _))
      (Entails.trans (AtomSep.sepConj_mono_right _ (Entails.trans (Entails.of_eq (AtomSep.pers_dup _))
        (AtomSep.sepConj_mono hc_ref (mul_ro_ent pl)))) (by sep_perm))
  refine Reaches.mono_pre (Entails.trans (AtomSep.sepConj_mono_left _ hctx_all) (by sep_perm)) ?_
  sym_open_inv as ⟨hro⟩
  rw [ptsTo_leBytes64_x4 aPtr dqA a0 a1 a2 a3, ptsTo_leBytes64_x4 bPtr dqB b0 b1 b2 b3]
  sym_stack_alloc 160; dsimp only at hsp_bound
  have hsp160 := sp_sub160_mod16 hsp hsp_bound
  stack_frame split (sp - 160#64) [40, 8, 16, 16, 8, 16, 16, 8, 16, 8, 8]
  sym_block to 0x010; simp only [ptsTo_pair64_split, BitVec.add_assoc]
  generalize hrb0 :
    (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb0
  have hup0 : UpperCS20 rbInit rb0 := by rw [← hrb0]; exact {}
  refine apply_chunk (mul_unpack_reaches onExit pl rb0 sp aPtr bPtr sretPtr dqA dqB
    a0 a1 a2 a3 b0 b1 b2 b3 hsp hsp_bound ha_bnd hb_bnd
    (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]))
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  clear hrb0
  sym_open_inv as ⟨rb1, h1_sp, h1_29, h1_19, h1_0, h1_1, h1_2, hup1⟩
  have hup01 := hup0.trans hup1; clear hup0 hup1
  have ha_val := leBytesToNat_leBytes64_x4_eq a0 a1 a2 a3
  have hb_val := leBytesToNat_leBytes64_x4_eq b0 b1 b2 b3
  have hL_lt : edOrderL < pow2_260 := by unfold edOrderL pow2_260; decide
  have hmul_lt : scalar52Val (wideLoW64 a0 a1 a2 a3 0#64) * scalar52Val (wideLoW64 b0 b1 b2 b3 0#64) <
      pow2_260 * edOrderL :=
    Nat.mul_lt_mul'' (Nat.lt_trans (ha_val ▸ ha_lt) hL_lt) (hb_val ▸ hb_lt)
  refine call_scalar52_mul (sp - 160#64) (sp - 160#64 + 48#64) (sp - 160#64 + 88#64)
    (wideLoW64 a0 a1 a2 a3 0#64) (wideLoW64 b0 b1 b2 b3 0#64) _hpl rfl rfl
    h1_sp hsp160 h1_0 h1_1 h1_2
    (wideLoW64_limbs52 a0 a1 a2 a3 0#64) (wideLoW64_limbs52 b0 b1 b2 b3 0#64) hmul_lt
    (by sep_cancel; exact Entails.rfl) fun rb_c hcs => ?_
  have hup02 := hup01.trans (UpperCS20.of_calleeSaved hcs); clear hup01
  sym_open_inv as ⟨out, hout_can, hout_val⟩
  refine apply_chunk (mul_pack_reaches onExit pl rb_c sp sretPtr out hout_can hsp hsp_bound hro
    (hcs.sp_eq.trans h1_sp) (hcs.x19_eq.trans h1_19))
    (by dsimp only [cst16PtsTo]; sep_cancel; exact AtomSep.Entails.rfl) ?_
  clear hcs h1_sp h1_29 h1_19 h1_0 h1_1 h1_2
  sym_open_inv as ⟨rb2, h2_sp, h2_19, gv0, gv1, gv2, gv3, gv4, gv5, gv6, gv7,
    gv16, gv17, gv18, gv19, gv20, gv21, gv23, gv24, hup2⟩
  have hup03 := hup02.trans hup2; clear hup02 hup2
  refine apply_chunk (mul_epilogue_reaches onExit pl rb2 sp sretPtr
    out.l0 out.l1 out.l2 out.l3 out.l4 hsp hsp_bound hsret_bnd
    h2_sp h2_19 gv0 gv1 gv2 gv3 gv4 gv5 gv6 gv7 gv16 gv17 gv18 gv19 gv20 gv21 gv23 gv24)
    (by sep_cancel; exact AtomSep.Entails.rfl) ?_
  clear h2_sp h2_19 gv0 gv1 gv2 gv3 gv4 gv5 gv6 gv7 gv16 gv17 gv18 gv19 gv20 gv21 gv23 gv24
  sym_open_inv as ⟨rb_end, he_sp, he_29, he_30, he_19, hup_end⟩
  have hup_all := hup03.trans hup_end; clear hup03 hup_end
  rw [scalar52PackedList_eq_natToLeBytes32 hout_can.1, hout_val, ← ha_val, ← hb_val]
  have hcs_final : CalleeSavedPreserved rbInit rb_end :=
    hup_all.to_calleeSaved he_19 he_29 he_sp
  rcases rb_end with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ex19, ex20, ex21, ex22, ex23, ex24, ex25, ex26, ex27, ex28, ex29, ex30, esp, _, _, _⟩
  rcases hcs_final with ⟨_, hex20, hex21, hex22, hex23, hex24, hex25, hex26, hex27, hex28,
    _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  dsimp only [rbInit] at he_sp he_29 he_30 he_19 hex20 hex21 hex22 hex23 hex24 hex25 hex26
  dsimp only [rbInit] at hex27 hex28 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  subst esp ex29 ex30 ex19 ex20 ex21 ex22 ex23 ex24 ex25 ex26 ex27 ex28
  sep_rw [ptsTo_uninit_of_full (sp - 160#64) (scalar52Bytes out),
          ptsTo_uninit_of_full (sp - 160#64 + 48#64) (scalar52Bytes (wideLoW64 a0 a1 a2 a3 0#64)),
          ptsTo_uninit_of_full (sp - 160#64 + 88#64) (scalar52Bytes (wideLoW64 b0 b1 b2 b3 0#64))]
  simp only [length_scalar52Bytes]
  stack_frame join (sp - 160#64); sym_stack_free
  rw [ptsTo_leBytes64_x4 aPtr dqA a0 a1 a2 a3, ptsTo_leBytes64_x4 bPtr dqB b0 b1 b2 b3]
  sym_ret

/-- Symbol-addressed `<&Scalar as Mul>::mul` contract (`0-sorry` wrapper). -/
theorem scalar_ref_mul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarMulPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarRefMulSym)
      (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) := by
  rw [hpl.sym_ref_mul]
  exact scalar_ref_mul_atom_ok hpl aPtr bPtr sretPtr dqA dqB a b

/-- `0-sorry` 1-instruction tail-jump contract for `<Scalar as Mul>::mul` (`b <&Scalar as Mul>::mul`). -/
theorem scalar_val_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarMulPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scalarValMulAtom.id)
      (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) := by
  have hcode : ScalarMulLoadedCtx pl ⊢ CodeAtomLoaded scalarValMulAtom pl := by
    unfold ScalarMulLoadedCtx; sep_cancel
  have htarget :
      pl.callTarget scalarValMulAtom.id 0 (.sym scalarRefMulSym false) =
        pl.symAddr scalarRefMulSym := by
    simp [LinkPlacement.callTarget, hpl.ven_val_mul, LinkPlacement.targetBase]
  have hcallee :
      AbiCallOk onExit (pl.callTarget scalarValMulAtom.id 0 (.sym scalarRefMulSym false))
        (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) :=
    htarget ▸ scalar_ref_mul_sym_ok hpl aPtr bPtr sretPtr dqA dqB a b
  apply AbiCallOk.of_exact_stack; intro rb hsp
  rw [← BitVec.add_zero (pl.atomAddr scalarValMulAtom.id)]
  refine Reaches.mono_pre
    (P' := ScalarMulLoadedCtx pl ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp 512 ∗
      (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b).pre rb ∗ emp)
    (by dsimp only [scalarMulSpec]; sep_perm) ?_
  refine step_atom_tail_jump26_conseq (atom := scalarValMulAtom) (off := 0)
    (r := { offset := 0, kind := .jump26, target := .sym scalarRefMulSym false, addend := 0 })
    (rb0 := rb) (rb := rb) (cap := 512) (spec := scalarMulSpec aPtr bPtr sretPtr dqA dqB a b)
    (R := emp) hcode (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl
    {} hsp (Nat.le_refl 512) hcallee ?_
  intro _ _; dsimp only [scalarMulSpec]; sep_perm

/-- Symbol-addressed `<Scalar as Mul>::mul` contract (`0-sorry` wrapper). -/
theorem scalar_val_mul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarMulPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarValMulSym)
      (ScalarMulLoadedCtx pl) (scalarMulSpec aPtr bPtr sretPtr dqA dqB a b) := by
  rw [hpl.sym_val_mul]
  exact scalar_val_mul_atom_ok hpl aPtr bPtr sretPtr dqA dqB a b

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul
