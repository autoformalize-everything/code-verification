/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq

/-!
# Verification of `<&Scalar as Add>::add` & `<Scalar as Add>::add` (`ScalarAdd`)

Defines `scalarRefAddSym`, `scalarValAddSym`, `ScalarAddPlacement`, `ScalarAddLoadedCtx`,
the AAPCS64 `x8`-sret specification `scalarAddSpec` (`x0 = aPtr`, `x1 = bPtr`, `x8 = sretPtr`,
`stackNeed := 128`, computing `natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL)`),
and proves `AbiCallOk` contracts for both `<&Scalar as Add>::add` (`204` instructions:
32-byte `u64×4` unpacking of `a` & `b`, 5-limb carry-propagated addition `u = a + b`,
constant-time conditional subtraction `u - edOrderL` via `subtle::black_box::<u8>`, and
13-constant AdvSIMD `ushl` + `uzp1` byte packing) and `<Scalar as Add>::add` (`1`-instruction
tail-jump wrapper).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches ReachesAt
  SepProp SepPersistent emp ptsTo ptsToU64 ptsToU128 ptsToUninit ptsTo_uninit_of_full
  regsOwn sepExists step_atom_tail_jump26_conseq
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 mask52 scalar52Val uxtb_uxtb_eq condSubL_spec d2_sub_norm
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  Ro16Ok roData_u128_ent dup2d_append_zero zext128_eq_append ins2d_1_append ubfx_48_4_norm
  ushl2d_sym_4_0 ushl2d_sym_0_44 ushl2d_sym_16_8 ushl2d_sym_36_28 ushl2d_sym_20_12
  ushl2d_sym_24_16 ushl2d_sym_8_0 ushl2d_sym_40_32 ushl2d_sym_0_40 ushl2d_sym_32_24
  ushl2d_sym_28_20 ushl2d_sym_12_4 ushl2d_sym_44_36
  scalar52PackedList wide_uzp1_trees_eq_packedList scalar52PackedList_unmasked_eq_natToLeBytes32
  exists_u64x4_of_len32 len_leBytes64 ptsTo_pair64_split ptsTo_leBytes64_x4
  wideLoW64 wideLoW64_zero_bounded leBytesToNat_leBytes64_x4_eq
  hwUnpack32_l0 hwUnpack32_l1 hwUnpack32_l2 hwUnpack32_l3 hwUnpack32_l4
  scalar52_add_limbs_spec UpperCS25 apply_chunk close_chunk close_chunk_rb
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs7_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3addAtom
  rNvXsz_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3addAtom
  curve25519_dalek_cst16_off0Atom curve25519_dalek_cst16_off10Atom
  curve25519_dalek_cst16_off20Atom curve25519_dalek_cst16_off30Atom
  curve25519_dalek_cst16_off40Atom curve25519_dalek_cst16_off50Atom
  curve25519_dalek_cst16_off60Atom curve25519_dalek_cst16_off70Atom
  curve25519_dalek_cst16_off80Atom curve25519_dalek_cst16_off90Atom
  curve25519_dalek_cst16_offa0Atom curve25519_dalek_cst16_offb0Atom
  curve25519_dalek_cst16_offc0Atom
  cst16_off6e0Atom cst16_off6f0Atom cst16_off700Atom cst16_off710Atom
  cst16_off720Atom cst16_off730Atom cst16_off740Atom cst16_off750Atom
  cst16_off760Atom cst16_off770Atom cst16_off780Atom cst16_off790Atom
  cst16_off7a0Atom
)

attribute [local simp] subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

/-! ## 1. Symbols, Atoms, `SHF_MERGE` Table, Placement, & Loaded Context -/

/-- Mangled symbol of `<&Scalar as core::ops::arith::Add>::add`. -/
@[expose] def scalarRefAddSym : String :=
  "_RNvXs7_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3add"

/-- Mangled symbol of `<Scalar as core::ops::arith::Add>::add`. -/
@[expose] def scalarValAddSym : String :=
  "_RNvXsz_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3add"

abbrev scalarRefAddAtom : CodeAtom :=
  rNvXs7_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarRNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3addAtom
#derive_code_word_tree scalarRefAddAtom

abbrev scalarValAddAtom : CodeAtom :=
  rNvXsz_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6ScalarNtNtNtCs2kXltWtc1W_4core3ops5arith3Add3addAtom

/-- Co-located `SHF_MERGE` `.rodata.cst16` `(secondary, primary)` pairs for `<&Scalar as Add>::add`
(`13/13` byte-identical reuse of `ScalarWideLoadedCtx`). -/
@[expose] def scalarAddRoMergePairs : List (AtomId × AtomId) :=
  [(cst16_off6e0Atom.id, curve25519_dalek_cst16_off0Atom.id),
   (cst16_off6f0Atom.id, curve25519_dalek_cst16_off10Atom.id),
   (cst16_off700Atom.id, curve25519_dalek_cst16_off20Atom.id),
   (cst16_off710Atom.id, curve25519_dalek_cst16_off30Atom.id),
   (cst16_off720Atom.id, curve25519_dalek_cst16_off40Atom.id),
   (cst16_off730Atom.id, curve25519_dalek_cst16_off50Atom.id),
   (cst16_off740Atom.id, curve25519_dalek_cst16_off60Atom.id),
   (cst16_off750Atom.id, curve25519_dalek_cst16_off70Atom.id),
   (cst16_off760Atom.id, curve25519_dalek_cst16_off80Atom.id),
   (cst16_off770Atom.id, curve25519_dalek_cst16_off90Atom.id),
   (cst16_off780Atom.id, curve25519_dalek_cst16_offa0Atom.id),
   (cst16_off790Atom.id, curve25519_dalek_cst16_offb0Atom.id),
   (cst16_off7a0Atom.id, curve25519_dalek_cst16_offc0Atom.id)]

/-- Static placement invariants for `<&Scalar as Add>::add` and `<Scalar as Add>::add`. -/
structure ScalarAddPlacement (pl : LinkPlacement) : Prop where
  sym_ref_add : pl.symAddr scalarRefAddSym = pl.atomAddr scalarRefAddAtom.id := by decide
  sym_val_add : pl.symAddr scalarValAddSym = pl.atomAddr scalarValAddAtom.id := by decide
  sym_black_box :
    pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by
    decide
  ven_ref_add : pl.veneerAt scalarRefAddAtom.id 0x01a0 = none := by decide
  ven_val_add : pl.veneerAt scalarValAddAtom.id 0x0000 = none := by decide

/-- Persistent loaded code and `.rodata.cst16` context for `<&Scalar as Add>::add` and
`<Scalar as Add>::add`. -/
@[expose] def ScalarAddLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded scalarRefAddAtom pl ∗
  CodeAtomLoaded scalarValAddAtom pl ∗
  CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
  RODataAtomLoaded cst16_off6e0Atom pl ∗ RODataAtomLoaded cst16_off6f0Atom pl ∗
  RODataAtomLoaded cst16_off700Atom pl ∗ RODataAtomLoaded cst16_off710Atom pl ∗
  RODataAtomLoaded cst16_off720Atom pl ∗ RODataAtomLoaded cst16_off730Atom pl ∗
  RODataAtomLoaded cst16_off740Atom pl ∗ RODataAtomLoaded cst16_off750Atom pl ∗
  RODataAtomLoaded cst16_off760Atom pl ∗ RODataAtomLoaded cst16_off770Atom pl ∗
  RODataAtomLoaded cst16_off780Atom pl ∗ RODataAtomLoaded cst16_off790Atom pl ∗
  RODataAtomLoaded cst16_off7a0Atom pl

instance instSepPersistentScalarAddLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ScalarAddLoadedCtx pl) := by
  unfold ScalarAddLoadedCtx; infer_instance

/-! ## 2. AAPCS64 Specification (`scalarAddSpec`) -/

/-- AAPCS64 `x8`-sret contract for `<&Scalar as Add>::add(a @ x0, b @ x1, sret @ x8)` and
`<Scalar as Add>::add`: given canonical 32-byte scalars `a, b < edOrderL`, writes
`natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL)` to `sretPtr` (`stackNeed := 128`). -/
@[expose] def scalarAddSpec (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a b : List (BitVec 8)) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0 = aPtr ∧ rb.x1 = bPtr ∧ rb.x8 = sretPtr ∧
      a.length = 32 ∧ b.length = 32 ∧
      leBytesToNat a < edOrderL ∧ leBytesToNat b < edOrderL ∧
      aPtr.toNat + 32 ≤ 2 ^ 64 ∧ bPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo aPtr dqA a ∗ ptsTo bPtr dqB b ∗
    ptsTo sretPtr .full (natToLeBytes 32 ((leBytesToNat a + leBytesToNat b) % edOrderL))

#derive_abi_frames scalarAddSpec

/-! ## 3. Private `.rodata.cst16` & Stack Helpers -/

private theorem ptsToUninit_64_u64 (p : BitVec 64) :
    ptsToUninit p 64 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
      ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
      ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8) := by
  change ptsToUninit p (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8))))))) = _
  iterate 7 rw [AtomSep.ptsToUninit_add (by decide)]
  simp [BitVec.add_assoc]

private theorem w13_14def9 : BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 57081#64) &&& 18446744069414649855#64 |||
      1310720#64)) = 0x14def9#64 := by decide

private abbrev AddRoOk1 (pl : LinkPlacement) : Prop :=
  Ro16Ok pl cst16_off6e0Atom ∧ Ro16Ok pl cst16_off6f0Atom ∧ Ro16Ok pl cst16_off700Atom ∧
  Ro16Ok pl cst16_off710Atom ∧ Ro16Ok pl cst16_off720Atom

private abbrev AddRoOk2 (pl : LinkPlacement) : Prop :=
  Ro16Ok pl cst16_off730Atom ∧ Ro16Ok pl cst16_off740Atom ∧ Ro16Ok pl cst16_off750Atom ∧
  Ro16Ok pl cst16_off760Atom ∧ Ro16Ok pl cst16_off770Atom ∧ Ro16Ok pl cst16_off780Atom ∧
  Ro16Ok pl cst16_off790Atom ∧ Ro16Ok pl cst16_off7a0Atom

private abbrev cst16PtsTo1 (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr cst16_off6e0Atom.id) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off6f0Atom.id) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off700Atom.id) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off710Atom.id) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (pl.atomAddr cst16_off720Atom.id) .discarded 0xffffffffffffffecfffffffffffffff4#128

private abbrev cst16PtsTo2 (pl : LinkPlacement) : SepProp :=
  ptsToU128 (pl.atomAddr cst16_off730Atom.id) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off740Atom.id) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (pl.atomAddr cst16_off750Atom.id) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (pl.atomAddr cst16_off760Atom.id) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off770Atom.id) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (pl.atomAddr cst16_off780Atom.id) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (pl.atomAddr cst16_off790Atom.id) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (pl.atomAddr cst16_off7a0Atom.id) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

private theorem ro_pair {P Q A B : SepProp} {p q : Prop}
    (h1 : P ⊢ ⌜p⌝ ∗ A) (h2 : Q ⊢ ⌜q⌝ ∗ B) : (P ∗ Q) ⊢ ⌜p ∧ q⌝ ∗ (A ∗ B) := by
  refine Entails.trans (AtomSep.sepConj_mono h1 h2) ?_
  refine Entails.trans (by sep_perm : (⌜p⌝ ∗ A) ∗ (⌜q⌝ ∗ B) ⊢ ⌜p⌝ ∗ ⌜q⌝ ∗ (A ∗ B)) ?_
  apply AtomSep.pure_sepConj_elim_left; intro hp
  apply AtomSep.pure_sepConj_elim_left; intro hq
  exact AtomSep.pure_sepConj_intro_left ⟨hp, hq⟩ Entails.rfl

private theorem add_ro_ent (pl : LinkPlacement) :
    ScalarAddLoadedCtx pl ⊢
      ⌜AddRoOk1 pl ∧ AddRoOk2 pl⌝ ∗ cst16PtsTo1 pl ∗ cst16PtsTo2 pl := by
  have h1 := ro_pair (roData_u128_ent (pl := pl) cst16_off6e0Atom 0xfffffffffffffffc0000000000000000#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off6f0Atom 0xfffffffffffffff0fffffffffffffff8#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off700Atom 0x0000000000000000ffffffffffffffd4#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off710Atom 0xffffffffffffffdcffffffffffffffe4#128)
             (roData_u128_ent (pl := pl) cst16_off720Atom 0xffffffffffffffecfffffffffffffff4#128))))
  have h2 := ro_pair (roData_u128_ent (pl := pl) cst16_off730Atom 0xffffffffffffffe8fffffffffffffff0#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off740Atom 0xfffffffffffffff80000000000000000#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off750Atom 0xffffffffffffffd8ffffffffffffffe0#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off760Atom 0x0000000000000000ffffffffffffffd8#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off770Atom 0xffffffffffffffe0ffffffffffffffe8#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off780Atom 0xffffffffffffffe4ffffffffffffffec#128)
    (ro_pair (roData_u128_ent (pl := pl) cst16_off790Atom 0xfffffffffffffff4fffffffffffffffc#128)
             (roData_u128_ent (pl := pl) cst16_off7a0Atom 0xffffffffffffffd4ffffffffffffffdc#128)))))))
  refine Entails.trans ?_ (ro_pair h1 h2)
  unfold ScalarAddLoadedCtx; sep_cancel

/-! ## 4. Chunk 1 (`0x018 -> 0x1a0`): `u64×4` Unpack, Carry Add, & Conditional Subtract `u - L` -/

private theorem add_unpack_sub_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (haL : leBytesToNat (Arm64.leBytes64 a0 ++ (Arm64.leBytes64 a1 ++
      (Arm64.leBytes64 a2 ++ Arm64.leBytes64 a3))) < edOrderL)
    (hbL : leBytesToNat (Arm64.leBytes64 b0 ++ (Arm64.leBytes64 b1 ++
      (Arm64.leBytes64 b2 ++ Arm64.leBytes64 b3))) < edOrderL)
    (_ha_bnd : aPtr.toNat + 32 ≤ 2 ^ 64) (_hb_bnd : bPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 64#64) (hr_x29 : rb.x29 = sp - 64#64)
    (hr0 : rb.x0 = aPtr) (hr1 : rb.x1 = bPtr) (hr19 : rb.x19 = sretPtr) :
    let a := wideLoW64 a0 a1 a2 a3 0#64
    let b := wideLoW64 b0 b1 b2 b3 0#64
    ReachesAt onExit
      (pl.atomAddr scalarRefAddAtom.id + 0x018#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x1a0#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗
        ptsToU64 aPtr dqA a0 ∗ ptsToU64 (aPtr + 8#64) dqA a1 ∗
        ptsToU64 (aPtr + 16#64) dqA a2 ∗ ptsToU64 (aPtr + 24#64) dqA a3 ∗
        ptsToU64 bPtr dqB b0 ∗ ptsToU64 (bPtr + 8#64) dqB b1 ∗
        ptsToU64 (bPtr + 16#64) dqB b2 ∗ ptsToU64 (bPtr + 24#64) dqB b3)
      (sepExists fun rb1 : MachineRegs => sepExists fun u : Scalar52 => sepExists fun d : Scalar52 =>
        ⌜rb1.sp = sp - 64#64 ∧ rb1.x29 = sp - 64#64 ∧ rb1.x19 = sretPtr ∧
          rb1.x0 = d.l4 >>> 63 ∧ rb1.x20 = d.l4 ∧
          rb1.x21 = d.l3 &&& mask52 ∧ rb1.x22 = d.l2 &&& mask52 ∧
          rb1.x23 = d.l0 &&& mask52 ∧ rb1.x24 = d.l1 &&& mask52 ∧
          UpperCS25 rb rb1 ∧
          u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧
          u.l3.toNat < 2 ^ 52 ∧ u.l4.toNat < 2 ^ 46 ∧
          scalar52Val u = scalar52Val a + scalar52Val b ∧ scalar52Val u < 2 * edOrderL ∧
          d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64 ∧
          d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64 ∧
          d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64 ∧
          d.l3 = u.l3 + d.l2.sshiftRight 63 ∧
          d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb1 ∗
        ptsTo aPtr dqA (Arm64.leBytes64 a0 ++ (Arm64.leBytes64 a1 ++
          (Arm64.leBytes64 a2 ++ Arm64.leBytes64 a3))) ∗
        ptsTo bPtr dqB (Arm64.leBytes64 b0 ++ (Arm64.leBytes64 b1 ++
          (Arm64.leBytes64 b2 ++ Arm64.leBytes64 b3)))) := by
  intro a b; dsimp only [ReachesAt]
  have hrb : rb = { rb with
      x0 := aPtr, x1 := bPtr, x19 := sretPtr, x29 := sp - 64#64, sp := sp - 64#64 } := by
    cases rb; dsimp only at *; subst hr_sp hr_x29 hr0 hr1 hr19; rfl
  rw [hrb]
  sym_chunk_steps (chunk := 16, latch := false) to 0x0cc
  rw [hwUnpack32_l0 a0 a1 a2 a3, hwUnpack32_l1 a0 a1 a2 a3, hwUnpack32_l2 a0 a1 a2 a3,
      hwUnpack32_l0 b0 b1 b2 b3]
  sym_chunk_steps (chunk := 16, latch := false) to 0x120
  rw [hwUnpack32_l1 b0 b1 b2 b3, hwUnpack32_l3 a0 a1 a2 a3, hwUnpack32_l2 b0 b1 b2 b3]
  sym_chunk_steps (chunk := 16, latch := false) to 0x160
  rw [hwUnpack32_l3 b0 b1 b2 b3, hwUnpack32_l4 a0 a1 a2 a3, hwUnpack32_l4 b0 b1 b2 b3]
  sym_chunk_steps (chunk := 16, latch := false) to 0x1a0
  simp only [d2_sub_norm]
  let t0 := b.l0 + a.l0
  let t1 := (a.l1 + (t0 >>> 52)) + b.l1
  let t2 := (a.l2 + (t1 >>> 52)) + b.l2
  let t3 := (a.l3 + (t2 >>> 52)) + b.l3
  let t4 := (a.l4 + b.l4) + (t3 >>> 52)
  obtain ⟨hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, ht4_mask⟩ := scalar52_add_limbs_spec
    (wideLoW64_zero_bounded a0 a1 a2 a3) (wideLoW64_zero_bounded b0 b1 b2 b3)
    (by rw [← leBytesToNat_leBytes64_x4_eq]; exact haL)
    (by rw [← leBytesToNat_leBytes64_x4_eq]; exact hbL)
    (t0 := t0) (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4)
    (BitVec.add_comm _ _)
    (by dsimp only [t1]; rw [BitVec.add_assoc, BitVec.add_comm _ b.l1, ← BitVec.add_assoc])
    (by dsimp only [t2]; rw [BitVec.add_assoc, BitVec.add_comm _ b.l2, ← BitVec.add_assoc])
    (by dsimp only [t3]; rw [BitVec.add_assoc, BitVec.add_comm _ b.l3, ← BitVec.add_assoc]) rfl
  let u : Scalar52 := ⟨t0 &&& mask52, t1 &&& mask52, t2 &&& mask52, t3 &&& mask52, t4 &&& mask52⟩
  let d0 := u.l0 + 0xfffd9ce5a30a2c13#64
  let d1 := (u.l1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64
  let d2 := (u.l2 + d1.sshiftRight 63) + 0xffffffffffeb2107#64
  let d3 := u.l3 + d2.sshiftRight 63
  let d : Scalar52 := ⟨d0, d1, d2, d3, (u.l4 + d3.sshiftRight 63) + 0xfffff00000000000#64⟩
  generalize hrb_out :
    (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ u)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ d)
  refine AtomSep.pure_sepConj_intro_left ?_ ?_
  · refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, {},
      hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only [d, u]; rw [ht4_mask]; rfl
    · dsimp only [d, u]; rw [ht4_mask]; rfl
  · rw [ptsTo_leBytes64_x4, ptsTo_leBytes64_x4]; sep_cancel

/-! ## 5. Chunks 2, 3, 4 (`0x1a4 -> 0x32c`): Masked Select, AdvSIMD Pack, & Epilogue -/

private theorem add_pack1_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr : BitVec 64) (d : Scalar52) (hro : AddRoOk1 pl)
    (hr_sp : rb.sp = sp - 64#64) (hr19 : rb.x19 = sretPtr)
    (hr0 : rb.x0 = ((d.l4 >>> 63).truncate 8).zeroExtend 64) (hr20 : rb.x20 = d.l4)
    (hr21 : rb.x21 = d.l3 &&& mask52) (hr22 : rb.x22 = d.l2 &&& mask52)
    (hr23 : rb.x23 = d.l0 &&& mask52) (hr24 : rb.x24 = d.l1 &&& mask52) :
    let mask := 0#64 - (((d.l4 >>> 63).truncate 8).zeroExtend 64)
    let s0 := (mask &&& 0x2631a5cf5d3ed#64) + (d.l0 &&& mask52)
    let s1 := ((mask &&& 0xdea2f79cd6581#64) + (d.l1 &&& mask52)) + (s0 >>> 52)
    let seam01 := (s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)
    let d4_add := d.l4 + (mask &&& 0x100000000000#64)
    let s2 := ((d.l2 &&& mask52) + (mask &&& 0x14def9#64)) + (s1 >>> 52)
    ReachesAt onExit
      (pl.atomAddr scalarRefAddAtom.id + 0x1a4#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x238#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗ cst16PtsTo1 pl)
      (sepExists fun rb2a : MachineRegs =>
        ⌜rb2a.sp = sp - 64#64 ∧ rb2a.x19 = sretPtr ∧ rb2a.x8 = d4_add ∧ rb2a.x9 = s0 ∧
          rb2a.x10 = s1 ∧ rb2a.x11 = seam01 ∧ rb2a.x12 = s2 ∧ rb2a.x21 = d.l3 &&& mask52 ∧
          rb2a.simd.v0 = 0xffffffffffffffdcffffffffffffffe4#128 ∧
          rb2a.simd.v1 = 0xffffffffffffffecfffffffffffffff4#128 ∧
          rb2a.simd.v2 = 0xfffffffffffffffc0000000000000000#128 ∧
          rb2a.simd.v3 = 0xfffffffffffffff0fffffffffffffff8#128 ∧
          rb2a.simd.v4 = 0x0000000000000000ffffffffffffffd4#128 ∧
          rb2a.simd.v5 = s1 ++ s1 ∧ rb2a.simd.v6 = 0#64 ++ seam01 ∧
          rb2a.simd.v18 = s0 ++ s0 ∧ UpperCS25 rb rb2a⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb2a ∗ cst16PtsTo1 pl) := by
  intro mask s0 s1 seam01 d4_add s2; dsimp only [ReachesAt, cst16PtsTo1]
  rcases hro with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  have hrb : rb = { rb with
      x0 := ((d.l4 >>> 63).truncate 8).zeroExtend 64, x19 := sretPtr, x20 := d.l4,
      x21 := d.l3 &&& mask52, x22 := d.l2 &&& mask52,
      x23 := d.l0 &&& mask52, x24 := d.l1 &&& mask52, sp := sp - 64#64 } := by
    cases rb; dsimp only at *; subst hr_sp hr19 hr0 hr20 hr21 hr22 hr23 hr24; rfl
  rw [hrb]; sym_chunk_steps (chunk := 16, latch := false) to 0x238
  simp only [uxtb_uxtb_eq, w13_14def9, ubfx_48_4_norm, dup2d_append_zero, zext128_eq_append]
  refine close_chunk (AtomSep.pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩
    (by sep_cancel))

private theorem add_pack2_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr s0 s1 seam01 s2 r3 d4_add : BitVec 64) (hro : AddRoOk2 pl)
    (hr_sp : rb.sp = sp - 64#64) (hr19 : rb.x19 = sretPtr)
    (hr8 : rb.x8 = d4_add) (hr9 : rb.x9 = s0) (hr10 : rb.x10 = s1)
    (hr11 : rb.x11 = seam01) (hr12 : rb.x12 = s2) (hr21 : rb.x21 = r3)
    (hv0 : rb.simd.v0 = 0xffffffffffffffdcffffffffffffffe4#128)
    (hv1 : rb.simd.v1 = 0xffffffffffffffecfffffffffffffff4#128)
    (hv2 : rb.simd.v2 = 0xfffffffffffffffc0000000000000000#128)
    (hv3 : rb.simd.v3 = 0xfffffffffffffff0fffffffffffffff8#128)
    (hv4 : rb.simd.v4 = 0x0000000000000000ffffffffffffffd4#128)
    (hv5 : rb.simd.v5 = s1 ++ s1) (hv6 : rb.simd.v6 = 0#64 ++ seam01)
    (hv18 : rb.simd.v18 = s0 ++ s0) :
    let s3 := r3 + (s2 >>> 52)
    let seam23 := (s2 >>> 48 &&& 15#64) ||| (s3 <<< 4)
    let s4 := d4_add + (s3 >>> 52)
    ReachesAt onExit
      (pl.atomAddr scalarRefAddAtom.id + 0x238#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x2e0#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗ cst16PtsTo2 pl)
      (sepExists fun rb2b : MachineRegs =>
        ⌜rb2b.sp = sp - 64#64 ∧ rb2b.x19 = sretPtr ∧
          rb2b.simd.v0 = (s1 >>> 36) ++ (s1 >>> 28) ∧ rb2b.simd.v1 = (s1 >>> 20) ++ (s1 >>> 12) ∧
          rb2b.simd.v2 = (s1 >>> 4) ++ seam01 ∧ rb2b.simd.v3 = (s2 >>> 16) ++ (s2 >>> 8) ∧
          rb2b.simd.v4 = s2 ++ (s1 >>> 44) ∧ rb2b.simd.v5 = (s4 >>> 8) ++ s4 ∧
          rb2b.simd.v6 = (s4 >>> 40) ++ (s4 >>> 32) ∧ rb2b.simd.v7 = seam23 ++ (s2 >>> 40) ∧
          rb2b.simd.v16 = (s4 >>> 24) ++ (s4 >>> 16) ∧ rb2b.simd.v17 = (s2 >>> 32) ++ (s2 >>> 24) ∧
          rb2b.simd.v18 = (s0 >>> 40) ++ (s0 >>> 32) ∧ rb2b.simd.v19 = (s0 >>> 24) ++ (s0 >>> 16) ∧
          rb2b.simd.v20 = (s0 >>> 8) ++ s0 ∧ rb2b.simd.v22 = (s3 >>> 44) ++ (s3 >>> 36) ∧
          rb2b.simd.v23 = (s3 >>> 12) ++ (s3 >>> 4) ∧ rb2b.simd.v24 = (s3 >>> 28) ++ (s3 >>> 20) ∧
          UpperCS25 rb rb2b⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb2b ∗ cst16PtsTo2 pl) := by
  intro s3 seam23 s4; dsimp only [ReachesAt, cst16PtsTo2]
  rcases hro with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  have hrb : rb = { rb with
      sp := sp - 64#64, x8 := d4_add, x9 := s0, x10 := s1, x11 := seam01, x12 := s2,
      x19 := sretPtr, x21 := r3,
      simd := { rb.simd with
        v0 := 0xffffffffffffffdcffffffffffffffe4#128, v1 := 0xffffffffffffffecfffffffffffffff4#128,
        v2 := 0xfffffffffffffffc0000000000000000#128, v3 := 0xfffffffffffffff0fffffffffffffff8#128,
        v4 := 0x0000000000000000ffffffffffffffd4#128,
        v5 := s1 ++ s1, v6 := 0#64 ++ seam01, v18 := s0 ++ s0 } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
    rcases simd; dsimp only at *
    subst hr_sp hr19 hr8 hr9 hr10 hr11 hr12 hr21 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv18; rfl
  rw [hrb]
  sym_chunk_steps (chunk := 16, latch := false) to 0x2e0
  simp only [dup2d_append_zero, zext128_eq_append, ins2d_1_append, ubfx_48_4_norm,
    ushl2d_sym_36_28, ushl2d_sym_20_12, ushl2d_sym_4_0, ushl2d_sym_16_8, ushl2d_sym_0_44,
    ushl2d_sym_8_0, ushl2d_sym_40_32, ushl2d_sym_0_40, ushl2d_sym_24_16, ushl2d_sym_32_24,
    ushl2d_sym_44_36, ushl2d_sym_12_4, ushl2d_sym_28_20]
  refine close_chunk (AtomSep.pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩
    (by sep_cancel))

private theorem add_epilogue_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp sretPtr s0 s1 s2 s3 s4 : BitVec 64)
    {x19 x20 x21 x22 x23 x24 x29 x30 : BitVec 64}
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 64 ≤ sp.toNat) (_hsret_bnd : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 64#64) (hr19 : rb.x19 = sretPtr)
    (hv0 : rb.simd.v0 = (s1 >>> 36) ++ (s1 >>> 28)) (hv1 : rb.simd.v1 = (s1 >>> 20) ++ (s1 >>> 12))
    (hv2 : rb.simd.v2 = (s1 >>> 4) ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)))
    (hv3 : rb.simd.v3 = (s2 >>> 16) ++ (s2 >>> 8)) (hv4 : rb.simd.v4 = s2 ++ (s1 >>> 44))
    (hv5 : rb.simd.v5 = (s4 >>> 8) ++ s4) (hv6 : rb.simd.v6 = (s4 >>> 40) ++ (s4 >>> 32))
    (hv7 : rb.simd.v7 = (((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4))) ++ (s2 >>> 40))
    (hv16 : rb.simd.v16 = (s4 >>> 24) ++ (s4 >>> 16)) (hv17 : rb.simd.v17 = (s2 >>> 32) ++ (s2 >>> 24))
    (hv18 : rb.simd.v18 = (s0 >>> 40) ++ (s0 >>> 32)) (hv19 : rb.simd.v19 = (s0 >>> 24) ++ (s0 >>> 16))
    (hv20 : rb.simd.v20 = (s0 >>> 8) ++ s0) (hv22 : rb.simd.v22 = (s3 >>> 44) ++ (s3 >>> 36))
    (hv23 : rb.simd.v23 = (s3 >>> 12) ++ (s3 >>> 4)) (hv24 : rb.simd.v24 = (s3 >>> 28) ++ (s3 >>> 20)) :
    ReachesAt onExit
      (pl.atomAddr scalarRefAddAtom.id + 0x2e0#64)
      (pl.atomAddr scalarRefAddAtom.id + 0x32c#64)
      (CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb ∗ ptsToUninit sretPtr 32 ∗
        ptsToU64 (sp - 64#64) .full x29 ∗ ptsToU64 (sp - 64#64 + 8#64) .full x30 ∗
        ptsToU64 (sp - 64#64 + 16#64) .full x24 ∗ ptsToU64 (sp - 64#64 + 24#64) .full x23 ∗
        ptsToU64 (sp - 64#64 + 32#64) .full x22 ∗ ptsToU64 (sp - 64#64 + 40#64) .full x21 ∗
        ptsToU64 (sp - 64#64 + 48#64) .full x20 ∗ ptsToU64 (sp - 64#64 + 56#64) .full x19)
      (sepExists fun rb_end : MachineRegs =>
        ⌜rb_end.sp = sp ∧ rb_end.x29 = x29 ∧ rb_end.x30 = x30 ∧ rb_end.x19 = x19 ∧
          rb_end.x20 = x20 ∧ rb_end.x21 = x21 ∧ rb_end.x22 = x22 ∧ rb_end.x23 = x23 ∧
          rb_end.x24 = x24 ∧ UpperCS25 rb rb_end⌝ ∗
        CodeAtomLoaded scalarRefAddAtom pl ∗ regsOwn rb_end ∗
        ptsTo sretPtr .full (scalar52PackedList ⟨s0, s1, s2, s3, s4⟩) ∗
        ptsToUninit (sp - 64#64) 64) := by
  dsimp only [ReachesAt]
  have hrb : rb = { rb with sp := sp - 64#64, x19 := sretPtr, simd := { rb.simd with
        v0 := (s1 >>> 36) ++ (s1 >>> 28), v1 := (s1 >>> 20) ++ (s1 >>> 12),
        v2 := (s1 >>> 4) ++ ((s0 >>> 48 &&& 15#64) ||| (s1 <<< 4)), v3 := (s2 >>> 16) ++ (s2 >>> 8),
        v4 := s2 ++ (s1 >>> 44), v5 := (s4 >>> 8) ++ s4, v6 := (s4 >>> 40) ++ (s4 >>> 32),
        v7 := (((s2 >>> 48 &&& 15#64) ||| (s3 <<< 4))) ++ (s2 >>> 40),
        v16 := (s4 >>> 24) ++ (s4 >>> 16), v17 := (s2 >>> 32) ++ (s2 >>> 24),
        v18 := (s0 >>> 40) ++ (s0 >>> 32), v19 := (s0 >>> 24) ++ (s0 >>> 16),
        v20 := (s0 >>> 8) ++ s0, v22 := (s3 >>> 44) ++ (s3 >>> 36),
        v23 := (s3 >>> 12) ++ (s3 >>> 4), v24 := (s3 >>> 28) ++ (s3 >>> 20) } } := by
    rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
    rcases simd; dsimp only at *
    subst hr_sp hr19 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv16 hv17 hv18 hv19 hv20 hv22 hv23 hv24; rfl
  rw [hrb]; sym_chunk_steps (chunk := 16, latch := false) to 0x32c; dsimp only [ptsToU64]
  sep_rw [ptsTo_uninit_of_full (sp - 64#64) (Arm64.leBytes64 x29),
          ptsTo_uninit_of_full (sp - 64#64 + 8#64) (Arm64.leBytes64 x30),
          ptsTo_uninit_of_full (sp - 64#64 + 16#64) (Arm64.leBytes64 x24),
          ptsTo_uninit_of_full (sp - 64#64 + 24#64) (Arm64.leBytes64 x23),
          ptsTo_uninit_of_full (sp - 64#64 + 32#64) (Arm64.leBytes64 x22),
          ptsTo_uninit_of_full (sp - 64#64 + 40#64) (Arm64.leBytes64 x21),
          ptsTo_uninit_of_full (sp - 64#64 + 48#64) (Arm64.leBytes64 x20),
          ptsTo_uninit_of_full (sp - 64#64 + 56#64) (Arm64.leBytes64 x19)]
  simp only [len_leBytes64, AtomSep.evalSimdPermuteVal_uzp1_16b,
    AtomSep.evalSimdPermuteVal_uzp1_8h, AtomSep.evalSimdPermuteVal_uzp1_4s]
  generalize hrb_out :
    (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_out
  refine close_chunk_rb rb_out ?_; subst hrb_out
  refine AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {}⟩ ?_
  rw [← wide_uzp1_trees_eq_packedList s0 s1 s2 s3 s4, ptsToUninit_64_u64 (sp - 64#64)]
  sep_cancel

/-! ## 6. Contracts -/

/-- Atom-addressed `AbiCallOk` contract for `<&Scalar as Add>::add`. -/
theorem scalar_ref_add_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : ScalarAddPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scalarRefAddAtom.id)
      (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) := by
  have hc_add : ScalarAddLoadedCtx pl ⊢ CodeAtomLoaded scalarRefAddAtom pl := by
    unfold ScalarAddLoadedCtx; sep_cancel
  have hc_bb : ScalarAddLoadedCtx pl ⊢
      CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl := by
    unfold ScalarAddLoadedCtx; sep_cancel
  have hbb_1a0 : AbiCallOk onExit
      (pl.callTarget scalarRefAddAtom.id 0x1a0
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      (ScalarAddLoadedCtx pl) subtleBlackBoxU8Spec := by
    have hsym' : pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" =
        pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id :=
      _hpl.sym_black_box
    simpa [LinkPlacement.callTarget, _hpl.ven_ref_add, LinkPlacement.targetBase, hsym'] using
      AbiCallOk.mono_ctx hc_bb (subtle_black_box_u8_atom_ok onExit pl)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [scalarAddSpec]
  sym_open_inv as ⟨hx0, hx1, hx8, ha_len, hb_len, haL, hbL, ha_bnd, hb_bnd, hsret_bnd⟩
  obtain ⟨a0, a1, a2, a3, rfl⟩ := exists_u64x4_of_len32 ha_len
  obtain ⟨b0, b1, b2, b3, rfl⟩ := exists_u64x4_of_len32 hb_len
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx1 hx8 hsp; subst x0 x1 x8
  let rbInit : MachineRegs :=
    { x0 := aPtr, x1 := bPtr, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
      x8 := sretPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
      x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
      x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
      x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
  have hctx_all : ScalarAddLoadedCtx pl ⊢
      ⌜AddRoOk1 pl ∧ AddRoOk2 pl⌝ ∗ ScalarAddLoadedCtx pl ∗
      CodeAtomLoaded scalarRefAddAtom pl ∗ cst16PtsTo1 pl ∗ cst16PtsTo2 pl := by
    refine Entails.trans (Entails.of_eq (AtomSep.pers_dup _))
      (Entails.trans (AtomSep.sepConj_mono_right _ (Entails.trans (Entails.of_eq (AtomSep.pers_dup _))
        (AtomSep.sepConj_mono hc_add (add_ro_ent pl)))) (by sep_perm))
  refine Reaches.mono_pre (Entails.trans (AtomSep.sepConj_mono_left _ hctx_all) (by sep_perm)) ?_
  sym_open_inv as ⟨hro1, hro2⟩
  rw [ptsTo_leBytes64_x4 aPtr dqA a0 a1 a2 a3, ptsTo_leBytes64_x4 bPtr dqB b0 b1 b2 b3]
  sym_stack_alloc 64; dsimp only at hsp_bound
  have hsp64 : 64 ≤ sp.toNat := by omega
  stack_frame split (sp - 64#64) [16, 16, 16, 16]
  sym_block to 0x018; simp only [ptsTo_pair64_split, BitVec.add_assoc]
  generalize hrb0 :
    (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb0
  have hup0 : UpperCS25 rbInit rb0 := by rw [← hrb0]; exact {}
  refine apply_chunk (add_unpack_sub_reaches onExit pl rb0 sp aPtr bPtr sretPtr dqA dqB
    a0 a1 a2 a3 b0 b1 b2 b3 haL hbL ha_bnd hb_bnd
    (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]) (by rw [← hrb0]))
    (by sep_cancel; exact Entails.rfl) ?_
  clear hrb0
  sym_open_inv as ⟨rb1, u, d, h1_sp, h1_29, h1_19, h1_0, h1_20, h1_21, h1_22, h1_23, h1_24, hup1,
    hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, hd0, hd1, hd2, hd3, hd4⟩
  have hup01 := hup0.trans hup1; clear hup0 hup1
  rcases rb1 with ⟨bx0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    bx19, bx20, bx21, bx22, bx23, bx24, _, _, _, _, bx29, _, bsp, _, _, _⟩
  dsimp only at h1_sp h1_29 h1_19 h1_0 h1_20 h1_21 h1_22 h1_23 h1_24
  subst bsp bx29 bx19 bx0 bx20 bx21 bx22 bx23 bx24
  sym_call hbb_1a0
  have hup_bb := UpperCS25.of_calleeSaved ‹CalleeSavedPreserved _ _›
  clear ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hx0_bb⟩; rw [hx0_bb]
  generalize hrb_bb :
    (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_bb
  have hup02 : UpperCS25 rbInit rb_bb := by
    rw [← hrb_bb]; exact
      { x25_eq := hup01.x25_eq, x26_eq := hup01.x26_eq,
        x27_eq := hup01.x27_eq, x28_eq := hup01.x28_eq,
        d8_eq := hup_bb.d8_eq.trans hup01.d8_eq, d9_eq := hup_bb.d9_eq.trans hup01.d9_eq,
        d10_eq := hup_bb.d10_eq.trans hup01.d10_eq, d11_eq := hup_bb.d11_eq.trans hup01.d11_eq,
        d12_eq := hup_bb.d12_eq.trans hup01.d12_eq, d13_eq := hup_bb.d13_eq.trans hup01.d13_eq,
        d14_eq := hup_bb.d14_eq.trans hup01.d14_eq, d15_eq := hup_bb.d15_eq.trans hup01.d15_eq }
  clear hup01 hup_bb
  refine apply_chunk (add_pack1_reaches onExit pl rb_bb sp sretPtr d hro1
    (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb])
    (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]))
    (by dsimp only [cst16PtsTo1]; sep_cancel; exact Entails.rfl) ?_
  clear hrb_bb
  sym_open_inv as ⟨rb2a, h2a_sp, h2a_19, h2a_8, h2a_9, h2a_10, h2a_11, h2a_12, h2a_21,
    hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv18, hup2a⟩
  have hup03 := hup02.trans hup2a; clear hup02 hup2a
  refine apply_chunk (add_pack2_reaches onExit pl rb2a sp sretPtr _ _ _ _ _ _ hro2
    h2a_sp h2a_19 h2a_8 h2a_9 h2a_10 h2a_11 h2a_12 h2a_21 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv18)
    (by dsimp only [cst16PtsTo2]; sep_cancel; exact Entails.rfl) ?_
  clear h2a_sp h2a_19 h2a_8 h2a_9 h2a_10 h2a_11 h2a_12 h2a_21 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv18
  sym_open_inv as ⟨rb2b, h2b_sp, h2b_19, gw0, gw1, gw2, gw3, gw4, gw5, gw6, gw7,
    gw16, gw17, gw18, gw19, gw20, gw22, gw23, gw24, hup2b⟩
  have hup04 := hup03.trans hup2b; clear hup03 hup2b
  refine apply_chunk (add_epilogue_reaches onExit pl rb2b sp sretPtr _ _ _ _ _
    hsp hsp64 hsret_bnd h2b_sp h2b_19 gw0 gw1 gw2 gw3 gw4 gw5 gw6 gw7
    gw16 gw17 gw18 gw19 gw20 gw22 gw23 gw24)
    (by sep_cancel; exact Entails.rfl) ?_
  clear h2b_sp h2b_19 gw0 gw1 gw2 gw3 gw4 gw5 gw6 gw7 gw16 gw17 gw18 gw19 gw20 gw22 gw23 gw24
  sym_open_inv as ⟨rb_end, he_sp, he_29, he_30, he_19, he_20, he_21, he_22, he_23, he_24, hup_end⟩
  have hup_all := hup04.trans hup_end; clear hup04 hup_end
  let mask := 0#64 - (((d.l4 >>> 63).truncate 8).zeroExtend 64)
  let s0 := (mask &&& 0x2631a5cf5d3ed#64) + (d.l0 &&& 0x000f_ffff_ffff_ffff#64)
  let s1 := ((mask &&& 0xdea2f79cd6581#64) + (d.l1 &&& 0x000f_ffff_ffff_ffff#64)) + (s0 >>> 52)
  let s2 := ((d.l2 &&& 0x000f_ffff_ffff_ffff#64) + (mask &&& 0x14def9#64)) + (s1 >>> 52)
  let s3 := (d.l3 &&& 0x000f_ffff_ffff_ffff#64) + (s2 >>> 52)
  let s4 := (d.l4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
  let out : Scalar52 := ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
    s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64,
    s4 &&& 0x000f_ffff_ffff_ffff#64⟩
  obtain ⟨hcan, hout_mod, hs0, hs1, hs2, hs3, hs4⟩ := condSubL_spec
    hu0 hu1 hu2 hu3 hu4 hu_lt hd0 hd1 hd2 hd3 hd4 rfl rfl rfl rfl rfl (BitVec.add_comm _ _)
    (by dsimp only [s1]; rw [BitVec.add_assoc, BitVec.add_comm _ (s0 >>> 52), ← BitVec.add_assoc])
    rfl rfl rfl (out := out) rfl
  dsimp only [mask52]
  rw [scalar52PackedList_unmasked_eq_natToLeBytes32 hcan hs0 hs1 hs2 hs3 hs4, hout_mod, hu_val,
      ← leBytesToNat_leBytes64_x4_eq a0 a1 a2 a3, ← leBytesToNat_leBytes64_x4_eq b0 b1 b2 b3]
  have hcs_final : CalleeSavedPreserved rbInit rb_end :=
    hup_all.to_calleeSaved he_19 he_20 he_21 he_22 he_23 he_24 he_29 he_sp
  rcases rb_end with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ex19, ex20, ex21, ex22, ex23, ex24, ex25, ex26, ex27, ex28, ex29, ex30, esp, _, _, _⟩
  rcases hcs_final with
    ⟨_, _, _, _, _, _, hex25, hex26, hex27, hex28, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  dsimp only [rbInit] at he_sp he_29 he_30 he_19 he_20 he_21 he_22 he_23 he_24
  dsimp only [rbInit] at hex25 hex26 hex27 hex28 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  subst esp ex29 ex30 ex19 ex20 ex21 ex22 ex23 ex24 ex25 ex26 ex27 ex28
  sym_stack_free
  rw [← ptsTo_leBytes64_x4 aPtr dqA a0 a1 a2 a3, ← ptsTo_leBytes64_x4 bPtr dqB b0 b1 b2 b3]
  sym_ret

/-- Symbol-addressed `<&Scalar as Add>::add` contract (`0-sorry` wrapper). -/
theorem scalar_ref_add_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarAddPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarRefAddSym)
      (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) := by
  rw [hpl.sym_ref_add]
  exact scalar_ref_add_atom_ok hpl aPtr bPtr sretPtr dqA dqB a b

/-- `0-sorry` 1-instruction tail-jump contract for `<Scalar as Add>::add` (`b <&Scalar as Add>::add`). -/
theorem scalar_val_add_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarAddPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scalarValAddAtom.id)
      (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) := by
  have hcode : ScalarAddLoadedCtx pl ⊢ CodeAtomLoaded scalarValAddAtom pl := by
    unfold ScalarAddLoadedCtx; sep_cancel
  have htarget :
      pl.callTarget scalarValAddAtom.id 0 (.sym scalarRefAddSym false) =
        pl.symAddr scalarRefAddSym := by
    simp [LinkPlacement.callTarget, hpl.ven_val_add, LinkPlacement.targetBase]
  have hcallee :
      AbiCallOk onExit (pl.callTarget scalarValAddAtom.id 0 (.sym scalarRefAddSym false))
        (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) :=
    htarget ▸ scalar_ref_add_sym_ok hpl aPtr bPtr sretPtr dqA dqB a b
  apply AbiCallOk.of_exact_stack; intro rb hsp
  rw [← BitVec.add_zero (pl.atomAddr scalarValAddAtom.id)]
  refine Reaches.mono_pre
    (P' := ScalarAddLoadedCtx pl ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp 128 ∗
      (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b).pre rb ∗ emp)
    (by dsimp only [scalarAddSpec]; sep_perm) ?_
  refine step_atom_tail_jump26_conseq (atom := scalarValAddAtom) (off := 0)
    (r := { offset := 0, kind := .jump26, target := .sym scalarRefAddSym false, addend := 0 })
    (rb0 := rb) (rb := rb) (cap := 128) (spec := scalarAddSpec aPtr bPtr sretPtr dqA dqB a b)
    (R := emp) hcode (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl
    {} hsp (Nat.le_refl 128) hcallee ?_
  intro _ _; dsimp only [scalarAddSpec]; sep_perm

/-- Symbol-addressed `<Scalar as Add>::add` contract (`0-sorry` wrapper). -/
theorem scalar_val_add_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ScalarAddPlacement pl)
    (aPtr bPtr sretPtr : BitVec 64) (dqA dqB : Dfrac) (a b : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarValAddSym)
      (ScalarAddLoadedCtx pl) (scalarAddSpec aPtr bPtr sretPtr dqA dqB a b) := by
  rw [hpl.sym_val_add]
  exact scalar_val_add_atom_ok hpl aPtr bPtr sretPtr dqA dqB a b

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd
