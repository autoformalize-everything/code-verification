/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarLowIR
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.IR.SimdLib
import GeneratedLean.VDec.ScalarFromBytesWideDecomp

/-!
# Verification of `<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order_wide` (`ScalarWide`)

Proves `0-sorry` `AbiCallOk` specifications (`scalar_from_bytes_mod_order_wide_atom_ok`,
`scalar_from_bytes_mod_order_wide_sym_ok`, and `scalar_from_bytes_mod_order_wide_sym_stack_ok`)
for the 284-instruction wide 512-bit modular reduction
`<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order_wide` via `ProofLib.VDec` `LowIR`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists sepConj_mono sepConj_mono_left sepConj_mono_right
  sepConj_elim_right pure_sepConj_intro_left ptsTo_uninit_of_full ptsToUninit_add
  bupd_intro bupd_sepConj)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (Scalar52 pow2_260 rInvModL rInvModL_spec
  pow2_260_mod_L pow2_520_mod_L scalar52Val scalar52Bytes scalar52PtsTo
  ptsTo_scalar52Bytes_eq Scalar52Canonical scalar52RR scalar52RModL
  scalar52RR_canonical scalar52RModL_canonical mul_lt_pow2_260_edOrderL_of_canonical_right
  uxtb_uxtb_eq condSubL_spec d2_sub_norm)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mont (scalar52MontgomeryMulSpec
  scalar52_montgomery_mul_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (ro_u128 ro_s52
  exists_u64x8_of_len64 wideLoW64 wideHiW64 wideLoW64_limbs52 wideHiW64_bounded
  leBytesToNat_leBytes64_x8_eq wide_uzp1_trees_eq_packedList
  scalar52PackedList scalar52PackedList_unmasked_eq_natToLeBytes32 scalar52_add_limbs_spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarLowIR (evalDup2d_eq evalIns2d1_eq
  ubfm64_48_51_eq ushl_vdec_4_0 ushl_vdec_0_44 ushl_vdec_16_8 ushl_vdec_36_28 ushl_vdec_20_12
  ushl_vdec_24_16 ushl_vdec_8_0 ushl_vdec_40_32 ushl_vdec_0_40 ushl_vdec_32_24 ushl_vdec_28_20
  ushl_vdec_12_4 ushl_vdec_44_36)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Generated.Crypto (
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom
  rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom
  curve25519_dalek_cst16_off0Atom curve25519_dalek_cst16_off10Atom curve25519_dalek_cst16_off20Atom
  curve25519_dalek_cst16_off30Atom curve25519_dalek_cst16_off40Atom curve25519_dalek_cst16_off50Atom
  curve25519_dalek_cst16_off60Atom curve25519_dalek_cst16_off70Atom curve25519_dalek_cst16_off80Atom
  curve25519_dalek_cst16_off90Atom curve25519_dalek_cst16_offa0Atom curve25519_dalek_cst16_offb0Atom
  curve25519_dalek_cst16_offc0Atom)
open GeneratedLean.VDec.ScalarFromBytesWideDecomp (
  scalarFromBytesWideMachCFG scalarFromBytesWideHints scalarFromBytesWideIR
  scalarFromBytesWide_decompiled scalarFromBytesWide_all64 scalarFromBytesWide_noVen)
open VDec.IR (CalleeEnv allocasUninit wpOps wpOps_pure_left wpOps_call0
  evalSimdPermuteVal_uzp1_16b evalSimdPermuteVal_uzp1_8h evalSimdPermuteVal_uzp1_4s)
open VDec.Lift (calleeEnvOfList abiCallSpec CalleeAbiEnv calleeAbiEnv_ofList
  calleeEntryOk_abi_target abiCallOk_conseq_ctx
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16 irFnOkWith_abiSret1)

/-! ## 1. Exported Symbol Name, Loaded Context, Placement, & `AbiSpec` -/

/-- Mangled symbol name for `<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order_wide`. -/
@[expose] def scalarFromBytesModOrderWideSym : String :=
  "_RNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wide"

/-- Persistent loaded `.text` (3 `CodeAtom`s) and `.rodata` (15 `ObjDataAtom`s) context for
    `Scalar::from_bytes_mod_order_wide`. -/
@[expose] def ScalarWideLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom pl ∗
  CodeAtomLoaded rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom pl ∗
  CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_16Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_17Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off0Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off10Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off20Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off30Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off40Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off50Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off60Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off70Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_off80Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_off90Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_offa0Atom pl ∗ RODataAtomLoaded curve25519_dalek_cst16_offb0Atom pl ∗
  RODataAtomLoaded curve25519_dalek_cst16_offc0Atom pl

instance instSepPersistentScalarWideLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ScalarWideLoadedCtx pl) := by
  unfold ScalarWideLoadedCtx; infer_instance

/-- Linker symbol and veneer placement invariants for `Scalar::from_bytes_mod_order_wide` and its
    callees (`Scalar52::montgomery_mul`, `subtle::black_box::<u8>`). -/
structure ScalarWidePlacement (pl : LinkPlacement) : Prop where
  sym_wide : pl.symAddr scalarFromBytesModOrderWideSym =
    pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id := by decide
  sym_mont_mul : pl.symAddr "_RNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mul" =
    pl.atomAddr rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.id := by decide
  sym_black_box : pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" =
    pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide
  ven_wide_1f0 : pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id 0x1f0 = none := by decide
  ven_wide_218 : pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id 0x218 = none := by decide
  ven_wide_2dc : pl.veneerAt rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id 0x2dc = none := by decide
  ven_mont_4a4 : pl.veneerAt rNvMs2_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u646scalarNtB5_8Scalar5214montgomery_mulAtom.id 0x4a4 = none := by decide

/-- Parameterized-stack AAPCS64 contract for `Scalar::from_bytes_mod_order_wide(in_x0, sret_x8)`. -/
@[expose] def scalarFromBytesModOrderWideStackSpec (stackNeed : Nat)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = inPtr ∧ rb.x8 = sretPtr ∧ bs.length = 64 ∧
      inPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

/-- Exact-stack (`448`B = `192`B frame + `256`B `Scalar52::montgomery_mul`) AAPCS64 contract for
    `Scalar::from_bytes_mod_order_wide(in_x0, sret_x8)`. -/
@[expose] def scalarFromBytesModOrderWideSpec
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec :=
  scalarFromBytesModOrderWideStackSpec 448 inPtr sretPtr dq bs

/-! ## 2. Local `.rodata`, Alloca Framing, & Wide-Reduction Helpers -/

private theorem wide_mont_add_mod_eq {lo hi loRed hiRed out : Scalar52} {bs : List (BitVec 8)}
    (hbs : leBytesToNat bs = scalar52Val lo + scalar52Val hi * pow2_260)
    (hlo : scalar52Val loRed = (scalar52Val lo * scalar52Val scalar52RModL * rInvModL) % edOrderL)
    (hhi : scalar52Val hiRed = (scalar52Val hi * scalar52Val scalar52RR * rInvModL) % edOrderL)
    (hout : scalar52Val out = (scalar52Val loRed + scalar52Val hiRed) % edOrderL) :
    scalar52Val out = leBytesToNat bs % edOrderL := by
  have hlo_mod : scalar52Val loRed % edOrderL = scalar52Val lo % edOrderL := by
    rw [hlo, Nat.mod_mod, ← pow2_260_mod_L, ← Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod,
        Nat.mul_assoc, ← Nat.mul_mod_mod (scalar52Val lo), rInvModL_spec, Nat.mul_one]
  have hhi_mod : scalar52Val hiRed % edOrderL = (scalar52Val hi * pow2_260) % edOrderL := by
    rw [hhi, Nat.mod_mod, ← pow2_520_mod_L, ← Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
    simp only [Nat.mul_assoc]
    rw [← Nat.mul_assoc (scalar52Val hi) pow2_260, ← Nat.mul_mod_mod (scalar52Val hi * pow2_260),
        rInvModL_spec, Nat.mul_one]
  rw [hout, Nat.add_mod, hlo_mod, hhi_mod, ← Nat.add_mod, ← hbs]

private abbrev wideAtom :=
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom
private abbrev wideCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl scalarFromBytesWideMachCFG.symSigs
    [ fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec,
      fun s => ∃ o a b dqA dqB x y, s = abiCallSpec 3 0 (scalar52MontgomeryMulSpec o a b dqA dqB x y) ]

private def wideRoPtsTo (pl : LinkPlacement) : SepProp :=
  let sa := (wideCallees pl).symAddr
  ptsTo (sa 3) .discarded (scalar52Bytes scalar52RR) ∗
  ptsTo (sa 2) .discarded (scalar52Bytes scalar52RModL) ∗
  ptsToU128 (sa 4) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (sa 5) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (sa 6) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (sa 7) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (sa 8) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
  ptsToU128 (sa 9) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (sa 10) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (sa 13) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (sa 12) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (sa 11) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (sa 14) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (sa 16) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (sa 15) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

private theorem scalarWideLoadedCtx_roPtsTo (pl : LinkPlacement) :
    ScalarWideLoadedCtx pl ⊢ wideRoPtsTo pl := by
  have hsym : ∀ (i : Nat) (id : AtomSep.ObjLink.AtomId),
      scalarFromBytesWideMachCFG.symSigs[i]? = some (.atom id 0, 0, 0) →
      (wideCallees pl).symAddr i = pl.atomAddr id := fun i id h => by
    simp [wideCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, h, LinkPlacement.targetBase]
  unfold ScalarWideLoadedCtx wideRoPtsTo; dsimp only
  rw [hsym 2 _ rfl, hsym 3 _ rfl, hsym 4 _ rfl, hsym 5 _ rfl, hsym 6 _ rfl, hsym 7 _ rfl, hsym 8 _ rfl,
      hsym 9 _ rfl, hsym 10 _ rfl, hsym 11 _ rfl, hsym 12 _ rfl, hsym 13 _ rfl, hsym 14 _ rfl,
      hsym 15 _ rfl, hsym 16 _ rfl]
  refine sepConj_elim_right _ _ |>.trans (sepConj_elim_right _ _ |>.trans (sepConj_elim_right _ _ |>.trans ?_))
  refine sepConj_mono (ro_s52 _ _) (sepConj_mono (ro_s52 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (ro_u128 _ _))))))))))))))

private theorem ptsToU128_append64 (p : BitVec 64) (dq : Dfrac) (hi lo : BitVec 64) :
    ptsToU128 p dq (hi ++ lo) = (ptsToU64 p dq lo ∗ ptsToU64 (p + 8#64) dq hi) := by
  have heq : Arm64.leBytes128 (hi ++ lo) = Arm64.leBytes64 lo ++ Arm64.leBytes64 hi := by
    dsimp only [Arm64.leBytes128]; congr 1 <;> (congr 1; bv_bits)
  dsimp only [ptsToU128, ptsToU64]
  rw [heq, AtomSep.ptsTo_append (by simp), show (Arm64.leBytes64 lo).length = 8 by rfl]

private theorem ptsTo_scalar52Bytes_q128 (p : BitVec 64) (dq : Dfrac) (s : Scalar52) :
    ptsTo p dq (scalar52Bytes s) =
      (ptsToU128 p dq (s.l1 ++ s.l0) ∗ ptsToU128 (p + 16#64) dq (s.l3 ++ s.l2) ∗ ptsToU64 (p + 32#64) dq s.l4) := by
  rw [ptsTo_scalar52Bytes_eq]; dsimp only [scalar52PtsTo]
  rw [ptsToU128_append64, ptsToU128_append64]; simp only [BitVec.add_assoc]
  apply Entails.antisymm <;> sep_cancel

private theorem ptsTo_scalar52Bytes_split64 (p : BitVec 64) (dq : Dfrac) (s : Scalar52) :
    ptsTo p dq (scalar52Bytes s) =
      (ptsToU64 p dq s.l0 ∗ ptsToU64 (p + 8#64) dq s.l1 ∗ ptsToU64 (p + 16#64) dq s.l2 ∗
       ptsToU64 (p + 24#64) dq s.l3 ∗ ptsToU64 (p + 32#64) dq s.l4) := by
  rw [ptsTo_scalar52Bytes_eq]; rfl

private theorem ptsToU64_uninit (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64, show (Arm64.leBytes64 v).length = 8 from rfl] using ptsTo_uninit_of_full p (Arm64.leBytes64 v)

private theorem ptsToU128_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 := by
  simpa [ptsToU128, show (Arm64.leBytes128 v).length = 16 from rfl] using ptsTo_uninit_of_full p (Arm64.leBytes128 v)

private theorem ptsTo_s52_q128_uninit (p : BitVec 64) (v0 v1 : BitVec 128) (v2 : BitVec 64) :
    (ptsToU128 p .full v0 ∗ ptsToU128 (p + 16#64) .full v1 ∗ ptsToU64 (p + 32#64) .full v2) ⊢
      |==> ptsToUninit p 40 := by
  have hs : ptsToUninit p 40 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8) := by
    change ptsToUninit p (16 + (16 + 8)) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  rw [hs]
  exact (sepConj_mono (ptsToU128_uninit _ _) (sepConj_mono (ptsToU128_uninit _ _) (ptsToU64_uninit _ _))).trans
    ((sepConj_mono_right _ (bupd_sepConj _ _)).trans (bupd_sepConj _ _))

private theorem wide_free_ab (base : BitVec 64) (loRed hiRed : Scalar52) :
    (ptsToU64 base .full loRed.l0 ∗ ptsToU64 (base + 8#64) .full loRed.l1 ∗
     ptsToU64 (base + 16#64) .full loRed.l2 ∗ ptsToU64 (base + 24#64) .full loRed.l3 ∗
     ptsToU64 (base + 32#64) .full loRed.l4 ∗ ptsToUninit (base + 40#64) 8 ∗
     ptsToU64 (base + 48#64) .full hiRed.l0 ∗ ptsToU64 (base + 48#64 + 8#64) .full hiRed.l1 ∗
     ptsToU64 (base + 64#64) .full hiRed.l2 ∗ ptsToU64 (base + 64#64 + 8#64) .full hiRed.l3 ∗
     ptsToU64 (base + 80#64) .full hiRed.l4 ∗
     ptsToU128 (base + 88#64) .full (hiRed.l1 ++ hiRed.l0) ∗
     ptsToU128 (base + 104#64) .full (hiRed.l3 ++ hiRed.l2) ∗
     ptsToU64 (base + 120#64) .full hiRed.l4) ⊢ |==> ptsToUninit base 128 := by
  have h128 : ptsToUninit base 128 =
      (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8 ∗
       ptsToUninit (base + 24#64) 8 ∗ ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 8 ∗
       ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 48#64 + 8#64) 8 ∗
       ptsToUninit (base + 64#64) 8 ∗ ptsToUninit (base + 64#64 + 8#64) 8 ∗
       ptsToUninit (base + 80#64) 8 ∗ ptsToUninit (base + 88#64) 16 ∗
       ptsToUninit (base + 104#64) 16 ∗ ptsToUninit (base + 120#64) 8) := by
    change ptsToUninit base (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (16 + (16 + 8))))))))))))) = _
    iterate 13 rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [h128]
  refine (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (ptsToU64_uninit _ _)
    (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (ptsToU64_uninit _ _)
    (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (bupd_intro _)
    (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (ptsToU64_uninit _ _)
    (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (ptsToU64_uninit _ _)
    (sepConj_mono (ptsToU64_uninit _ _) (sepConj_mono (ptsToU128_uninit _ _)
    (sepConj_mono (ptsToU128_uninit _ _) (ptsToU64_uninit _ _)))))))))))))).trans ?_
  iterate 13 refine (sepConj_mono_right _ ?_).trans (bupd_sepConj _ _)
  exact Entails.rfl

private theorem wide_pack_ent {sretPtr inPtr ab0 : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {v0 v1 : BitVec 128} {R : SepProp}
    (hR : R ⊢ ptsTo inPtr dq bs ∗ ptsToUninit ab0 128)
    (hv : Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1 = natToLeBytes 32 (leBytesToNat bs % edOrderL)) :
    ptsTo sretPtr .full (Arm64.leBytes128 v0) ∗ ptsTo (sretPtr + 16#64) .full (Arm64.leBytes128 v1) ∗ R ⊢
      (ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))) ∗
        ptsToUninit ab0 128 ∗ emp := by
  have hmerge : ptsTo sretPtr .full (Arm64.leBytes128 v0) ∗ ptsTo (sretPtr + 16#64) .full (Arm64.leBytes128 v1) =
      ptsTo sretPtr .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) := by
    rw [AtomSep.ptsTo_append (by simp), show (Arm64.leBytes128 v0).length = 16 by rfl]
  rw [← AtomSep.sepConj_assoc, hmerge, hv]
  exact (sepConj_mono_right _ hR).trans (by sep_cancel)

private theorem take1_drop_le64 (w : BitVec 64) (rest : List (BitVec 8)) (j : Nat) (hj : j < 8) :
    ((Arm64.leBytes64 w ++ rest).drop j).take 1 = [BitVec.extractLsb' (8 * j) 8 w] := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem take1_drop_le64_nil (w : BitVec 64) (j : Nat) (hj : j < 8) :
    ((Arm64.leBytes64 w).drop j).take 1 = [BitVec.extractLsb' (8 * j) 8 w] := by
  simpa using take1_drop_le64 w [] j hj

private theorem drop7_le64 (w : BitVec 64) : (Arm64.leBytes64 w).drop 7 = [BitVec.extractLsb' 56 8 w] := rfl
private theorem take1_le64 (w : BitVec 64) (rest : List (BitVec 8)) :
    (Arm64.leBytes64 w ++ rest).take 1 = [BitVec.extractLsb' 0 8 w] := rfl

private theorem take2_le64 (w : BitVec 64) (rest : List (BitVec 8)) :
    Arm64.word16OfBytesLE ((Arm64.leBytes64 w ++ rest).take 2) 0 = w.truncate 16 := by
  dsimp only [Arm64.leBytes64, List.cons_append, List.take, Arm64.word16OfBytesLE, List.getD]; bv_bits

private theorem take2_le64_nil (w : BitVec 64) :
    Arm64.word16OfBytesLE ((Arm64.leBytes64 w).take 2) 0 = w.truncate 16 := by
  simpa using take2_le64 w []

private theorem take4_le64 (w : BitVec 64) (rest : List (BitVec 8)) :
    Arm64.word32OfBytesLE ((Arm64.leBytes64 w ++ rest).take 4) 0 = w.truncate 32 := by
  dsimp only [Arm64.leBytes64, List.cons_append, List.take, Arm64.word32OfBytesLE, List.getD]; bv_bits

private theorem bfm64_48_7_eq (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .BFM dst src 48 7 =
      (dst &&& ~~~(0xff#64 <<< 16)) ||| ((src &&& 0xff#64) <<< 16) := by
  simp [Arm64.evalBitfield]

private theorem bfm64_24_7_eq (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .BFM dst src 24 7 =
      (dst &&& ~~~(0xff#64 <<< 40)) ||| ((src &&& 0xff#64) <<< 40) := by
  simp [Arm64.evalBitfield]

private theorem drop_le64_ge (w : BitVec 64) (rest : List (BitVec 8)) (k : Nat) (hk : 8 ≤ k) :
    (Arm64.leBytes64 w ++ rest).drop k = rest.drop (k - 8) := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp [Arm64.leBytes64]; exact hk), List.nil_append]; rfl

private theorem wide_limbs_eq {bs : List (BitVec 8)} {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    (hbs_eq : bs = Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++
      (Arm64.leBytes64 w3 ++ (Arm64.leBytes64 w4 ++ (Arm64.leBytes64 w5 ++
      (Arm64.leBytes64 w6 ++ Arm64.leBytes64 w7))))))) :
    let b (k : Nat) : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((List.take 1 (List.drop k bs)).headD 0#8))
    let b63 : BitVec 64 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((List.drop 63 bs).headD 0#8))
    let u32 (k : Nat) : BitVec 64 := BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (List.take 4 (List.drop k bs)) 0)
    let u16 (k : Nat) : BitVec 32 := BitVec.zeroExtend 32 (Arm64.word16OfBytesLE (List.take 2 (List.drop k bs)) 0)
    (((BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (List.take 4 bs) 0) |||
        b 4 <<< 32 ||| b 5 <<< (40 % 64) ||| b 6 <<< 48) &&& 4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 w4).l0) ∧
    ((BitVec.truncate 64 (((u32 8 ||| b 12 <<< 32) ++
        (BitVec.zeroExtend 64 (Arm64.word32OfBytesLE (List.take 4 bs) 0) |||
          b 4 <<< 32 ||| b 5 <<< (40 % 64) ||| b 6 <<< 48 ||| b 7 <<< 56)) >>> (52 % 64)) &&& 4503599627370495#64) =
      (wideLoW64 w0 w1 w2 w3 w4).l1) ∧
    ((BitVec.truncate 64 ((u32 16 ++ (b 13 <<< (40 % 64) ||| b 14 <<< 48 ||| b 15 <<< 56)) >>> (40 % 64)) &&&
        4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 w4).l2) ∧
    (BitVec.truncate 64 ((BitVec.zeroExtend 64 (u16 24) ++
        (b 21 <<< (40 % 64) ||| b 20 <<< 32 ||| b 22 <<< 48 ||| b 23 <<< 56 ||| u32 16)) >>> (28 % 64)) =
      (wideLoW64 w0 w1 w2 w3 w4).l3) ∧
    ((BitVec.truncate 64 ((b 32 ++
        (b 26 <<< 16 ||| b 27 <<< 24 ||| b 28 <<< 32 ||| b 29 <<< (40 % 64) ||| b 30 <<< 48 ||| b 31 <<< 56)) >>> 16) &&&
        4503599627370495#64) = (wideLoW64 w0 w1 w2 w3 w4).l4) ∧
    (((b 38 <<< 48 ||| b 37 <<< (40 % 64) ||| b 32 |||
        (b 34 <<< 16 ||| b 33 <<< 8 ||| b 35 <<< 24 ||| b 36 <<< 32)) >>> 4) = (wideHiW64 w4 w5 w6 w7).l0) ∧
    ((BitVec.truncate 64 ((Arm64.evalBitfield .W64 .BFM (u32 40 ||| b 44 <<< 32) (b 45) 24 7 ++ b 39 <<< 56) >>> 56) &&&
        4503599627370495#64) = (wideHiW64 w4 w5 w6 w7).l1) ∧
    (BitVec.truncate 64 ((u32 48 ++ (b 47 <<< 56 ||| b 46 <<< 48 ||| b 45 <<< (40 % 64))) >>> (44 % 64)) =
      (wideHiW64 w4 w5 w6 w7).l2) ∧
    ((BitVec.truncate 64 ((BitVec.zeroExtend 64 (u16 56 ||| BitVec.truncate 32 (b 58 <<< 16)) ++
        (b 52 <<< 32 ||| b 53 <<< (40 % 64) ||| b 54 <<< 48 ||| b 55 <<< 56)) >>> 32) &&& 4503599627370495#64) =
      (wideHiW64 w4 w5 w6 w7).l3) ∧
    ((Arm64.evalBitfield .W64 .BFM
        (b 60 <<< 32 ||| b 59 <<< 24 ||| b 61 <<< (40 % 64) ||| b 62 <<< 48 ||| b63 <<< 56) (b 58) 48 7 >>> (20 % 64)) =
      (wideHiW64 w4 w5 w6 w7).l4) := by
  dsimp only [wideLoW64, wideHiW64]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp (discharger := decide) only [hbs_eq, drop_le64_ge, take1_drop_le64, take1_drop_le64_nil,
      take1_le64, drop7_le64, take2_le64, take2_le64_nil, take4_le64, bfm64_24_7_eq, bfm64_48_7_eq,
      List.drop_zero, List.headD_cons, Nat.reduceSub, Nat.reduceMod, Nat.reduceMul]
    bv_bits

private theorem wide_add_condSubL_pack {bs : List (BitVec 8)} {loS hiS loRed hiRed : Scalar52}
    (hle_split : leBytesToNat bs = scalar52Val loS + scalar52Val hiS * pow2_260)
    (hlo_can : Scalar52Canonical loRed) (hhi_can : Scalar52Canonical hiRed)
    (hlo_rinv : scalar52Val loRed = (scalar52Val loS * scalar52Val scalar52RModL * rInvModL) % edOrderL)
    (hhi_rinv : scalar52Val hiRed = (scalar52Val hiS * scalar52Val scalar52RR * rInvModL) % edOrderL) :
    let t0 := loRed.l0 + hiRed.l0
    let t1 := hiRed.l1 + (t0 >>> 52) + loRed.l1
    let t2 := loRed.l2 + hiRed.l2 + (t1 >>> 52)
    let t3 := loRed.l3 + hiRed.l3 + (t2 >>> 52)
    let t4 := loRed.l4 + hiRed.l4 + (t3 >>> 52)
    let u0 := t0 &&& 0x000f_ffff_ffff_ffff#64
    let u1 := t1 &&& 0x000f_ffff_ffff_ffff#64
    let u2 := t2 &&& 0x000f_ffff_ffff_ffff#64
    let u3 := t3 &&& 0x000f_ffff_ffff_ffff#64
    let u4 := t4 &&& 0x000f_ffff_ffff_ffff#64
    let d0 := u0 + 0xfffd9ce5a30a2c13#64
    let d1 := (u1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64
    let d2 := (u2 + d1.sshiftRight 63) - 1363968#64 - 3833#64
    let d3 := u3 + d2.sshiftRight 63
    let d4 := (u4 + d3.sshiftRight 63) + 0xfffff00000000000#64
    let mask := 0#64 - ((d4 >>> 63).truncate 8).zeroExtend 64
    let s0 := (mask &&& 0x2631a5cf5d3ed#64) + (d0 &&& 0x000f_ffff_ffff_ffff#64)
    let s1 := ((mask &&& 0xdea2f79cd6581#64) + (d1 &&& 0x000f_ffff_ffff_ffff#64)) + (s0 >>> 52)
    let s2 := ((mask &&& 0x14def9#64) + (d2 &&& 0x000f_ffff_ffff_ffff#64)) + (s1 >>> 52)
    let s3 := (d3 &&& 0x000f_ffff_ffff_ffff#64) + (s2 >>> 52)
    let s4 := (d4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
    scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ = natToLeBytes 32 (leBytesToNat bs % edOrderL) := by
  intro t0 t1 t2 t3 t4 u0 u1 u2 u3 u4 d0 d1 d2 d3 d4 mask s0 s1 s2 s3 s4
  have ht1 : t1 = loRed.l1 + hiRed.l1 + (t0 >>> 52) := by
    dsimp only [t1]; rw [BitVec.add_comm _ loRed.l1, ← BitVec.add_assoc, BitVec.add_comm loRed.l1]
  obtain ⟨hu0, hu1, hu2, hu3, hu4, hu_val, hu_lt, _⟩ :=
    scalar52_add_limbs_spec hlo_can.1 hhi_can.1 hlo_can.2 hhi_can.2 rfl ht1 rfl rfl rfl
  dsimp only [Scalar52Base.mask52] at hu0 hu1 hu2 hu3 hu4 hu_val hu_lt
  have hd2_eq : d2 = (u2 + d1.sshiftRight 63) + 0xffffffffffeb2107#64 := d2_sub_norm _
  let out : Scalar52 := ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
    s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64, s4 &&& 0x000f_ffff_ffff_ffff#64⟩
  obtain ⟨hcan, hout_mod, hs0, hs1, hs2, hs3, hs4⟩ := condSubL_spec
    hu0 hu1 hu2 hu3 hu4 hu_lt rfl rfl hd2_eq rfl rfl rfl rfl rfl rfl rfl (BitVec.add_comm _ _)
    (by dsimp only [s1]; rw [BitVec.add_assoc, BitVec.add_comm _ (s0 >>> 52), ← BitVec.add_assoc])
    (by dsimp only [s2]; rw [BitVec.add_comm (mask &&& 0x14def9#64) _]) rfl rfl (out := out) rfl
  have hout_val := wide_mont_add_mod_eq hle_split hlo_rinv hhi_rinv (by rw [hout_mod, ← hu_val])
  rw [← hout_val]; exact scalar52PackedList_unmasked_eq_natToLeBytes32 hcan hs0 hs1 hs2 hs3 hs4

/-! ## 3. Top-Level `AbiCallOk` Theorems (`atom_ok`, `sym_ok`, & `sym_stack_ok`) -/

theorem scalar_from_bytes_mod_order_wide_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar25from_bytes_mod_order_wideAtom.id)
      ctx (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs) := by
  let augSpec : AbiSpec :=
    { stackNeed := 448
      pre := fun rb => wideRoPtsTo pl ∗ (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs).pre rb
      post := (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs).post }
  refine abiCallOk_conseq_ctx (spec := augSpec) (Nat.le_refl _)
    (fun _ => sepConj_mono_left _ (hctx.trans (scalarWideLoadedCtx_roPtsTo pl)))
    (fun _ _ => Entails.rfl) ?_
  let callees : CalleeEnv := wideCallees pl
  have hnoVen : ∀ {sym}, ∀ r ∈ wideAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
      pl.veneerAt wideAtom.id r.offset = none :=
    fun {_} => scalarFromBytesWide_noVen pl (by
      intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl
      · exact hpl.ven_wide_1f0
      · exact hpl.ven_wide_218
      · exact hpl.ven_wide_2dc)
  have hcallees : CalleeAbiEnv onExit wideAtom pl ctx 256
      scalarFromBytesWideMachCFG.symSigs callees := by
    refine calleeAbiEnv_ofList fun idx P hget => ?_
    rcases idx with _ | _ | idx
    · cases hget
      exact calleeEntryOk_abi_target rfl hnoVen fun irSpec hir =>
        ⟨subtleBlackBoxU8Spec, hir, ⟨fun _ => rfl, fun _ _ => rfl⟩, by decide,
         by dsimp only [LinkPlacement.targetBase]; rw [hpl.sym_black_box]
            exact AbiCallOk.mono_ctx (hctx.trans (by unfold ScalarWideLoadedCtx; sep_cancel))
              (subtle_black_box_u8_atom_ok onExit pl)⟩
    · cases hget
      exact calleeEntryOk_abi_target rfl hnoVen fun irSpec ⟨o, a, b, dqA, dqB, x, y, hir⟩ =>
        ⟨scalar52MontgomeryMulSpec o a b dqA dqB x y, hir, ⟨fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl 256,
         by dsimp only [LinkPlacement.targetBase]; rw [BitVec.add_zero]
            exact AbiCallOk.mono_ctx (hctx.trans (by unfold ScalarWideLoadedCtx; sep_cancel))
              (scalar52_montgomery_mul_atom_ok onExit pl o a b dqA dqB x y hpl.ven_mont_4a4 hpl.sym_black_box)⟩
    · simp at hget
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16 wideAtom
    scalarFromBytesWideMachCFG scalarFromBytesWideHints scalarFromBytesWideIR callees augSpec 1 0 256
    (hctx.trans (by unfold ScalarWideLoadedCtx; sep_cancel))
    scalarFromBytesWide_decompiled scalarFromBytesWide_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
  apply irFnOkWith_abiSret1; intro ab sret a0 _hab
  dsimp only [augSpec, scalarFromBytesModOrderWideSpec, scalarFromBytesModOrderWideStackSpec,
    scalarFromBytesWideIR, allocasUninit]
  ir_enter
  apply wpOps.conseq (Q := ⌜a0 = inPtr ∧ sret = sretPtr ∧ bs.length = 64 ∧
      inPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    (wideRoPtsTo pl ∗ ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ ptsToUninit (ab 0) 128)) (by sep_cancel)
  apply wpOps_pure_left; rintro ⟨ha0, hsret, hbs_len, _, _⟩; subst a0 sret
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hbs_eq⟩ := exists_u64x8_of_len64 hbs_len
  have halloca_split : ptsToUninit (ab 0) 128 =
      (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
       ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 40) := by
    change ptsToUninit (ab 0) (16 + (16 + (8 + (8 + (16 + (16 + (8 + 40))))))) = _
    iterate 7 rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  apply wpOps.conseq (Q := wideRoPtsTo pl ∗ ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗
      ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
      ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 40)
    (by rw [halloca_split]; sep_cancel)
  ir_steps_slice
  let loS := wideLoW64 w0 w1 w2 w3 w4
  let hiS := wideHiW64 w4 w5 w6 w7
  obtain ⟨hl0, hl1, hl2, hl3, hl4, hh0, hh1, hh2, hh3, hh4⟩ := wide_limbs_eq hbs_eq
  dsimp only at hl0 hl1 hl2 hl3 hl4 hh0 hh1 hh2 hh3 hh4
  apply wpOps.conseq (Q :=
    ptsTo (ab 0) .full (scalar52Bytes loS) ∗ ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗
    ptsToUninit (ab 0 + 88#64) 40 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
    ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl)
    (by rw [ptsTo_scalar52Bytes_split64 (ab 0), ptsTo_scalar52Bytes_split64 (ab 0 + 48#64)]
        dsimp only [loS, hiS]
        rw [← hl0, ← hl1, ← hl2, ← hl3, ← hl4, ← hh0, ← hh1, ← hh2, ← hh3, ← hh4]
        simp only [BitVec.add_assoc]; sep_cancel)
  -- Call 1: `Scalar52::montgomery_mul(ab 0 + 88, ab 0, &R_MOD_L)`
  have hlo_limbs := wideLoW64_limbs52 w0 w1 w2 w3 w4
  apply wpOps_call0 (spec := abiCallSpec 3 0 (scalar52MontgomeryMulSpec
      (ab 0 + 88#64) (ab 0) (callees.symAddr 2) .full .discarded loS scalar52RModL))
    (R := ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
      ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl)
  · dsimp only [callees, wideCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, _, _, _, _, _, rfl⟩
  · dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, VDec.Lift.abiCallSpec]
    rw [VDec.Lift.abiCallPre_3]
    dsimp only [scalar52MontgomeryMulSpec, wideRoPtsTo, callees]; rw [AtomSep.sepConj_assoc]
    have hmul := mul_lt_pow2_260_edOrderL_of_canonical_right hlo_limbs scalar52RModL_canonical
    exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hlo_limbs, scalar52RModL_canonical.1.toLimbs52, hmul⟩
      (by sep_cancel)
  · dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, VDec.Lift.abiCallSpec]
    rw [VDec.Lift.abiCallPost_0]; dsimp only [scalar52MontgomeryMulSpec]
    apply wpOps.conseq (Q := (sepExists fun loRed : Scalar52 =>
        ⌜Scalar52Canonical loRed ∧
          scalar52Val loRed = (scalar52Val loS * scalar52Val scalar52RModL * rInvModL) % edOrderL ∧
          (scalar52Val loRed * pow2_260) % edOrderL = (scalar52Val loS * scalar52Val scalar52RModL) % edOrderL⌝ ∗
        ptsTo (ab 0 + 88#64) .full (scalar52Bytes loRed)) ∗
      (ptsTo (ab 0) .full (scalar52Bytes loS) ∗ ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl))
      (by sep_cancel)
    apply VDec.IR.wpOps_exists_left_frame; intro loRed
    apply wpOps.conseq (Q := ⌜Scalar52Canonical loRed ∧
        scalar52Val loRed = (scalar52Val loS * scalar52Val scalar52RModL * rInvModL) % edOrderL ∧
        (scalar52Val loRed * pow2_260) % edOrderL = (scalar52Val loS * scalar52Val scalar52RModL) % edOrderL⌝ ∗
      (ptsToU128 (ab 0 + 88#64) .full (loRed.l1 ++ loRed.l0) ∗
       ptsToU128 (ab 0 + 104#64) .full (loRed.l3 ++ loRed.l2) ∗
       ptsToU64 (ab 0 + 120#64) .full loRed.l4 ∗
       ptsToU128 (ab 0) .full (loS.l1 ++ loS.l0) ∗
       ptsToU128 (ab 0 + 16#64) .full (loS.l3 ++ loS.l2) ∗
       ptsToU64 (ab 0 + 32#64) .full loS.l4 ∗
       ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
       ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl))
      (by rw [ptsTo_scalar52Bytes_q128 (ab 0 + 88#64), ptsTo_scalar52Bytes_q128 (ab 0)]
          simp only [BitVec.add_assoc]; sep_cancel)
    apply wpOps_pure_left; rintro ⟨hlo_can, hlo_rinv, _⟩
    ir_steps; ir_enter
    have hu := ptsTo_s52_q128_uninit (ab 0 + 88#64) (loRed.l1 ++ loRed.l0) (loRed.l3 ++ loRed.l2) loRed.l4
    simp only [BitVec.add_assoc, show (88#64 + 16#64 : BitVec 64) = 104#64 from rfl,
      show (88#64 + 32#64 : BitVec 64) = 120#64 from rfl] at hu
    ir_sep_rw [hu]; ir_steps
    -- Call 2: `Scalar52::montgomery_mul(ab 0 + 88, ab 0 + 48, &RR)`
    have hhi_limbs := (wideHiW64_bounded w4 w5 w6 w7).toLimbs52
    apply wpOps_call0 (spec := abiCallSpec 3 0 (scalar52MontgomeryMulSpec
        (ab 0 + 88#64) (ab 0 + 48#64) (callees.symAddr 3) .full .discarded hiS scalar52RR))
      (R := ptsToU128 (ab 0) .full (loRed.l1 ++ loRed.l0) ∗
        ptsToU128 (ab 0 + 16#64) .full (loRed.l3 ++ loRed.l2) ∗
        ptsToU64 (ab 0 + 32#64) .full loRed.l4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
        ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl)
    · dsimp only [callees, wideCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, _, _, _, _, _, rfl⟩
    · dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, VDec.Lift.abiCallSpec]
      rw [VDec.Lift.abiCallPre_3]
      dsimp only [scalar52MontgomeryMulSpec, wideRoPtsTo, callees]; rw [AtomSep.sepConj_assoc]
      have hmul := mul_lt_pow2_260_edOrderL_of_canonical_right hhi_limbs scalar52RR_canonical
      exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, hhi_limbs, scalar52RR_canonical.1.toLimbs52, hmul⟩
        (by sep_cancel)
    · dsimp only [VDec.IR.envGetList, VDec.IR.envGet, List.map, VDec.Lift.abiCallSpec]
      rw [VDec.Lift.abiCallPost_0]; dsimp only [scalar52MontgomeryMulSpec]
      apply wpOps.conseq (Q := (sepExists fun hiRed : Scalar52 =>
          ⌜Scalar52Canonical hiRed ∧
            scalar52Val hiRed = (scalar52Val hiS * scalar52Val scalar52RR * rInvModL) % edOrderL ∧
            (scalar52Val hiRed * pow2_260) % edOrderL = (scalar52Val hiS * scalar52Val scalar52RR) % edOrderL⌝ ∗
          ptsTo (ab 0 + 88#64) .full (scalar52Bytes hiRed)) ∗
        (ptsTo (ab 0 + 48#64) .full (scalar52Bytes hiS) ∗
         ptsToU128 (ab 0) .full (loRed.l1 ++ loRed.l0) ∗
         ptsToU128 (ab 0 + 16#64) .full (loRed.l3 ++ loRed.l2) ∗
         ptsToU64 (ab 0 + 32#64) .full loRed.l4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
         ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl))
        (by sep_cancel)
      apply VDec.IR.wpOps_exists_left_frame; intro hiRed
      apply wpOps.conseq (Q := ⌜Scalar52Canonical hiRed ∧
          scalar52Val hiRed = (scalar52Val hiS * scalar52Val scalar52RR * rInvModL) % edOrderL ∧
          (scalar52Val hiRed * pow2_260) % edOrderL = (scalar52Val hiS * scalar52Val scalar52RR) % edOrderL⌝ ∗
        (ptsToU128 (ab 0 + 88#64) .full (hiRed.l1 ++ hiRed.l0) ∗
         ptsToU128 (ab 0 + 104#64) .full (hiRed.l3 ++ hiRed.l2) ∗
         ptsToU64 (ab 0 + 120#64) .full hiRed.l4 ∗
         ptsToU128 (ab 0 + 48#64) .full (hiS.l1 ++ hiS.l0) ∗
         ptsToU128 (ab 0 + 64#64) .full (hiS.l3 ++ hiS.l2) ∗
         ptsToU64 (ab 0 + 80#64) .full hiS.l4 ∗
         ptsToU64 (ab 0) .full loRed.l0 ∗ ptsToU64 (ab 0 + 8#64) .full loRed.l1 ∗
         ptsToU64 (ab 0 + 16#64) .full loRed.l2 ∗ ptsToU64 (ab 0 + 24#64) .full loRed.l3 ∗
         ptsToU64 (ab 0 + 32#64) .full loRed.l4 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
         ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32 ∗ wideRoPtsTo pl))
        (by rw [ptsTo_scalar52Bytes_q128 (ab 0 + 88#64), ptsTo_scalar52Bytes_q128 (ab 0 + 48#64),
                ptsToU128_append64 (ab 0), ptsToU128_append64 (ab 0 + 16#64)]
            simp only [BitVec.add_assoc]; sep_cancel)
      apply wpOps_pure_left; rintro ⟨hhi_can, hhi_rinv, _⟩
      ir_steps
      ir_sep_rw [ptsToU128_append64 (ab 0 + 48#64)]
      ir_steps
      ir_sep_rw [ptsToU128_append64 (ab 0 + 64#64)]
      ir_steps
      ir_call (abiCallSpec 1 1 subtleBlackBoxU8Spec) with bbRet
      rotate_left; · rfl
      apply wpOps_pure_left; intro hbb
      have hsret_split : ptsToUninit sretPtr 32 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16) := by
        change ptsToUninit sretPtr (16 + 16) = _; rw [ptsToUninit_add (by decide)]
      ir_sep_rw [hsret_split, wide_free_ab (ab 0) loRed hiRed]
      dsimp only [wideRoPtsTo, callees]
      ir_steps; ir_enter; ir_steps
      rw [VDec.Lift.abiCallPostSret_0]; dsimp only
      have hcNeg0 : ((((11283#64 &&& 18446744069414649855#64 ||| 2735341568#64) &&& 18446462603027808255#64 |||
          172507361443840#64) &&& 281474976710655#64 ||| 18445899648779419648#64) : BitVec 64) = 0xfffd9ce5a30a2c13#64 := rfl
      have hcNeg1 : ((((39551#64 &&& 18446744069414649855#64 ||| 2251423744#64) &&& 18446462603027808255#64 |||
          23983097380864#64) &&& 281474976710655#64 ||| 18442803424035602432#64) : BitVec 64) = 0xfff215d086329a7f#64 := rfl
      have hcL0 : ((((54253#64 &&& 18446744069414649855#64 ||| 1559560192#64) &&& 18446462603027808255#64 |||
          108963320299520#64) &&& 281474976710655#64 ||| 562949953421312#64) : BitVec 64) = 0x2631a5cf5d3ed#64 := rfl
      have hcL1 : ((((25985#64 &&& 18446744069414649855#64 ||| 2043478016#64) &&& 18446462603027808255#64 |||
          257487584362496#64) &&& 281474976710655#64 ||| 3659174697238528#64) : BitVec 64) = 0xdea2f79cd6581#64 := rfl
      have hcL2 : BitVec.zeroExtend 64 ((57081#32 &&& 65535#32) ||| 1310720#32) = 0x14def9#64 := rfl
      have hle_split : leBytesToNat bs = scalar52Val loS + scalar52Val hiS * pow2_260 := by
        rw [hbs_eq]; exact leBytesToNat_leBytes64_x8_eq w0 w1 w2 w3 w4 w5 w6 w7
      have hpack := wide_add_condSubL_pack hle_split hlo_can hhi_can hlo_rinv hhi_rinv
      dsimp only at hpack
      have hbb_t8 := (congrArg (fun x => (x.truncate 8).zeroExtend 64) hbb).trans (uxtb_uxtb_eq _)
      simp only [hcNeg0, hcNeg1, show (52 % 64) = 52 from rfl, show (63 % 64) = 63 from rfl] at hbb_t8
      apply wide_pack_ent (by sep_cancel)
      rw [← hpack, ← wide_uzp1_trees_eq_packedList]
      simp +zetaDelta +zetaHave only [
        show (!false && (1#4 == 7#4 || 1#4 == 5#4)) = false from rfl,
        show (!false && (3#4 == 7#4 || 3#4 == 5#4)) = false from rfl,
        show (!false && (1#4 == 1#4 || 1#4 == 3#4)) = true from rfl,
        show (!false && (3#4 == 1#4 || 3#4 == 3#4)) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
        evalSimdPermuteVal_uzp1_16b, evalSimdPermuteVal_uzp1_8h, evalSimdPermuteVal_uzp1_4s,
        evalDup2d_eq, evalIns2d1_eq, ScalarPackBase.zext128_eq_append,
        ushl_vdec_4_0, ushl_vdec_0_44, ushl_vdec_16_8, ushl_vdec_36_28, ushl_vdec_20_12, ushl_vdec_24_16,
        ushl_vdec_8_0, ushl_vdec_40_32, ushl_vdec_0_40, ushl_vdec_32_24, ushl_vdec_28_20, ushl_vdec_12_4,
        ushl_vdec_44_36, ubfm64_48_51_eq, hcNeg0, hcNeg1, hcL0, hcL1, hcL2, hbb_t8,
        show (52 % 64) = 52 from rfl, show (63 % 64) = 63 from rfl]

/-- Symbol-addressed `AbiCallOk` (`stackNeed = 448`) for `Scalar::from_bytes_mod_order_wide`. -/
theorem scalar_from_bytes_mod_order_wide_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarFromBytesModOrderWideSpec inPtr sretPtr dq bs) :=
  hpl.sym_wide.symm ▸ scalar_from_bytes_mod_order_wide_atom_ok hpl hctx inPtr sretPtr dq bs

/-- Stack-relaxed symbol-addressed `AbiCallOk` (`448 ≤ stackNeed`, e.g. `4096` for `Protocol`). -/
theorem scalar_from_bytes_mod_order_wide_sym_stack_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : ScalarWidePlacement pl) (hctx : ctx ⊢ ScalarWideLoadedCtx pl)
    {stackNeed : Nat} (hstack : 448 ≤ stackNeed)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
      (scalarFromBytesModOrderWideStackSpec stackNeed inPtr sretPtr dq bs) := by
  intro rb cap hsp hle
  exact scalar_from_bytes_mod_order_wide_sym_ok hpl hctx inPtr sretPtr dq bs rb cap hsp
    (Nat.le_trans hstack hle)

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide
