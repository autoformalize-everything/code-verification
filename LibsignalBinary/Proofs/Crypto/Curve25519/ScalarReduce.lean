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
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarLowIR
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Focus
import GeneratedLean.VDec.ScalarReduceDecomp
meta import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarLowIR

/-!
# Verification of `Scalar::reduce` & `Scalar::from_bytes_mod_order` (`ScalarReduce`)

Proves `0-sorry` `AbiCallOk` and symbol-addressed contracts for
`<curve25519_dalek::scalar::Scalar>::reduce` (`435` instructions) via `ProofLib.VDec` `LowIR`,
`<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order` (`3`-instruction tail-call wrapper),
and `scalar_from_bytes_mod_order_uninit_ok` matching `Protocol.DefsSpecsCrypto.scalarModCallSpec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  CalleeSavedPreserved regsOwn StackBelow ptsTo ptsToUninit ptsToU128 emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right sepExists_mono
  bupd_frame_l bupd_sepExists stackFrame_ptsTo_to_uninit_len step_atom_tail_jump26_conseq)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded RelocSite relocSiteAt)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val Scalar52Bounded Scalar52Canonical
  scalar52RModL scalar52RModL_canonical rInvModL_spec pow2_260_mod_L
  mul_lt_pow2_260_edOrderL_of_canonical_right
  pair128 mask52_lt pair128_mul_const_lt pair128_ubfx20_lsl44_lt
  adc_step_lt adc_step_cross_lt mont_div52_col mont_div52_col0 split52_col pair128_split52_last
  cios_montgomery_mod_spec condSubL_spec montgomery_out_eq_mod d2_sub_norm uxtb_uxtb_eq)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  ro_u128 exists_u64x4_of_len32 wideLoW64 wideLoW64_zero_l4 wideLoW64_zero_bounded
  leBytesToNat_leBytes64_x4_eq wide_uzp1_trees_eq_packedList
  scalar52PackedList scalar52PackedList_unmasked_eq_natToLeBytes32
  lsl52_sub_eq_mul_mask52 lsl44_sub_eq_mul_mask44)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarLowIR (
  evalDup2d_eq evalIns2d1_eq ubfm64_48_51_eq
  ushl_vdec_4_0 ushl_vdec_0_44 ushl_vdec_16_8 ushl_vdec_36_28 ushl_vdec_20_12 ushl_vdec_24_16
  ushl_vdec_8_0 ushl_vdec_40_32 ushl_vdec_0_40 ushl_vdec_32_24 ushl_vdec_28_20 ushl_vdec_12_4
  ushl_vdec_44_36)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom
  cst16_off400Atom cst16_off410Atom cst16_off420Atom cst16_off430Atom
  cst16_off440Atom cst16_off450Atom cst16_off460Atom cst16_off470Atom
  cst16_off480Atom cst16_off490Atom cst16_off4a0Atom cst16_off4b0Atom
  cst16_off4c0Atom)
open GeneratedLean.VDec.ScalarReduceDecomp (
  scalarReduceMachCFG scalarReduceHints scalarReduceIR
  scalarReduce_ir_0 scalarReduce_ir_1 scalarReduce_ir_2
  scalarReduce_decompiled scalarReduce_all64 scalarReduce_noVen)
open VDec.IR (IRFn CalleeEnv AllocaId Val Op wpOps envGetList envGet allocasUninit wpOps_pure_left
  wpOps_load8_u32_byte_dq wpOps_load16_u32_slice wpOps_load32_u32_slice wpOps_load64_slice
  evalSimdPermuteVal_uzp1_16b evalSimdPermuteVal_uzp1_8h evalSimdPermuteVal_uzp1_4s)
open VDec.Lift (calleeEnvOfList abiCallSpec CalleeAbiEnv calleeAbiEnv_ofList calleeEntryOk_abi_target
  abiCallOk_conseq_ctx liftFnAtom_abi_sound_withMaxCalleeStack irFnOk_abi2)

attribute [local simp] subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

/-! ## 1. Exported Symbol Names, Placement, Loaded Context, & `AbiSpec`s -/

/-- Mangled symbol name for `<curve25519_dalek::scalar::Scalar>::reduce`. -/
@[expose] def scalarReduceSym : String :=
  "_RNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduce"

/-- Mangled symbol name for `<curve25519_dalek::scalar::Scalar>::from_bytes_mod_order`. -/
@[expose] def scalarFromBytesModOrderSym : String :=
  "_RNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_order"

/-- Static symbol-to-atom and veneer-absence placement conditions for `Scalar::reduce` and
    `Scalar::from_bytes_mod_order`. -/
structure ScalarReducePlacement (pl : LinkPlacement) : Prop where
  sym_black_box :
    pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by
    decide
  sym_reduce :
    pl.symAddr scalarReduceSym =
      pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id := by
    decide
  sym_from_bytes_mod_order :
    pl.symAddr scalarFromBytesModOrderSym =
      pl.atomAddr
        rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom.id := by
    decide
  ven_reduce :
    pl.veneerAt rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id 0x554 =
      none := by
    decide
  ven_from_bytes_mod_order :
    pl.veneerAt
      rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom.id 0x8 =
      none := by
    decide

/-- Persistent loaded `.text` and `.rodata.cst16` context for `Scalar::reduce` and
    `Scalar::from_bytes_mod_order`. -/
@[expose] def ScalarReduceLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
  CodeAtomLoaded rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom pl ∗
  CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl ∗
  RODataAtomLoaded cst16_off400Atom pl ∗ RODataAtomLoaded cst16_off410Atom pl ∗
  RODataAtomLoaded cst16_off420Atom pl ∗ RODataAtomLoaded cst16_off430Atom pl ∗
  RODataAtomLoaded cst16_off440Atom pl ∗ RODataAtomLoaded cst16_off450Atom pl ∗
  RODataAtomLoaded cst16_off460Atom pl ∗ RODataAtomLoaded cst16_off470Atom pl ∗
  RODataAtomLoaded cst16_off480Atom pl ∗ RODataAtomLoaded cst16_off490Atom pl ∗
  RODataAtomLoaded cst16_off4a0Atom pl ∗ RODataAtomLoaded cst16_off4b0Atom pl ∗
  RODataAtomLoaded cst16_off4c0Atom pl

instance instSepPersistentScalarReduceLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ScalarReduceLoadedCtx pl) := by
  unfold ScalarReduceLoadedCtx; infer_instance

/-- AAPCS64 contract for `<Scalar>::reduce(out_x0, in_x1)`. -/
@[expose] def scalarReduceSpec (outPtr inPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 192
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = inPtr ∧ bs.length = 32 ∧
      inPtr.toNat + 32 ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq bs ∗ ptsToUninit outPtr 32
  post := fun _ _ =>
    ptsTo inPtr dq bs ∗ ptsTo outPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

/-- AAPCS64 `x8`-sret contract for `<Scalar>::from_bytes_mod_order(in_x0, sret_x8)`. -/
@[expose] def scalarFromBytesModOrderSpec (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 192
  pre := fun rb =>
    ⌜rb.x0 = inPtr ∧ rb.x8 = sretPtr ∧ bs.length = 32 ∧
      inPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

#derive_abi_frames scalarFromBytesModOrderSpec

/-- By-value `x0` consumption contract (`ptsTo inPtr .full bs -> ptsToUninit inPtr 32`),
    definitionally matching `Protocol.DefsSpecsCrypto.scalarModCallSpec`. -/
@[expose] def scalarFromBytesModOrderUninitSpec (stackNeed : Nat)
    (inPtr sretPtr : BitVec 64) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = inPtr ∧ rb.x8 = sretPtr ∧ inPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr .full bs ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsToUninit inPtr 32 ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

/-! ## 2. Local `.rodata`, Byte-Unpacking, & Post-Reduction Helpers -/

private theorem reduce_out_eq_mod {a out : Scalar52} (hcan : Scalar52Canonical out)
    (hmod : (scalar52Val out * pow2_260) % edOrderL =
      (scalar52Val a * scalar52Val scalar52RModL) % edOrderL) :
    scalar52Val out = scalar52Val a % edOrderL := by
  have hmod' : (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * pow2_260) % edOrderL := by
    rw [hmod, ← pow2_260_mod_L, Nat.mul_mod_mod]
  obtain ⟨hrinv, _⟩ := montgomery_out_eq_mod hcan hmod'
  rw [hrinv, Nat.mul_assoc, ← Nat.mul_mod_mod (scalar52Val a), rInvModL_spec, Nat.mul_one]

private abbrev redAtom :=
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom
private abbrev fromBytesAtom :=
  rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom
private abbrev reduceCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl scalarReduceMachCFG.symSigs
    [fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec]

private def reduceRoPtsTo (pl : LinkPlacement) : SepProp :=
  let sa := (reduceCallees pl).symAddr
  ptsToU128 (sa 1) .discarded 0xfffffffffffffffc0000000000000000#128 ∗
  ptsToU128 (sa 2) .discarded 0x0000000000000000ffffffffffffffd4#128 ∗
  ptsToU128 (sa 3) .discarded 0xfffffffffffffff0fffffffffffffff8#128 ∗
  ptsToU128 (sa 4) .discarded 0xffffffffffffffdcffffffffffffffe4#128 ∗
  ptsToU128 (sa 5) .discarded 0xffffffffffffffecfffffffffffffff4#128 ∗
  ptsToU128 (sa 7) .discarded 0xffffffffffffffe8fffffffffffffff0#128 ∗
  ptsToU128 (sa 8) .discarded 0xfffffffffffffff80000000000000000#128 ∗
  ptsToU128 (sa 10) .discarded 0xffffffffffffffd8ffffffffffffffe0#128 ∗
  ptsToU128 (sa 9) .discarded 0x0000000000000000ffffffffffffffd8#128 ∗
  ptsToU128 (sa 6) .discarded 0xffffffffffffffe0ffffffffffffffe8#128 ∗
  ptsToU128 (sa 11) .discarded 0xffffffffffffffe4ffffffffffffffec#128 ∗
  ptsToU128 (sa 12) .discarded 0xfffffffffffffff4fffffffffffffffc#128 ∗
  ptsToU128 (sa 13) .discarded 0xffffffffffffffd4ffffffffffffffdc#128

private theorem scalarReduceLoadedCtx_roPtsTo (pl : LinkPlacement) :
    ScalarReduceLoadedCtx pl ⊢ reduceRoPtsTo pl := by
  have hsym : ∀ (i : Nat) (id : AtomSep.ObjLink.AtomId),
      scalarReduceMachCFG.symSigs[i]? = some (.atom id 0, 0, 0) →
      (reduceCallees pl).symAddr i = pl.atomAddr id := fun i id h => by
    simp [reduceCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, h, LinkPlacement.targetBase]
  unfold ScalarReduceLoadedCtx reduceRoPtsTo; dsimp only
  rw [hsym 1 _ rfl, hsym 2 _ rfl, hsym 3 _ rfl, hsym 4 _ rfl, hsym 5 _ rfl, hsym 6 _ rfl, hsym 7 _ rfl,
      hsym 8 _ rfl, hsym 9 _ rfl, hsym 10 _ rfl, hsym 11 _ rfl, hsym 12 _ rfl, hsym 13 _ rfl]
  refine sepConj_elim_right _ _ |>.trans (sepConj_elim_right _ _ |>.trans (sepConj_elim_right _ _ |>.trans ?_))
  refine sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _) (sepConj_mono (ro_u128 _ _)
    (ro_u128 _ _))))))))))))

private theorem wpOps_load8_val {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 8}
    {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hoff : off < bs.length) (hval : bs[off]'hoff = v)
    (hnext : wpOps callees ab rest (.i32 (v.zeroExtend 32) :: env) (ptsTo base dq bs ∗ R) k) :
    wpOps callees ab (.load .B8 false false addrIdx :: rest) env (ptsTo base dq bs ∗ R) k :=
  wpOps_load8_u32_byte_dq Entails.rfl haddr hoff (by rw [hval]; exact hnext)

private theorem wpOps_load16_val {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat} {v : BitVec 16}
    {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 (2 * idx))
    (hbnd : 2 * idx + 2 ≤ bs.length) (hval : Arm64.word16OfBytesLE bs (2 * idx) = v)
    (hnext : wpOps callees ab rest (.i32 (v.zeroExtend 32) :: env) (ptsTo base dq bs ∗ R) k) :
    wpOps callees ab (.load .H16 false false addrIdx :: rest) env (ptsTo base dq bs ∗ R) k :=
  wpOps_load16_u32_slice Entails.rfl haddr hbnd (by rw [hval]; exact hnext)

private theorem slice_x4_leBytes {w0 w1 w2 w3 : BitVec 64} :
    let bs := Arm64.leBytes64 w0 ++ (Arm64.leBytes64 w1 ++ (Arm64.leBytes64 w2 ++ Arm64.leBytes64 w3))
    AtomSep.Pure.readSlice bs 0 4 = Arm64.leBytes32 (w0.truncate 32) ∧
    AtomSep.Pure.readSlice bs 8 4 = Arm64.leBytes32 (w1.truncate 32) ∧
    AtomSep.Pure.readSlice bs 16 8 = Arm64.leBytes64 w2 ∧
    AtomSep.Pure.readSlice bs 26 4 = Arm64.leBytes32 ((w3 >>> 16).truncate 32) ∧
    Arm64.word16OfBytesLE bs 24 = w3.truncate 16 := by
  dsimp only [AtomSep.Pure.readSlice, Arm64.leBytes64, Arm64.leBytes32, Arm64.word16OfBytesLE]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.cons_append, List.nil_append, List.drop, List.take, List.getD, List.cons.injEq, and_true] <;>
    first | bv_bits | refine ⟨by bv_bits, by bv_bits, by bv_bits, by bv_bits⟩ | rfl

private theorem red_limbs_eq (w0 w1 w2 w3 : BitVec 64) :
    let z8 (b : BitVec 8) : BitVec 64 := (b.zeroExtend 32).zeroExtend 64
    let lo0 := (w0.truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 32 8 w0) <<< 32 |||
      z8 (BitVec.extractLsb' 40 8 w0) <<< 40 ||| z8 (BitVec.extractLsb' 48 8 w0) <<< 48
    (lo0 &&& 0xfffffffffffff#64 = (wideLoW64 w0 w1 w2 w3 0#64).l0) ∧
    ((((((w1.truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 32 8 w1) <<< 32) ++
        (lo0 ||| z8 (BitVec.extractLsb' 56 8 w0) <<< 56)) >>> 52).truncate 64) =
      (wideLoW64 w0 w1 w2 w3 0#64).l1) ∧
    (((((w2.truncate 32).zeroExtend 64 ++
        (z8 (BitVec.extractLsb' 40 8 w1) <<< 40 ||| z8 (BitVec.extractLsb' 48 8 w1) <<< 48 |||
         z8 (BitVec.extractLsb' 56 8 w1) <<< 56)) >>> 40).truncate 64 &&& 0xfffffffffffff#64) =
      (wideLoW64 w0 w1 w2 w3 0#64).l2) ∧
    (((((w3.truncate 16).zeroExtend 32).zeroExtend 64 ++
        ((w2.truncate 32).zeroExtend 64 ||| ((w2 >>> 32).truncate 32).zeroExtend 64 <<< 32)) >>> 28).truncate 64 =
      (wideLoW64 w0 w1 w2 w3 0#64).l3) ∧
    ((((w3 >>> 16).truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 48 8 w3) <<< 32 |||
      z8 (BitVec.extractLsb' 56 8 w3) <<< 40) = (wideLoW64 w0 w1 w2 w3 0#64).l4) := by
  intro z8 lo0
  have hw0 : lo0 ||| z8 (BitVec.extractLsb' 56 8 w0) <<< 56 = w0 := by dsimp only [lo0, z8]; bv_bits
  have hw1_40 : (w1.truncate 32).zeroExtend 64 ||| z8 (BitVec.extractLsb' 32 8 w1) <<< 32 =
      w1 &&& 0xffffffffff#64 := by dsimp only [z8]; bv_bits
  have hw1_hi : z8 (BitVec.extractLsb' 40 8 w1) <<< 40 ||| z8 (BitVec.extractLsb' 48 8 w1) <<< 48 |||
      z8 (BitVec.extractLsb' 56 8 w1) <<< 56 = w1 &&& 0xffffff0000000000#64 := by dsimp only [z8]; bv_bits
  have hw2 : (w2.truncate 32).zeroExtend 64 ||| ((w2 >>> 32).truncate 32).zeroExtend 64 <<< 32 = w2 := by bv_bits
  rw [wideLoW64_zero_l4]; dsimp only [wideLoW64]
  refine ⟨by dsimp only [lo0, z8]; bv_bits, ?_, ?_, ?_, by dsimp only [z8]; bv_bits⟩
  · rw [hw0, hw1_40]; bv_bits
  · rw [hw1_hi]; bv_bits
  · rw [hw2]; bv_bits

private theorem shl_trunc32_mask52 (w : BitVec 64) :
    ((w.truncate 32).zeroExtend 64 <<< 52 = (w &&& 0xfffffffffffff#64) <<< 52) ∧
    ((w.truncate 32).zeroExtend 64 <<< 44 = (w &&& 0xfffffffffffff#64) <<< 44) := ⟨by bv_bits, by bv_bits⟩

private theorem shl_mask52 (x : BitVec 64) :
    (x <<< 52 = (x &&& 0xfffffffffffff#64) <<< 52) ∧
    (x <<< 44 = (x &&& 0xfffffffffffff#64) <<< 44) := ⟨by bv_bits, by bv_bits⟩

private theorem shl_trunc32_ushr16 (w : BitVec 64) :
    (((w >>> 16).truncate 32).zeroExtend 64 <<< 52 = (w >>> 16) <<< 52) ∧
    (((w >>> 16).truncate 32).zeroExtend 64 <<< 44 = (w >>> 16) <<< 44) := ⟨by bv_bits, by bv_bits⟩

private theorem pack_pair128_ent {outPtr inPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {v0 v1 : BitVec 128} {R : SepProp}
    (hR : R ⊢ ptsTo inPtr dq bs)
    (hv : Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1 = natToLeBytes 32 (leBytesToNat bs % edOrderL)) :
    ptsTo outPtr .full (Arm64.leBytes128 v0) ∗ ptsTo (outPtr + 16#64) .full (Arm64.leBytes128 v1) ∗ R ⊢
      (ptsTo inPtr dq bs ∗ ptsTo outPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))) ∗ emp := by
  have hmerge : ptsTo outPtr .full (Arm64.leBytes128 v0) ∗ ptsTo (outPtr + 16#64) .full (Arm64.leBytes128 v1) =
      ptsTo outPtr .full (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) := by
    rw [AtomSep.ptsTo_append (by simp), show (Arm64.leBytes128 v0).length = 16 by rfl]
  rw [← AtomSep.sepConj_assoc, hmerge, hv]
  exact (sepConj_mono_right _ hR).trans (by sep_cancel)

/-! ## 3. Top-Level `AbiCallOk` Theorems (`Scalar::reduce` & `Scalar::from_bytes_mod_order`) -/

/-- Atom-addressed `AbiCallOk` contract for `<Scalar>::reduce` via `ProofLib.VDec` `LowIR`. -/
theorem scalar_reduce_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id)
      (ScalarReduceLoadedCtx pl)
      (scalarReduceSpec outPtr inPtr dq bs) := by
  let augSpec : AbiSpec :=
    { stackNeed := 192
      pre := fun rb => reduceRoPtsTo pl ∗ (scalarReduceSpec outPtr inPtr dq bs).pre rb
      post := (scalarReduceSpec outPtr inPtr dq bs).post }
  refine abiCallOk_conseq_ctx (spec := augSpec) (Nat.le_refl _)
    (fun _ => sepConj_mono_left _ (scalarReduceLoadedCtx_roPtsTo pl)) (fun _ _ => Entails.rfl) ?_
  let callees : CalleeEnv := reduceCallees pl
  have hnoVen : ∀ {sym}, ∀ r ∈ redAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.target = sym →
      pl.veneerAt redAtom.id r.offset = none :=
    fun {_} => scalarReduce_noVen pl (by intro off hoff; simp at hoff; subst hoff; exact hpl.ven_reduce)
  have hcallees : CalleeAbiEnv onExit redAtom pl (ScalarReduceLoadedCtx pl) 16
      scalarReduceMachCFG.symSigs callees := by
    refine calleeAbiEnv_ofList fun idx P hget => ?_
    rcases idx with _ | idx
    · cases hget
      exact calleeEntryOk_abi_target rfl hnoVen fun irSpec hir =>
        ⟨subtleBlackBoxU8Spec, hir, ⟨fun _ => rfl, fun _ _ => rfl⟩, by decide,
         by dsimp only [LinkPlacement.targetBase]
            change AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) _ _
            rw [hpl.sym_black_box]
            exact AbiCallOk.mono_ctx (by unfold ScalarReduceLoadedCtx; sep_cancel)
              (subtle_black_box_u8_atom_ok onExit pl)⟩
    · simp at hget
  refine liftFnAtom_abi_sound_withMaxCalleeStack redAtom
    scalarReduceMachCFG scalarReduceHints scalarReduceIR callees augSpec 2 0 16
    (by unfold ScalarReduceLoadedCtx; sep_cancel)
    scalarReduce_decompiled scalarReduce_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩ hcallees ?_
  apply irFnOk_abi2; intro ab a0 a1
  dsimp only [augSpec, scalarReduceSpec, IRFn.allocas, IRFn.entry, allocasUninit]
  ir_enter_rev scalarReduce_ir_0
  apply wpOps.conseq (Q := ⌜a0 = outPtr ∧ a1 = inPtr ∧ bs.length = 32 ∧
      inPtr.toNat + 32 ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    (ptsTo inPtr dq bs ∗ ptsToUninit outPtr 32 ∗ reduceRoPtsTo pl)) (by sep_cancel)
  apply wpOps_pure_left; rintro ⟨ha0, ha1, hbs_len, _, _⟩; subst a0 a1
  obtain ⟨w0, w1, w2, w3, hbs_eq⟩ := exists_u64x4_of_len32 hbs_len
  obtain ⟨hs0, hs8, hs16, hs26, hw24⟩ := slice_x4_leBytes (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3)
  refine wpOps_load32_u32_slice (off := 0) (v := w0.truncate 32) Entails.rfl (by simp [envGet]) (by omega) (hbs_eq ▸ hs0) ?_
  ir_bind_pure 0 1
  refine wpOps_load8_val (off := 4) (v := BitVec.extractLsb' 32 8 w0) hv0_2 (by omega) (by subst hbs_eq; rfl) ?_
  ir_bind_pure 0 4
  refine wpOps_load8_val (off := 5) (v := BitVec.extractLsb' 40 8 w0) hv0_6 (by omega) (by subst hbs_eq; rfl) ?_
  ir_bind_pure 0 8
  refine wpOps_load8_val (off := 6) (v := BitVec.extractLsb' 48 8 w0) hv0_9 (by omega) (by subst hbs_eq; rfl) ?_
  ir_bind_pure 0 11
  refine wpOps_load8_val (off := 12) (v := BitVec.extractLsb' 32 8 w1) hv0_24 (by omega) (by subst hbs_eq; rfl) ?_
  ir_bind_pure 0 26
  refine wpOps_load32_u32_slice (off := 26) (v := (w3 >>> 16).truncate 32) Entails.rfl hv0_52 (by omega) (hbs_eq ▸ hs26) ?_
  ir_bind_pure 0 54
  refine wpOps_load32_u32_slice (off := 8) (v := w1.truncate 32) Entails.rfl hv0_58 (by omega) (hbs_eq ▸ hs8) ?_
  ir_bind_pure 0 60
  refine wpOps_load8_val (off := 7) (v := BitVec.extractLsb' 56 8 w0) hv0_78 (by omega) (by subst hbs_eq; rfl) ?_
  ir_bind_pure 0 80
  refine wpOps_load8_val (off := 13) (v := BitVec.extractLsb' 40 8 w1) hv0_90 (by omega) (by subst hbs_eq; rfl) ?_
  ir_bind_pure 0 92
  refine wpOps_load8_val (off := 14) (v := BitVec.extractLsb' 48 8 w1) hv0_101 (by omega) (by subst hbs_eq; rfl) ?_
  ir_bind_pure 0 103
  refine wpOps_load8_val (off := 15) (v := BitVec.extractLsb' 56 8 w1) hv0_104 (by omega) (by subst hbs_eq; rfl) ?_
  ir_bind_pure 0 106
  refine wpOps_load64_slice (off := 16) (v := w2) Entails.rfl hv0_116 (by omega) (hbs_eq ▸ hs16) ?_
  ir_bind_pure 0 118
  refine wpOps_load16_val (idx := 12) (v := w3.truncate 16) hv0_132 (by omega) (hbs_eq ▸ hw24) ?_
  ir_bind_pure 0 134
  refine wpOps_load8_val (off := 30) (v := BitVec.extractLsb' 48 8 w3) hv0_137 (by omega) (by subst hbs_eq; rfl) ?_
  ir_bind_pure 0 139
  refine wpOps_load8_val (off := 31) (v := BitVec.extractLsb' 56 8 w3) hv0_140 (by omega) (by subst hbs_eq; rfl) ?_
  ir_bind_pure 0 142
  apply wpOps.nil; dsimp only [VDec.IR.wpTerm, envGetList, envGet, List.map]
  ir_enter_rev scalarReduce_ir_1; ir_bind_pure 1 0
  apply wpOps.nil; dsimp only [VDec.IR.wpTerm, envGetList, envGet, List.map]
  ir_enter_rev scalarReduce_ir_2; ir_bind_pure 2 0
  ir_call (abiCallSpec 1 1 subtleBlackBoxU8Spec) with bbRet
  rotate_left; · rfl
  apply wpOps_pure_left; intro hbb
  have hout_split : ptsToUninit outPtr 32 = (ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 16) := by
    change ptsToUninit outPtr (16 + 16) = _; rw [AtomSep.ptsToUninit_add (by decide)]
  ir_sep_rw [hout_split]
  dsimp only [reduceRoPtsTo, callees]
  ir_steps; ir_enter; ir_steps
  rw [VDec.Lift.abiCallPost_0]; dsimp only
  let a : Scalar52 := wideLoW64 w0 w1 w2 w3 0#64
  have ha_bnd : Scalar52Bounded a := wideLoW64_zero_bounded w0 w1 w2 w3
  obtain ⟨hrl0, hrl1, hrl2, hrl3, hrl4⟩ := red_limbs_eq w0 w1 w2 w3
  have ha0_eq : v0_67 = a.l0 := by
    rw [hv0_67, hv0_56, hv0_55, hv0_54, hv0_34, hv0_33, hv0_32, hv0_18, hv0_17, hv0_16, hv0_15]; exact hrl0
  have ha1_eq : v0_84 = a.l1 := by
    rw [hv0_84, hv0_82, hv0_81, hv0_80, hv0_71, hv0_70, hv0_69, hv0_68,
        hv0_56, hv0_55, hv0_54, hv0_34, hv0_33, hv0_32, hv0_18, hv0_17, hv0_16, hv0_15]; exact hrl1
  have ha2_eq : v0_143 = a.l2 := by
    rw [hv0_143, hv0_126, hv0_125, hv0_114, hv0_113, hv0_112, hv0_109, hv0_108, hv0_107, hv0_94, hv0_93]; exact hrl2
  have ha3_eq : v0_135 = a.l3 := by
    rw [hv0_135, hv0_134, hv0_130, hv0_129, hv0_128, hv0_127, hv0_119]; exact hrl3
  have ha4_eq : v0_155 = a.l4 := by
    rw [hv0_155, hv0_154, hv0_153, hv0_147, hv0_146, hv0_145, hv0_144]; exact hrl4
  have hl0 := ha_bnd.1; have hl1 := ha_bnd.2.1; have hl2 := ha_bnd.2.2.1; have hl3 := ha_bnd.2.2.2.1
  have hl4 : a.l4.toNat < 2 ^ 52 := Nat.lt_trans ha_bnd.2.2.2.2 (by decide)
  have hR0 : (0xf48bd6721e6ed#64 : BitVec 64).toNat = scalar52RModL.l0.toNat := by decide
  have hR1 : (0x3bab5ac67e45a#64 : BitVec 64).toNat = scalar52RModL.l1.toNat := by decide
  have hR2 : (0xfffffeb35e51b#64 : BitVec 64).toNat = scalar52RModL.l2.toNat := by decide
  have hR3 : (0xfffffffffffff#64 : BitVec 64).toNat = scalar52RModL.l3.toNat := by decide
  have hR4 : (0xfffffffffff#64 : BitVec 64).toNat = scalar52RModL.l4.toNat := by decide
  have hL0 : (0x2631a5cf5d3ed#64 : BitVec 64).toNat = 0x2631a5cf5d3ed := by decide
  have hL1 : (0xdea2f79cd6581#64 : BitVec 64).toNat = 0xdea2f79cd6581 := by decide
  have hL2 : (0x14def9#64 : BitVec 64).toNat = 0x14def9 := by decide
  have hm03_lo : v0_166 = a.l0 * 0xfffffffffffff#64 := by
    rw [hv0_166, hv0_163, hv0_162, ha0_eq, (shl_trunc32_mask52 w0).1]; exact lsl52_sub_eq_mul_mask52 _ _ rfl
  have hm04_lo : v0_197 = a.l0 * 0xfffffffffff#64 := by
    rw [hv0_197, hv0_165, hv0_164, ha0_eq, (shl_trunc32_mask52 w0).2]; exact lsl44_sub_eq_mul_mask44 _ _ rfl
  have hm13_lo : v0_198 = a.l1 * 0xfffffffffffff#64 := by
    rw [hv0_198, hv0_185, ha1_eq]; exact lsl52_sub_eq_mul_mask52 _ _ rfl
  have hm14_lo : v0_208 = a.l1 * 0xfffffffffff#64 := by
    rw [hv0_208, hv0_200, ha1_eq]; exact lsl44_sub_eq_mul_mask44 _ _ rfl
  have hm23_lo : v0_209 = a.l2 * 0xfffffffffffff#64 := by
    rw [hv0_209, hv0_201, (shl_mask52 v0_126).1, ← hv0_143, ha2_eq]; exact lsl52_sub_eq_mul_mask52 _ _ rfl
  have hm24_lo : v1_2 = a.l2 * 0xfffffffffff#64 := by
    rw [hv1_2, hv0_218, (shl_mask52 v0_126).2, ← hv0_143, ha2_eq]; exact lsl44_sub_eq_mul_mask44 _ _ rfl
  have hm33_lo : v1_3 = a.l3 * 0xfffffffffffff#64 := by
    rw [hv1_3, hv0_205, ha3_eq]; exact lsl52_sub_eq_mul_mask52 _ _ rfl
  have hm34_lo : v1_28 = a.l3 * 0xfffffffffff#64 := by
    rw [hv1_28, hv1_9, ha3_eq]; exact lsl44_sub_eq_mul_mask44 _ _ rfl
  have hm43_lo : v1_29 = a.l4 * 0xfffffffffffff#64 := by
    rw [hv1_29, hv1_11, hv0_231, ha4_eq, (shl_trunc32_ushr16 w3).1, ← wideLoW64_zero_l4 w0 w1 w2 w3]
    exact lsl52_sub_eq_mul_mask52 _ _ rfl
  have hm44_lo : v2_88 = a.l4 * 0xfffffffffff#64 := by
    rw [hv2_88, hv2_77, hv0_64, ha4_eq, (shl_trunc32_ushr16 w3).2, ← wideLoW64_zero_l4 w0 w1 w2 w3]
    exact lsl44_sub_eq_mul_mask44 _ _ rfl
  have ⟨hp00, b00⟩ := pair128_mul_const_lt hl0 (ha0_eq ▸ hv0_72) (ha0_eq ▸ hv0_75) hR0
  have ⟨hp01, b01⟩ := pair128_mul_const_lt hl0 (ha0_eq ▸ hv0_73) (ha0_eq ▸ hv0_74) hR1
  have ⟨hp02, b02⟩ := pair128_mul_const_lt hl0 (ha0_eq ▸ hv0_83) (ha0_eq ▸ hv0_85) hR2
  have ⟨hp03, b03⟩ := pair128_mul_const_lt hl0 (ha0_eq ▸ hv0_76) hm03_lo hR3
  have ⟨hp04, b04⟩ := pair128_mul_const_lt hl0 (ha0_eq ▸ hv0_160) hm04_lo hR4
  have ⟨hp10, b10⟩ := pair128_mul_const_lt hl1 (ha1_eq ▸ hv0_86) (ha1_eq ▸ hv0_87) hR0
  have ⟨hp11, b11⟩ := pair128_mul_const_lt hl1 (ha1_eq ▸ hv0_92) (ha1_eq ▸ hv0_88) hR1
  have ⟨hp12, b12⟩ := pair128_mul_const_lt hl1 (ha1_eq ▸ hv0_99) (ha1_eq ▸ hv0_97) hR2
  have ⟨hp13, b13⟩ := pair128_mul_const_lt hl1 (ha1_eq ▸ hv0_106) hm13_lo hR3
  have ⟨hp14, b14⟩ := pair128_mul_const_lt hl1 (ha1_eq ▸ hv0_161) hm14_lo hR4
  have ⟨hp20, b20⟩ := pair128_mul_const_lt hl2 (ha2_eq ▸ hv1_90) (ha2_eq ▸ hv1_87) hR0
  have ⟨hp21, b21⟩ := pair128_mul_const_lt hl2 (ha2_eq ▸ hv0_148) (ha2_eq ▸ hv0_149) hR1
  have ⟨hp22, b22⟩ := pair128_mul_const_lt hl2 (ha2_eq ▸ hv1_102) (ha2_eq ▸ hv1_73) hR2
  have ⟨hp23, b23⟩ := pair128_mul_const_lt hl2 (ha2_eq ▸ hv0_167) hm23_lo hR3
  have ⟨hp24, b24⟩ := pair128_mul_const_lt hl2 (ha2_eq ▸ hv0_175) hm24_lo hR4
  have ⟨hp30, b30⟩ := pair128_mul_const_lt hl3 (ha3_eq ▸ hv0_152) (ha3_eq ▸ hv0_159) hR0
  have ⟨hp31, b31⟩ := pair128_mul_const_lt hl3 (ha3_eq ▸ hv1_129) (ha3_eq ▸ hv1_146) hR1
  have ⟨hp32, b32⟩ := pair128_mul_const_lt hl3 (ha3_eq ▸ hv0_206) (ha3_eq ▸ hv0_196) hR2
  have ⟨hp33, b33⟩ := pair128_mul_const_lt hl3 (ha3_eq ▸ hv0_170) hm33_lo hR3
  have ⟨hp34, b34⟩ := pair128_mul_const_lt hl3 (ha3_eq ▸ hv1_4) hm34_lo hR4
  have ⟨hp40, b40⟩ := pair128_mul_const_lt hl4 (ha4_eq ▸ hv1_161) (ha4_eq ▸ hv1_156) hR0
  have ⟨hp41, b41⟩ := pair128_mul_const_lt hl4 (ha4_eq ▸ hv2_0) (ha4_eq ▸ hv1_190) hR1
  have ⟨hp42, b42⟩ := pair128_mul_const_lt hl4 (ha4_eq ▸ hv0_225) (ha4_eq ▸ hv0_211) hR2
  have ⟨hp43, b43⟩ := pair128_mul_const_lt hl4 (ha4_eq ▸ hv0_171) hm43_lo hR3
  have ⟨hp44, b44⟩ := pair128_mul_const_lt hl4 (ha4_eq ▸ hv2_74) hm44_lo hR4
  have ⟨hs1, bs1⟩ := adc_step_lt hp10 hp01 b10 b01 (by decide) hv0_98 hv0_95
  have ⟨hs2, bs2⟩ := adc_step_lt hp11 hp02 b11 b02 (by decide) hv0_121 hv0_110
  have ⟨hs3a, bs3a⟩ := adc_step_lt hp12 hp03 b12 b03 (by decide) hv0_176 hv0_168
  have ⟨hs3b, bs3b⟩ := adc_step_lt hs3a hp21 bs3a b21 (by decide) hv0_184 hv0_178
  have ⟨hs3, bs3⟩ := adc_step_lt hs3b hp30 bs3b b30 (by decide) hv0_202 hv0_194
  have ⟨hs4, bs4⟩ := adc_step_lt hp13 hp04 b13 b04 (by decide) hv0_207 hv0_203
  have ⟨hs5a, bs5a⟩ := adc_step_lt hp23 hp14 b23 b14 (by decide) hv0_230 hv0_216
  have ⟨hs5, bs5⟩ := adc_step_lt hs5a hp32 bs5a b32 (by decide) hv1_5 hv1_0
  have ⟨hs6a, bs6a⟩ := adc_step_lt hp33 hp24 b33 b24 (by decide) hv1_20 hv1_7
  have ⟨hs6, bs6⟩ := adc_step_lt hs6a hp42 bs6a b42 (by decide) hv1_31 hv1_21
  have ⟨hs7, bs7⟩ := adc_step_lt hp43 hp34 b43 b34 (by decide) hv1_34 hv1_32
  -- Cols 0..8
  have hn0_lt : v0_224.toNat < 2 ^ 52 := by rw [hv0_224]; exact mask52_lt _
  have ⟨hm00, bm00⟩ := pair128_mul_const_lt hn0_lt hv1_23 hv1_10 hL0
  have ⟨hc0, _⟩ := adc_step_lt hm00 hp00 bm00 b00 (by decide) hv1_40 hv1_35
  have ⟨he0, hq0_lt⟩ := mont_div52_col0 hp00 hv0_224 hv0_199 hv1_49 hc0 b00 bm00
  have ⟨hm01, bm01⟩ := pair128_mul_const_lt hn0_lt hv1_37 hv1_30 hL1
  have ⟨hc1a, bc1a⟩ := adc_step_lt hs1 hm01 bs1 bm01 (by decide) hv1_74 hv1_58
  have ⟨hc1b, bc1b⟩ := adc_step_lt hc1a (rfl : pair128 0#64 v1_49 = _) bc1a hq0_lt (by decide) hv1_78 hv1_75
  have hn1_lt : v1_84.toNat < 2 ^ 52 := by rw [hv1_84]; exact mask52_lt _
  have ⟨hm10, bm10⟩ := pair128_mul_const_lt hn1_lt hv1_86 hv1_85 hL0
  have ⟨hc1, _⟩ := adc_step_lt hm10 hc1b bm10 bc1b (by decide) hv1_91 hv1_88
  have ⟨he1, hq1_lt⟩ := mont_div52_col hc1b hv1_84 hv1_77 hv1_99 hv1_98 hc1 bc1b bm10
  have ⟨hm02, bm02⟩ := pair128_mul_const_lt hn0_lt hv1_82 hv1_80 hL2
  have ⟨hm11, bm11⟩ := pair128_mul_const_lt hn1_lt hv1_100 hv1_94 hL1
  have ⟨hc2a, bc2a⟩ := adc_step_lt hs2 hm02 bs2 bm02 (by decide) hv1_95 hv1_92
  have ⟨hc2b, bc2b⟩ := adc_step_lt hc2a hp20 bc2a b20 (by decide) hv1_101 hv1_96
  have ⟨hc2c, bc2c⟩ := adc_step_lt hc2b hm11 bc2b bm11 (by decide) hv1_118 hv1_104
  have ⟨hc2d, bc2d⟩ := adc_step_lt hc2c (rfl : pair128 v1_99 v1_98 = _) bc2c hq1_lt (by decide) hv1_126 hv1_119
  have hn2_lt : v1_131.toNat < 2 ^ 52 := by rw [hv1_131]; exact mask52_lt _
  have ⟨hm20, bm20⟩ := pair128_mul_const_lt hn2_lt hv1_133 hv1_132 hL0
  have ⟨hc2, _⟩ := adc_step_lt hm20 hc2d bm20 bc2d (by decide) hv1_138 hv1_135
  have ⟨he2, hq2_lt⟩ := mont_div52_col hc2d hv1_131 hv1_125 hv1_140 hv1_139 hc2 bc2d bm20
  have ⟨hm12, bm12⟩ := pair128_mul_const_lt hn1_lt hv1_113 hv1_128 hL2
  have ⟨hm21, bm21⟩ := pair128_mul_const_lt hn2_lt hv1_137 hv1_134 hL1
  have ⟨hc3a, bc3a⟩ := adc_step_lt hs3 hm12 bs3 bm12 (by decide) hv1_145 hv1_143
  have ⟨hc3b, bc3b⟩ := adc_step_lt hc3a hm21 bc3a bm21 (by decide) hv1_149 hv1_147
  have ⟨hc3c, bc3c⟩ := adc_step_lt hc3b (rfl : pair128 v1_140 v1_139 = _) bc3b hq2_lt (by decide) hv1_153 hv1_150
  have hn3_lt : v1_158.toNat < 2 ^ 52 := by rw [hv1_158]; exact mask52_lt _
  have ⟨hm30, bm30⟩ := pair128_mul_const_lt hn3_lt hv1_160 hv1_159 hL0
  have ⟨hc3, _⟩ := adc_step_lt hm30 hc3c bm30 bc3c (by decide) hv1_165 hv1_162
  have ⟨he3, hq3_lt⟩ := mont_div52_col hc3c hv1_158 hv1_152 hv1_167 hv1_166 hc3 bc3c bm30
  have ⟨hm04, bm04⟩ := pair128_ubfx20_lsl44_lt hv0_224 hv1_171 hv1_168
  have ⟨hm22, bm22⟩ := pair128_mul_const_lt hn2_lt hv1_142 hv1_155 hL2
  have ⟨hm31, bm31⟩ := pair128_mul_const_lt hn3_lt hv1_175 hv1_164 hL1
  have ⟨hc4a, bc4a⟩ := adc_step_lt hs4 hm04 bs4 bm04 (by decide) hv1_172 hv1_169
  have ⟨hc4b, bc4b⟩ := adc_step_lt hc4a hp22 bc4a b22 (by decide) hv1_176 hv1_173
  have ⟨hc4c, bc4c⟩ := adc_step_lt hc4b hp31 bc4b b31 (by decide) hv1_179 hv1_177
  have ⟨hc4d, bc4d⟩ := adc_step_lt hc4c hp40 bc4c b40 (by decide) hv1_184 hv1_180
  have ⟨hc4e, bc4e⟩ := adc_step_lt hc4d hm22 bc4d bm22 (by decide) hv1_187 hv1_185
  have ⟨hc4f, bc4f⟩ := adc_step_lt hc4e hm31 bc4e bm31 (by decide) hv1_191 hv1_188
  have ⟨hc4g, bc4g⟩ := adc_step_lt hc4f (rfl : pair128 v1_167 v1_166 = _) bc4f hq3_lt (by decide) hv1_195 hv1_192
  have hn4_lt : v2_3.toNat < 2 ^ 52 := by rw [hv2_3]; exact mask52_lt _
  have ⟨hm40, bm40⟩ := pair128_mul_const_lt hn4_lt hv2_5 hv2_4 hL0
  have ⟨hc4, _⟩ := adc_step_lt hm40 hc4g bm40 bc4g (by decide) hv2_10 hv2_7
  have ⟨he4, hq4_lt⟩ := mont_div52_col hc4g hv2_3 hv1_194 hv2_16 hv2_15 hc4 bc4g bm40
  have ⟨hm14, bm14⟩ := pair128_ubfx20_lsl44_lt hv1_84 hv2_11 hv2_12
  have ⟨hm32, bm32⟩ := pair128_mul_const_lt hn3_lt hv2_1 hv1_183 hL2
  have ⟨hm41, bm41⟩ := pair128_mul_const_lt hn4_lt hv2_9 hv2_6 hL1
  have ⟨hc5a, bc5a⟩ := adc_step_lt hs5 hm14 bs5 bm14 (by decide) hv2_17 hv2_13
  have ⟨hc5b, bc5b⟩ := adc_step_lt hc5a hp41 bc5a b41 (by decide) hv2_21 hv2_18
  have ⟨hc5c, bc5c⟩ := adc_step_lt hc5b hm32 bc5b bm32 (by decide) hv2_24 hv2_22
  have ⟨hc5d, bc5d⟩ := adc_step_lt hc5c hm41 bc5c bm41 (by decide) hv2_28 hv2_25
  have ⟨hc5e, bc5e⟩ := adc_step_lt hc5d (rfl : pair128 v2_16 v2_15 = _) bc5d hq4_lt (by decide) hv2_32 hv2_29
  have ⟨he5, hq5_lt⟩ := split52_col hc5e hv2_41 hv2_37 hv2_36 bc5e
  have ⟨hm24, bm24⟩ := pair128_ubfx20_lsl44_lt hv1_131 hv2_31 hv2_33
  have ⟨hm42, bm42⟩ := pair128_mul_const_lt hn4_lt hv2_27 hv2_20 hL2
  have ⟨hc6a, bc6a⟩ := adc_step_lt hs6 hm24 bs6 bm24 (by decide) hv2_38 hv2_34
  have ⟨hc6b, bc6b⟩ := adc_step_lt hc6a hm42 bc6a bm42 (by decide) hv2_48 hv2_42
  have ⟨hc6c, bc6c⟩ := adc_step_lt hc6b (rfl : pair128 v2_37 v2_36 = _) bc6b hq5_lt (by decide) hv2_55 hv2_49
  have ⟨he6, hq6_lt⟩ := split52_col hc6c hv2_69 hv2_66 hv2_65 bc6c
  have ⟨hm34, bm34⟩ := pair128_ubfx20_lsl44_lt hv1_158 hv2_56 hv2_57
  have ⟨hc7a, bc7a⟩ := adc_step_lt hs7 hm34 bs7 bm34 (by decide) hv2_64 hv2_58
  have ⟨hc7b, bc7b⟩ := adc_step_lt hc7a (rfl : pair128 v2_66 v2_65 = _) bc7a hq6_lt (by decide) hv2_75 hv2_70
  have ⟨he7, hq7_lt⟩ := split52_col hc7b hv2_99 hv2_103 hv2_100 bc7b
  have ⟨hm44, bm44⟩ := pair128_ubfx20_lsl44_lt hv2_3 hv2_96 hv2_93
  have ⟨hc8a, bc8a⟩ := adc_step_cross_lt hp44 hm44 b44 bm44 (by decide) hv2_104 hv2_94
  have ⟨hc8b, bc8b⟩ := adc_step_lt hc8a (rfl : pair128 v2_103 v2_100 = _) bc8a hq7_lt (by decide) hv2_111 hv2_105
  have he8 : v2_113.toNat + v2_116.toNat * 2 ^ 52 =
      a.l4.toNat * scalar52RModL.l4.toNat + v2_3.toNat * 0x100000000000 + pair128 v2_103 v2_100 := by
    rw [pair128_split52_last hv2_113 hv2_116 (Nat.lt_of_lt_of_le (hc8b.symm ▸ bc8b) (by decide)), hc8b]
  have hab_lt := mul_lt_pow2_260_edOrderL_of_canonical_right ha_bnd.toLimbs52 scalar52RModL_canonical
  have ⟨hu4_lt, hU_lt, hU_mod⟩ := cios_montgomery_mod_spec (a := a) (b := scalar52RModL)
    (u0 := v2_41) (u1 := v2_69) (u2 := v2_99)
    hn0_lt hn1_lt hn2_lt hn3_lt hn4_lt hab_lt he0 he1
    (by rw [he2, Nat.add_comm (a.l1.toNat * _), Nat.add_right_comm _ (v0_224.toNat * _)])
    (by rw [he3, Nat.add_right_comm (a.l1.toNat * _) (a.l0.toNat * _), Nat.add_comm (a.l1.toNat * _)])
    (by rw [he4, Nat.add_right_comm (a.l1.toNat * _) (a.l0.toNat * _),
            Nat.add_right_comm _ (a.l0.toNat * _) (a.l2.toNat * _),
            Nat.add_right_comm (a.l1.toNat * _) (v0_224.toNat * _),
            Nat.add_right_comm _ (a.l0.toNat * _) (a.l3.toNat * _)])
    (by rw [he5, Nat.add_right_comm (a.l2.toNat * _) (a.l1.toNat * _), Nat.add_comm (a.l2.toNat * _),
            Nat.add_right_comm _ (v1_84.toNat * _)])
    (by rw [he6, Nat.add_comm (a.l3.toNat * _)]) he7 he8
  have hu0_lt : v2_41.toNat < 2 ^ 52 := by rw [hv2_41]; exact mask52_lt _
  have hu1_lt : v2_69.toNat < 2 ^ 52 := by rw [hv2_69]; exact mask52_lt _
  have hu2_lt : v2_99.toNat < 2 ^ 52 := by rw [hv2_99]; exact mask52_lt _
  have hu3_lt : v2_113.toNat < 2 ^ 52 := by rw [hv2_113]; exact mask52_lt _
  have hd1 : v2_97 = (v2_69 + v2_67.sshiftRight 63) + 0xfff215d086329a7f#64 := by rw [hv2_97, hv2_73, hv2_72]
  have hd2 : v2_115 = (v2_99 + v2_97.sshiftRight 63) + 0xffffffffffeb2107#64 := by
    rw [hv2_115, hv2_110, hv2_102, hv2_101]; exact d2_sub_norm _
  have hd3 : v2_121 = v2_113 + v2_115.sshiftRight 63 := by rw [hv2_121, hv2_120]
  have hd4 : v2_128 = (v2_116 + v2_121.sshiftRight 63) + 0xfffff00000000000#64 := by rw [hv2_128, hv2_125, hv2_124]
  have hbb_t8 : BitVec.zeroExtend 64 (BitVec.truncate 8 bbRet) = ((v2_128 >>> 63).truncate 8).zeroExtend 64 := by
    rw [hbb, hv2_129, uxtb_uxtb_eq]
  let mask := 0#64 - ((v2_128 >>> 63).truncate 8).zeroExtend 64
  let s0 := v2_83 + (mask &&& 0x2631a5cf5d3ed#64)
  let s1 := (mask &&& 0xdea2f79cd6581#64) + (s0 >>> 52) + v2_108
  let s2 := (v2_123 + (mask &&& 0x14def9#64)) + (s1 >>> 52)
  let s3 := v2_127 + (s2 >>> 52)
  let s4 := (v2_128 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
  let out : Scalar52 := ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64,
    s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64, s4 &&& 0x000f_ffff_ffff_ffff#64⟩
  obtain ⟨hcan, hval_mod, hs0, hs1, hs2, hs3, hs4⟩ := condSubL_spec
    hu0_lt hu1_lt hu2_lt hu3_lt hu4_lt hU_lt
    hv2_67 hd1 hd2 hd3 hd4 hv2_83 hv2_108 hv2_123 hv2_127 rfl rfl rfl rfl rfl rfl (out := out) rfl
  have hout_mod : (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * scalar52Val scalar52RModL) % edOrderL := by
    rw [hval_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hU_mod]
  have hout_val : scalar52Val out = leBytesToNat bs % edOrderL := by
    rw [reduce_out_eq_mod hcan hout_mod, hbs_eq, leBytesToNat_leBytes64_x4_eq]
  have hpack : scalar52PackedList ⟨s0, s1, s2, s3, s4⟩ = natToLeBytes 32 (leBytesToNat bs % edOrderL) := by
    rw [← hout_val]; exact scalar52PackedList_unmasked_eq_natToLeBytes32 hcan hs0 hs1 hs2 hs3 hs4
  apply pack_pair128_ent (by sep_cancel)
  rw [← hpack, ← wide_uzp1_trees_eq_packedList s0 s1 s2 s3 s4]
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
    ushl_vdec_44_36, ubfm64_48_51_eq, hbb_t8, show (52 % 64) = 52 from rfl]

/-- Symbol-addressed `AbiCallOk` contract for `<Scalar>::reduce`. -/
theorem scalar_reduce_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit (pl.symAddr scalarReduceSym)
      (ScalarReduceLoadedCtx pl)
      (scalarReduceSpec outPtr inPtr dq bs) := by
  rw [hpl.sym_reduce]
  exact scalar_reduce_atom_ok onExit pl outPtr inPtr dq bs hpl

/-- Atom-addressed `AbiCallOk` contract for `<Scalar>::from_bytes_mod_order` (`mov x1, x0; mov x0, x8; b Scalar::reduce`). -/
theorem scalar_from_bytes_mod_order_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB2_6Scalar20from_bytes_mod_orderAtom.id)
      (ScalarReduceLoadedCtx pl) (scalarFromBytesModOrderSpec inPtr sretPtr dq bs) := by
  let r : RelocSite := { offset := 8, kind := .jump26, addend := 0, target := .atom redAtom.id 0 }
  have hrel : relocSiteAt fromBytesAtom.relocs 8 = some r := rfl
  have hcall : AbiCallOk onExit (pl.callTarget fromBytesAtom.id 8 r.target)
      (ScalarReduceLoadedCtx pl) (scalarReduceSpec sretPtr inPtr dq bs) := by
    unfold LinkPlacement.callTarget LinkPlacement.targetBase; rw [hpl.ven_from_bytes_mod_order]
    dsimp only [r]; rw [BitVec.add_zero]; exact scalar_reduce_atom_ok onExit pl sretPtr inPtr dq bs hpl
  have hcode : ScalarReduceLoadedCtx pl ⊢ CodeAtomLoaded fromBytesAtom pl := by
    dsimp only [ScalarReduceLoadedCtx]; sep_frame
  intro rb0 cap hsp hcap; dsimp only [scalarFromBytesModOrderSpec]
  sym_open_inv as ⟨hx0, hx8, hlen, hin_bnd, hsret_bnd⟩
  refine Reaches.mono_pre (sepConj_mono_left _
    ((Entails.of_eq (AtomSep.pers_dup _)).trans (sepConj_mono_right _ hcode))) ?_
  have hrb0 : rb0 = { rb0 with x0 := inPtr, x8 := sretPtr } := by
    cases rb0; dsimp only at hx0 hx8; subst hx0 hx8; rfl
  rw [hrb0]; sym_block to 0x8
  generalize hrb1 : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb1
  have hsp1 : rb1.sp = rb0.sp := by rw [← hrb1]
  refine Reaches.mono_pre (P' := ScalarReduceLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗
      (scalarReduceSpec sretPtr inPtr dq bs).pre rb1 ∗ CodeAtomLoaded fromBytesAtom pl) ?_ ?_
  · rw [hsp1]; dsimp only [scalarReduceSpec]
    refine (by sep_perm : _ ⊢ ScalarReduceLoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow rb0.sp cap ∗
      (ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32) ∗ CodeAtomLoaded fromBytesAtom pl).trans ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (AtomSep.pure_sepConj_intro_left ⟨by rw [← hrb1], by rw [← hrb1], hlen, hin_bnd, hsret_bnd⟩ Entails.rfl))))
  exact step_atom_tail_jump26_conseq (off := 8) (r := r)
    hcode hrel rfl rfl rfl (by decide) (by decide) (by rw [← hrb1])
    (by rw [← hrb1]; constructor <;> rfl) (by rw [hsp1]; exact hsp) hcap hcall
    (fun _ _ => by rw [hsp1]; dsimp only [scalarReduceSpec]; sep_cancel)

/-- Symbol-addressed `AbiCallOk` contract for `<Scalar>::from_bytes_mod_order`. -/
theorem scalar_from_bytes_mod_order_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (inPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym)
      (ScalarReduceLoadedCtx pl)
      (scalarFromBytesModOrderSpec inPtr sretPtr dq bs) := by
  rw [hpl.sym_from_bytes_mod_order]
  exact scalar_from_bytes_mod_order_atom_ok onExit pl inPtr sretPtr dq bs hpl

/-- Generic postcondition weakening from `scalarFromBytesModOrderSpec ... .full` to
    `scalarFromBytesModOrderUninitSpec` via `AtomSep.stackFrame_ptsTo_to_uninit_len`. -/
theorem scalar_from_bytes_mod_order_uninit_of_ok {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    (stackNeed : Nat) (inPtr sretPtr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 32) (hstack : 192 ≤ stackNeed := by decide)
    (hok : AbiCallOk onExit entry ctx (scalarFromBytesModOrderSpec inPtr sretPtr .full bs)) :
    AbiCallOk onExit entry ctx (scalarFromBytesModOrderUninitSpec stackNeed inPtr sretPtr bs) := by
  intro rb cap hsp hle
  dsimp only [scalarFromBytesModOrderUninitSpec]
  sym_open_inv as ⟨hx0, hx8, hin_bnd, hsret_bnd⟩
  have hpre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo inPtr .full bs ∗ ptsToUninit sretPtr 32) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (scalarFromBytesModOrderSpec inPtr sretPtr .full bs).pre rb) := by
    dsimp only [scalarFromBytesModOrderSpec]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (AtomSep.pure_sepConj_intro_left ⟨hx0, hx8, hlen, hin_bnd, hsret_bnd⟩ Entails.rfl)))
  apply Reaches.bupd_post
  refine Reaches.mono_pre hpre (Reaches.mono_post ?_ (hok rb cap hsp (Nat.le_trans hstack hle)))
  intro pc'
  dsimp only [scalarFromBytesModOrderSpec]
  have huninit : ptsTo inPtr .full bs ⊢ |==> ptsToUninit inPtr 32 :=
    stackFrame_ptsTo_to_uninit_len hlen
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_sepExists _))
  refine sepExists_mono fun rb' => ?_
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
  exact sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ huninit) (AtomSep.bupd_frame_r _ _))

/-- Direct symbol-addressed `scalarModCallSpec`-compatible contract for `<Scalar>::from_bytes_mod_order`. -/
theorem scalar_from_bytes_mod_order_uninit_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stackNeed : Nat) (inPtr sretPtr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 32) (hstack : 192 ≤ stackNeed := by decide)
    (hpl : ScalarReducePlacement pl) :
    AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderSym)
      (ScalarReduceLoadedCtx pl)
      (scalarFromBytesModOrderUninitSpec stackNeed inPtr sretPtr bs) :=
  scalar_from_bytes_mod_order_uninit_of_ok stackNeed inPtr sretPtr bs hlen hstack
    (scalar_from_bytes_mod_order_sym_ok onExit pl inPtr sretPtr .full bs hpl)

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce
