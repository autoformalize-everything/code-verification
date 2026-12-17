/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.Field51SqrtRatioIDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `FieldElement51::sqrt_ratio_i` (`SqrtRatio`)

Proves `0-sorry` `AbiCallOk` contract `fe51_sqrt_ratio_i_ctx_ok` for `FieldElement51::sqrt_ratio_i`
via `VDec` (`Field51SqrtRatioIDecomp`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails
  ptsTo ptsToUninit ptsToU8 ptsToU32 ptsToU64 emp sepConj sepExists
  pers_dup sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VDec.IR (CalleeEnv IRReaches allocasUninit wpOps)
open VDec.Lift (
  abiCallSpec abiCallSpecSret calleeEnvOfList
  CalleeAbiEnv calleeAbiEnv_8 calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  irFnOk_abi3 liftFnAtom_abi_sound_withMaxCalleeStack
)
open VerifiedLibraries.Common (p25519 fpNeg fpMul fpSq fpPow sqrtM1 natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom cst16_off140Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51ToFp Fe51Wide Fe51Tight fe51SqrtM1
  fe51WeakReduce fe51Quot fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes packLimbs51ToBytes32
  fe51Zero fe51Sub fe51Sub_props fe51ToFp_zero fe51ToFp_sqrtM1 fe51SqrtM1_tight
  fe51ToFp_lt ptsTo_fe51Bytes_eq subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym fe51ToBytesSym
  sqrtRatioICallOffsets subtleBlackBoxU8Spec subtleCtEq32Spec fe51ToBytesSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  roData_fe51SqrtM1 roData_cst16_off140 p58_chain_eq iterFpSq_one
  sqrt_ratio_i_pure_spec fe51_is_negative_bit fe51Bytes_ptsToU128_lo fe51Bytes_ptsToU128_hi
  sub_bias1_0_and_mask51 sub_bias1_k_and_mask51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (fe51SqrtRatioISpec SqrtRatioIPost)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  fe51_reclaim bupd_ptsTo_uninit ab_slot_bnd lit_bias16_0_movk lit_bias16_k
  zext64_19 zext64_trunc32_19 mod64_51_eq trunc32_ushr51_eq
  simd_dup_cond_f simd_dup_cond_t simd_umov_cond_t
  trunc8_trunc32 trunc8_zext64 trunc32_zext64 pack32_plain_eq
  bv128_truncate64_append evalSimdInsDupVec_dup2d evalSimdInsDupGpr_hi64
  evalSimdThreeSame_sub2d evalSimdThreeSame_and16b evalSimdImmShift_usra_2d_51
)
open GeneratedLean.VDec.Field51SqrtRatioIDecomp (
  field51SqrtRatioIMachCFG field51SqrtRatioIHints field51SqrtRatioIIR
  field51SqrtRatioI_ir_11 field51SqrtRatioI_ir_12
  field51SqrtRatioI_decompiled field51SqrtRatioI_all64
)

set_option allowUnsafeReducibility true
attribute [local irreducible]
  p25519 fpNeg fpMul fpSq fpPow sqrtM1 iterFpSq fe51ToFp

/-! ## 1. Callee Environment, `.rodata`, & Local VDec Helpers -/

private abbrev sqrtAtom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom
private abbrev sqrtM1Atom := lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom

private def sqrtCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl field51SqrtRatioIMachCFG.symSigs [
    fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec,
    fun s => ∃ dst src dIn fe k, s = abiCallSpecSret 2 0 (fe51Pow2kSpec dst src dIn fe k),
    fun s => ∃ dst src dIn fe, s = abiCallSpecSret 1 0 (fe51ToBytesSpec dst src dIn fe),
    fun s => ∃ dst pA pB dA dB a b, s = abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
    fun s => ∃ dst src dIn fe, s = abiCallSpec 2 0 (fe51Pow22501Spec dst src dIn fe),
    fun s => ∃ pA pB dA dB bsA bsB, s = abiCallSpec 2 1 (subtleCtEq32Spec pA pB dA dB bsA bsB),
    fun _ => False, fun _ => False
  ]

private theorem fe51Bytes_ptsTo16_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsTo ptr dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (ptr + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := fe51Bytes_ptsToU128_lo ptr dq fe

private theorem fe51Bytes_ptsTo16_hi_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU64 ptr dq fe.l0 ∗
       ptsTo (ptr + 8#64) dq (Arm64.leBytes128 (fe.l2 ++ fe.l1)) ∗
       ptsTo (ptr + 24#64) dq (Arm64.leBytes128 (fe.l4 ++ fe.l3))) := fe51Bytes_ptsToU128_hi ptr dq fe

private theorem len_natToLeBytes32 (n : Nat) : (natToLeBytes 32 n).length = 32 := by simp [natToLeBytes]

private theorem ptsTo_bytes8_eq (p : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsToU8 p dq b0 ∗ ptsToU8 (p + 1#64) dq b1 ∗ ptsToU8 (p + 2#64) dq b2 ∗ ptsToU8 (p + 3#64) dq b3 ∗
     ptsToU8 (p + 4#64) dq b4 ∗ ptsToU8 (p + 5#64) dq b5 ∗ ptsToU8 (p + 6#64) dq b6 ∗ ptsToU8 (p + 7#64) dq b7) =
    ptsTo p dq [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h1 : ∀ (q : BitVec 64) (x : BitVec 8) (xs : List (BitVec 8)), xs.length + 1 ≤ 2 ^ 64 →
      ptsTo q dq (x :: xs) = (ptsToU8 q dq x ∗ ptsTo (q + 1#64) dq xs) := fun q x xs hlen =>
    AtomSep.ptsTo_append (addr := q) (dq := dq) (bs1 := [x]) (bs2 := xs) (by simpa [Nat.add_comm] using hlen)
  symm; iterate 8 (rw [h1 _ _ _ (by simp)])
  simp only [AtomSep.ptsTo_nil, AtomSep.sepConj_emp, BitVec.add_assoc]; rfl

private theorem ptsTo_bytes8_off8 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsToU8 (p + 8#64) .full b0 ∗ ptsToU8 (p + 9#64) .full b1 ∗ ptsToU8 (p + 10#64) .full b2 ∗
     ptsToU8 (p + 11#64) .full b3 ∗ ptsToU8 (p + 12#64) .full b4 ∗ ptsToU8 (p + 13#64) .full b5 ∗
     ptsToU8 (p + 14#64) .full b6 ∗ ptsToU8 (p + 15#64) .full b7) =
    ptsTo (p + 8#64) .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_bytes8_eq (p + 8#64) .full b0 b1 b2 b3 b4 b5 b6 b7

private theorem ptsTo_bytes8_off16 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsToU8 (p + 16#64) .full b0 ∗ ptsToU8 (p + 17#64) .full b1 ∗ ptsToU8 (p + 18#64) .full b2 ∗
     ptsToU8 (p + 19#64) .full b3 ∗ ptsToU8 (p + 20#64) .full b4 ∗ ptsToU8 (p + 21#64) .full b5 ∗
     ptsToU8 (p + 22#64) .full b6 ∗ ptsToU8 (p + 23#64) .full b7) =
    ptsTo (p + 16#64) .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_bytes8_eq (p + 16#64) .full b0 b1 b2 b3 b4 b5 b6 b7

private theorem ptsTo_bytes8_off24 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsToU8 (p + 24#64) .full b0 ∗ ptsToU8 (p + 25#64) .full b1 ∗ ptsToU8 (p + 26#64) .full b2 ∗
     ptsToU8 (p + 27#64) .full b3 ∗ ptsToU8 (p + 28#64) .full b4 ∗ ptsToU8 (p + 29#64) .full b5 ∗
     ptsToU8 (p + 30#64) .full b6 ∗ ptsToU8 (p + 31#64) .full b7) =
    ptsTo (p + 24#64) .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_bytes8_eq (p + 24#64) .full b0 b1 b2 b3 b4 b5 b6 b7

private theorem fe51_to_bytes_ir_fold_join (p u0 u1 u2 u3 u4 : BitVec 64) :
    (ptsTo p .full [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
       (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
       (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
          ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
       (u1 >>> 5).truncate 8] ∗
     ptsTo (p + 8#64) .full [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8,
       (u1 >>> 37).truncate 8,
       ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
       (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ∗
     ptsTo (p + 16#64) .full [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
       ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
       (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ∗
     ptsTo (p + 24#64) .full [(u3 >>> 39).truncate 8,
       ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
       (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
       (u4 >>> 36).truncate 8, (Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 8]) =
    ptsTo p .full (packLimbs51ToBytes32
      ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩) := by
  have hj : ∀ (q : BitVec 64) (a b : List (BitVec 8)), a.length = 8 → b.length + 8 ≤ 2 ^ 64 →
      (ptsTo q .full a ∗ ptsTo (q + 8#64) .full b) = ptsTo q .full (a ++ b) := fun q a b ha hb => by
    have h := AtomSep.ptsTo_append (addr := q) (dq := .full) (bs1 := a) (bs2 := b) (by omega)
    rw [ha] at h; exact h.symm
  rw [show p + 24#64 = p + 16#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      hj (p + 16#64) _ _ rfl (by simp),
      show p + 16#64 = p + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      hj (p + 8#64) _ _ rfl (by simp), hj p _ _ rfl (by simp)]
  simpa only [List.append_assoc] using congrArg (ptsTo p .full) (pack32_plain_eq u0 u1 u2 u3 u4)

private theorem vdec_simd_orr_self (v : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true false 2#2 3#5 v v 0#128 = v := by simp [VDec.IR.evalSimdThreeSameVal]

private theorem bsl_sel_bool (b : Bool) (a c : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 a c
      ((0#64 - (if b then 1#64 else 0#64)) ++ (0#64 - (if b then 1#64 else 0#64))) =
    if b then a else c := by
  cases b
  · simp [VDec.IR.evalSimdThreeSameVal]
  · change VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 a c (BitVec.allOnes 128) = a
    simp only [VDec.IR.evalSimdThreeSameVal, beq_self_eq_true, ↓reduceIte, BitVec.and_allOnes]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bif_sel_bool (b : Bool) (a c : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 a
      ((0#64 - (if b then 1#64 else 0#64)) ++ (0#64 - (if b then 1#64 else 0#64))) c =
    if b then c else a := by
  cases b
  · change VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 a 0#128 c = a
    simp only [VDec.IR.evalSimdThreeSameVal, beq_self_eq_true, ↓reduceIte,
      show ~~~(0#128 : BitVec 128) = BitVec.allOnes 128 from rfl, BitVec.and_allOnes]
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · change VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 a (BitVec.allOnes 128) c = c
    simp [VDec.IR.evalSimdThreeSameVal]

private theorem bv64_sel_bool (b : Bool) (x y : BitVec 64) :
    ((x &&& (0#64 - (if b then 1#64 else 0#64))) ||| (y &&& ((if b then 1#64 else 0#64) - 1#64))) =
    if b then x else y := by
  cases b <;> simp [show (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 from rfl]

private theorem bool_or_bv64 (a b : Bool) :
    ((BitVec.truncate 32 (if a then 1#64 else 0#64) |||
      BitVec.truncate 32 (if b then 1#64 else 0#64)).zeroExtend 64) =
    if (a || b) then 1#64 else 0#64 := by cases a <;> cases b <;> decide
private theorem zext8_bool_bv64 (b : Bool) :
    ((if b then 1#64 else 0#64).truncate 8).zeroExtend 64 = if b then 1#64 else 0#64 := by cases b <;> decide
private theorem and_ff_bool_bv64 (b : Bool) :
    ((if b then 1#64 else 0#64) &&& 255#64) = if b then 1#64 else 0#64 := by cases b <;> decide
private theorem trunc8_bool_bv64 (b : Bool) :
    BitVec.truncate 8 (if b = true then 1#64 else 0#64) = if b = true then 1#8 else 0#8 := by cases b <;> decide
private theorem trunc8_zext64_8 (x : BitVec 8) : (x.zeroExtend 64).truncate 8 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
private theorem is_neg_bit_zext (x : BitVec 64) :
    ((x.truncate 32 &&& 1#32).zeroExtend 64) = (x &&& 1#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases i with
  | zero => simp
  | succ k => simp [hi]
private theorem fe51_cells_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU64 ptr dq fe.l0 ∗ ptsToU64 (ptr + 8#64) dq fe.l1 ∗
       ptsToU64 (ptr + 16#64) dq fe.l2 ∗ ptsToU64 (ptr + 24#64) dq fe.l3 ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := ptsTo_fe51Bytes_eq ptr dq fe
private theorem bias1_0_lit_eq :
    (18446744073709551312#64 &&& 281474976710655#64 ||| 1970324836974592#64 : BitVec 64) =
      0x0007fffffffffed0#64 := by decide
private theorem ite_apply {α β : Type} (b : Bool) (x y : α) (f : α → β) :
    (if b then f x else f y) = f (if b then x else y) := by cases b <;> rfl
private theorem ite_fe51_tight (b : Bool) {x y : Fe51} (hx : Fe51Tight x) (hy : Fe51Tight y) :
    Fe51Tight (if b then x else y) := by cases b <;> assumption
private theorem join_uninit_8_8 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) = ptsToUninit p 16 :=
  (@AtomSep.ptsToUninit_add p 8 8 (by decide)).symm
private theorem join_uninit_16_16 (p : BitVec 64) :
    (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) = ptsToUninit p 32 :=
  (@AtomSep.ptsToUninit_add p 16 16 (by decide)).symm
private theorem bupd_u64_uninit (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  AtomSep.ptsTo_uninit_of_full p (Arm64.leBytes64 v)
private theorem fpSub_zero_eq_fpNeg (x : Nat) (hx : x < p25519) :
    VerifiedLibraries.Common.fpSub 0 x = fpNeg x := by
  unfold VerifiedLibraries.Common.fpSub fpNeg p25519 at *; simp [Nat.mod_eq_of_lt hx]

private theorem fe51Sub_zero_bias1 (x : Fe51) :
    let n := fe51Sub fe51Zero x
    (((0x0007fffffffffed0#64 - x.l0) &&& 2251799813685247#64) + (bias16_k - x.l4) >>> 51 * 19#64 = n.l0) ∧
    (((0x0007fffffffffff0#64 - x.l1) &&& 2251799813685247#64) + (bias16_0 - x.l0) >>> 51 = n.l1) ∧
    (((0x0007fffffffffff0#64 - x.l2) &&& 2251799813685247#64) + (bias16_k - x.l1) >>> 51 = n.l2) ∧
    (((0x0007fffffffffff0#64 - x.l3) &&& 2251799813685247#64) + (bias16_k - x.l2) >>> 51 = n.l3) ∧
    (((0x0007fffffffffff0#64 - x.l4) &&& 2251799813685247#64) + (bias16_k - x.l3) >>> 51 = n.l4) := by
  dsimp only [fe51Sub, fe51Zero, fe51WeakReduce]
  simp only [show (2251799813685247#64 : BitVec 64) = mask51 from rfl,
    sub_bias1_0_and_mask51, sub_bias1_k_and_mask51, BitVec.zero_add, and_self]

private theorem fe51Sub_zero_limbs (x : Fe51) :
    let n := fe51Sub fe51Zero x
    ((bias16_0 - x.l0 &&& 2251799813685247#64) + (bias16_k - x.l4) >>> 51 * 19#64 = n.l0) ∧
    ((bias16_k - x.l1 &&& 2251799813685247#64) + (bias16_0 - x.l0) >>> 51 = n.l1) ∧
    ((bias16_k - x.l2 &&& 2251799813685247#64) + (bias16_k - x.l1) >>> 51 = n.l2) ∧
    ((bias16_k - x.l3 &&& 2251799813685247#64) + (bias16_k - x.l2) >>> 51 = n.l3) ∧
    ((bias16_k - x.l4 &&& 2251799813685247#64) + (bias16_k - x.l3) >>> 51 = n.l4) := by
  dsimp only [fe51Sub, fe51Zero, fe51WeakReduce]
  simp only [show (2251799813685247#64 : BitVec 64) = mask51 from rfl, BitVec.zero_add, and_self]

private theorem roData_sqrt_ent (pl : LinkPlacement) :
    (RODataAtomLoaded sqrtM1Atom pl ∗ RODataAtomLoaded cst16_off140Atom pl) ⊢
      ⌜(pl.atomAddr sqrtM1Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
      ptsTo (pl.atomAddr cst16_off140Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) := by
  refine Entails.trans (AtomSep.sepConj_mono (roData_fe51SqrtM1 pl) (roData_cst16_off140 pl)) ?_
  rw [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_, hb1⟩
  rw [AtomSep.sepConj_left_comm]; apply pure_sepConj_elim_left; intro _
  refine pure_sepConj_intro_left (Nat.le_trans hb1 (by decide)) ?_
  dsimp only [AtomSep.ptsToU128]; sep_perm

private theorem sqrtM1_symAddr (pl : LinkPlacement) :
    (sqrtCallees pl).symAddr 6 = pl.atomAddr sqrtM1Atom.id := by
  simp [sqrtCallees, calleeEnvOfList, field51SqrtRatioIMachCFG, VDec.Lift.symAddrOfSigs,
        AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl

private theorem cst140_symAddr (pl : LinkPlacement) :
    (sqrtCallees pl).symAddr 7 = pl.atomAddr cst16_off140Atom.id := by
  simp [sqrtCallees, calleeEnvOfList, field51SqrtRatioIMachCFG, VDec.Lift.symAddrOfSigs,
        AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl

private theorem sqrt_post_of_chain {u v v2 v3 v6 v7 uv3 uv7 t250 t252 p58 r0 r0_sq check nu nui r1 r_sel r_neg r_final : Fe51}
    {b1 b2 b3 : Bool}
    (hchk_t : Fe51Tight check) (hnu_t : Fe51Tight nu) (hnui_t : Fe51Tight nui)
    (hv2_fp : fe51ToFp v2 = iterFpSq 1 (fe51ToFp v)) (hv3_fp : fe51ToFp v3 = fpMul (fe51ToFp v2) (fe51ToFp v))
    (hv6_fp : fe51ToFp v6 = iterFpSq 1 (fe51ToFp v3)) (hv7_fp : fe51ToFp v7 = fpMul (fe51ToFp v6) (fe51ToFp v))
    (huv3_fp : fe51ToFp uv3 = fpMul (fe51ToFp u) (fe51ToFp v3)) (huv7_fp : fe51ToFp uv7 = fpMul (fe51ToFp u) (fe51ToFp v7))
    (ht250_fp : fe51ToFp t250 = fpPow (fe51ToFp uv7) (2 ^ 250 - 1))
    (ht252_fp : fe51ToFp t252 = iterFpSq 2 (fe51ToFp t250)) (hp58_fp : fe51ToFp p58 = fpMul (fe51ToFp uv7) (fe51ToFp t252))
    (hr0_fp : fe51ToFp r0 = fpMul (fe51ToFp uv3) (fe51ToFp p58)) (hr0_sq_fp : fe51ToFp r0_sq = iterFpSq 1 (fe51ToFp r0))
    (hchk_fp : fe51ToFp check = fpMul (fe51ToFp v) (fe51ToFp r0_sq))
    (hnu_fp : fe51ToFp nu = VerifiedLibraries.Common.fpSub (fe51ToFp fe51Zero) (fe51ToFp u))
    (hnui_fp : fe51ToFp nui = fpMul (fe51ToFp nu) (fe51ToFp fe51SqrtM1))
    (hr1_fp : fe51ToFp r1 = fpMul (fe51ToFp fe51SqrtM1) (fe51ToFp r0))
    (hb1_def : (fe51ToBytesPure check == natToLeBytes 32 (fe51ToFp u)) = b1)
    (hb2_def : (fe51ToBytesPure check == fe51ToBytesPure nu) = b2)
    (hb3_def : (fe51ToBytesPure check == fe51ToBytesPure nui) = b3)
    (hrsel_def : (if (b3 || b2) then r1 else r0) = r_sel)
    (hr_neg_fp : fe51ToFp r_neg = VerifiedLibraries.Common.fpSub (fe51ToFp fe51Zero) (fe51ToFp r_sel))
    (hrfin_def : (if (fe51ToFp r_sel % 2 == 1) then r_neg else r_sel) = r_final) :
    SqrtRatioIPost (fe51ToFp u) (fe51ToFp v) (b2 || b1) (fe51ToFp r_final) := by
  have hp := sqrt_ratio_i_pure_spec (fe51ToFp_lt u) (fe51ToFp_lt v)
  have hnu_eq : fe51ToFp nu = fpNeg (fe51ToFp u) := by
    rw [hnu_fp, fe51ToFp_zero]; exact fpSub_zero_eq_fpNeg _ (fe51ToFp_lt u)
  have hrneg_eq : fe51ToFp r_neg = fpNeg (fe51ToFp r_sel) := by
    rw [hr_neg_fp, fe51ToFp_zero]; exact fpSub_zero_eq_fpNeg _ (fe51ToFp_lt r_sel)
  have hp58_eq := p58_chain_eq _ _ _ _ ht250_fp ht252_fp hp58_fp
  dsimp only at hp
  rw [← hrfin_def, ← ite_apply _ r_neg r_sel fe51ToFp, hrneg_eq,
      ← hrsel_def, ← ite_apply _ r1 r0 fe51ToFp, hr1_fp, fe51ToFp_sqrtM1,
      ← hb1_def, ← hb2_def, ← hb3_def,
      fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, fe51ToBytesPure_eq_natToLeBytes hnu_t.toWide,
      fe51ToBytesPure_eq_natToLeBytes hnui_t.toWide, hnui_fp, hnu_eq, fe51ToFp_sqrtM1,
      hchk_fp, hr0_sq_fp, hr0_fp, huv3_fp, hp58_eq, huv7_fp, hv7_fp, hv6_fp, hv3_fp, hv2_fp,
      iterFpSq_one, iterFpSq_one, iterFpSq_one]
  exact hp

/-! ## 2. Block 11 SIMD Tail & Top-Level `AbiCallOk` Contract (`fe51_sqrt_ratio_i_ctx_ok`) -/

private theorem sqrt_b11_tail_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (a0 : BitVec 64)
    (r0 r1 : Fe51) (b1 b2 b3 : Bool) (hr0_t : Fe51Tight r0) (hr1_t : Fe51Tight r1)
    (env : List VDec.IR.Val)
    (hrot : VDec.IR.envGet env 0 = .i64 (if (b3 || b2) then 1#64 else 0#64))
    (h19 : VDec.IR.envGet env 51 = .i64 19#64)
    (hc2 : VDec.IR.envGet env 52 = .i64 (if b2 then 1#64 else 0#64))
    {P_in F : SepProp} {Q Qtail : List VDec.IR.Val → SepProp}
    (hPre : P_in ⊢
      ptsToUninit (ab 0 + 132#64) 16 ∗ ptsToUninit (ab 0 + 148#64) 32 ∗
      ptsToUninit (ab 0 + 180#64) 16 ∗
      ptsToU32 (ab 0 + 200#64) .full (BitVec.truncate 32 (if b1 then 1#64 else 0#64)) ∗
      ptsToU64 (ab 0 + 204#64) .full a0 ∗
      ptsTo (ab 0 + 292#64) .full (fe51Bytes r0) ∗
      ptsTo (ab 0 + 500#64) .full (fe51Bytes r1) ∗
      ptsTo (pl.atomAddr cst16_off140Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) ∗
      ptsToUninit a0 48 ∗ F)
    (hFinish : ∀ env',
      let r_sel := if (b3 || b2) then r1 else r0
      let r_neg := fe51Sub fe51Zero r_sel
      let r_final := if (fe51ToFp r_sel % 2 == 1) then r_neg else r_sel
      wpOps (sqrtCallees pl) ab [] env'
        (ptsToU8 a0 .full (if (b2 || b1) then 1#8 else 0#8) ∗
         ptsToUninit (a0 + 1#64) 7 ∗
         ptsTo (a0 + 8#64) .full (fe51Bytes r_final) ∗
         ptsTo (ab 0 + 132#64) .full (Arm64.leBytes128 (r_sel.l3 ++ r_sel.l2)) ∗
         ptsTo (ab 0 + 148#64) .full (Arm64.leBytes128 (r_sel.l4 ++ r_sel.l3)) ∗
         ptsTo (ab 0 + 164#64) .full (Arm64.leBytes128 (r_sel.l2 ++ r_sel.l1)) ∗
         ptsTo (ab 0 + 180#64) .full (Arm64.leBytes128 (r_sel.l1 ++ r_sel.l0)) ∗
         ptsToU32 (ab 0 + 200#64) .full (BitVec.truncate 32 (if b1 then 1#64 else 0#64)) ∗
         ptsToU64 (ab 0 + 204#64) .full a0 ∗
         ptsTo (ab 0 + 292#64) .full (fe51Bytes r_final) ∗
         ptsTo (ab 0 + 500#64) .full (fe51Bytes r1) ∗
         F)
        (fun env'' P'' =>
          VDec.IR.wpTerm (sqrtCallees pl)
            (fun bid args P3 => IRReaches field51SqrtRatioIIR (sqrtCallees pl) ab Q bid args P3 Qtail)
            (fun retVals P3 => P3 ⊢ Q retVals)
            field51SqrtRatioI_ir_12.term env'' P'' field51SqrtRatioIIR.allocas ab
            (fun retVals P3 => P3 ⊢ Qtail retVals))) :
    wpOps (sqrtCallees pl) ab (field51SqrtRatioI_ir_11.ops.drop 60) env P_in
      (fun env' P' =>
        VDec.IR.wpTerm (sqrtCallees pl)
          (fun bid args P'' => IRReaches field51SqrtRatioIIR (sqrtCallees pl) ab Q bid args P'' Qtail)
          (fun retVals P'' => P'' ⊢ Q retVals)
          field51SqrtRatioI_ir_11.term env' P' field51SqrtRatioIIR.allocas ab
          (fun retVals P'' => P'' ⊢ Qtail retVals)) := by
  refine VDec.IR.wpOps.conseq hPre ?_
  dsimp only [field51SqrtRatioI_ir_11, List.drop]
  ir_sep_rw [fe51Bytes_ptsTo16_hi_eq (ab 0 + 292#64) .full r0,
    fe51Bytes_ptsTo16_hi_eq (ab 0 + 500#64) .full r1]
  ir_steps
  simp +zetaDelta only [hrot, AtomSep.Pure.word128OfBytesLE_leBytes128, zext8_bool_bv64,
    simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    evalSimdInsDupVec_dup2d, vdec_simd_orr_self, bsl_sel_bool]
  ir_sep_rw [← fe51Bytes_ptsTo16_hi_eq (ab 0 + 292#64) .full r0,
    ← fe51Bytes_ptsTo16_hi_eq (ab 0 + 500#64) .full r1,
    fe51Bytes_ptsTo16_eq (ab 0 + 292#64) .full r0,
    fe51Bytes_ptsTo16_eq (ab 0 + 500#64) .full r1]
  obtain ⟨r_sel, hrsel_def⟩ : ∃ x, (if (b3 || b2) then r1 else r0) = x := ⟨_, rfl⟩
  have hr_sel_t : Fe51Tight r_sel := hrsel_def ▸ ite_fe51_tight (b3 || b2) hr1_t hr0_t
  have hsel10 : (if (b3 || b2) then r1.l1 ++ r1.l0 else r0.l1 ++ r0.l0) = r_sel.l1 ++ r_sel.l0 :=
    hrsel_def ▸ ite_apply (b3 || b2) r1 r0 (fun x => x.l1 ++ x.l0)
  have hsel21 : (if (b3 || b2) then r1.l2 ++ r1.l1 else r0.l2 ++ r0.l1) = r_sel.l2 ++ r_sel.l1 :=
    hrsel_def ▸ ite_apply (b3 || b2) r1 r0 (fun x => x.l2 ++ x.l1)
  have hsel32 : (if (b3 || b2) then r1.l3 ++ r1.l2 else r0.l3 ++ r0.l2) = r_sel.l3 ++ r_sel.l2 :=
    hrsel_def ▸ ite_apply (b3 || b2) r1 r0 (fun x => x.l3 ++ x.l2)
  have hsel43 : (if (b3 || b2) then r1.l4 ++ r1.l3 else r0.l4 ++ r0.l3) = r_sel.l4 ++ r_sel.l3 :=
    hrsel_def ▸ ite_apply (b3 || b2) r1 r0 (fun x => x.l4 ++ x.l3)
  ir_step_mem; ir_step_mem; ir_step_mem
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    simd_umov_cond_t, ↓reduceIte, List.getD_cons_zero,
    vdec_simd_orr_self, bsl_sel_bool, bif_sel_bool, hsel10, hsel21, hsel43,
    evalSimdInsDupGpr_hi64, bv128_truncate64_append]
  ir_step_mem
  simp only [h19, mod64_51_eq, trunc32_ushr51_eq, zext64_trunc32_19]
  ir_steps
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, bsl_sel_bool, hsel32,
    mod64_51_eq, is_neg_bit_zext]
  have hisneg := fe51_is_negative_bit hr_sel_t.toWide
  dsimp only [fe51WeakReduce, fe51Quot, mask51] at hisneg
  rw [hisneg]
  ir_call subtleBlackBoxU8Spec with negMask
  ir_pure_left hneg_eq; subst hneg_eq
  ir_sep_rw [← fe51Bytes_ptsTo16_eq (ab 0 + 292#64) .full r0]
  ir_sep_apply (fe51_reclaim (ab 0 + 292#64) r0)
  ir_alloca_split (ab 0 + 292#64) [8, 16, 16]
  rw [← cst140_symAddr pl]
  ir_step_mem; ir_step_mem; ir_step_mem; ir_step_mem
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    lit_bias16_k, evalSimdInsDupVec_dup2d]
  ir_steps
  obtain ⟨r_neg, hrneg_def⟩ : ∃ x, fe51Sub fe51Zero r_sel = x := ⟨_, rfl⟩
  obtain ⟨r_final, hrfin_def⟩ : ∃ x, (if (fe51ToFp r_sel % 2 == 1) then r_neg else r_sel) = x := ⟨_, rfl⟩
  have ⟨hneg_l0, hneg_l1, hneg_l2, hneg_l3, hneg_l4⟩ := hrneg_def ▸ fe51Sub_zero_bias1 r_sel
  have hfin_l0 := hrfin_def ▸ ite_apply (fe51ToFp r_sel % 2 == 1) r_neg r_sel Fe51.l0
  have hfin21 := hrfin_def ▸ ite_apply (fe51ToFp r_sel % 2 == 1) r_neg r_sel (fun x => x.l2 ++ x.l1)
  have hfin43 := hrfin_def ▸ ite_apply (fe51ToFp r_sel % 2 == 1) r_neg r_sel (fun x => x.l4 ++ x.l3)
  simp only [h19, hc2, BitVec.ofNat_eq_ofNat, AtomSep.Pure.word128OfBytesLE_leBytes128, cst140_symAddr,
    simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    zext8_bool_bv64, and_ff_bool_bv64, bias1_0_lit_eq, evalSimdInsDupVec_dup2d,
    mod64_51_eq, trunc32_ushr51_eq, zext64_trunc32_19,
    hneg_l0, bv64_sel_bool, hfin_l0, bool_or_bv64]
  conv =>
    arg 5
    simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, cst140_symAddr,
      simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte,
      List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
      zext8_bool_bv64, and_ff_bool_bv64, lit_bias16_k, bias1_0_lit_eq,
      evalSimdInsDupVec_dup2d, vdec_simd_orr_self, evalSimdThreeSame_sub2d,
      evalSimdThreeSame_and16b, evalSimdImmShift_usra_2d_51,
      mod64_51_eq, trunc32_ushr51_eq, zext64_trunc32_19,
      hneg_l1, hneg_l2, hneg_l3, hneg_l4, bsl_sel_bool, bif_sel_bool, hfin21, hfin43]
  ir_call subtleBlackBoxU8Spec with okMask
  ir_pure_left hok_eq; subst hok_eq
  ir_sep_rw [← fe51Bytes_ptsTo16_hi_eq (ab 0 + 292#64) .full r_final,
    fe51Bytes_ptsTo16_eq (ab 0 + 292#64) .full r_final]
  ir_alloca_split a0 [1, 7, 16, 16, 8]
  ir_steps; ir_enter; ir_step_mem; ir_step_mem
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, trunc8_bool_bv64, trunc8_zext64_8]
  ir_sep_rw [← fe51Bytes_ptsTo16_eq (a0 + 8#64) .full r_final,
    ← fe51Bytes_ptsTo16_eq (ab 0 + 292#64) .full r_final,
    ← fe51Bytes_ptsTo16_eq (ab 0 + 500#64) .full r1]
  subst hrsel_def hrneg_def hrfin_def
  refine VDec.IR.wpOps.conseq ?_ (hFinish _)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
  sep_cancel

local macro "sr_fold_bytes " ptr:term:max u0:ident u1:ident u2:ident u3:ident u4:ident : tactic =>
  `(tactic| ir_sep_rw [ptsTo_bytes8_eq $ptr .full, ptsTo_bytes8_off8 $ptr,
    ptsTo_bytes8_off16 $ptr, ptsTo_bytes8_off24 $ptr,
    fe51_to_bytes_ir_fold_join $ptr $u0 $u1 $u2 $u3 $u4])

local macro "sr_canon_vars " fe:ident r:ident hr:ident q:ident hq:ident
    u0:ident hu0:ident u1:ident hu1:ident u2:ident hu2:ident u3:ident hu3:ident u4:ident hu4:ident
    hr0:ident hr1:ident hr2:ident hr3:ident hr4:ident hqe:ident : tactic =>
  `(tactic| (
    obtain ⟨$r, $hr⟩ : ∃ x, fe51WeakReduce ($fe).l0 ($fe).l1 ($fe).l2 ($fe).l3 ($fe).l4 = x := ⟨_, rfl⟩
    obtain ⟨$q, $hq⟩ : ∃ x, fe51Quot $r = x := ⟨_, rfl⟩
    obtain ⟨$u0, $hu0⟩ : ∃ x, ($r).l0 + $q * 19#64 = x := ⟨_, rfl⟩
    obtain ⟨$u1, $hu1⟩ : ∃ x, ($r).l1 + ($u0 >>> 51) = x := ⟨_, rfl⟩
    obtain ⟨$u2, $hu2⟩ : ∃ x, ($r).l2 + ($u1 >>> 51) = x := ⟨_, rfl⟩
    obtain ⟨$u3, $hu3⟩ : ∃ x, ($r).l3 + ($u2 >>> 51) = x := ⟨_, rfl⟩
    obtain ⟨$u4, $hu4⟩ : ∃ x, ($r).l4 + ($u3 >>> 51) = x := ⟨_, rfl⟩
    have $hr0 : (($fe).l0 &&& 2251799813685247#64) + (($fe).l4 >>> 51) * 19#64 = ($r).l0 := by rw [← $hr]; rfl
    have $hr1 : (($fe).l1 &&& 2251799813685247#64) + ($fe).l0 >>> 51 = ($r).l1 := by rw [← $hr]; rfl
    have $hr2 : (($fe).l2 &&& 2251799813685247#64) + ($fe).l1 >>> 51 = ($r).l2 := by rw [← $hr]; rfl
    have $hr3 : (($fe).l3 &&& 2251799813685247#64) + ($fe).l2 >>> 51 = ($r).l3 := by rw [← $hr]; rfl
    have $hr4 : (($fe).l4 &&& 2251799813685247#64) + ($fe).l3 >>> 51 = ($r).l4 := by rw [← $hr]; rfl
    have $hqe : (($r).l4 + (($r).l3 + (($r).l2 + (($r).l1 + (($r).l0 + 19#64) >>> 51) >>> 51) >>> 51) >>> 51) >>> 51 = $q := by
      rw [← $hq]; rfl))

local macro "sr_fe_call " spec:term " with " res:ident ht:ident hfp:ident " by " pf:term : tactic =>
  `(tactic| (ir_call $spec; rotate_left 1; exact $pf; ir_exists $res; ir_pure_left ⟨$ht, $hfp⟩))

local macro "sr_ct_eq " hab:ident pA:term:max pB:term:max bsA:term:max bsB:term:max
    hA:term:max hB:term:max oA:num oB:num " => " c:ident hc:ident : tactic =>
  `(tactic| (
    ir_call (subtleCtEq32Spec $pA $pB .full .full $bsA $bsB) with $c
    rotate_left 1; exact ⟨rfl, rfl, $hA, $hB, ab_slot_bnd $hab (off := $oA) (sz := 32),
      ab_slot_bnd $hab (off := $oB) (sz := 32)⟩
    ir_pure_left $hc))

local macro "sr_split32 " ptr:term:max : tactic =>
  `(tactic| ir_alloca_split $ptr [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])
local macro "sr_split32_8 " ptr:term:max : tactic =>
  `(tactic| ir_alloca_split $ptr [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1, 8])

/-- Persistent-context `AbiCallOk` contract for `FieldElement51::sqrt_ratio_i`. -/
theorem fe51_sqrt_ratio_i_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr vPtr : BitVec 64) (dqU dqV : Dfrac) (u v : Fe51)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom pl)
    (hro_sqrt : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_8Atom pl)
    (hro_cst140 : ctx ⊢ RODataAtomLoaded cst16_off140Atom pl)
    (hven : ∀ off ∈ sqrtRatioICallOffsets, pl.veneerAt
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dIn fe))
    (htobytes_ok : ∀ dst src dIn fe,
      AbiCallOk onExit (pl.symAddr fe51ToBytesSym) ctx (fe51ToBytesSpec dst src dIn fe))
    (hct_eq_ok : ∀ pA pB dA dB bsA bsB,
      AbiCallOk onExit
        (pl.atomAddr rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom.id)
        ctx (subtleCtEq32Spec pA pB dA dB bsA bsB))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtom.id)
      ctx (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v) := by
  have hdup : ctx ⊢ ctx ∗ (RODataAtomLoaded sqrtM1Atom pl ∗ RODataAtomLoaded cst16_off140Atom pl) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (Entails.of_eq (pers_dup ctx)) (AtomSep.sepConj_mono hro_sqrt hro_cst140)))
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hcov : ∀ r ∈ sqrtAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ sqrtRatioICallOffsets := by decide
  have hcallees : CalleeAbiEnv onExit sqrtAtom pl ctx 1040
      field51SqrtRatioIMachCFG.symSigs (sqrtCallees pl) field51SqrtRatioIMachCFG.sretSyms :=
    calleeAbiEnv_8
      (calleeEntryOk_abi rfl (fun _ hr hk _ => hven _ (hcov _ hr hk))
        (by rintro _ rfl; exact ⟨_, rfl, {}, by dsimp [subtleBlackBoxU8Spec]; decide, hbb_ok⟩))
      (calleeEntryOk_abi_sret rfl (fun _ hr hk _ => hven _ (hcov _ hr hk))
        (by rintro _ ⟨dst, src, dIn, fe, k, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51Pow2kSpec]; decide, hpow2k_ok dst src dIn fe k⟩))
      (calleeEntryOk_abi_sret rfl (fun _ hr hk _ => hven _ (hcov _ hr hk))
        (by rintro _ ⟨dst, src, dIn, fe, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51ToBytesSpec]; decide, htobytes_ok dst src dIn fe⟩))
      (calleeEntryOk_abi_sret rfl (fun _ hr hk _ => hven _ (hcov _ hr hk))
        (by rintro _ ⟨dst, pA, pB, dA, dB, a, b, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51MulSpec]; decide, hmul_ok dst pA pB dA dB a b⟩))
      (calleeEntryOk_abi_atom rfl (fun _ hr hk _ => hven _ (hcov _ hr hk))
        (by rintro _ ⟨dst, src, dIn, fe, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51Pow22501Spec]; decide, hpow22501_ok dst src dIn fe⟩))
      (calleeEntryOk_abi_atom rfl (fun _ hr hk _ => hven _ (hcov _ hr hk))
        (by rintro _ ⟨pA, pB, dA, dB, bsA, bsB, rfl⟩; exact ⟨_, rfl, {}, by dsimp [subtleCtEq32Spec]; decide, hct_eq_ok pA pB dA dB bsA bsB⟩))
      calleeEntryOk_data calleeEntryOk_data
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    sqrtAtom field51SqrtRatioIMachCFG field51SqrtRatioIHints field51SqrtRatioIIR (sqrtCallees pl)
    (AbiSpec.withPersCtx (RODataAtomLoaded sqrtM1Atom pl ∗ RODataAtomLoaded cst16_off140Atom pl)
      (fe51SqrtRatioISpec outPtr uPtr vPtr dqU dqV u v))
    3 0 1040 hcode field51SqrtRatioI_decompiled field51SqrtRatioI_all64 rfl rfl rfl
    (by dsimp [AbiSpec.withPersCtx, fe51SqrtRatioISpec]; decide) {} hcallees ?_
  apply irFnOk_abi3; intro ab a0 a1 a2
  have halloc : allocasUninit ab field51SqrtRatioIIR.allocas 0 = ptsToUninit (ab 0) 596 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, fe51SqrtRatioISpec]; rw [halloc]
  ir_sep_apply (roData_sqrt_ent pl)
  ir_pure_left hro_bnd
  ir_pure_left ⟨rfl, rfl, rfl, hu_w, hv_w, hout_bnd, hu_bnd, hv_bnd⟩
  refine IRReaches.conseq (P' := ptsToUninit (ab 0) 596 ∗
      ptsTo (pl.atomAddr sqrtM1Atom.id) .discarded (fe51Bytes fe51SqrtM1) ∗
      ptsTo (pl.atomAddr cst16_off140Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) ∗
      ptsToUninit a0 48 ∗ ptsTo a1 dqU (fe51Bytes u) ∗ ptsTo a2 dqV (fe51Bytes v))
    (by sep_cancel)
    (IRReaches.ptsToUninit_va_bound (len := 596) (by decide) fun hab => ?_)
  have sb (off : Nat) (ho : off + 40 ≤ 596 := by decide) := ab_slot_bnd hab (off := off) (sz := 40) ho
  ir_alloca_split (ab 0) [204, 8, 40, 40, 40, 40, 40, 40, 40, 8, 40, 40, 16]
  -- B0: 12 field calls computing v2..check
  ir_enter; ir_steps
  sr_fe_call (fe51Pow2kSpec (ab 0 + 500#64) a2 dqV v 1) with v2 hv2_t hv2_fp by ⟨rfl, rfl, rfl, by decide, by decide, hv_w, sb 500, hv_bnd⟩
  ir_steps
  sr_fe_call (fe51MulSpec (ab 0 + 212#64) (ab 0 + 500#64) a2 .full dqV v2 v) with v3 hv3_t hv3_fp by ⟨rfl, rfl, rfl, hv2_t.toWide, hv_w, sb 212, sb 500, hv_bnd⟩
  ir_sep_apply (fe51_reclaim (ab 0 + 500#64) v2); ir_steps
  sr_fe_call (fe51Pow2kSpec (ab 0 + 500#64) (ab 0 + 212#64) .full v3 1) with v6 hv6_t hv6_fp by ⟨rfl, rfl, rfl, by decide, by decide, hv3_t.toWide, sb 500, sb 212⟩
  ir_steps
  sr_fe_call (fe51MulSpec (ab 0 + 252#64) (ab 0 + 500#64) a2 .full dqV v6 v) with v7 hv7_t hv7_fp by ⟨rfl, rfl, rfl, hv6_t.toWide, hv_w, sb 252, sb 500, hv_bnd⟩
  ir_sep_apply (fe51_reclaim (ab 0 + 500#64) v6); ir_steps
  sr_fe_call (fe51MulSpec (ab 0 + 332#64) a1 (ab 0 + 212#64) dqU .full u v3) with uv3 huv3_t huv3_fp by ⟨rfl, rfl, rfl, hu_w, hv3_t.toWide, sb 332, hu_bnd, sb 212⟩
  ir_steps
  sr_fe_call (fe51MulSpec (ab 0 + 412#64) a1 (ab 0 + 252#64) dqU .full u v7) with uv7 huv7_t huv7_fp by ⟨rfl, rfl, rfl, hu_w, hv7_t.toWide, sb 412, hu_bnd, sb 252⟩
  ir_sep_rw [← @AtomSep.ptsToUninit_add (ab 0 + 500#64) 40 40 (by decide)]; ir_steps
  ir_call (fe51Pow22501Spec (ab 0 + 500#64) (ab 0 + 412#64) .full uv7)
  rotate_left 1; exact ⟨rfl, rfl, huv7_t.toWide, ab_slot_bnd hab (off := 500) (sz := 80), sb 412⟩
  ir_exists t250; ir_exists t11; ir_pure_left ⟨ht250_t, _ht11_t, ht250_fp, _ht11_fp⟩
  ir_sep_rw [fe51Bytes_ptsTo16_eq (ab 0 + 500#64) .full t250]
  ir_alloca_split (ab 0 + 452#64) [32, 8]; ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_sep_rw [← fe51Bytes_ptsTo16_eq (ab 0 + 500#64) .full t250, ← fe51Bytes_ptsTo16_eq (ab 0 + 452#64) .full t250]
  ir_sep_apply (fe51_reclaim (ab 0 + 500#64) t250); ir_sep_apply (fe51_reclaim (ab 0 + 500#64 + 40#64) t11)
  sr_fe_call (fe51Pow2kSpec (ab 0 + 500#64) (ab 0 + 452#64) .full t250 2) with t252 ht252_t ht252_fp by ⟨rfl, rfl, rfl, by decide, by decide, ht250_t.toWide, sb 500, sb 452⟩
  ir_steps
  sr_fe_call (fe51MulSpec (ab 0 + 372#64) (ab 0 + 412#64) (ab 0 + 500#64) .full .full uv7 t252) with p58 hp58_t hp58_fp by ⟨rfl, rfl, rfl, huv7_t.toWide, ht252_t.toWide, sb 372, sb 412, sb 500⟩
  ir_sep_apply (fe51_reclaim (ab 0 + 412#64) uv7); ir_sep_apply (fe51_reclaim (ab 0 + 452#64) t250)
  ir_sep_apply (fe51_reclaim (ab 0 + 500#64) t252); ir_steps
  sr_fe_call (fe51MulSpec (ab 0 + 292#64) (ab 0 + 332#64) (ab 0 + 372#64) .full .full uv3 p58) with r0 hr0_t hr0_fp by ⟨rfl, rfl, rfl, huv3_t.toWide, hp58_t.toWide, sb 292, sb 332, sb 372⟩
  ir_sep_apply (fe51_reclaim (ab 0 + 332#64) uv3); ir_sep_apply (fe51_reclaim (ab 0 + 372#64) p58); ir_steps
  sr_fe_call (fe51Pow2kSpec (ab 0 + 500#64) (ab 0 + 292#64) .full r0 1) with r0_sq hr0_sq_t hr0_sq_fp by ⟨rfl, rfl, rfl, by decide, by decide, hr0_t.toWide, sb 500, sb 292⟩
  ir_steps
  sr_fe_call (fe51MulSpec (ab 0 + 412#64) a2 (ab 0 + 500#64) dqV .full v r0_sq) with check hchk_t hchk_fp by ⟨rfl, rfl, rfl, hv_w, hr0_sq_t.toWide, sb 412, hv_bnd, sb 500⟩
  ir_sep_apply (fe51_reclaim (ab 0 + 212#64) v3); ir_sep_apply (fe51_reclaim (ab 0 + 252#64) v7)
  ir_sep_apply (fe51_reclaim (ab 0 + 500#64) r0_sq)
  -- B0 tail .. B2: to_bytes(check) into 452..484, to_bytes(u) into 500..532, ct_eq -> c1
  ir_alloca_split (ab 0) [4, 16, 8, 16, 8, 16, 8, 16, 8, 4, 4, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4]
  sr_split32_8 (ab 0 + 452#64)
  ir_sep_rw [fe51_cells_eq (ab 0 + 412#64) .full check]; ir_steps
  sr_canon_vars check cr hcr_def cq hcq_def cu0 hcu0_def cu1 hcu1_def cu2 hcu2_def cu3 hcu3_def cu4 hcu4_def
    hcr0 hcr1 hcr2 hcr3 hcr4 hcq
  simp only [mod64_51_eq, trunc32_ushr51_eq, zext64_19, hcr0, hcr1, hcr2, hcr3, hcr4]
  simp only [hcq, hcu0_def, hcu1_def, hcu2_def, hcu3_def, hcu4_def]
  ir_enter; ir_steps; ir_enter; ir_steps
  simp only [Nat.reduceMod, trunc8_zext64, trunc8_trunc32, trunc32_zext64]
  have hchk_bytes_eq : packLimbs51ToBytes32
      ⟨cu0 &&& mask51, cu1 &&& mask51, cu2 &&& mask51, cu3 &&& mask51, cu4 &&& mask51⟩ = fe51ToBytesPure check := by
    rw [← hcu4_def, ← hcu3_def, ← hcu2_def, ← hcu1_def, ← hcu0_def, ← hcq_def, ← hcr_def]; rfl
  sr_fold_bytes (ab 0 + 452#64) cu0 cu1 cu2 cu3 cu4
  rw [hchk_bytes_eq]
  ir_alloca_split (ab 0 + 500#64) [32, 8]
  ir_call (fe51ToBytesSpec (ab 0 + 500#64) a1 dqU u)
  rotate_left 1; exact ⟨rfl, rfl, hu_w, ab_slot_bnd hab (off := 500) (sz := 32), hu_bnd⟩
  ir_steps
  have hchk_len : (fe51ToBytesPure check).length = 32 := by
    rw [fe51ToBytesPure_eq_natToLeBytes hchk_t.toWide, len_natToLeBytes32]
  sr_ct_eq hab (ab 0 + 452#64) (ab 0 + 500#64) (fe51ToBytesPure check) (natToLeBytes 32 (fe51ToFp u))
    hchk_len (len_natToLeBytes32 _) 452 500 => c1 hc1_eq
  ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 452#64) (fe51ToBytesPure check) 32 hchk_len)
  ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 500#64) (natToLeBytes 32 (fe51ToFp u)) 32 (len_natToLeBytes32 _))
  -- B2 tail .. B8: reload check_bytes to 452..484, compute neg_u & to_bytes(neg_u) to 500..532, ct_eq -> c2
  sr_split32 (ab 0 + 452#64); sr_split32 (ab 0 + 500#64)
  ir_sep_rw [fe51_cells_eq a1 dqU u]
  ir_steps; ir_enter; ir_steps; ir_enter; ir_steps; ir_enter; ir_steps
  obtain ⟨nu, hnu_def⟩ : ∃ x, fe51Sub fe51Zero u = x := ⟨_, rfl⟩
  have hzero_w : Fe51Wide fe51Zero := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have ⟨hnu_t, hnu_fp⟩ := hnu_def ▸ fe51Sub_props (a := fe51Zero) (b := u) hzero_w hu_w
  sr_canon_vars nu nr hnr_def nq hnq_def nu0 hnu0_def nu1 hnu1_def nu2 hnu2_def nu3 hnu3_def nu4 hnu4_def
    hnr0 hnr1 hnr2 hnr3 hnr4 hnq
  have ⟨hnu_l0, hnu_l1, hnu_l2, hnu_l3, hnu_l4⟩ := hnu_def ▸ fe51Sub_zero_limbs u
  simp only [mod64_51_eq, trunc32_ushr51_eq, zext64_19, zext64_trunc32_19, lit_bias16_0_movk, lit_bias16_k,
    hnu_l0, hnu_l1, hnu_l2, hnu_l3, hnu_l4, hnr0, hnr1, hnr2, hnr3, hnr4]
  simp only [hnq, hnu0_def, hnu1_def, hnu2_def, hnu3_def]
  ir_enter; ir_steps; ir_enter; ir_steps; ir_enter; ir_steps
  simp only [Nat.reduceMod, trunc8_zext64, trunc8_trunc32, hnu4_def]
  have hnu_bytes_eq : packLimbs51ToBytes32
      ⟨nu0 &&& mask51, nu1 &&& mask51, nu2 &&& mask51, nu3 &&& mask51, nu4 &&& mask51⟩ = fe51ToBytesPure nu := by
    rw [← hnu4_def, ← hnu3_def, ← hnu2_def, ← hnu1_def, ← hnu0_def, ← hnq_def, ← hnr_def]; rfl
  sr_fold_bytes (ab 0 + 500#64) nu0 nu1 nu2 nu3 nu4
  sr_fold_bytes (ab 0 + 452#64) cu0 cu1 cu2 cu3 cu4
  rw [hchk_bytes_eq, hnu_bytes_eq]
  have hnu_len : (fe51ToBytesPure nu).length = 32 := by
    rw [fe51ToBytesPure_eq_natToLeBytes hnu_t.toWide, len_natToLeBytes32]
  sr_ct_eq hab (ab 0 + 452#64) (ab 0 + 500#64) (fe51ToBytesPure check) (fe51ToBytesPure nu)
    hchk_len hnu_len 452 500 => c2 hc2_eq
  ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 452#64) (fe51ToBytesPure check) 32 hchk_len)
  ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 500#64) (fe51ToBytesPure nu) 32 hnu_len)
  ir_sep_rw [← @AtomSep.ptsToUninit_add (ab 0 + 452#64) 32 8 (by decide)]
  ir_alloca_split (ab 0 + 500#64) [16, 16]; ir_steps
  ir_sep_rw [← fe51_cells_eq (ab 0 + 500#64) .full nu]
  sr_fe_call (fe51MulSpec (ab 0 + 452#64) (ab 0 + 500#64) (pl.atomAddr sqrtM1Atom.id) .full .discarded nu fe51SqrtM1)
    with nui hnui_t hnui_fp by ⟨rfl, rfl, sqrtM1_symAddr pl, hnu_t.toWide, fe51SqrtM1_tight.toWide, sb 452, sb 500, hro_bnd⟩
  ir_sep_apply (fe51_reclaim (ab 0 + 500#64) nu)
  -- B8 tail .. B11: to_bytes(check) into 332..364, to_bytes(nui) into 372..404, ct_eq -> c3, r1 = sqrt_m1 * r0
  sr_split32_8 (ab 0 + 332#64); sr_split32_8 (ab 0 + 372#64)
  ir_sep_rw [fe51_cells_eq (ab 0 + 452#64) .full nui]; ir_steps
  sr_canon_vars nui nir hnir_def niq hniq_def niu0 hniu0_def niu1 hniu1_def niu2 hniu2_def niu3 hniu3_def niu4 hniu4_def
    hnir0 hnir1 hnir2 hnir3 hnir4 hniq
  simp only [mod64_51_eq, trunc32_ushr51_eq, zext64_19, hcr0, hcr1, hcr2, hcr3, hcr4, hnir0, hnir1, hnir2, hnir3, hnir4]
  simp only [hcq, hcu0_def, hcu1_def, hcu2_def, hcu3_def, hcu4_def, hniq, hniu0_def]
  ir_enter; ir_steps; ir_enter; ir_steps; ir_enter; ir_steps
  simp only [Nat.reduceMod, trunc8_zext64, trunc8_trunc32, trunc32_zext64, hniu1_def, hniu2_def, hniu3_def, hniu4_def]
  have hnui_bytes_eq : packLimbs51ToBytes32
      ⟨niu0 &&& mask51, niu1 &&& mask51, niu2 &&& mask51, niu3 &&& mask51, niu4 &&& mask51⟩ = fe51ToBytesPure nui := by
    rw [← hniu4_def, ← hniu3_def, ← hniu2_def, ← hniu1_def, ← hniu0_def, ← hniq_def, ← hnir_def]; rfl
  sr_fold_bytes (ab 0 + 372#64) niu0 niu1 niu2 niu3 niu4
  sr_fold_bytes (ab 0 + 332#64) cu0 cu1 cu2 cu3 cu4
  rw [hchk_bytes_eq, hnui_bytes_eq]
  have hnui_len : (fe51ToBytesPure nui).length = 32 := by
    rw [fe51ToBytesPure_eq_natToLeBytes hnui_t.toWide, len_natToLeBytes32]
  sr_ct_eq hab (ab 0 + 332#64) (ab 0 + 372#64) (fe51ToBytesPure check) (fe51ToBytesPure nui)
    hchk_len hnui_len 332 372 => c3 hc3_eq
  ir_steps
  sr_fe_call (fe51MulSpec (ab 0 + 500#64) (pl.atomAddr sqrtM1Atom.id) (ab 0 + 292#64) .discarded .full fe51SqrtM1 r0)
    with r1 hr1_t hr1_fp by ⟨rfl, sqrtM1_symAddr pl, rfl, fe51SqrtM1_tight.toWide, hr0_t.toWide, sb 500, hro_bnd, sb 292⟩
  obtain ⟨b1, hb1_def⟩ : ∃ x, (fe51ToBytesPure check == natToLeBytes 32 (fe51ToFp u)) = x := ⟨_, rfl⟩
  obtain ⟨b2, hb2_def⟩ : ∃ x, (fe51ToBytesPure check == fe51ToBytesPure nu) = x := ⟨_, rfl⟩
  obtain ⟨b3, hb3_def⟩ : ∃ x, (fe51ToBytesPure check == fe51ToBytesPure nui) = x := ⟨_, rfl⟩
  rw [hb1_def] at hc1_eq; rw [hb2_def] at hc2_eq; rw [hb3_def] at hc3_eq
  subst hc1_eq hc2_eq hc3_eq
  ir_steps; simp only [trunc32_zext64, bool_or_bv64]
  ir_call subtleBlackBoxU8Spec with rotMask
  ir_pure_left hrot_eq; subst hrot_eq
  ir_sep_apply (bupd_u64_uninit (ab 0 + 132#64) (cu0 >>> 32))
  ir_sep_apply (bupd_u64_uninit (ab 0 + 148#64) (cu2 >>> 42))
  ir_sep_apply (bupd_u64_uninit (ab 0 + 164#64) (cu2 >>> 2))
  ir_sep_apply (bupd_u64_uninit (ab 0 + 180#64) (cu0 >>> 8))
  ir_sep_rw [join_uninit_8_8 (ab 0 + 132#64), join_uninit_8_8 (ab 0 + 148#64),
    join_uninit_8_8 (ab 0 + 164#64), join_uninit_8_8 (ab 0 + 180#64), join_uninit_16_16 (ab 0 + 148#64)]
  refine sqrt_b11_tail_ok ab a0 r0 r1 b1 b2 b3 hr0_t hr1_t _
    (by cases b2 <;> cases b3 <;> rfl) rfl (by cases b2 <;> rfl) (by sep_frame; exact Entails.rfl) ?_
  intro env' r_sel r_neg r_final
  ir_sep_rw [← fe51_cells_eq (ab 0 + 412#64) .full check,
    ← fe51_cells_eq (ab 0 + 452#64) .full nui, ← fe51_cells_eq a1 dqU u]
  ir_sep_apply (fe51_reclaim (ab 0 + 292#64) r_final)
  ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 332#64) (fe51ToBytesPure check) 32 hchk_len)
  ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 372#64) (fe51ToBytesPure nui) 32 hnui_len)
  ir_sep_apply (fe51_reclaim (ab 0 + 412#64) check); ir_sep_apply (fe51_reclaim (ab 0 + 452#64) nui)
  ir_sep_apply (fe51_reclaim (ab 0 + 500#64) r1)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
  ir_alloca_reclaim (ab 0); ir_steps
  have hr_sel_t := ite_fe51_tight (b3 || b2) hr1_t hr0_t
  have ⟨hr_neg_t, hr_neg_fp⟩ := fe51Sub_props (a := fe51Zero) (b := r_sel) hzero_w hr_sel_t.toWide
  have hr_fin_t := ite_fe51_tight (fe51ToFp r_sel % 2 == 1) hr_neg_t hr_sel_t
  have hpure := sqrt_post_of_chain hchk_t hnu_t hnui_t hv2_fp hv3_fp hv6_fp hv7_fp huv3_fp huv7_fp
    ht250_fp ht252_fp hp58_fp hr0_fp hr0_sq_fp hchk_fp hnu_fp hnui_fp hr1_fp
    hb1_def hb2_def hb3_def rfl hr_neg_fp rfl
  dsimp only [VDec.Lift.abiCallPost]
  refine Entails.trans ?_
    (sepConj_mono_left _ (sepConj_mono_left _ (sepExists_intro _ (b2 || b1))))
  refine Entails.trans ?_
    (sepConj_mono_left _ (sepConj_mono_left _ (sepExists_intro _ r_final)))
  refine Entails.trans ?_
    (sepConj_mono_left _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hr_fin_t, hpure⟩ Entails.rfl)))
  sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatio
