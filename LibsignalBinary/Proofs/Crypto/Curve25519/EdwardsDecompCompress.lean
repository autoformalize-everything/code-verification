/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.EdwardsDecompressDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `CompressedEdwardsY::decompress` (`EdwardsDecompCompress`)

Proves `0-sorry` `AbiCallOk` contract `decompress_ctx_ok` for
`curve25519_dalek::edwards::CompressedEdwardsY::decompress` in `LibsignalBinary`,
via verified decompilation (`GeneratedLean.VDec.EdwardsDecompressDecomp`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit ptsTo_uninit_of_full ptsToUninit_add
  sepConj_mono sepConj_mono_right pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (edD fpAdd fpSub fpNeg fpMul fpSq EdPoint decodeEdDalek leBytesToNat)
open LibsignalBinary.Generated.Crypto (
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom cst16_off180Atom cst16_off190Atom cst16_off1a0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide
  fe51One fe51One_tight fe51ToFp_one fe51WeakReduce fe51Add fe51Add_wide_of_tight
  fe51Sub fe51Sub_props fe51Neg fe51Neg_props fe51FromBytes fe51FromBytes_tight
  subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym subtleBlackBoxU8Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (
  ptsToU128_pair64 fe51Bytes_ptsToU128_lo fe51Bytes_ptsToU128_hi
  sub_bias1_0_and_mask51 iterFpSq_one
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Ed51Valid ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq SqrtRatioIPost fe51SqrtRatioISpec
  optEd51PtsTo decompressSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec decompressCallOffsets
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (
  fe51EdD fe51EdD_tight fe51ToFp_edD roData_fe51EdD roData_cst16_off180 roData_cst16_off190
  roData_cst16_off1a0 decompress_sign_eq_top_bit decompress_some_valid decompress_none_eq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  fe51_reclaim ab_slot_bnd lit_mask51 lit_bias16_k zext64_19 mod64_51_eq trunc32_ushr51_eq
  simd_dup_cond_f simd_dup_cond_t simd_umov_cond_t
  bv128_truncate64_append evalSimdInsDupVec_dup2d evalSimdInsDupGpr_hi64
  evalSimdThreeSame_add2d evalSimdThreeSame_sub2d evalSimdThreeSame_and16b
  evalSimdExt_8 evalSimdImmShift_usra_2d_51
)
open GeneratedLean.VDec.EdwardsDecompressDecomp (
  edwardsDecompressMachCFG edwardsDecompressHints edwardsDecompressIR edwardsDecompress_ir_1
  edwardsDecompress_decompiled edwardsDecompress_all64
)
open VDec.IR (CalleeEnv IRReaches allocasUninit wpOps)
open VDec.Lift (
  CalleeAbiEnv calleeEnvOfList abiCallSpec abiCallSpecSret
  calleeAbiEnv_8 calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_abi_atom calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack irFnOk_abiSret1
)

abbrev decompressAtom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom

/-! ## 1. Callee Environment, Slice Loaders, & 2D SIMD Helpers -/

private def decompressCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl edwardsDecompressMachCFG.symSigs
    [fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec,
     fun s => ∃ dst src dqIn fe k, s = abiCallSpecSret 2 0 (fe51Pow2kSpec dst src dqIn fe k),
     fun s => ∃ dst pA pB dA dB a b, s = abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
     fun s => ∃ dst uPtr vPtr dqU dqV u v, s = abiCallSpec 3 0 (fe51SqrtRatioISpec dst uPtr vPtr dqU dqV u v),
     fun _ => False, fun _ => False, fun _ => False, fun _ => False]

private theorem ro_symAddr_4 (pl : LinkPlacement) :
    (decompressCallees pl).symAddr 4 = pl.atomAddr cst16_off180Atom.id := BitVec.add_zero _
private theorem ro_symAddr_5 (pl : LinkPlacement) :
    (decompressCallees pl).symAddr 5 = pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id :=
  BitVec.add_zero _
private theorem ro_symAddr_6 (pl : LinkPlacement) :
    (decompressCallees pl).symAddr 6 = pl.atomAddr cst16_off190Atom.id := BitVec.add_zero _
private theorem ro_symAddr_7 (pl : LinkPlacement) :
    (decompressCallees pl).symAddr 7 = pl.atomAddr cst16_off1a0Atom.id := BitVec.add_zero _

private theorem leBytes64_word64OfBytesLE (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE bs off) = (bs.drop off).take 8 := by
  have hlen : ((bs.drop off).take 8).length = 8 := by simp; omega
  have hb (k : Nat) (hk : k < 8) : bs.getD (off + k) 0#8 = ((bs.drop off).take 8)[k]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_take, List.getElem_drop]
  rcases h8 : (bs.drop off).take 8 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (rw [h8] at hlen; simp at hlen)
  have hget : ∀ k (hk : k < 8), bs.getD (off + k) 0#8 = [b0, b1, b2, b3, b4, b5, b6, b7][k]'(by simpa using hk) := by
    intro k hk; rw [hb k hk]; simp [h8]
  dsimp only [Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
  rw [show off + 4 + 1 = off + 5 by omega, show off + 4 + 2 = off + 6 by omega,
      show off + 4 + 3 = off + 7 by omega]
  have h0 : bs.getD off 0#8 = b0 := by simpa using hget 0 (by decide)
  rw [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
      hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, Arm64.leBytes64]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem ptsTo_split_u64_slice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (hlen : bs.length = 32) (hoff : off + 8 ≤ 32) :
    ptsTo base dq bs =
      (ptsToU64 (base + BitVec.ofNat 64 off) dq (Arm64.word64OfBytesLE bs off) ∗
       ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 8)) dq (bs.drop (off + 8))) := by
  have hs0 : (bs.drop off).take 8 ++ bs.drop (off + 8) = bs.drop off := by
    rw [show bs.drop (off + 8) = (bs.drop off).drop 8 by simp [List.drop_drop], List.take_append_drop]
  conv => lhs; rw [show bs = bs.take off ++ ((bs.drop off).take 8 ++ bs.drop (off + 8)) by
    rw [hs0, List.take_append_drop]]
  have hl1 : (bs.take off).length = off := by simp; omega
  have hl2 : ((bs.drop off).take 8).length = 8 := by simp; omega
  have hl3 : (bs.drop (off + 8)).length = 32 - (off + 8) := by simp [hlen]
  rw [AtomSep.ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega),
      hl1, AtomSep.ptsTo_append (by rw [hl2, hl3]; omega), hl2, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← leBytes64_word64OfBytesLE bs off (by omega)]
  change (ptsTo base dq (bs.take off) ∗
    (ptsToU64 (base + BitVec.ofNat 64 off) dq (Arm64.word64OfBytesLE bs off) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) dq (bs.drop (off + 8)))) = _
  sep_perm

private theorem ptsTo_split_u8_31 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    ptsTo base dq bs =
      (ptsToU8 (base + 31#64) dq (bs[31]'(by omega)) ∗ ptsTo base dq (bs.take 31)) := by
  have hdrop : bs.drop 31 = [bs[31]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_iff.mpr (by omega)]
  conv => lhs; rw [show bs = bs.take 31 ++ [bs[31]'(by omega)] by rw [← hdrop, List.take_append_drop]]
  rw [AtomSep.ptsTo_append (by simp [hlen]), show (bs.take 31).length = 31 by simp [hlen]]
  change (ptsTo base dq (bs.take 31) ∗ ptsToU8 (base + 31#64) dq (bs[31]'(by omega))) = _
  sep_perm

private theorem ubfm64_3_53 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 3 53 = (x >>> 3) &&& mask51 := rfl
private theorem ubfm64_6_56 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 6 56 = (x >>> 6) &&& mask51 := rfl
private theorem ubfm64_1_51 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 1 51 = (x >>> 1) &&& mask51 := rfl
private theorem ubfm64_12_62 (x : BitVec 64) : Arm64.evalBitfield .W64 .UBFM 0#64 x 12 62 = (x >>> 12) &&& mask51 := rfl

private theorem vdec_simd_bit16b_sel (c : Bool) (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdThreeSameVal true true 2#2 3#5 (b1 ++ b0)
      ((if c then 0xffffffffffffffff#64 else 0#64) ++ (if c then 0xffffffffffffffff#64 else 0#64))
      (a1 ++ a0) =
      (if c then b1 else a1) ++ (if c then b0 else a0) := by
  have hall : (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 : BitVec 128) = BitVec.allOnes 128 := rfl
  have hz : (0#64 ++ 0#64 : BitVec 128) = 0#128 := rfl
  cases c
  · simp [hz, VDec.IR.evalSimdThreeSameVal]
  · simp only [↓reduceIte, hall, VDec.IR.evalSimdThreeSameVal, beq_self_eq_true, BitVec.and_allOnes]
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem neg_mask64_of_bool (c : Bool) :
    0#64 - ((if c then (1#64 : BitVec 64) else 0#64) &&& 0xff#64) =
      if c then 0xffffffffffffffff#64 else 0#64 := by cases c <;> rfl

private theorem bv64_sel_neg_sub1 (c : Bool) (a b : BitVec 64) :
    ((b &&& (if c then 0xffffffffffffffff#64 else 0#64)) |||
     (a &&& (((if c then 1#64 else 0#64) &&& 0xff#64) - 1#64))) = if c then b else a := by
  cases c <;> simp [BitVec.and_zero, BitVec.or_zero, BitVec.zero_or]

private theorem bb_top_bit_eq (b : BitVec 8) :
    ((((((b.zeroExtend 32) >>> 7).zeroExtend 64).truncate 8).zeroExtend 64) : BitVec 64) =
      if (b.toNat / 128 == 1) then 1#64 else 0#64 := by
  have hb := b.isLt
  have hsh : ((b.zeroExtend 32) >>> 7).toNat = b.toNat / 128 := by
    rw [BitVec.toNat_ushiftRight, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32), Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  rcases (by omega : b.toNat / 128 = 0 ∨ b.toNat / 128 = 1) with h0 | h1
  · simp only [h0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hsh]; rfl
  · simp only [h1, beq_self_eq_true, ↓reduceIte,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hsh]; rfl

private theorem roData_decompress_ent (pl : LinkPlacement) :
    (RODataAtomLoaded cst16_off180Atom pl ∗
     RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl ∗
     RODataAtomLoaded cst16_off190Atom pl ∗
     RODataAtomLoaded cst16_off1a0Atom pl) ⊢
      (⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ (bias16_0 - 1#64))) ∗
       ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id) .discarded (fe51Bytes fe51EdD) ∗
       ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded (Arm64.leBytes128 (0#64 ++ 1#64)) ∗
       ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0))) := by
  have h1' := Entails.trans (roData_cst16_off180 pl) (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)
  have h2' := Entails.trans (roData_fe51EdD pl) (AtomSep.pure_sepConj_elim_left fun ⟨_, hb⟩ =>
    AtomSep.pure_sepConj_intro_left (Nat.le_trans hb (by decide) : _ + 40 ≤ 2 ^ 64) (Entails.refl _))
  have h3' := Entails.trans (roData_cst16_off190 pl) (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)
  have h4' := Entails.trans (roData_cst16_off1a0 pl) (AtomSep.pure_sepConj_elim_left fun _ => Entails.refl _)
  refine Entails.trans (sepConj_mono h1' (sepConj_mono h2' (sepConj_mono h3' h4'))) ?_
  sep_cancel

private theorem ed51_mid_reslice (p : BitVec 64) (X Y T : Fe51) :
    (ptsToU64 (p + 32#64) .full X.l4 ∗ ptsToU128 (p + 40#64) .full (Y.l1 ++ Y.l0) ∗
     ptsToU128 (p + 56#64) .full (Y.l3 ++ Y.l2) ∗ ptsToU64 (p + 72#64) .full Y.l4 ∗
     ptsToU64 (p + 80#64) .full 1#64 ∗ ptsToU128 (p + 88#64) .full (0#64 ++ 0#64) ∗
     ptsToU128 (p + 104#64) .full (0#64 ++ 0#64) ∗ ptsToU64 (p + 120#64) .full T.l0) =
    (ptsToU128 (p + 32#64) .full (Y.l0 ++ X.l4) ∗ ptsToU128 (p + 48#64) .full (Y.l2 ++ Y.l1) ∗
     ptsToU128 (p + 64#64) .full (Y.l4 ++ Y.l3) ∗ ptsToU128 (p + 80#64) .full (0#64 ++ 1#64) ∗
     ptsToU128 (p + 96#64) .full (0#64 ++ 0#64) ∗ ptsToU128 (p + 112#64) .full (T.l0 ++ 0#64)) := by
  simp only [ptsToU128_pair64, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem ed51_out_join (p : BitVec 64) (X Y T : Fe51) :
    (ptsToU128 p .full (X.l1 ++ X.l0) ∗ ptsToU128 (p + 16#64) .full (X.l3 ++ X.l2) ∗
     ptsToU128 (p + 32#64) .full (Y.l0 ++ X.l4) ∗ ptsToU128 (p + 48#64) .full (Y.l2 ++ Y.l1) ∗
     ptsToU128 (p + 64#64) .full (Y.l4 ++ Y.l3) ∗ ptsToU128 (p + 80#64) .full (0#64 ++ 1#64) ∗
     ptsToU128 (p + 96#64) .full (0#64 ++ 0#64) ∗ ptsToU128 (p + 112#64) .full (T.l0 ++ 0#64) ∗
     ptsToU128 (p + 128#64) .full (T.l2 ++ T.l1) ∗ ptsToU128 (p + 144#64) .full (T.l4 ++ T.l3)) =
    ptsTo p .full (ed51Bytes ⟨X, Y, fe51One, T⟩) := by
  rw [ptsTo_ed51Bytes_eq]; dsimp only [ed51PtsTo, fe51One]
  rw [ptsTo_fe51Bytes_eq p, ptsTo_fe51Bytes_eq (p + 40#64),
      ptsTo_fe51Bytes_eq (p + 80#64), ptsTo_fe51Bytes_eq (p + 120#64)]
  dsimp only [fe51PtsTo]
  simp only [ptsToU128_pair64, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem bupd_sqrt_out_uninit (p : BitVec 64) (isSq : Bool) (r : Fe51) :
    (ptsToU8 p .full (if isSq then 1#8 else 0#8) ∗
     ptsToUninit (p + 1#64) 7 ∗
     ptsTo (p + 8#64) .full (fe51Bytes r)) ⊢ |==> ptsToUninit p 48 := by
  have h1 : ptsToU8 p .full (if isSq then 1#8 else 0#8) ⊢ |==> ptsToUninit p 1 := by
    simpa [ptsToU8] using ptsTo_uninit_of_full p [if isSq then 1#8 else 0#8]
  refine Entails.trans (sepConj_mono h1 (sepConj_mono (AtomSep.bupd_intro _) (fe51_reclaim (p + 8#64) r))) ?_
  refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) ?_
  refine Entails.trans (AtomSep.bupd_sepConj _ _) (AtomSep.bupd_mono ?_)
  rw [show (48 : Nat) = 1 + (7 + 40) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.refl _

private theorem sub_bias16_0_lo_mask51 (x : BitVec 64) :
    (((((0xfffffffffffffed0#64 : BitVec 64) &&& 0xffffffffffff#64) ||| 0x7000000000000#64) - x) &&& mask51) =
      (bias16_0 - x) &&& mask51 := sub_bias1_0_and_mask51 x

private theorem add_bias16_0_sub1 (x : BitVec 64) : x + (bias16_0 - 1#64) = (x + bias16_0) - 1#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem fe51_cond_neg_props (c : Bool) (x : Fe51) (hx : Fe51Tight x) :
    Fe51Tight (if c then fe51Neg x else x) ∧
    fe51ToFp (if c then fe51Neg x else x) = if c then fpNeg (fe51ToFp x) else fe51ToFp x := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hx, trivial⟩
  · exact fe51Neg_props hx.toWide

private theorem fe51_cond_neg_fold_hi (p : BitVec 64) (c : Bool) (x : Fe51) :
    (ptsToU64 (p + 320#64) .full
        (if c then (bias16_0 - x.l0 &&& mask51) + (bias16_k - x.l4) >>> 51 * 19#64 else x.l0) ∗
     ptsToU128 (p + 328#64) .full
        ((if c then (bias16_k - x.l2 &&& mask51) + (bias16_k - x.l1) >>> 51 else x.l2) ++
         (if c then (bias16_k - x.l1 &&& mask51) + (bias16_0 - x.l0) >>> 51 else x.l1)) ∗
     ptsToU128 (p + 344#64) .full
        ((if c then (bias16_k - x.l4 &&& mask51) + (bias16_k - x.l3) >>> 51 else x.l4) ++
         (if c then (bias16_k - x.l3 &&& mask51) + (bias16_k - x.l2) >>> 51 else x.l3))) =
    (ptsToU128 (p + 320#64) .full ((if c then fe51Neg x else x).l1 ++ (if c then fe51Neg x else x).l0) ∗
     ptsToU128 (p + 336#64) .full ((if c then fe51Neg x else x).l3 ++ (if c then fe51Neg x else x).l2) ∗
     ptsToU64 (p + 352#64) .full (if c then fe51Neg x else x).l4) := by
  have h1 := fe51Bytes_ptsToU128_hi (p + 320#64) .full (if c then fe51Neg x else x)
  have h2 := fe51Bytes_ptsToU128_lo (p + 320#64) .full (if c then fe51Neg x else x)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
  rw [← h2, h1]; cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

/-! ## 2. Block 1 (`isSq = true`) & Top-Level `AbiCallOk` Contract (`decompress_ctx_ok`) -/

private abbrev decompB1Core (ab : VDec.IR.AllocaId → BitVec 64) (sret a0 : BitVec 64)
    (dqIn : Dfrac) (yBytes : List (BitVec 8)) (yFe xEven xCur : Fe51) : SepProp :=
  ptsTo (ab 0) .full (Arm64.leBytes128 (mask51 ++ mask51)) ∗
  ptsTo (ab 0 + 16#64) .full (Arm64.leBytes128 (bias16_k ++ bias16_k)) ∗
  ptsTo (ab 0 + 32#64) .full (Arm64.leBytes128 (xEven.l1 ++ xEven.l0)) ∗
  ptsTo (ab 0 + 48#64) .full (Arm64.leBytes128 (xEven.l3 ++ xEven.l2)) ∗
  ptsToU64 (ab 0 + 64#64) .full xEven.l4 ∗
  ptsTo (ab 0 + 72#64) .full (Arm64.leBytes128 (yFe.l1 ++ yFe.l0)) ∗
  ptsTo (ab 0 + 88#64) .full (Arm64.leBytes128 (yFe.l3 ++ yFe.l2)) ∗
  ptsToU64 (ab 0 + 104#64) .full yFe.l4 ∗
  ptsToUninit (ab 0 + 112#64) 40 ∗ ptsToUninit (ab 0 + 152#64) 40 ∗
  ptsToUninit (ab 0 + 192#64) 128 ∗
  ptsTo (ab 0 + 320#64) .full (Arm64.leBytes128 (xCur.l1 ++ xCur.l0)) ∗
  ptsTo (ab 0 + 336#64) .full (Arm64.leBytes128 (xCur.l3 ++ xCur.l2)) ∗
  ptsToUninit (ab 0 + 360#64) 8 ∗
  ptsTo (ab 0 + 368#64) .full (Arm64.leBytes128 (yFe.l1 ++ yFe.l0)) ∗
  ptsTo (ab 0 + 384#64) .full (Arm64.leBytes128 (yFe.l3 ++ yFe.l2)) ∗
  ptsToU64 (ab 0 + 400#64) .full yFe.l4 ∗
  ptsToUninit (ab 0 + 408#64) 8 ∗ ptsToUninit sret 168 ∗ ptsTo a0 dqIn yBytes

private theorem decompress_b1_tail_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret a0 : BitVec 64)
    (dqIn : Dfrac) (yBytes : List (BitVec 8)) (yFe xEven xOut : Fe51) (env68 : List VDec.IR.Val)
    (hptr : VDec.IR.envGet env68 0 = .i64 (ab 0 + 352#64))
    (hsret : VDec.IR.envGet env68 66 = .i64 sret)
    (hy_len : yBytes.length = 32) (hab : (ab 0).toNat + 416 ≤ Arm64.USER_VA_LIMIT)
    (hyFe : fe51FromBytes yBytes = yFe) (hyFe_t : Fe51Tight yFe)
    (hxEven_t : Fe51Tight xEven) (hxOut_t : Fe51Tight xOut)
    (hxOut_fp : fe51ToFp xOut =
      if ((leBytesToNat yBytes / 2 ^ 255) % 2 == 1) then fpNeg (fe51ToFp xEven) else fe51ToFp xEven)
    (hsqrt_post' : SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) true (fe51ToFp xEven))
    (Q Qtail : List VDec.IR.Val → SepProp)
    (hQ : Q [] = (optEd51PtsTo sret (decodeEdDalek yBytes) ∗ ptsTo a0 dqIn yBytes) ∗
        ptsToUninit (ab 0) 416 ∗ emp) :
    wpOps (decompressCallees pl) ab (edwardsDecompress_ir_1.ops.drop 66) env68
      (ptsToU64 (ab 0 + 352#64) .full xOut.l4 ∗ decompB1Core ab sret a0 dqIn yBytes yFe xEven xOut)
      (fun env' P' =>
        VDec.IR.wpTerm (decompressCallees pl)
          (fun bid args P'' => IRReaches edwardsDecompressIR (decompressCallees pl) ab Q bid args P'' Qtail)
          (fun retVals P'' => P'' ⊢ Q retVals)
          edwardsDecompress_ir_1.term env' P' edwardsDecompressIR.allocas ab
          (fun retVals P'' => P'' ⊢ Qtail retVals)) := by
  dsimp only [edwardsDecompress_ir_1, List.drop, decompB1Core]
  refine VDec.IR.wpOps_load64_at (addr := ab 0 + 352#64) (v := xOut.l4)
    (haddr := by simp [hptr]) (hent := Entails.refl _) ?_
  ir_steps
  have hxOut_320_eq := (fe51Bytes_ptsToU128_lo (ab 0 + 320#64) .full xOut).symm
  have hyFe_368_eq := (fe51Bytes_ptsToU128_lo (ab 0 + 368#64) .full yFe).symm
  simp only [ptsToU128, BitVec.add_assoc, BitVec.reduceAdd] at hxOut_320_eq hyFe_368_eq
  ir_sep_rw [hxOut_320_eq, hyFe_368_eq]
  ir_call (fe51MulSpec (ab 0 + 152#64) (ab 0 + 320#64) (ab 0 + 368#64) .full .full xOut yFe)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hxOut_t.toWide, hyFe_t.toWide,
    ab_slot_bnd hab (off := 152) (sz := 40), ab_slot_bnd hab (off := 320) (sz := 40),
    ab_slot_bnd hab (off := 368) (sz := 40)⟩
  ir_exists tOut; ir_pure_left ⟨htOut_t, htOut_fp⟩
  ir_alloca_split (ab 0 + 112#64) [8, 16, 16]
  ir_alloca_split sret [8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  have htOut_hi := fe51Bytes_ptsToU128_hi (ab 0 + 152#64) .full tOut
  dsimp only [ptsToU128] at htOut_hi
  ir_sep_rw [← hyFe_368_eq, htOut_hi]
  iterate 8 ir_step_mem
  iterate 2 (ir_pure; simp only [hsret]; ir_step_mem)
  iterate 2 ir_step_mem
  iterate 2 (ir_pure; simp only [hsret]; ir_step_mem)
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl,
    show (0#128 : BitVec 128) = 0#64 ++ 0#64 from rfl, BitVec.add_assoc]
  have hmid := ed51_mid_reslice (ab 0 + 32#64) xOut yFe tOut
  simp only [ptsToU128, BitVec.add_assoc, BitVec.reduceAdd] at hmid
  ir_sep_rw [hmid]
  ir_step_mem; ir_pure; simp only [hsret]; ir_step_mem
  ir_step_mem; iterate 2 (ir_pure; simp only [hsret]; ir_step_mem)
  ir_step_mem; iterate 3 (ir_pure; simp only [hsret]; ir_step_mem)
  ir_steps; simp only [hsret]
  ir_enter; ir_steps; ir_enter; ir_step_mem
  ir_sep_apply (fe51_reclaim (ab 0 + 320#64) xOut)
  ir_alloca_reclaim (ab 0); ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    show (BitVec.zeroExtend 64 1#32 : BitVec 64) = 1#64 from rfl]
  rcases decompress_some_valid hy_len hyFe.symm hxEven_t hsqrt_post' hxOut_t hxOut_fp htOut_t htOut_fp with
    ⟨hsome, hEdValid⟩
  have hout := ed51_out_join (sret + 8#64) xOut yFe tOut
  simp only [ptsToU128, BitVec.add_assoc, BitVec.reduceAdd] at hout
  rw [hQ, hsome]; dsimp only [optEd51PtsTo]
  refine Entails.trans ?_ (sepConj_mono (AtomSep.sepConj_mono_left _ (sepConj_mono_right _
    (AtomSep.sepExists_intro _ ⟨xOut, yFe, fe51One, tOut⟩))) (Entails.refl _))
  refine Entails.trans ?_ (sepConj_mono (AtomSep.sepConj_mono_left _ (sepConj_mono_right _
    (AtomSep.pure_sepConj_intro_left hEdValid (Entails.refl _)))) (Entails.refl _))
  rw [← hout]; sep_cancel

private theorem decompress_b1_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (sret a0 : BitVec 64)
    (dqIn : Dfrac) (yBytes : List (BitVec 8)) (yFe xEven : Fe51)
    (hy_len : yBytes.length = 32) (hab : (ab 0).toNat + 416 ≤ Arm64.USER_VA_LIMIT)
    (hyFe : fe51FromBytes yBytes = yFe) (hyFe_t : Fe51Tight yFe) (hxEven_t : Fe51Tight xEven)
    (hsqrt_post' : SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) true (fe51ToFp xEven))
    (Q Qtail : List VDec.IR.Val → SepProp)
    (hQ : Q [] = (optEd51PtsTo sret (decodeEdDalek yBytes) ∗ ptsTo a0 dqIn yBytes) ∗
        ptsToUninit (ab 0) 416 ∗ emp) :
    IRReaches edwardsDecompressIR (decompressCallees pl) ab Q 1
      [VDec.IR.Val.i64 a0, VDec.IR.Val.i64 sret]
      (ptsToU64 (ab 0 + 352#64) .full xEven.l4 ∗
       ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) ∗
       decompB1Core ab sret a0 dqIn yBytes yFe xEven xEven) Qtail := by
  dsimp only [decompB1Core]; ir_enter
  have hs31 := ptsTo_split_u8_31 a0 dqIn yBytes hy_len
  ir_sep_rw [hs31]; ir_step_mem; ir_sep_rw [← hs31]; ir_steps
  ir_call subtleBlackBoxU8Spec with topBit
  ir_pure_left htopBit
  simp only [bb_top_bit_eq] at htopBit
  obtain ⟨signBit, hsignBit⟩ : ∃ b : Bool, ((yBytes[31]'(by omega)).toNat / 128 == 1) = b := ⟨_, rfl⟩
  rw [hsignBit] at htopBit
  have hsign_eq : signBit = ((leBytesToNat yBytes / 2 ^ 255) % 2 == 1) := by
    rw [← hsignBit, decompress_sign_eq_top_bit hy_len]
  have hxEven_320_eq := (fe51Bytes_ptsToU128_lo (ab 0 + 320#64) .full xEven).symm
  have hxEven_320_hi := fe51Bytes_ptsToU128_hi (ab 0 + 320#64) .full xEven
  simp only [ptsToU128, BitVec.add_assoc, BitVec.reduceAdd] at hxEven_320_eq hxEven_320_hi
  ir_sep_rw [hxEven_320_eq, hxEven_320_hi]
  rw [← ro_symAddr_7 pl]
  ir_step_mem; ir_step_mem
  ir_sep_rw [← hxEven_320_hi, ← hxEven_320_eq]
  ir_step_mem; ir_step_mem
  ir_sep_rw [hxEven_320_eq, hxEven_320_hi]
  ir_step_mem
  refine VDec.IR.wpOps.conseq (Entails.of_eq (by rw [AtomSep.sepConj_comm (ptsTo _ _ _), AtomSep.sepConj_assoc, AtomSep.sepConj_assoc])) ?_
  refine VDec.IR.wpOps_load64_at (addr := ab 0 + 320#64) (v := xEven.l0)
    (haddr := by simp [VDec.IR.envGet]) (hent := Entails.refl _) ?_
  iterate 7 apply VDec.IR.wpOps_pure_intro
  simp only [VDec.IR.evalPureOp, VDec.IR.envGet,
    AtomSep.Pure.word128OfBytesLE_leBytes128, htopBit, neg_mask64_of_bool, evalSimdThreeSame_sub2d]
  iterate 12 apply VDec.IR.wpOps_pure_intro
  simp only [VDec.IR.evalPureOp, VDec.IR.envGetList, VDec.IR.envGet,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    simd_dup_cond_f, simd_dup_cond_t, simd_umov_cond_t, Bool.false_eq_true, ↓reduceIte,
    evalSimdInsDupVec_dup2d, evalSimdThreeSame_and16b, evalSimdExt_8, evalSimdInsDupGpr_hi64,
    lit_mask51, sub_bias16_0_lo_mask51]
  iterate 9 apply VDec.IR.wpOps_pure_intro
  simp only [VDec.IR.evalPureOp, VDec.IR.envGet,
    evalSimdImmShift_usra_2d_51, vdec_simd_bit16b_sel,
    zext64_19, mod64_51_eq, trunc32_ushr51_eq, bv64_sel_neg_sub1]
  ir_step_mem; ir_step_mem; ir_step_mem; ir_pure
  have hprops := fe51_cond_neg_props signBit xEven hxEven_t
  have hfold_neg := fe51_cond_neg_fold_hi (ab 0) signBit xEven
  dsimp only [ptsToU128] at hfold_neg
  ir_sep_rw [hfold_neg]
  refine VDec.IR.wpOps.conseq ?_
    (decompress_b1_tail_ok ab sret a0 dqIn yBytes yFe xEven (if signBit then fe51Neg xEven else xEven) _
      (by simp [VDec.IR.envGet]) rfl
      hy_len hab hyFe hyFe_t hxEven_t hprops.1 (hsign_eq ▸ hprops.2) hsqrt_post' Q Qtail hQ)
  dsimp only [decompB1Core]; sep_cancel

/-- Persistent-context `AbiCallOk` contract for `CompressedEdwardsY::decompress`. -/
theorem decompress_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (yBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded decompressAtom pl)
    (hro180 : ctx ⊢ RODataAtomLoaded cst16_off180Atom pl)
    (hroEdD : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl)
    (hro190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl)
    (hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl)
    (hven : ∀ off ∈ decompressCallOffsets, pl.veneerAt decompressAtom.id off = none)
    (hpow2k_ok : ∀ dst src dqSrc fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqSrc fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hsqrt_ok : ∀ dst uPtr vPtr dqU dqV u v,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement5112sqrt_ratio_iAtomId)
        ctx (fe51SqrtRatioISpec dst uPtr vPtr dqU dqV u v))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit (pl.atomAddr decompressAtom.id) ctx
      (decompressSpec outPtr inPtr dqIn yBytes) := by
  have hdup : ctx ⊢ ctx ∗
      (RODataAtomLoaded cst16_off180Atom pl ∗
       RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl ∗
       RODataAtomLoaded cst16_off190Atom pl ∗ RODataAtomLoaded cst16_off1a0Atom pl) := by
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ ?_)
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hro180 ?_)
    refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hroEdD ?_)
    exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hro190 hro1a0)
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hrmem : ∀ r ∈ decompressAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ decompressCallOffsets := by decide
  have hcallees : CalleeAbiEnv onExit decompressAtom pl ctx 1760
      edwardsDecompressMachCFG.symSigs (decompressCallees pl) edwardsDecompressMachCFG.sretSyms :=
    calleeAbiEnv_8
      (calleeEntryOk_abi rfl (fun r hr hk _ => hven r.offset (hrmem r hr hk))
        (by rintro _ rfl; exact ⟨_, rfl, {}, by dsimp [subtleBlackBoxU8Spec]; decide, hbb_ok⟩))
      (calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (hrmem r hr hk))
        (by rintro _ ⟨dst, src, dqSrc, fe, k, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51Pow2kSpec]; decide, hpow2k_ok dst src dqSrc fe k⟩))
      (calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven r.offset (hrmem r hr hk))
        (by rintro _ ⟨dst, pA, pB, dA, dB, a, b, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51MulSpec]; decide, hmul_ok dst pA pB dA dB a b⟩))
      (calleeEntryOk_abi_atom rfl (fun r hr hk _ => hven r.offset (hrmem r hr hk))
        (by rintro _ ⟨dst, uPtr, vPtr, dqU, dqV, u, v, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51SqrtRatioISpec]; decide, hsqrt_ok dst uPtr vPtr dqU dqV u v⟩))
      calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data calleeEntryOk_data
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack
    decompressAtom edwardsDecompressMachCFG edwardsDecompressHints edwardsDecompressIR (decompressCallees pl)
    (AbiSpec.withPersCtx
      (RODataAtomLoaded cst16_off180Atom pl ∗
       RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom pl ∗
       RODataAtomLoaded cst16_off190Atom pl ∗ RODataAtomLoaded cst16_off1a0Atom pl)
      (decompressSpec outPtr inPtr dqIn yBytes))
    1 0 1760 hcode edwardsDecompress_decompiled edwardsDecompress_all64 rfl rfl rfl
    (by dsimp [AbiSpec.withPersCtx, decompressSpec]; decide) {} hcallees ?_
  apply irFnOk_abiSret1; intro ab sret a0
  have halloc : allocasUninit ab edwardsDecompressIR.allocas 0 = ptsToUninit (ab 0) 416 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, decompressSpec]; rw [halloc]
  ir_sep_apply (roData_decompress_ent pl)
  ir_pure_left hEdD_bnd
  ir_pure_left ⟨rfl, rfl, hy_len, hout_bnd, hin_bnd⟩
  refine IRReaches.conseq
    (P' := ptsToUninit (ab 0) 416 ∗
      ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ (bias16_0 - 1#64))) ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id) .discarded (fe51Bytes fe51EdD) ∗
      ptsTo (pl.atomAddr cst16_off190Atom.id) .discarded (Arm64.leBytes128 (0#64 ++ 1#64)) ∗
      ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) ∗
      ptsToUninit sret 168 ∗ ptsTo a0 dqIn yBytes)
    (by sep_cancel)
    (IRReaches.ptsToUninit_va_bound (len := 416) (by decide) fun hab => ?_)
  ir_alloca_split (ab 0) [32, 40, 16, 16, 8, 40, 40, 8, 16, 16, 8, 40, 8, 16, 16, 32, 8, 8, 48]
  ir_enter
  have hs6 := ptsTo_split_u64_slice a0 dqIn yBytes 6 hy_len (by decide)
  have hs0 : ptsTo a0 dqIn yBytes =
      (ptsToU64 a0 dqIn (Arm64.word64OfBytesLE yBytes 0) ∗
       ptsTo a0 dqIn (yBytes.take 0) ∗ ptsTo (a0 + 8#64) dqIn (yBytes.drop 8)) := by
    simpa using ptsTo_split_u64_slice a0 dqIn yBytes 0 hy_len (by decide)
  have hs12 := ptsTo_split_u64_slice a0 dqIn yBytes 12 hy_len (by decide)
  have hs19 := ptsTo_split_u64_slice a0 dqIn yBytes 19 hy_len (by decide)
  have hs24 := ptsTo_split_u64_slice a0 dqIn yBytes 24 hy_len (by decide)
  ir_sep_rw [hs6]; ir_step_mem; ir_sep_rw [← hs6]
  ir_sep_rw [hs0]; ir_step_mem; ir_sep_rw [← hs0]
  ir_sep_rw [hs12]; ir_step_mem; ir_sep_rw [← hs12]
  ir_sep_rw [hs19]; ir_step_mem; ir_sep_rw [← hs19]
  ir_sep_rw [hs24]; ir_step_mem; ir_sep_rw [← hs24]
  ir_steps
  simp only [lit_mask51, ubfm64_3_53, ubfm64_6_56, ubfm64_1_51, ubfm64_12_62, BitVec.add_assoc]
  obtain ⟨yFe, hyFe⟩ : ∃ v, fe51FromBytes yBytes = v := ⟨_, rfl⟩
  have hyFe_t : Fe51Tight yFe := hyFe ▸ fe51FromBytes_tight yBytes
  have hfold_yFe := (ptsTo_fe51Bytes_eq (ab 0 + 200#64) .full yFe).symm
  conv at hfold_yFe => lhs; rw [← hyFe]; dsimp only [fe51PtsTo, fe51FromBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_yFe
  ir_sep_rw [hfold_yFe]
  ir_call (fe51Pow2kSpec (ab 0 + 240#64) (ab 0 + 200#64) .full yFe 1)
  rotate_left 1; exact ⟨rfl, rfl, rfl, by decide, by decide, hyFe_t.toWide,
    ab_slot_bnd hab (off := 240) (sz := 40), ab_slot_bnd hab (off := 200) (sz := 40)⟩
  ir_exists y2; ir_pure_left ⟨hy2_t, hy2_fp⟩
  -- B0 part 2: u = y2 - 1 at ab 0 + 280 using 2D SIMD, store mask51/bias16_k at ab 0 + 0..32, mul(y2, edD) -> dy2
  rw [← ro_symAddr_4 pl, ← ro_symAddr_5 pl]
  have hy2_hi := fe51Bytes_ptsToU128_hi (ab 0 + 240#64) .full y2
  have hy2_lo := fe51Bytes_ptsToU128_lo (ab 0 + 240#64) .full y2
  dsimp only [ptsToU128] at hy2_hi hy2_lo
  ir_sep_rw [hy2_hi]
  ir_step_mem; ir_step_mem
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, simd_dup_cond_f, simd_dup_cond_t,
    Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
    evalSimdInsDupVec_dup2d]
  ir_step_mem
  ir_sep_rw [← hy2_hi, hy2_lo]
  ir_steps
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, simd_dup_cond_f, simd_dup_cond_t,
    simd_umov_cond_t, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil, evalSimdInsDupVec_dup2d, evalSimdThreeSame_add2d, evalSimdThreeSame_and16b,
    evalSimdExt_8, evalSimdInsDupGpr_hi64, bv128_truncate64_append, evalSimdImmShift_usra_2d_51,
    zext64_19, lit_bias16_k, mod64_51_eq, trunc32_ushr51_eq, show (1 : BitVec 64) = 1#64 from rfl,
    add_bias16_0_sub1, BitVec.add_assoc]
  obtain ⟨uFe, huFe⟩ : ∃ v, fe51Sub y2 fe51One = v := ⟨_, rfl⟩
  have ⟨hu_t, hu_fp⟩ : Fe51Tight uFe ∧ fe51ToFp uFe = fpSub (fe51ToFp y2) (fe51ToFp fe51One) :=
    huFe ▸ fe51Sub_props hy2_t.toWide fe51One_tight.toWide
  have hfold_u := (fe51Bytes_ptsToU128_hi (ab 0 + 280#64) .full uFe).symm
  dsimp only [ptsToU128] at hfold_u
  conv at hfold_u => lhs; rw [← huFe]; dsimp only [fe51Sub, fe51One, fe51WeakReduce]
  simp only [BitVec.sub_zero, BitVec.add_assoc, BitVec.reduceAdd] at hfold_u
  ir_sep_rw [hfold_u, ← hy2_lo]
  rw [ro_symAddr_5 pl]
  ir_call (fe51MulSpec (ab 0 + 32#64) (ab 0 + 240#64) (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_6Atom.id)
    .full .discarded y2 fe51EdD)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hy2_t.toWide, fe51EdD_tight.toWide,
    ab_slot_bnd hab (off := 32) (sz := 40), ab_slot_bnd hab (off := 240) (sz := 40), hEdD_bnd⟩
  ir_exists dy2; ir_pure_left ⟨hdy2_t, hdy2_fp⟩
  -- B0 part 3: v = dy2 + 1 at ab 0 + 320, sqrt_ratio_i(u, v) at ab 0 + 368
  rw [← ro_symAddr_6 pl]
  have hdy2_lo := fe51Bytes_ptsToU128_lo (ab 0 + 32#64) .full dy2
  dsimp only [ptsToU128] at hdy2_lo
  ir_sep_rw [hdy2_lo]
  ir_steps
  simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, evalSimdThreeSame_add2d,
    show (0 : BitVec 64) = 0#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl,
    BitVec.add_zero, BitVec.add_assoc]
  obtain ⟨vFe, hvFe⟩ : ∃ v, fe51Add dy2 fe51One = v := ⟨_, rfl⟩
  have ⟨hv_w, hv_fp⟩ : Fe51Wide vFe ∧ fe51ToFp vFe = fpAdd (fe51ToFp dy2) (fe51ToFp fe51One) :=
    hvFe ▸ fe51Add_wide_of_tight hdy2_t fe51One_tight
  have hfold_v := (fe51Bytes_ptsToU128_lo (ab 0 + 320#64) .full vFe).symm
  dsimp only [ptsToU128] at hfold_v
  conv at hfold_v => lhs; rw [← hvFe]; dsimp only [fe51Add, fe51One]
  simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at hfold_v
  ir_sep_rw [hfold_v, ← hdy2_lo]
  ir_call (fe51SqrtRatioISpec (ab 0 + 368#64) (ab 0 + 280#64) (ab 0 + 320#64) .full .full uFe vFe)
  rotate_left 1; exact ⟨rfl, rfl, rfl, hu_t.toWide, hv_w,
    ab_slot_bnd hab (off := 368) (sz := 48), ab_slot_bnd hab (off := 280) (sz := 40),
    ab_slot_bnd hab (off := 320) (sz := 40)⟩
  ir_exists isSq; ir_exists xEven; ir_pure_left ⟨hxEven_t, hsqrt_post⟩
  -- B0 part 4: shuffle xEven & yFe copies in ab 0, read isSq byte, branch on isSq == 0
  ir_sep_apply (fe51_reclaim (ab 0 + 32#64) dy2)
  ir_sep_apply (fe51_reclaim (ab 0 + 320#64) vFe)
  ir_alloca_split (ab 0 + 32#64) [32, 8]
  ir_alloca_split (ab 0 + 320#64) [32, 8]
  have hyFe_lo := fe51Bytes_ptsToU128_lo (ab 0 + 200#64) .full yFe
  have hxEven_lo := fe51Bytes_ptsToU128_lo (ab 0 + 376#64) .full xEven
  dsimp only [ptsToU128] at hyFe_lo hxEven_lo
  ir_sep_rw [hyFe_lo, hxEven_lo]
  iterate 15 ir_step_mem
  ir_sep_rw [← hxEven_lo]
  ir_sep_apply (bupd_sqrt_out_uninit (ab 0 + 368#64) isSq xEven)
  ir_sep_apply (fe51_reclaim (ab 0 + 240#64) y2)
  ir_sep_apply (fe51_reclaim (ab 0 + 280#64) uFe)
  ir_alloca_split (ab 0 + 368#64) [32, 8, 8]
  ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]
  have hsqrt_post' : SqrtRatioIPost (fpSub (fpSq (fe51ToFp yFe)) 1)
      (fpAdd (fpMul edD (fpSq (fe51ToFp yFe))) 1) isSq (fe51ToFp xEven) := by
    have hmul_comm : fpMul (fpSq (fe51ToFp yFe)) edD = fpMul edD (fpSq (fe51ToFp yFe)) := by
      dsimp only [fpMul]; rw [Nat.mul_comm]
    rwa [hu_fp, hv_fp, hdy2_fp, hy2_fp, iterFpSq_one, fe51ToFp_one, fe51ToFp_edD, hmul_comm] at hsqrt_post
  cases isSq with
  | false =>
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    ir_alloca_split sret [8, 160]
    ir_enter; ir_steps; ir_enter; ir_step_mem
    ir_alloca_reclaim (ab 0); ir_steps
    have hnone := decompress_none_eq hy_len hyFe.symm hsqrt_post'
    dsimp only [VDec.Lift.abiCallPostSret, AbiSpec.withPersCtx, decompressSpec]
    rw [hnone]; dsimp only [optEd51PtsTo]
    change _ ⊢ ((ptsToU64 sret .full 0#64 ∗ ptsToUninit (sret + 8#64) 160) ∗
      ptsTo a0 dqIn yBytes) ∗ ptsToUninit (ab 0) 416 ∗ emp
    sep_cancel
  | true =>
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    ir_sep_rw [← hyFe_lo]
    ir_sep_apply (fe51_reclaim (ab 0 + 200#64) yFe)
    have hjoin128 :
        (ptsToUninit (ab 0 + 192#64) 8 ∗ ptsToUninit (ab 0 + 200#64) 40 ∗
         ptsToUninit (ab 0 + 240#64) 40 ∗ ptsToUninit (ab 0 + 280#64) 40) =
        ptsToUninit (ab 0 + 192#64) 128 := by
      rw [show (128 : Nat) = 8 + (40 + (40 + 40)) from rfl,
          ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hjoin128]
    refine IRReaches.conseq ?_
      (decompress_b1_ok ab sret a0 dqIn yBytes yFe xEven hy_len hab hyFe hyFe_t hxEven_t hsqrt_post' _ _ rfl)
    dsimp only [decompB1Core]; sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompCompress
