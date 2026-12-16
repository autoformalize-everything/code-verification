/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.EdwardsPointNegDecomp
import GeneratedLean.VDec.EdwardsToMontDecomp
import GeneratedLean.VDec.EdwardsCompressDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2

/-!
# Verification of `EdwardsPoint::{neg, to_montgomery, compress}` (`EdwardsDecompNegMont`)

Proves `0-sorry` `AbiCallOk` contracts (`edwards_neg_ctx_ok`, `edwards_to_montgomery_ctx_ok`,
`edwards_compress_ctx_ok`) in `LibsignalBinary` via ProofLib V2 verified decompilation
(`EdwardsPointNegDecomp`, `EdwardsToMontDecomp`, `EdwardsCompressDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMont

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToUninit_add sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt AtomVeneersLoaded abiCallOk_of_fnSpecAt_conseq
)
open VerifiedLibraries.Common (EdPoint edNeg edOnCurve encodeEd fpInv natToLeBytes)
open LibsignalBinary.Generated.Crypto (
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom
  cst16_off9b0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51ToFp Fe51Wide
  fe51WeakReduce fe51Add fe51Add_wide_of_tight fe51Neg fe51Sub fe51Sub_props
  fe51Quot packLimbs51ToBytes32 subtleBlackBoxU8Sym fe51MulSym fe51Pow2kSym subtleBlackBoxU8Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  umaddl_ushr51_19 zext64_trunc32_19 hwByte0_mask51 hwByte_shift_mask51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SqrtRatioMath (inv_chain_eq fe51_is_negative_bit)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ptsTo_ed51Bytes_eq Ed51Valid edToMontU
  edwardsCompressSpec edwardsToMontgomerySpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec edwardsNegSpec
  edwardsToMontgomeryCallOffsets edwardsCompressCallOffsets
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompMath (
  roData_cst16_off9b0 ed51Valid_to_montgomery ed51Valid_neg
  ed51Valid_affine_coords compress_set_sign_eq_encodeEd
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  fe51Bytes_eq_ptsToQ fe51Bytes_eq_ptsToQ_hi fe51Bytes_eq_ptsToQ_mid
  fe51Bytes_eq_u64x5 fe51_join_off fe51_reclaim bupd_ptsTo_uninit ab_slot_bnd ptr_off_bnd
  atomVeneersLoaded_of_offsets sret1_readArgs
  subtleBlackBoxU8CallSpec subtleBlackBoxU8_fnSpecAt wpOps_call_bb
  wpOps_call_fe51Mul wpOps_call_fe51Pow2k wpOps_call_fe51Pow22501
  bv128_truncate64_append evalSimdInsDupVec_dup2d evalSimdInsDupGpr_hi64
  evalSimdThreeSame_sub2d evalSimdThreeSame_and16b evalSimdExt_8 evalSimdImmShift_usra_2d_51
  simd_dup_cond_f simd_dup_cond_t simd_umov_cond_t mod64_51_eq
  sub_add_eq_add_sub trunc8_trunc32 trunc8_zext64 lit_mask51 lit_bias16_k zext64_19
  vdec64_byte31_signed pack32_with_last31 pack32_plain_eq
  fe51_pack_eq_natToLeBytes uninit32_split_q4 uninit8_split_bytes uninit8_split_bytes_off
  ptsTo_join8 ptsTo_join8_off ptsTo_join_q4
)
open GeneratedLean.VDec.EdwardsPointNegDecomp (
  edwardsPointNegMachCFG edwardsPointNegHints edwardsPointNegIR edwardsPointNeg_decompiled
)
open GeneratedLean.VDec.EdwardsToMontDecomp (
  edwardsToMontMachCFG edwardsToMontHints edwardsToMontIR edwardsToMont_decompiled
  edwardsToMont_ir_0 edwardsToMont_ir_1 edwardsToMont_ir_2 edwardsToMont_ir_3 edwardsToMont_ir_4
)
open GeneratedLean.VDec.EdwardsCompressDecomp (
  edwardsCompressMachCFG edwardsCompressHints edwardsCompressIR edwardsCompress_decompiled
  edwardsCompress_ir_0 edwardsCompress_ir_1 edwardsCompress_ir_2
  edwardsCompress_ir_3 edwardsCompress_ir_4 edwardsCompress_ir_5
)

set_option allowUnsafeReducibility true
attribute [local irreducible]
  VerifiedLibraries.Common.p25519 VerifiedLibraries.Common.fpAdd VerifiedLibraries.Common.fpSub
  VerifiedLibraries.Common.fpNeg VerifiedLibraries.Common.fpMul VerifiedLibraries.Common.fpSq
  fpInv VerifiedLibraries.Common.fpPow EdwardsModelsDefs.iterFpSq fe51ToFp

/-! ## 1. Abbreviations & Shared Memory-Tiling Helpers -/

private abbrev negAtom :=
  rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom
private abbrev toMontAtom :=
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
private abbrev compressAtom :=
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom
private abbrev pow22501Atom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom

private abbrev toMontCfg (pl : LinkPlacement) :=
  VDec.V2.CallCfg.ofFn pl edwardsToMontMachCFG edwardsToMontHints 1040 .sysv

private abbrev compressCfg (pl : LinkPlacement) :=
  VDec.V2.CallCfg.ofFn pl edwardsCompressMachCFG edwardsCompressHints 1040 .sysv

private theorem ed51Bytes_split_fields (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (fe51Bytes pt.X) ∗ ptsTo (p + 40#64) dq (fe51Bytes pt.Y) ∗
       ptsTo (p + 80#64) dq (fe51Bytes pt.Z) ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; rfl

private theorem fe51Q_off_eq (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4)) := by
  rw [fe51Bytes_eq_ptsToQ]; dsimp only [CurveV2Defs.fe51PtsToQ]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fe51Q_pair_eq (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo ((p + BitVec.ofNat 64 off) + 16#64) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4)) := by
  rw [fe51Bytes_eq_ptsToQ]; dsimp only [CurveV2Defs.fe51PtsToQ]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fe51Q_re_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
    ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) :=
  Entails.of_eq (fe51Q_off_eq p off dq fe).symm

private theorem fe51Q_hi_pair_eq (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes64 fe.l0) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 8)) dq (Arm64.leBytes128 (fe.l2 ++ fe.l1)) ∗
       ptsTo ((p + BitVec.ofNat 64 (off + 8)) + 16#64) dq (Arm64.leBytes128 (fe.l4 ++ fe.l3))) := by
  rw [fe51Bytes_eq_ptsToQ_hi]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fe51Q_mid_off_eq (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes64 fe.l2) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (Arm64.leBytes128 (fe.l4 ++ fe.l3))) := by
  rw [fe51Bytes_eq_ptsToQ_mid]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fe51U64_pair_lo (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes64 fe.l0) ∗
       ptsTo ((p + BitVec.ofNat 64 off) + 8#64) dq (Arm64.leBytes64 fe.l1) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes64 fe.l2) ∗
       ptsTo ((p + BitVec.ofNat 64 (off + 16)) + 8#64) dq (Arm64.leBytes64 fe.l3) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4)) := by
  rw [fe51Bytes_eq_u64x5]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fe51U64_pair_hi (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) =
      (ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes64 fe.l0) ∗
       ptsTo ((p + BitVec.ofNat 64 off) + 8#64) dq (Arm64.leBytes64 fe.l1) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes64 fe.l2) ∗
       ptsTo (p + BitVec.ofNat 64 (off + 24)) dq (Arm64.leBytes64 fe.l3) ∗
       ptsTo ((p + BitVec.ofNat 64 (off + 24)) + 8#64) dq (Arm64.leBytes64 fe.l4)) := by
  rw [fe51Bytes_eq_u64x5]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem pack32_encodeEd_eq (u0 u1 u2 u3 u4 : BitVec 64)
    (P : EdPoint) (hon : edOnCurve P = true)
    (hY : packLimbs51ToBytes32 ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩ =
      natToLeBytes 32 P.y) :
    [u0.truncate 8, (u0 >>> 8).truncate 8, (u0 >>> 16).truncate 8, (u0 >>> 24).truncate 8,
     (u0 >>> 32).truncate 8, (u0 >>> 40).truncate 8,
     (Arm64.evalBitfield .W32 .BFM (((u0 >>> 48).truncate 32).zeroExtend 64)
        ((u1.truncate 32).zeroExtend 64) 29 28).truncate 8,
     (u1 >>> 5).truncate 8] ++
    [(u1 >>> 13).truncate 8, (u1 >>> 21).truncate 8, (u1 >>> 29).truncate 8, (u1 >>> 37).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u1 45 50).truncate 32 ||| (u2.truncate 32 <<< 6)).truncate 8,
     (u2 >>> 2).truncate 8, (u2 >>> 10).truncate 8, (u2 >>> 18).truncate 8] ++
    [(u2 >>> 26).truncate 8, (u2 >>> 34).truncate 8, (u2 >>> 42).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u2 50 50).truncate 32 ||| (u3.truncate 32 <<< 1)).truncate 8,
     (u3 >>> 7).truncate 8, (u3 >>> 15).truncate 8, (u3 >>> 23).truncate 8, (u3 >>> 31).truncate 8] ++
    [(u3 >>> 39).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u3 47 50).truncate 32 ||| (u4.truncate 32 <<< 4)).truncate 8,
     (u4 >>> 4).truncate 8, (u4 >>> 12).truncate 8, (u4 >>> 20).truncate 8, (u4 >>> 28).truncate 8,
     (u4 >>> 36).truncate 8,
     ((Arm64.evalBitfield .W64 .UBFM 0#64 u4 44 50).truncate 32 |||
       ((if P.x % 2 == 1 then (1#64 : BitVec 64) else 0#64).truncate 32 <<< 7)).truncate 8] =
    encodeEd P := by
  rw [pack32_with_last31, vdec64_byte31_signed u4 (P.x % 2 == 1)]
  dsimp only [packLimbs51ToBytes32] at hY
  exact compress_set_sign_eq_encodeEd hon _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hY

local macro "nm_call_22501 " dq:term:max haddr:ident hchk:ident hok:ident hw:term:max hctx:ident
    " bnd " hbnd:term " frame " f0:ident f1:ident " => "
    t19:ident t3:ident ht19_t:ident ht3_t:ident ht19_fp:ident ht3_fp:ident
    ht19:ident ht3:ident : tactic =>
  `(tactic| (
    iApply (wpOps_call_fe51Pow22501 $dq $haddr $hchk $hok $hw)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact $hbnd
    iSplitL []; · iExact $hctx
    iFrame [$f0:ident $f1:ident]
    iIntros $t19:ident $t3:ident %hp19 $ht19:ident $ht3:ident $f1:ident
    rcases hp19 with ⟨$ht19_t, $ht3_t, $ht19_fp, $ht3_fp⟩))

local macro "nm_call_pow2k " dq:term:max k:num haddr:ident hchk:ident hok:ident hw:term:max hctx:ident
    " bnd " hbnd:term " frame " f0:ident f1:ident " => "
    res:ident ht:ident hfp:ident hres:ident : tactic =>
  `(tactic| (
    iApply (wpOps_call_fe51Pow2k $dq $k $haddr $hchk $hok $hw)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact $hbnd
    iSplitL []; · iExact $hctx
    iFrame [$f0:ident $f1:ident]
    iIntros $res:ident %hres_p $hres:ident $f1:ident
    rcases hres_p with ⟨$ht, $hfp⟩))

local macro "nm_call_mul " dq1:term:max dq2:term:max haddr:ident hchk:ident hok:ident
    hw1:term:max hw2:term:max hctx:ident
    " bnd " hbnd:term " frame " f0:ident f1:ident f2:ident " => "
    res:ident ht:ident hfp:ident hres:ident : tactic =>
  `(tactic| (
    iApply (wpOps_call_fe51Mul $dq1 $dq2 $haddr $hchk $hok $hw1 $hw2)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact $hbnd
    iSplitL []; · iExact $hctx
    iFrame [$f0:ident $f1:ident $f2:ident]
    iIntros $res:ident %hres_p $hres:ident $f1:ident $f2:ident
    rcases hres_p with ⟨$ht, $hfp⟩))

/-! ## 2. `<EdwardsPoint as Neg>::neg` (`edwards_neg_ctx_ok`) -/

private def edwardsNegCallSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : CallSpec :=
  CallSpec.sret1 (stackNeed := 0)
    (pre := fun x8 x0 =>
      ⌜x8 = outPtr ∧ x0 = selfPtr ∧ Ed51Valid pt P ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))
    (post := fun _ _ =>
      (AtomSep.sepExists fun out : Ed51Point =>
        ⌜Ed51Valid out (edNeg P)⌝ ∗ ptsTo outPtr .full (ed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt))

private theorem edwards_neg_out_split (p : BitVec 64) :
    ptsToUninit p 160 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16 ∗ ptsToUninit (p + 24#64) 16 ∗
      ptsToUninit (p + 40#64) 16 ∗ ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8 ∗
      ptsToUninit (p + 80#64) 32 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 32 := by
  refine Entails.of_eq ?_
  rw [show (160 : Nat) = 8 + (16 + (16 + (16 + (16 + (8 + (32 + (16 + 32))))))) from rfl]
  iterate 8 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

theorem edwards_neg_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off9b0Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXso_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPointNtNtNtCs2kXltWtc1W_4core3ops5arith3Neg3negAtom.id)
      ctx (edwardsNegSpec outPtr selfPtr dqSelf pt P) := by
  have hvenL : ctx ⊢ AtomVeneersLoaded negAtom pl :=
    atomVeneersLoaded_of_offsets [] (by decide) (fun _ h => by cases h)
  have hv2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr negAtom.id)
      (edwardsNegCallSpec outPtr selfPtr dqSelf pt P) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      negAtom edwardsPointNegMachCFG edwardsPointNegHints edwardsPointNegIR
      (edwardsNegCallSpec outPtr selfPtr dqSelf pt P) 0 hcode hvenL edwardsPointNeg_decompiled ?_
      (hstack := by dsimp only [edwardsNegCallSpec, CallSpec.sret1, CallSig.sret, edwardsPointNegHints])
      (hnonnull := by decide) (hchkShape := by dsimp only [edwardsNegCallSpec, CallSpec.sret1]; decide)
    dsimp only [edwardsNegCallSpec]
    v2_start as [#hctx [%hp [hout hself]]]
    rcases hp with ⟨rfl, rfl, hV, _, _⟩
    have hro_pts : ctx ⊢ ⌜(pl.atomAddr cst16_off9b0Atom.id).toNat % 16 = 0 ∧
        (pl.atomAddr cst16_off9b0Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
        ptsTo (pl.atomAddr cst16_off9b0Atom.id) .discarded (Arm64.leBytes128 (bias16_k ++ bias16_0)) :=
      Entails.trans hro (roData_cst16_off9b0 pl)
    iDestruct (hro_pts) with [#hctx] as [%_hroB hroPts]
    iDestruct (edwards_neg_out_split a0) with [hout] as
      [ho0 [ho8 [ho24 [ho40 [ho56 [ho72 [ho80 [ho112 ho128]]]]]]]]
    have hY_sp := fe51Q_off_eq a1 40 dqSelf pt.Y
    have hZ_sp := fe51Q_pair_eq a1 80 dqSelf pt.Z
    iDestruct (Entails.of_eq (ed51Bytes_split_fields a1 dqSelf pt)) with [hself] as [hX [hY [hZ hT]]]
    iDestruct (Entails.of_eq (fe51Bytes_eq_ptsToQ_mid a1 dqSelf pt.X)) with [hX] as [hX0 [hX16 hX24]]
    iDestruct (Entails.of_eq hY_sp) with [hY] as [hY0 [hY16 hY32]]
    wp_steps_dag
    rw [show VDec.V2.symAddrOfSigs pl edwardsPointNegMachCFG.symSigs 0 +
        BitVec.ofInt 64 0 = pl.atomAddr cst16_off9b0Atom.id by
      simp [VDec.V2.symAddrOfSigs, AtomSep.ObjLink.LinkPlacement.targetBase, edwardsPointNegMachCFG]; rfl]
    wp_steps_dag
    iDestruct (Entails.of_eq ((fe51Bytes_eq_ptsToQ_mid a1 dqSelf pt.X).symm.trans
      (fe51Bytes_eq_ptsToQ_hi a1 dqSelf pt.X))) with [hX0 hX16 hX24] as [hX0 [hX8 hX24]]
    have hT_hi := fe51Q_hi_pair_eq a1 120 dqSelf pt.T
    have hT_mid := fe51Q_mid_off_eq a1 120 dqSelf pt.T
    iDestruct (Entails.of_eq hZ_sp) with [hZ] as [hZ0 [hZ16 hZ32]]
    iDestruct (Entails.of_eq hT_hi) with [hT] as [hT0 [hT8 hT24]]
    wp_steps_dag
    rw [show a1 + BitVec.ofNat 64 (128 + 16) = (a1 + 128#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
    wp_steps_dag
    rw [show a1 + BitVec.ofNat 64 (80 + 16) = (a1 + 80#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
    wp_steps_dag
    rw [show a1 + BitVec.ofNat 64 (128 + 16) = (a1 + 128#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
    iDestruct (Entails.of_eq (hT_hi.symm.trans hT_mid)) with [hT0 hT8 hT24] as [hT0 [hT16 hT24]]
    wp_steps_dag; wp_ret
    iDestruct (Entails.of_eq (fe51Bytes_eq_ptsToQ_hi a1 dqSelf pt.X).symm) with [hX0 hX8 hX24] as hX
    iDestruct (Entails.of_eq hY_sp.symm) with [hY0 hY16 hY32] as hY
    iDestruct (fe51Q_re_off a1 80 dqSelf pt.Z) with [hZ0 hZ16 hZ32] as hZ
    iDestruct (Entails.of_eq hT_mid.symm) with [hT0 hT16 hT24] as hT
    iDestruct (Entails.of_eq (ed51Bytes_split_fields a1 dqSelf pt).symm) with [hX hY hZ hT] as hSelfOut
    iSplitR [hSelfOut]
    · iExists ⟨fe51Neg pt.X, pt.Y, pt.Z, fe51Neg pt.T⟩
      iSplitL []; · iPureIntro; exact ed51Valid_neg hV
      have hOut_eq :
          ptsTo a0 .full (ed51Bytes ⟨fe51Neg pt.X, pt.Y, pt.Z, fe51Neg pt.T⟩) =
            (ptsTo a0 .full (Arm64.leBytes64 (fe51Neg pt.X).l0) ∗
             ptsTo (a0 + 8#64) .full (Arm64.leBytes128 ((fe51Neg pt.X).l2 ++ (fe51Neg pt.X).l1)) ∗
             ptsTo (a0 + 24#64) .full (Arm64.leBytes128 ((fe51Neg pt.X).l4 ++ (fe51Neg pt.X).l3)) ∗
             ptsTo (a0 + 40#64) .full (Arm64.leBytes128 (pt.Y.l1 ++ pt.Y.l0)) ∗
             ptsTo (a0 + 56#64) .full (Arm64.leBytes128 (pt.Y.l3 ++ pt.Y.l2)) ∗
             ptsTo (a0 + 72#64) .full (Arm64.leBytes64 pt.Y.l4) ∗
             ptsTo (a0 + 80#64) .full (Arm64.leBytes128 (pt.Z.l1 ++ pt.Z.l0)) ∗
             ptsTo (a0 + BitVec.ofNat 64 (80 + 16)) .full (Arm64.leBytes128 (pt.Z.l3 ++ pt.Z.l2)) ∗
             ptsTo (a0 + 112#64) .full (Arm64.leBytes64 pt.Z.l4) ∗
             ptsTo (a0 + BitVec.ofNat 64 (112 + 8)) .full (Arm64.leBytes64 (fe51Neg pt.T).l0) ∗
             ptsTo (a0 + 128#64) .full (Arm64.leBytes128 ((fe51Neg pt.T).l2 ++ (fe51Neg pt.T).l1)) ∗
             ptsTo (a0 + BitVec.ofNat 64 (128 + 16)) .full (Arm64.leBytes128 ((fe51Neg pt.T).l4 ++ (fe51Neg pt.T).l3))) := by
        rw [ed51Bytes_split_fields, fe51Bytes_eq_ptsToQ_hi a0 .full (fe51Neg pt.X),
            fe51Bytes_eq_ptsToQ (a0 + 40#64) .full pt.Y, fe51Bytes_eq_ptsToQ (a0 + 80#64) .full pt.Z,
            fe51Bytes_eq_ptsToQ_hi (a0 + 120#64) .full (fe51Neg pt.T)]
        dsimp only [CurveV2Defs.fe51PtsToQ]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
      rw [hOut_eq]; dsimp only [fe51Neg, fe51WeakReduce]
      subst_vars
      simp only [simd_dup_cond_f, simd_dup_cond_t, simd_umov_cond_t,
        Bool.false_eq_true, ↓reduceIte, List.getElem?_nil, AtomSep.Pure.word128OfBytesLE_leBytes128,
        lit_bias16_k, lit_mask51, zext64_19, mod64_51_eq,
        evalSimdInsDupVec_dup2d, evalSimdInsDupGpr_hi64, evalSimdThreeSame_sub2d,
        evalSimdThreeSame_and16b, evalSimdExt_8, evalSimdImmShift_usra_2d_51,
        bv128_truncate64_append, umaddl_ushr51_19] at *
      iFrame
    · iExact hSelfOut
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edwardsNegSpec, edwardsNegCallSpec, CallSpec.sret1]; rw [sret1_readArgs]; exact Entails.rfl

/-! ## 3. `EdwardsPoint::to_montgomery` (`edwards_to_montgomery_ctx_ok`) -/

private def edwardsToMontCallSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : CallSpec :=
  CallSpec.sret1 (stackNeed := 1392)
    (pre := fun x8 x0 =>
      ⌜x8 = outPtr ∧ x0 = selfPtr ∧ Ed51Valid pt P ∧
        outPtr.toNat + 32 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 32 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))
    (post := fun _ _ =>
      ptsTo outPtr .full (natToLeBytes 32 (edToMontU P)) ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))

private theorem toMont_alloca_split (p : BitVec 64) :
    ptsToUninit p 296 ⊢
      ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8 ∗
      ptsToUninit (p + 40#64) 16 ∗ ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8 ∗
      ptsToUninit (p + 80#64) 40 ∗
      ptsToUninit (p + 120#64) 16 ∗ ptsToUninit (p + 136#64) 16 ∗ ptsToUninit (p + 152#64) 8 ∗
      ptsToUninit (p + 160#64) 8 ∗ ptsToUninit (p + 168#64) 32 ∗ ptsToUninit (p + 200#64) 8 ∗
      ptsToUninit (p + 208#64) 8 ∗ ptsToUninit (p + 216#64) 80 := by
  refine Entails.of_eq ?_
  rw [show (296 : Nat) = 16 + (16 + (8 + (16 + (16 + (8 + (40 + (16 + (16 + (8 + (8 + (32 + (8 + (8 + 80))))))))))))) from rfl]
  iterate 14 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem toMont_alloca_rejoin (p : BitVec 64) :
    ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40 ∗
    ptsToUninit (p + 120#64) 40 ∗ ptsToUninit (p + 160#64) 8 ∗ ptsToUninit (p + 168#64) 40 ∗
    ptsToUninit (p + 208#64) 8 ∗ ptsToUninit (p + 216#64) 40 ∗ ptsToUninit (p + 256#64) 40 ⊢
      ptsToUninit p 296 := by
  refine Entails.of_eq ?_
  rw [show (296 : Nat) = 40 + (40 + (40 + (40 + (8 + (40 + (8 + (40 + 40))))))) from rfl]
  iterate 8 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

/-- Blocks 3..5 of `EdwardsPoint::to_montgomery`: pack canonical limbs `(uu0, r1..r4)` into 32 LE bytes. -/
private theorem edwards_to_mont_pack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : SepProp) (a0 uu0 r1 r2 r3 r4 : BitVec 64)
    (allocaBase : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (hpost : (ptsTo a0 .full (packLimbs51ToBytes32
        ⟨uu0 &&& mask51, (r1 + (uu0 >>> 51)) &&& mask51,
         (r2 + ((r1 + (uu0 >>> 51)) >>> 51)) &&& mask51,
         (r3 + ((r2 + ((r1 + (uu0 >>> 51)) >>> 51)) >>> 51)) &&& mask51,
         (r4 + ((r3 + ((r2 + ((r1 + (uu0 >>> 51)) >>> 51)) >>> 51)) >>> 51)) &&& mask51⟩) ∗ F) ⊢
      post []) :
    (ptsToUninit a0 32 ∗ F) ⊢
    VDec.V2.wpBlock onExit (toMontCfg pl) edwardsToMontIR allocaBase post 3
      [.i64 uu0, .i64 r1, .i64 a0, .i64 (uu0 >>> 8), .i64 r2, .i64 r3, .i64 r4] tailPost := by
  iStart as [hout hF]
  iDestruct (uninit32_split_q4 a0) with [hout] as [hq0 [hq1 [hq2 hq3]]]
  iDestruct (uninit8_split_bytes a0) with [hq0] as [hb0 [hb1 [hb2 [hb3 [hb4 [hb5 [hb6 hb7]]]]]]]
  iDestruct (uninit8_split_bytes_off a0 8) with [hq1] as [hb8 [hb9 [hb10 [hb11 [hb12 [hb13 [hb14 hb15]]]]]]]
  wp_steps_dag; dsimp only [edwardsToMont_ir_3]; wp_jump
  iDestruct (ptsTo_join8 a0 ..) with [hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7] as hq0_done
  iDestruct (uninit8_split_bytes_off a0 16) with [hq2] as [hb16 [hb17 [hb18 [hb19 [hb20 [hb21 [hb22 hb23]]]]]]]
  iDestruct (uninit8_split_bytes_off a0 24) with [hq3] as [hb24 [hb25 [hb26 [hb27 [hb28 [hb29 [hb30 hb31]]]]]]]
  wp_steps_dag; dsimp only [edwardsToMont_ir_4]; wp_jump
  iDestruct (ptsTo_join8_off a0 8 ..) with [hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15] as hq1_done
  wp_steps_dag; wp_ret
  iDestruct (ptsTo_join8_off a0 16 ..) with [hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23] as hq2_done
  iDestruct (ptsTo_join8_off a0 24 ..) with [hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31] as hq3_done
  iDestruct (ptsTo_join_q4 a0 _ _ _ _ rfl rfl rfl rfl) with [hq0_done hq1_done hq2_done hq3_done] as hOut
  iApply (hpost)
  iSplitR [hF]
  · rw [← pack32_plain_eq uu0 (r1 + (uu0 >>> 51))
      (r2 + ((r1 + (uu0 >>> 51)) >>> 51))
      (r3 + ((r2 + ((r1 + (uu0 >>> 51)) >>> 51)) >>> 51))
      (r4 + ((r3 + ((r2 + ((r1 + (uu0 >>> 51)) >>> 51)) >>> 51)) >>> 51))]
    subst_vars; simp only [trunc8_zext64, Nat.reduceMod]; iExact hOut
  · iExact hF

theorem edwards_to_montgomery_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom pl)
    (hven : ∀ off ∈ edwardsToMontgomeryCallOffsets,
      pl.veneerAt
        rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id
        off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
      ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P) := by
  have hvenL : ctx ⊢ AtomVeneersLoaded toMontAtom pl :=
    atomVeneersLoaded_of_offsets edwardsToMontgomeryCallOffsets (by decide) hven
  have hv2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr toMontAtom.id)
      (edwardsToMontCallSpec outPtr selfPtr dqSelf pt P) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      toMontAtom edwardsToMontMachCFG edwardsToMontHints edwardsToMontIR
      (edwardsToMontCallSpec outPtr selfPtr dqSelf pt P) 1040 hcode hvenL edwardsToMont_decompiled ?_
      (hstack := by dsimp only [edwardsToMontCallSpec, CallSpec.sret1, CallSig.sret, edwardsToMontHints])
      (hnonnull := by decide) (hchkShape := by dsimp only [edwardsToMontCallSpec, CallSpec.sret1]; decide)
    dsimp only [edwardsToMontCallSpec]
    v2_start as [#hctx [[%hp [hout hself]] halloca]]
    rcases hp with ⟨rfl, rfl, hV, _, _⟩
    rcases hV.1 with ⟨_hXt, hYt, hZt, _hTt⟩
    have hab296 : (allocaBase 0).toNat + 296 ≤ Arm64.USER_VA_LIMIT := (hab 0 296 rfl).2
    have hchkP : (toMontCfg pl).checkCall (some 0) 3 0 (CallSig.sret 2 96 .sysv) false ((toMontCfg pl).symSimdSig 0).1 0 = true := rfl
    have hchkM : (toMontCfg pl).checkCall (some 1) 3 0 (CallSig.sret 2 224 .sysv) false ((toMontCfg pl).symSimdSig 1).1 0 = true := rfl
    have hchk22 : (toMontCfg pl).checkCall (some 2) 2 0 (CallSig.c 2 0 1040 .sysv) false ((toMontCfg pl).symSimdSig 2).1 0 = true := rfl
    have haddrP : (toMontCfg pl).symAddr 0 = pl.symAddr fe51Pow2kSym := rfl
    have haddrM : (toMontCfg pl).symAddr 1 = pl.symAddr fe51MulSym := rfl
    have haddr22 : (toMontCfg pl).symAddr 2 = pl.atomAddr pow22501Atom.id := by
      simp [toMontCfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs,
        AtomSep.ObjLink.LinkPlacement.targetBase, edwardsToMontMachCFG]; rfl
    iDestruct (Entails.of_eq (ed51Bytes_split_fields a1 dqSelf pt)) with [hself] as [hX [hY [hZ hT]]]
    iDestruct (Entails.of_eq (fe51U64_pair_lo a1 40 dqSelf pt.Y)) with [hY] as [hY0 [hY1 [hY2 [hY3 hY4]]]]
    iDestruct (Entails.of_eq (fe51U64_pair_lo a1 80 dqSelf pt.Z)) with [hZ] as [hZ0 [hZ1 [hZ2 [hZ3 hZ4]]]]
    iDestruct (toMont_alloca_split (allocaBase 0)) with [halloca] as
      [ha0 [ha16 [ha32 [ha40 [ha56 [ha72 [ha80 [ha120 [ha136 [ha152 [ha160 [ha168 [ha200 [ha208 ha216]]]]]]]]]]]]]]
    v2_enter_blk edwardsToMont_ir_0
    wp_steps_dag
    rw [show a1 + BitVec.ofNat 64 (40 + 8) = (a1 + 40#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    wp_steps_dag
    rw [show a1 + BitVec.ofNat 64 (56 + 8) = (a1 + 56#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    wp_steps_dag
    rw [show a1 + BitVec.ofNat 64 (96 + 8) = (a1 + 96#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    wp_steps_dag; wp_jump; wp_steps_dag
    have hb0 : (0xfffffffffffffed0#64 &&& 0xffffffffffff#64 ||| 0x7f000000000000#64) = bias16_0 := rfl
    have hsub_b0 (x y : BitVec 64) : (x - y) + bias16_0 = x + bias16_0 - y := sub_add_eq_add_sub x y bias16_0
    have hsub_bk (x y : BitVec 64) : (x - y) + bias16_k = x + bias16_k - y := sub_add_eq_add_sub x y bias16_k
    let U : Fe51 := fe51Add pt.Y pt.Z
    let W : Fe51 := fe51Sub pt.Z pt.Y
    have ⟨hU_wide, hU_fp⟩ := fe51Add_wide_of_tight hYt hZt
    have hW_props := fe51Sub_props hZt.toWide hYt.toWide
    iDestruct (fe51_join_off a1 40 pt.Y dqSelf) with [hY0 hY1 hY2 hY3 hY4] as hY
    iDestruct (fe51_join_off a1 80 pt.Z dqSelf) with [hZ0 hZ1 hZ2 hZ3 hZ4] as hZ
    iDestruct (Entails.of_eq (ed51Bytes_split_fields a1 dqSelf pt).symm) with [hX hY hZ hT] as hSelfOut
    have hU_eq := Entails.of_eq (fe51Bytes_eq_u64x5 (allocaBase 0) .full U).symm
    have hW_eq := fe51_join_off (allocaBase 0) 40 W
    conv at hU_eq => lhs; dsimp only [U, fe51Add]
    conv at hW_eq => lhs; dsimp only [W, fe51Sub, fe51WeakReduce]
    subst_vars
    simp only [lit_mask51, zext64_19, hb0, lit_bias16_k, mod64_51_eq,
      hsub_b0, hsub_bk, zext64_trunc32_19, umaddl_ushr51_19] at *
    v2_name_ptsTo (allocaBase 0) as ha0_0; v2_name_ptsTo (allocaBase 0 + 8#64) as ha0_1
    v2_name_ptsTo (allocaBase 0 + 16#64) as ha16_0; v2_name_ptsTo (allocaBase 0 + 24#64) as ha16_1
    v2_name_ptsTo (allocaBase 0 + 40#64) as ha40_0; v2_name_ptsTo (allocaBase 0 + 48#64) as ha40_1
    v2_name_ptsTo (allocaBase 0 + 56#64) as ha56_0; v2_name_ptsTo (allocaBase 0 + 64#64) as ha56_1
    iDestruct (hU_eq) with [ha0_0 ha0_1 ha16_0 ha16_1 ha32] as hU
    iDestruct (hW_eq) with [ha40_0 ha40_1 ha56_0 ha56_1 ha72] as hW
    nm_call_22501 .full haddr22 hchk22 hpow22501_ok hW_props.1.toWide hctx
      bnd ⟨ab_slot_bnd hab296 (off := 216) (sz := 80), ab_slot_bnd hab296 (off := 40) (sz := 40)⟩
      frame ha216 hW => t19 t3 ht19_t ht3_t ht19_fp ht3_fp ht19 ht3
    iDestruct (Entails.of_eq (fe51Q_pair_eq (allocaBase 0) 216 .full t19)) with [ht19] as
      [ht19_0 [ht19_16 ht19_32]]
    have ht3_sp : ptsTo ((allocaBase 0 + 216#64) + 40#64) .full (fe51Bytes t3) =
        (ptsTo (allocaBase 0 + 256#64) .full (Arm64.leBytes128 (t3.l1 ++ t3.l0)) ∗
         ptsTo (allocaBase 0 + 272#64) .full (Arm64.leBytes128 (t3.l3 ++ t3.l2)) ∗
         ptsTo (allocaBase 0 + 288#64) .full (Arm64.leBytes64 t3.l4)) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using fe51Q_off_eq (allocaBase 0) 256 .full t3
    iDestruct (Entails.of_eq ht3_sp) with [ht3] as [ht3_0 [ht3_16 ht3_32]]
    wp_steps_dag; dsimp only [edwardsToMont_ir_1]; wp_jump; wp_steps_dag
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128] at *
    iDestruct (fe51Q_re_off (allocaBase 0) 216 .full t19) with [ht19_0 ht19_16 ht19_32] as ht19_216
    iDestruct (fe51Q_re_off (allocaBase 0) 256 .full t3) with [ht3_0 ht3_16 ht3_32] as ht3_256
    v2_name_ptsTo (allocaBase 0 + 168#64) as ha168_0; v2_name_ptsTo (allocaBase 0 + 184#64) as ha168_1
    iDestruct (fe51Q_re_off (allocaBase 0) 120 .full t19) with [ha120 ha136 ha152] as ht19_120
    iDestruct (fe51Q_re_off (allocaBase 0) 168 .full t3) with [ha168_0 ha168_1 ha200] as ht3_168
    iMod (fe51_reclaim (allocaBase 0 + 216#64) t19) with [ht19_216] as ha216_u
    nm_call_pow2k .full 5 haddrP hchkP hpow2k_ok ht19_t.toWide hctx
      bnd ⟨rfl, ab_slot_bnd hab296 (off := 216) (sz := 40), ab_slot_bnd hab296 (off := 120) (sz := 40)⟩
      frame ha216_u ht19_120 => t24 ht24_t ht24_fp ht24
    wp_steps_dag
    nm_call_mul .full .full haddrM hchkM hmul_ok ht24_t.toWide ht3_t.toWide hctx
      bnd ⟨ab_slot_bnd hab296 (off := 80) (sz := 40), ab_slot_bnd hab296 (off := 216) (sz := 40),
        ab_slot_bnd hab296 (off := 168) (sz := 40)⟩
      frame ha80 ht24 ht3_168 => invW hinvW_t hinvW_fp hinvW
    iMod (fe51_reclaim (allocaBase 0 + 216#64) t24) with [ht24] as ha216_u
    wp_steps_dag
    nm_call_mul .full .full haddrM hchkM hmul_ok hU_wide hinvW_t.toWide hctx
      bnd ⟨ab_slot_bnd hab296 (off := 216) (sz := 40),
        by simpa using ab_slot_bnd hab296 (off := 0) (sz := 40),
        ab_slot_bnd hab296 (off := 80) (sz := 40)⟩
      frame ha216_u hU hinvW => uOut huOut_t huOut_fp huOut
    iMod (fe51_reclaim (allocaBase 0) U) with [hU] as hu0
    iMod (fe51_reclaim (allocaBase 0 + 40#64) W) with [hW] as hu40
    iMod (fe51_reclaim (allocaBase 0 + 80#64) invW) with [hinvW] as hu80
    iMod (fe51_reclaim (allocaBase 0 + 120#64) t19) with [ht19_120] as hu120
    iMod (fe51_reclaim (allocaBase 0 + 168#64) t3) with [ht3_168] as hu168
    iMod (fe51_reclaim (allocaBase 0 + 256#64) t3) with [ht3_256] as hu256
    iDestruct (Entails.of_eq (fe51U64_pair_hi (allocaBase 0) 216 .full uOut)) with [huOut] as
      [huOut0 [huOut1 [huOut2 [huOut3 huOut4]]]]
    wp_steps_dag
    rw [show allocaBase 0 + BitVec.ofNat 64 (216 + 8) = (allocaBase 0 + 216#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    wp_steps_dag; dsimp only [edwardsToMont_ir_2]; wp_jump
    iDestruct (fe51_join_off (allocaBase 0) 216 uOut) with [huOut0 huOut1 huOut2 huOut3 huOut4] as huOut
    iMod (fe51_reclaim (allocaBase 0 + 216#64) uOut) with [huOut] as hu216
    iDestruct (toMont_alloca_rejoin (allocaBase 0)) with
      [hu0 hu40 hu80 hu120 ha160 hu168 ha208 hu216 hu256] as hallocaDone
    have hu_mont : fe51ToFp uOut = edToMontU P := by
      have hinv := inv_chain_eq (fe51ToFp W) _ _ _ _ ht19_fp ht3_fp ht24_fp hinvW_fp
      rw [huOut_fp, hinv, hU_fp, hW_props.2]; exact ed51Valid_to_montgomery hV
    let ru := fe51WeakReduce uOut.l0 uOut.l1 uOut.l2 uOut.l3 uOut.l4
    let qu := fe51Quot ru; let uu0 := ru.l0 + qu * 19#64
    have hpack : natToLeBytes 32 (edToMontU P) =
        packLimbs51ToBytes32
          ⟨uu0 &&& mask51, (ru.l1 + (uu0 >>> 51)) &&& mask51,
           (ru.l2 + ((ru.l1 + (uu0 >>> 51)) >>> 51)) &&& mask51,
           (ru.l3 + ((ru.l2 + ((ru.l1 + (uu0 >>> 51)) >>> 51)) >>> 51)) &&& mask51,
           (ru.l4 + ((ru.l3 + ((ru.l2 + ((ru.l1 + (uu0 >>> 51)) >>> 51)) >>> 51)) >>> 51)) &&& mask51⟩ := by
      rw [← hu_mont]; exact (fe51_pack_eq_natToLeBytes uOut huOut_t.toWide).symm
    have hargs : ∀ (l : List VDec.IR.Val), l = [.i64 uu0, .i64 ru.l1, .i64 a0, .i64 (uu0 >>> 8),
        .i64 ru.l2, .i64 ru.l3, .i64 ru.l4] →
        (ptsToUninit a0 32 ∗ (ptsTo a1 dqSelf (ed51Bytes pt) ∗ ptsToUninit (allocaBase 0) 296)) ⊢
        VDec.V2.wpBlock onExit (toMontCfg pl) edwardsToMontIR allocaBase
          (fun _ => (ptsTo a0 .full (natToLeBytes 32 (edToMontU P)) ∗ ptsTo a1 dqSelf (ed51Bytes pt)) ∗
            ptsToUninit (allocaBase 0) 296 ∗ emp) 3 l
          (fun _ => ptsTo a0 .full (natToLeBytes 32 (edToMontU P)) ∗ ptsTo a1 dqSelf (ed51Bytes pt)) := by
      intro l hl; rw [hl]
      refine edwards_to_mont_pack _ a0 uu0 ru.l1 ru.l2 ru.l3 ru.l4 allocaBase _ _ ?_
      rw [hpack]; iStart as [hOut [hSelfOut hallocaDone]]
      iSplitR [hallocaDone]; · iFrame
      iSplitL [hallocaDone]; · iExact hallocaDone
      iPureIntro
    iApply (hargs _ ?_); · iFrame
    · dsimp only [uu0, qu, ru, fe51Quot, fe51WeakReduce]; subst_vars
      simp only [lit_mask51, Nat.reduceMod, zext64_trunc32_19, umaddl_ushr51_19]
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edwardsToMontgomerySpec, edwardsToMontCallSpec, CallSpec.sret1]
  rw [sret1_readArgs]; exact Entails.rfl

/-! ## 4. `EdwardsPoint::compress` (`edwards_compress_ctx_ok`) -/

private def edwardsCompressCallSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : CallSpec :=
  CallSpec.sret1 (stackNeed := 1552)
    (pre := fun x8 x0 =>
      ⌜x8 = outPtr ∧ x0 = selfPtr ∧ Ed51Valid pt P ∧
        outPtr.toNat + 32 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 32 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))
    (post := fun _ _ =>
      ptsTo outPtr .full (encodeEd P) ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))

private theorem compress_alloca_top (p : BitVec 64) :
    ptsToUninit p 388 ⊢
      ptsToUninit p 156 ∗ ptsToUninit (p + 156#64) 40 ∗
      ptsToUninit (p + 196#64) 32 ∗ ptsToUninit (p + 228#64) 8 ∗ ptsToUninit (p + 236#64) 8 ∗
      ptsToUninit (p + 244#64) 32 ∗ ptsToUninit (p + 276#64) 8 ∗ ptsToUninit (p + 284#64) 8 ∗
      ptsToUninit (p + 292#64) 80 ∗ ptsToUninit (p + 372#64) 16 := by
  refine Entails.of_eq ?_
  rw [show (388 : Nat) = 156 + (40 + (32 + (8 + (8 + (32 + (8 + (8 + (80 + 16)))))))) from rfl]
  iterate 9 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem compress_alloca_rejoin_top (p : BitVec 64) :
    ptsToUninit p 156 ∗ ptsToUninit (p + 156#64) 40 ∗
    ptsToUninit (p + 196#64) 40 ∗ ptsToUninit (p + 236#64) 8 ∗
    ptsToUninit (p + 244#64) 40 ∗ ptsToUninit (p + 284#64) 8 ∗
    ptsToUninit (p + 292#64) 40 ∗ ptsToUninit (p + 332#64) 40 ∗
    ptsToUninit (p + 372#64) 16 ⊢ ptsToUninit p 388 := by
  refine Entails.of_eq ?_
  rw [show (388 : Nat) = 156 + (40 + (40 + (8 + (40 + (8 + (40 + (40 + 16))))))) from rfl]
  iterate 8 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem compress_spill_split_lo (p : BitVec 64) :
    ptsToUninit p 156 ⊢
      ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 8 ∗ ptsToUninit (p + 12#64) 8 ∗
      ptsToUninit (p + 20#64) 8 ∗ ptsToUninit (p + 28#64) 16 ∗ ptsToUninit (p + 44#64) 8 ∗
      ptsToUninit (p + 52#64) 4 ∗ ptsToUninit (p + 56#64) 4 ∗ ptsToUninit (p + 60#64) 16 ∗
      ptsToUninit (p + 76#64) 8 ∗ ptsToUninit (p + 84#64) 16 ∗ ptsToUninit (p + 100#64) 8 ∗
      ptsToUninit (p + 108#64) 48 := by
  refine Entails.of_eq ?_
  rw [show (156 : Nat) = 4 + (8 + (8 + (8 + (16 + (8 + (4 + (4 + (16 + (8 + (16 + (8 + 48))))))))))) from rfl]
  iterate 12 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem compress_spill_split_hi (p : BitVec 64) :
    ptsToUninit (p + 108#64) 48 ⊢
      ptsToUninit (p + 108#64) 4 ∗ ptsToUninit (p + 112#64) 4 ∗ ptsToUninit (p + 116#64) 8 ∗
      ptsToUninit (p + 124#64) 8 ∗ ptsToUninit (p + 132#64) 8 ∗ ptsToUninit (p + 140#64) 8 ∗
      ptsToUninit (p + 148#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (48 : Nat) = 4 + (4 + (8 + (8 + (8 + (8 + 8))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private def compressSpillUninit (p : BitVec 64) : SepProp :=
  ptsToUninit (p + 20#64) 8 ∗ ptsToUninit (p + 28#64) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (28 + 8)) 8 ∗
  ptsToUninit (p + 44#64) 8 ∗ ptsToUninit (p + 56#64) 4 ∗ ptsToUninit (p + 60#64) 8 ∗
  ptsToUninit (p + BitVec.ofNat 64 (60 + 8)) 8 ∗ ptsToUninit (p + 76#64) 8 ∗ ptsToUninit (p + 84#64) 8 ∗
  ptsToUninit (p + BitVec.ofNat 64 (84 + 8)) 8 ∗ ptsToUninit (p + 100#64) 8 ∗ ptsToUninit (p + 112#64) 4 ∗
  ptsToUninit (p + 116#64) 8 ∗ ptsToUninit (p + 124#64) 8 ∗ ptsToUninit (p + 132#64) 8 ∗
  ptsToUninit (p + 140#64) 8 ∗ ptsToUninit (p + 148#64) 8

private theorem compress_spill_rejoin_full (p : BitVec 64) :
    ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 8 ∗ ptsToUninit (p + 12#64) 8 ∗
    ptsToUninit (p + 52#64) 4 ∗ ptsToUninit (p + 108#64) 4 ∗ compressSpillUninit p ⊢
      ptsToUninit p 156 := by
  have h156 : ptsToUninit p 156 =
      (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 8 ∗ ptsToUninit (p + 12#64) 8 ∗
       ptsToUninit (p + 20#64) 8 ∗ ptsToUninit (p + 28#64) 8 ∗ ptsToUninit (p + 36#64) 8 ∗
       ptsToUninit (p + 44#64) 8 ∗ ptsToUninit (p + 52#64) 4 ∗ ptsToUninit (p + 56#64) 4 ∗
       ptsToUninit (p + 60#64) 8 ∗ ptsToUninit (p + 68#64) 8 ∗ ptsToUninit (p + 76#64) 8 ∗
       ptsToUninit (p + 84#64) 8 ∗ ptsToUninit (p + 92#64) 8 ∗ ptsToUninit (p + 100#64) 8 ∗
       ptsToUninit (p + 108#64) 4 ∗ ptsToUninit (p + 112#64) 4 ∗ ptsToUninit (p + 116#64) 8 ∗
       ptsToUninit (p + 124#64) 8 ∗ ptsToUninit (p + 132#64) 8 ∗ ptsToUninit (p + 140#64) 8 ∗
       ptsToUninit (p + 148#64) 8) := by
    rw [show (156 : Nat) = 4 + (8 + (8 + (8 + (8 + (8 + (8 + (4 + (4 + (8 + (8 + (8 + (8 + (8 + (8 + (4 + (4 + (8 + (8 + (8 + (8 + 8)))))))))))))))))))) from rfl]
    iterate 21 (rw [ptsToUninit_add (by decide)])
    simp only [BitVec.add_assoc]; rfl
  rw [h156]; dsimp only [compressSpillUninit]; sep_cancel

private theorem bb_neg_bit_eq (u : BitVec 64) :
    (((((u.truncate 32) &&& 1#32).zeroExtend 64).truncate 8).zeroExtend 64) = (u &&& 1#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h8 : k < 8 <;> simp [hk, h0, h8]

private theorem bupd_le64 (p v : BitVec 64) : ptsTo p .full (Arm64.leBytes64 v) ⊢ |==> ptsToUninit p 8 :=
  bupd_ptsTo_uninit p (Arm64.leBytes64 v) 8 (AtomSep.Pure.leBytes64_length v)

private theorem bupd_le32 (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (Arm64.leBytes32 v) ⊢ |==> ptsToUninit p 4 :=
  bupd_ptsTo_uninit p (Arm64.leBytes32 v) 4 (by simp [Arm64.leBytes32])

/-- Blocks 5..6 of `EdwardsPoint::compress`: read spill slots `20..148`, write bytes
    `7, 9, 14, 15, 16..31`, reclaim all spills `20..148`, and return. -/
private theorem edwards_compress_from5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (a0 vx23 vx10 vx8 : BitVec 64)
    (allocaBase : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp) :
    (ptsToUninit (a0 + 7#64) 1 ∗ ptsToUninit (a0 + 9#64) 1 ∗
     ptsToUninit (a0 + 14#64) 1 ∗ ptsToUninit (a0 + 15#64) 1 ∗
     ptsToUninit (a0 + 16#64) 8 ∗ ptsToUninit (a0 + 24#64) 8 ∗
     AtomSep.sepExists fun s20 : BitVec 64 => ptsTo (allocaBase 0 + 20#64) .full (Arm64.leBytes64 s20) ∗
     AtomSep.sepExists fun s28 : BitVec 64 => ptsTo (allocaBase 0 + 28#64) .full (Arm64.leBytes64 s28) ∗
     AtomSep.sepExists fun s36 : BitVec 64 => ptsTo (allocaBase 0 + BitVec.ofNat 64 (28 + 8)) .full (Arm64.leBytes64 s36) ∗
     AtomSep.sepExists fun s44 : BitVec 64 => ptsTo (allocaBase 0 + 44#64) .full (Arm64.leBytes64 s44) ∗
     AtomSep.sepExists fun s56 : BitVec 32 => ptsTo (allocaBase 0 + 56#64) .full (Arm64.leBytes32 s56) ∗
     AtomSep.sepExists fun s60 : BitVec 64 => ptsTo (allocaBase 0 + 60#64) .full (Arm64.leBytes64 s60) ∗
     AtomSep.sepExists fun s68 : BitVec 64 => ptsTo (allocaBase 0 + BitVec.ofNat 64 (60 + 8)) .full (Arm64.leBytes64 s68) ∗
     AtomSep.sepExists fun s76 : BitVec 64 => ptsTo (allocaBase 0 + 76#64) .full (Arm64.leBytes64 s76) ∗
     AtomSep.sepExists fun s84 : BitVec 64 => ptsTo (allocaBase 0 + 84#64) .full (Arm64.leBytes64 s84) ∗
     AtomSep.sepExists fun s92 : BitVec 64 => ptsTo (allocaBase 0 + BitVec.ofNat 64 (84 + 8)) .full (Arm64.leBytes64 s92) ∗
     AtomSep.sepExists fun s100 : BitVec 64 => ptsTo (allocaBase 0 + 100#64) .full (Arm64.leBytes64 s100) ∗
     AtomSep.sepExists fun s112 : BitVec 32 => ptsTo (allocaBase 0 + 112#64) .full (Arm64.leBytes32 s112) ∗
     AtomSep.sepExists fun s116 : BitVec 64 => ptsTo (allocaBase 0 + 116#64) .full (Arm64.leBytes64 s116) ∗
     AtomSep.sepExists fun s124 : BitVec 64 => ptsTo (allocaBase 0 + 124#64) .full (Arm64.leBytes64 s124) ∗
     AtomSep.sepExists fun s132 : BitVec 64 => ptsTo (allocaBase 0 + 132#64) .full (Arm64.leBytes64 s132) ∗
     AtomSep.sepExists fun s140 : BitVec 64 => ptsTo (allocaBase 0 + 140#64) .full (Arm64.leBytes64 s140) ∗
     AtomSep.sepExists fun s148 : BitVec 64 => ptsTo (allocaBase 0 + 148#64) .full (Arm64.leBytes64 s148) ∗
     ((ptsTo (a0 + 7#64) .full [vx23.truncate 8] ∗ ptsTo (a0 + 9#64) .full [vx10.truncate 8] ∗
       ptsTo (a0 + 14#64) .full [s20.truncate 8] ∗ ptsTo (a0 + 15#64) .full [s28.truncate 8] ∗
       ptsTo (a0 + 16#64) .full [s44.truncate 8, s36.truncate 8, s60.truncate 8, s56.truncate 8,
         s76.truncate 8, s68.truncate 8, s84.truncate 8, s92.truncate 8] ∗
       ptsTo (a0 + 24#64) .full [s100.truncate 8, s112.truncate 8, s116.truncate 8, s124.truncate 8,
         s132.truncate 8, s140.truncate 8, s148.truncate 8, vx8.truncate 8] ∗
       compressSpillUninit (allocaBase 0)) -∗ post [])) ⊢
    VDec.V2.wpBlock onExit (compressCfg pl) edwardsCompressIR allocaBase post 5
      [.i64 a0, .i64 vx23, .i64 vx10, .i64 vx8] tailPost := by
  iStart as [hb7 [hb9 [hb14 [hb15 [hq2 [hq3 ⟨s20, hs20, ⟨s28, hs28, ⟨s36, hs36, ⟨s44, hs44, ⟨s56, hs56, ⟨s60, hs60, ⟨s68, hs68, ⟨s76, hs76, ⟨s84, hs84, ⟨s92, hs92, ⟨s100, hs100, ⟨s112, hs112, ⟨s116, hs116, ⟨s124, hs124, ⟨s132, hs132, ⟨s140, hs140, ⟨s148, hs148, hK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩]]]]]]
  iDestruct (uninit8_split_bytes_off a0 16) with [hq2] as [hb16 [hb17 [hb18 [hb19 [hb20 [hb21 [hb22 hb23]]]]]]]
  iDestruct (uninit8_split_bytes_off a0 24) with [hq3] as [hb24 [hb25 [hb26 [hb27 [hb28 [hb29 [hb30 hb31]]]]]]]
  wp_steps_dag; dsimp only [edwardsCompress_ir_5]; wp_jump
  iMod (bupd_le64 _ _) with [hs20] as hs20_u; iMod (bupd_le64 _ _) with [hs28] as hs28_u
  iMod (bupd_le64 _ _) with [hs36] as hs36_u; iMod (bupd_le64 _ _) with [hs44] as hs44_u
  iMod (bupd_le32 _ _) with [hs56] as hs56_u; iMod (bupd_le64 _ _) with [hs60] as hs60_u
  iMod (bupd_le64 _ _) with [hs68] as hs68_u; iMod (bupd_le64 _ _) with [hs76] as hs76_u
  iMod (bupd_le64 _ _) with [hs84] as hs84_u
  wp_steps_dag
  iMod (bupd_le64 _ _) with [hs92] as hs92_u; iMod (bupd_le64 _ _) with [hs100] as hs100_u
  iMod (bupd_le32 _ _) with [hs112] as hs112_u; iMod (bupd_le64 _ _) with [hs116] as hs116_u
  iMod (bupd_le64 _ _) with [hs124] as hs124_u; iMod (bupd_le64 _ _) with [hs132] as hs132_u
  iMod (bupd_le64 _ _) with [hs140] as hs140_u; iMod (bupd_le64 _ _) with [hs148] as hs148_u
  wp_ret
  iDestruct (ptsTo_join8_off a0 16 ..) with [hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23] as hq2_done
  iDestruct (ptsTo_join8_off a0 24 ..) with [hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31] as hq3_done
  iApply hK; dsimp only [compressSpillUninit]; iFrame

/-- Blocks 3..4 (handing off to `edwards_compress_from5`): spill packed `y` bytes,
    call `subtle::black_box`, write all 32 compressed bytes, and close `encodeEd P`. -/
private theorem edwards_compress_from3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : SepProp) (a0 yu0 yu1 yu2 r3 r4 negBit : BitVec 64) (P : EdPoint)
    (allocaBase : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (hon : edOnCurve P = true)
    (hneg : (negBit.truncate 8).zeroExtend 64 = if P.x % 2 == 1 then 1#64 else 0#64)
    (hfold_y : packLimbs51ToBytes32
      ⟨yu0 &&& mask51, yu1 &&& mask51, yu2 &&& mask51,
       (r3 + (yu2 >>> 51)) &&& mask51,
       (r4 + ((r3 + (yu2 >>> 51)) >>> 51)) &&& mask51⟩ = natToLeBytes 32 P.y)
    (hpost : (ptsTo a0 .full (encodeEd P) ∗ ptsToUninit (allocaBase 0) 156 ∗ F) ⊢ post []) :
    (FnSpecAt onExit (pl.symAddr subtleBlackBoxU8Sym) subtleBlackBoxU8CallSpec ∗
     ptsToUninit a0 32 ∗ ptsToUninit (allocaBase 0) 156 ∗ F) ⊢
    VDec.V2.wpBlock onExit (compressCfg pl) edwardsCompressIR allocaBase post 3
      [.i64 yu0, .i64 (yu1 >>> 13), .i64 (yu1 >>> 29), .i64 (yu1 >>> 37),
       .i64 r3, .i64 yu2, .i64 (Arm64.evalBitfield .W64 .UBFM 0#64 yu1 45 50), .i64 r4,
       .i64 negBit, .i64 a0, .i64 (yu0 >>> 8), .i64 (yu1 >>> 21),
       .i64 (yu0 >>> 16), .i64 (yu0 >>> 24),
       .i64 (((Arm64.evalBitfield .W32 .BFM (((yu0 >>> 48).truncate 32).zeroExtend 64)
         ((yu1.truncate 32).zeroExtend 64) 29 28).truncate 32).zeroExtend 64),
       .i64 (yu1 >>> 5)] tailPost := by
  have hchkBB : (compressCfg pl).checkCall (some 0) 1 1 subtleBlackBoxU8CallSpec.sig false
      ((compressCfg pl).symSimdSig 0).1 0 = true := rfl
  have haddrBB : (compressCfg pl).symAddr 0 = pl.symAddr subtleBlackBoxU8Sym := rfl
  iStart as [#hbbCall [hout [hSpill hF]]]
  iDestruct (compress_spill_split_lo (allocaBase 0)) with [hSpill] as
    [hs0 [hs4 [hs12 [hs20 [hs28 [hs44 [hs52 [hs56 [hs60 [hs76 [hs84 [hs100 hSpillHi]]]]]]]]]]]]
  wp_steps_dag; dsimp only [edwardsCompress_ir_3]; wp_jump
  iDestruct (compress_spill_split_hi (allocaBase 0)) with [hSpillHi] as
    [hs108 [hs112 [hs116 [hs124 [hs132 [hs140 hs148]]]]]]
  wp_steps_dag
  iApply (wpOps_call_bb haddrBB hchkBB); iSplitL []; · iExact hbbCall
  dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
  iDestruct (uninit32_split_q4 a0) with [hout] as [hq0 [hq1 [hq2 hq3]]]
  iDestruct (uninit8_split_bytes a0) with [hq0] as [hb0 [hb1 [hb2 [hb3 [hb4 [hb5 [hb6 hb7]]]]]]]
  iDestruct (uninit8_split_bytes_off a0 8) with [hq1] as [hb8 [hb9 [hb10 [hb11 [hb12 [hb13 [hb14 hb15]]]]]]]
  wp_steps_dag; dsimp only [edwardsCompress_ir_4]; wp_jump
  iMod (bupd_le32 _ _) with [hs0] as hs0_u
  iMod (bupd_le64 _ _) with [hs4] as hs4_u
  iMod (bupd_le64 _ _) with [hs12] as hs12_u
  v2_name_ptsTo (allocaBase 0 + 28#64) as hs28; v2_name_ptsTo (allocaBase 0 + 36#64) as hs36
  v2_name_ptsTo (allocaBase 0 + 60#64) as hs60; v2_name_ptsTo (allocaBase 0 + 68#64) as hs68
  v2_name_ptsTo (allocaBase 0 + 84#64) as hs84; v2_name_ptsTo (allocaBase 0 + 92#64) as hs92
  iApply (edwards_compress_from5 a0 _ _ _ allocaBase post tailPost)
  iFrame [hb7 hb9 hb14 hb15 hq2 hq3]
  v2_feed_le hs20; v2_feed_le hs28; v2_feed_le hs36; v2_feed_le hs44
  v2_feed_le hs56; v2_feed_le hs60; v2_feed_le hs68; v2_feed_le hs76
  v2_feed_le hs84; v2_feed_le hs92; v2_feed_le hs100; v2_feed_le hs112
  v2_feed_le hs116; v2_feed_le hs124; v2_feed_le hs132; v2_feed_le hs140; v2_feed_le hs148
  iIntros [hb7 [hb9 [hb14 [hb15 [hq2_done [hq3_done hspRest]]]]]]
  iDestruct (ptsTo_join8 a0 ..) with [hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7] as hq0_done
  iDestruct (ptsTo_join8_off a0 8 ..) with [hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15] as hq1_done
  iDestruct (ptsTo_join_q4 a0 _ _ _ _ rfl rfl rfl rfl) with [hq0_done hq1_done hq2_done hq3_done] as hOut
  iDestruct (compress_spill_rejoin_full (allocaBase 0)) with [hs0_u hs4_u hs12_u hs52 hs108 hspRest] as hsp156
  have hOutEq := pack32_encodeEd_eq yu0 yu1 yu2 (r3 + (yu2 >>> 51))
    (r4 + ((r3 + (yu2 >>> 51)) >>> 51)) P hon hfold_y
  iApply (hpost)
  iSplitL [hOut]
  · rw [← hOutEq]; subst_vars; simp only [hneg, trunc8_zext64, trunc8_trunc32, Nat.reduceMod]; iExact hOut
  · iFrame

/-- Blocks 1..6 of `EdwardsPoint::compress`: compute affine `(x, y) = (X * recip, Y * recip)`,
    weak-reduce & canonicalize both, call `black_box`, and write the 32 compressed bytes. -/
private theorem edwards_compress_from1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : SepProp) (a0 a1 : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (recip : Fe51) (allocaBase : VDec.IR.AllocaId → BitVec 64)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec)
    (hV : Ed51Valid pt P) (hself_bnd : a1.toNat + 160 ≤ 2 ^ 64)
    (hab388 : (allocaBase 0).toNat + 388 ≤ Arm64.USER_VA_LIMIT)
    (hrecip_t : Field51Base.Fe51Tight recip) (hrecip_inv : fe51ToFp recip = fpInv (fe51ToFp pt.Z))
    (post tailPost : List VDec.IR.Val → SepProp)
    (hpost : ∀ bs : List (BitVec 8), bs = encodeEd P →
      (ptsTo a0 .full bs ∗ ptsTo a1 dqSelf (fe51Bytes pt.X) ∗ ptsTo (a1 + 40#64) dqSelf (fe51Bytes pt.Y) ∗
       ptsToUninit (allocaBase 0) 156 ∗ ptsToUninit (allocaBase 0 + 156#64) 40 ∗
       ptsToUninit (allocaBase 0 + 292#64) 40 ∗ ptsToUninit (allocaBase 0 + 332#64) 40 ∗ F) ⊢
      post []) :
    (ctx ∗ ptsToUninit a0 32 ∗ ptsTo a1 dqSelf (fe51Bytes pt.X) ∗ ptsTo (a1 + 40#64) dqSelf (fe51Bytes pt.Y) ∗
     ptsToUninit (allocaBase 0) 156 ∗ ptsTo (allocaBase 0 + 156#64) .full (fe51Bytes recip) ∗
     ptsToUninit (allocaBase 0 + 292#64) 40 ∗ ptsToUninit (allocaBase 0 + 332#64) 40 ∗ F) ⊢
    VDec.V2.wpBlock onExit (compressCfg pl) edwardsCompressIR allocaBase post 1 [.i64 a1, .i64 a0] tailPost := by
  have hon : edOnCurve P = true := hV.2.1
  rcases hV.1 with ⟨hXt, hYt, _, _⟩
  have hchkM : (compressCfg pl).checkCall (some 2) 3 0 (CallSig.sret 2 224 .sysv) false ((compressCfg pl).symSimdSig 2).1 0 = true := rfl
  have haddrM : (compressCfg pl).symAddr 2 = pl.symAddr fe51MulSym := rfl
  iStart as [#hctx [hout [hX [hY [hSpill [hrecip [ha292_u [ha332_u hF]]]]]]]]
  iDestruct (subtleBlackBoxU8_fnSpecAt hbb_ok) with [#hctx] as #hbbCall
  wp_steps_dag
  nm_call_mul dqSelf .full haddrM hchkM hmul_ok hXt.toWide hrecip_t.toWide hctx
    bnd ⟨ab_slot_bnd hab388 (off := 292) (sz := 40),
      by simpa using ptr_off_bnd hself_bnd (off := 0) (sz := 40), ab_slot_bnd hab388 (off := 156) (sz := 40)⟩
    frame ha292_u hX hrecip => xAff hxAff_t hxAff_fp hxAff
  wp_steps_dag
  nm_call_mul dqSelf .full haddrM hchkM hmul_ok hYt.toWide hrecip_t.toWide hctx
    bnd ⟨ab_slot_bnd hab388 (off := 332) (sz := 40),
      ptr_off_bnd hself_bnd (off := 40) (sz := 40), ab_slot_bnd hab388 (off := 156) (sz := 40)⟩
    frame ha332_u hY hrecip => yAff hyAff_t hyAff_fp hyAff
  iMod (fe51_reclaim (allocaBase 0 + 156#64) recip) with [hrecip] as hu156
  iDestruct (Entails.of_eq (fe51U64_pair_hi (allocaBase 0) 292 .full xAff)) with [hxAff] as [hx0 [hx1 [hx2 [hx3 hx4]]]]
  iDestruct (Entails.of_eq (fe51U64_pair_hi (allocaBase 0) 332 .full yAff)) with [hyAff] as [hy0 [hy1 [hy2 [hy3 hy4]]]]
  wp_steps_dag
  rw [show allocaBase 0 + BitVec.ofNat 64 (332 + 8) = (allocaBase 0 + 332#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  wp_steps_dag
  rw [show allocaBase 0 + BitVec.ofNat 64 (316 + 8) = (allocaBase 0 + 316#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  wp_steps_dag
  rw [show allocaBase 0 + BitVec.ofNat 64 (292 + 8) = (allocaBase 0 + 292#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  wp_steps_dag; dsimp only [edwardsCompress_ir_1]; wp_jump
  iDestruct (fe51_join_off (allocaBase 0) 292 xAff) with [hx0 hx1 hx2 hx3 hx4] as hxAff
  iDestruct (fe51_join_off (allocaBase 0) 332 yAff) with [hy0 hy1 hy2 hy3 hy4] as hyAff
  iMod (fe51_reclaim (allocaBase 0 + 292#64) xAff) with [hxAff] as hu292
  iMod (fe51_reclaim (allocaBase 0 + 332#64) yAff) with [hyAff] as hu332
  wp_steps_dag; dsimp only [edwardsCompress_ir_2]; wp_jump
  rcases ed51Valid_affine_coords hV with ⟨hx_aff, hy_aff⟩
  have hxAff_eq : fe51ToFp xAff = P.x := by rw [hxAff_fp, hrecip_inv, hx_aff]
  have hyAff_eq : fe51ToFp yAff = P.y := by rw [hyAff_fp, hrecip_inv, hy_aff]
  have hneg_x := fe51_is_negative_bit hxAff_t.toWide
  dsimp only [fe51WeakReduce, fe51Quot] at hneg_x; rw [hxAff_eq] at hneg_x
  let rx := fe51WeakReduce xAff.l0 xAff.l1 xAff.l2 xAff.l3 xAff.l4
  let qx := fe51Quot rx; let ux0 := rx.l0 + qx
  let negBit : BitVec 64 := ((ux0.truncate 32 &&& 1#32).zeroExtend 64)
  have hneg : (negBit.truncate 8).zeroExtend 64 = if P.x % 2 == 1 then 1#64 else 0#64 := by
    dsimp only [negBit]; rw [bb_neg_bit_eq]; exact hneg_x
  let ry := fe51WeakReduce yAff.l0 yAff.l1 yAff.l2 yAff.l3 yAff.l4
  let qy := fe51Quot ry; let yu0 := ry.l0 + qy * 19#64
  let yu1 := ry.l1 + (yu0 >>> 51); let yu2 := ry.l2 + (yu1 >>> 51)
  have hfold_y : packLimbs51ToBytes32
      ⟨yu0 &&& mask51, yu1 &&& mask51, yu2 &&& mask51,
       (ry.l3 + (yu2 >>> 51)) &&& mask51,
       (ry.l4 + ((ry.l3 + (yu2 >>> 51)) >>> 51)) &&& mask51⟩ = natToLeBytes 32 P.y := by
    rw [← hyAff_eq]; exact fe51_pack_eq_natToLeBytes yAff hyAff_t.toWide
  have hargs : ∀ (l : List VDec.IR.Val), l =
      [.i64 yu0, .i64 (yu1 >>> 13), .i64 (yu1 >>> 29), .i64 (yu1 >>> 37),
       .i64 ry.l3, .i64 yu2, .i64 (Arm64.evalBitfield .W64 .UBFM 0#64 yu1 45 50), .i64 ry.l4,
       .i64 negBit, .i64 a0, .i64 (yu0 >>> 8), .i64 (yu1 >>> 21),
       .i64 (yu0 >>> 16), .i64 (yu0 >>> 24),
       .i64 (((Arm64.evalBitfield .W32 .BFM (((yu0 >>> 48).truncate 32).zeroExtend 64)
         ((yu1.truncate 32).zeroExtend 64) 29 28).truncate 32).zeroExtend 64),
       .i64 (yu1 >>> 5)] →
      (FnSpecAt onExit (pl.symAddr subtleBlackBoxU8Sym) subtleBlackBoxU8CallSpec ∗
       ptsToUninit a0 32 ∗ ptsToUninit (allocaBase 0) 156 ∗
       (ptsTo a1 dqSelf (fe51Bytes pt.X) ∗ ptsTo (a1 + 40#64) dqSelf (fe51Bytes pt.Y) ∗
        ptsToUninit (allocaBase 0 + 156#64) 40 ∗ ptsToUninit (allocaBase 0 + 292#64) 40 ∗
        ptsToUninit (allocaBase 0 + 332#64) 40 ∗ F)) ⊢
      VDec.V2.wpBlock onExit (compressCfg pl) edwardsCompressIR allocaBase post 3 l tailPost := by
    intro l hl; rw [hl]
    refine edwards_compress_from3 _ a0 yu0 yu1 yu2 ry.l3 ry.l4 negBit P allocaBase post tailPost
      hon hneg hfold_y ?_
    iStart as [hOut [hsp156 [hX [hY [hu156 [hu292 [hu332 hF]]]]]]]
    iApply (hpost (encodeEd P) rfl); iFrame
  iApply (hargs _ ?_)
  · iSplitL []; · iExact hbbCall
    iFrame
  · dsimp only [negBit, ux0, qx, rx, yu2, yu1, yu0, qy, ry, fe51Quot, fe51WeakReduce]; subst_vars
    simp only [lit_mask51, zext64_19, Nat.reduceMod, zext64_trunc32_19, umaddl_ushr51_19]

theorem edwards_compress_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom pl)
    (hven : ∀ off ∈ edwardsCompressCallOffsets,
      pl.veneerAt
        rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id
        off = none)
    (hpow22501_ok : ∀ dst src dqIn fe,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dqIn fe))
    (hpow2k_ok : ∀ dst src dqIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dqIn fe k))
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hbb_ok : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint8compressAtom.id)
      ctx (edwardsCompressSpec outPtr selfPtr dqSelf pt P) := by
  have hvenL : ctx ⊢ AtomVeneersLoaded compressAtom pl :=
    atomVeneersLoaded_of_offsets edwardsCompressCallOffsets (by decide) hven
  have hv2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr compressAtom.id)
      (edwardsCompressCallSpec outPtr selfPtr dqSelf pt P) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      compressAtom edwardsCompressMachCFG edwardsCompressHints edwardsCompressIR
      (edwardsCompressCallSpec outPtr selfPtr dqSelf pt P) 1040 hcode hvenL edwardsCompress_decompiled ?_
      (hstack := by dsimp only [edwardsCompressCallSpec, CallSpec.sret1, CallSig.sret, edwardsCompressHints])
      (hnonnull := by decide) (hchkShape := by dsimp only [edwardsCompressCallSpec, CallSpec.sret1]; decide)
    dsimp only [edwardsCompressCallSpec]
    v2_start as [#hctx [[%hp [hout hself]] halloca]]
    rcases hp with ⟨rfl, rfl, hV, _hout_bnd, hself_bnd⟩
    rcases hV.1 with ⟨_hXt, _hYt, hZt, _hTt⟩
    have hab388 : (allocaBase 0).toNat + 388 ≤ Arm64.USER_VA_LIMIT := (hab 0 388 rfl).2
    have hchkP : (compressCfg pl).checkCall (some 1) 3 0 (CallSig.sret 2 96 .sysv) false ((compressCfg pl).symSimdSig 1).1 0 = true := rfl
    have hchkM : (compressCfg pl).checkCall (some 2) 3 0 (CallSig.sret 2 224 .sysv) false ((compressCfg pl).symSimdSig 2).1 0 = true := rfl
    have hchk22 : (compressCfg pl).checkCall (some 3) 2 0 (CallSig.c 2 0 1040 .sysv) false ((compressCfg pl).symSimdSig 3).1 0 = true := rfl
    have haddrP : (compressCfg pl).symAddr 1 = pl.symAddr fe51Pow2kSym := rfl
    have haddrM : (compressCfg pl).symAddr 2 = pl.symAddr fe51MulSym := rfl
    have haddr22 : (compressCfg pl).symAddr 3 = pl.atomAddr pow22501Atom.id := by
      simp [compressCfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs,
        AtomSep.ObjLink.LinkPlacement.targetBase, edwardsCompressMachCFG]; rfl
    iDestruct (Entails.of_eq (ed51Bytes_split_fields a1 dqSelf pt)) with [hself] as [hX [hY [hZ hT]]]
    iDestruct (compress_alloca_top (allocaBase 0)) with [halloca] as
      [hSpill [ha156 [ha196 [ha228 [ha236 [ha244 [ha276 [ha284 [ha292 ha372]]]]]]]]]
    wp_steps_dag
    nm_call_22501 dqSelf haddr22 hchk22 hpow22501_ok hZt.toWide hctx
      bnd ⟨ab_slot_bnd hab388 (off := 292) (sz := 80), ptr_off_bnd hself_bnd (off := 80) (sz := 40)⟩
      frame ha292 hZ => t19 t3 ht19_t ht3_t ht19_fp ht3_fp ht19 ht3
    iDestruct (Entails.of_eq (fe51Q_pair_eq (allocaBase 0) 292 .full t19)) with [ht19] as [ht19_0 [ht19_16 ht19_32]]
    have ht3_sp : ptsTo ((allocaBase 0 + 292#64) + 40#64) .full (fe51Bytes t3) =
        (ptsTo (allocaBase 0 + 332#64) .full (Arm64.leBytes128 (t3.l1 ++ t3.l0)) ∗
         ptsTo (allocaBase 0 + 348#64) .full (Arm64.leBytes128 (t3.l3 ++ t3.l2)) ∗
         ptsTo (allocaBase 0 + 364#64) .full (Arm64.leBytes64 t3.l4)) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using fe51Q_off_eq (allocaBase 0) 332 .full t3
    iDestruct (Entails.of_eq ht3_sp) with [ht3] as [ht3_0 [ht3_16 ht3_32]]
    wp_steps_dag; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128] at *
    iDestruct (fe51Q_re_off (allocaBase 0) 292 .full t19) with [ht19_0 ht19_16 ht19_32] as ht19_292
    iDestruct (fe51Q_re_off (allocaBase 0) 332 .full t3) with [ht3_0 ht3_16 ht3_32] as ht3_332
    v2_name_ptsTo (allocaBase 0 + 196#64) as ha196_0; v2_name_ptsTo (allocaBase 0 + 212#64) as ha196_1
    v2_name_ptsTo (allocaBase 0 + 244#64) as ha244_0; v2_name_ptsTo (allocaBase 0 + 260#64) as ha244_1
    iDestruct (fe51Q_re_off (allocaBase 0) 196 .full t19) with [ha196_0 ha196_1 ha228] as ht19_196
    iDestruct (fe51Q_re_off (allocaBase 0) 244 .full t3) with [ha244_0 ha244_1 ha276] as ht3_244
    iMod (fe51_reclaim (allocaBase 0 + 292#64) t19) with [ht19_292] as ha292_u
    nm_call_pow2k .full 5 haddrP hchkP hpow2k_ok ht19_t.toWide hctx
      bnd ⟨rfl, ab_slot_bnd hab388 (off := 292) (sz := 40), ab_slot_bnd hab388 (off := 196) (sz := 40)⟩
      frame ha292_u ht19_196 => t24 ht24_t ht24_fp ht24
    wp_steps_dag
    nm_call_mul .full .full haddrM hchkM hmul_ok ht24_t.toWide ht3_t.toWide hctx
      bnd ⟨ab_slot_bnd hab388 (off := 156) (sz := 40), ab_slot_bnd hab388 (off := 292) (sz := 40),
        ab_slot_bnd hab388 (off := 244) (sz := 40)⟩
      frame ha156 ht24 ht3_244 => recip hrecip_t hrecip_fp hrecip
    iMod (fe51_reclaim (allocaBase 0 + 292#64) t24) with [ht24] as ha292_u
    iMod (fe51_reclaim (allocaBase 0 + 332#64) t3) with [ht3_332] as ha332_u
    iMod (fe51_reclaim (allocaBase 0 + 196#64) t19) with [ht19_196] as hu196
    iMod (fe51_reclaim (allocaBase 0 + 244#64) t3) with [ht3_244] as hu244
    dsimp only [edwardsCompress_ir_0]; wp_jump
    have hrecip_inv : fe51ToFp recip = fpInv (fe51ToFp pt.Z) :=
      inv_chain_eq (fe51ToFp pt.Z) _ _ _ _ ht19_fp ht3_fp ht24_fp hrecip_fp
    iApply (edwards_compress_from1
      (ptsTo (a1 + 80#64) dqSelf (fe51Bytes pt.Z) ∗ ptsTo (a1 + 120#64) dqSelf (fe51Bytes pt.T) ∗
       ptsToUninit (allocaBase 0 + 196#64) 40 ∗ ptsToUninit (allocaBase 0 + 236#64) 8 ∗
       ptsToUninit (allocaBase 0 + 244#64) 40 ∗ ptsToUninit (allocaBase 0 + 284#64) 8 ∗
       ptsToUninit (allocaBase 0 + 372#64) 16)
      a0 a1 dqSelf pt P recip allocaBase hmul_ok hbb_ok
      hV hself_bnd hab388 hrecip_t hrecip_inv _ _ fun bs hbs => by
      rw [hbs]
      iStart as [hOut [hX [hY [hsp156 [hu156 [hu292 [hu332 [hZ [hT [hu196 [ha236 [hu244 [ha284 ha372]]]]]]]]]]]]]
      iDestruct (Entails.of_eq (ed51Bytes_split_fields a1 dqSelf pt).symm) with [hX hY hZ hT] as hSelfOut
      iDestruct (compress_alloca_rejoin_top (allocaBase 0)) with
        [hsp156 hu156 hu196 ha236 hu244 ha284 hu292 hu332 ha372] as hallocaDone
      iSplitR [hallocaDone]; · iFrame
      iSplitL [hallocaDone]; · iExact hallocaDone
      iPureIntro)
    iSplitL []; · iExact hctx
    iFrame
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [edwardsCompressSpec, edwardsCompressCallSpec, CallSpec.sret1]
  rw [sret1_readArgs]; exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDecompNegMont
