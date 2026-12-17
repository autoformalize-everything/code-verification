/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq -- proof-setup: allow-public-import
import GeneratedLean.VDec.ProjNielsSelectDecomp
import GeneratedLean.VDec.AffineNielsSelectDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `LookupTable::{Affine,Projective}NielsPoint::select` (`EdwardsTablesSelect`)

Proves `affine_lookup_select_atom_ok` and `proj_lookup_select_atom_ok` (`0-sorry`) via `VDec`
(`AffineNielsSelectDecomp` and `ProjNielsSelectDecomp`) for constant-time signed radix-16 lookup
over 8 `AffineNiels51` / `ProjNiels51` table entries in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edOnCurve edSmul)
open VDec.IR (CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  CalleeAbiEnv calleeEnvOfList abiCallSpec
  calleeAbiEnv_3 calleeEntryOk_abi calleeEntryOk_data
  liftFnAtom_abi_sound_withMaxCalleeStack irFnOk_abi3
)
open LibsignalBinary.Generated.Crypto (
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  cst16_off1b0Atom cst16_off1c0Atom cst16_off1d0Atom cst16_off1e0Atom
)
open GeneratedLean.VDec.AffineNielsSelectDecomp (
  affineNielsSelectMachCFG affineNielsSelectHints affineNielsSelectIR
  affineNielsSelect_decompiled affineNielsSelect_all64
)
open GeneratedLean.VDec.ProjNielsSelectDecomp (
  projNielsSelectMachCFG projNielsSelectHints projNielsSelectIR
  projNielsSelect_decompiled projNielsSelect_all64
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51Zero fe51One fe51Sub fe51WeakReduce
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok umaddl_ushr51_19)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  AffineNiels51 affineNiels51Bytes AffineNiels51Valid length_affineNiels51Bytes
  ProjNiels51 projNiels51Bytes ProjNiels51Valid length_projNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  edSignedSmul affineNielsTableBytes fe51AffineNielsZero AffineNielsTable8 affineLookupSelectSpec
  projNielsTableBytes fe51ProjNielsZero ProjNielsTable8 projLookupSelectSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath (
  affineNielsNeg projNielsNeg selectStep select8
  selectAffine8_valid selectProj8_valid
  selectOutAffine selectOutAffine_valid selectOutProj selectOutProj_valid
  w22OfByte w23OfByte w24OfByte evalBitfield_sxtb_byte evalBitfield_sbfx7_byte
  cst16_off1b0_eq cst16_off1c0_eq cst16_off1d0_eq cst16_off1e0_eq leBytes128_append64
  bv128_lo64 bv128_zext64 bv128_and_pair bv128_xor_pair
  bv64_xor_cancel_left bv64_xor_cancel_right
  zipSimdLanes_sub_2d zipSimdLanes_usra51_2d dup_2d_const
  ptsTo_affineNiels51Bytes_3 ptsTo_affineNiels51Bytes_select ptsToUninit_120_select
  ptsTo_projNiels51Bytes_4 ptsTo_projNiels51Bytes_select ptsToUninit_160_select
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (fe51Bytes_ptsToU128_eq)

@[expose] def affineSelectCallOffsets : List Nat := [0x74, 0x138]
@[expose] def projSelectCallOffsets : List Nat := [0x80, 0x16c]

/-! ## 1. Shared Rodata, Bitfield, AdvSIMD, Memory, & Loop Helpers -/

private abbrev affSelAtom :=
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
private abbrev projSelAtom :=
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom

private def selCallees (pl : LinkPlacement) (cfg : VDec.Lift.FnMachCFG) : CalleeEnv :=
  calleeEnvOfList pl cfg.symSigs
    [fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec, fun _ => False, fun _ => False]

private theorem roData_cst16_ent (atom : ObjDataAtom) (pl : LinkPlacement)
    (v : BitVec 128) (hbytes : atom.bytes = Arm64.leBytes128 v)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢ ptsToU128 (pl.atomAddr atom.id) .discarded v := by
  have h1 := AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) (hnorel := hrel) (hlen := hlen)
  rwa [hbytes] at h1

private theorem sbfm32_0_7_tr (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    (Arm64.evalBitfield .W32 .SBFM 0#64 ((x.truncate 32).zeroExtend 64) 0 7).truncate 32 =
      (w22OfByte d).truncate 32 := by
  rw [evalBitfield_sxtb_byte 0#64 _ d (by rw [← hx]; bv_bits)]

private theorem sbfm32_7_7_tr (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    (Arm64.evalBitfield .W32 .SBFM 0#64 ((x.truncate 32).zeroExtend 64) 7 7).truncate 32 =
      (w23OfByte d).truncate 32 := by
  rw [evalBitfield_sbfx7_byte 0#64 _ d (by rw [← hx]; bv_bits)]

private theorem zext64_trunc32_w22 (d : BitVec 8) : ((w22OfByte d).truncate 32).zeroExtend 64 = w22OfByte d := by
  revert d; decide
private theorem zext64_trunc32_w23 (d : BitVec 8) : ((w23OfByte d).truncate 32).zeroExtend 64 = w23OfByte d := by
  revert d; decide
private theorem w24_ir_eq (d : BitVec 8) :
    ((w23OfByte d).truncate 32 + (w22OfByte d).truncate 32).zeroExtend 64 = w24OfByte d := by
  revert d; decide

private theorem condHolds_NE_subPState32 (a b : BitVec 32) :
    Arm64.ConditionHolds .NE (AtomSep.subPState a b) = (a != b) := by
  by_cases h : a = b
  · subst h; simp [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry,
      show BitVec.truncate 32 ((1#33 : BitVec 33) + (BitVec.zeroExtend 33 (~~~a) + BitVec.zeroExtend 33 a)) = 0#32 by bv_omega]
  · have htr : BitVec.truncate 32 ((1#33 : BitVec 33) + (BitVec.zeroExtend 33 (~~~b) + BitVec.zeroExtend 33 a)) ≠ 0#32 := by bv_omega
    simp [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, bne, beq_false_of_ne htr, beq_false_of_ne h]

private theorem loop_csinc_eq (d : BitVec 8) (k : Fin 9) (hk : 1 ≤ k.val) :
    (((if Arm64.ConditionHolds .NE
          (AtomSep.subPState (((w24OfByte d).truncate 32 ^^^ (BitVec.ofNat 64 k.val).truncate 32) &&& 0xffff#32)
            ((((w23OfByte d).truncate 32).truncate 16).zeroExtend 32))
        then 0#32 else 0#32 + 1#32).zeroExtend 64).truncate 8).zeroExtend 64 =
      if (d.toInt.natAbs == k.val) then 1#64 else 0#64 := by
  rw [condHolds_NE_subPState32]; revert d k hk; decide

private theorem sign_lsr_eq (d : BitVec 8) :
    (((((w22OfByte d).truncate 32 >>> 7) &&& 1#32).zeroExtend 64).truncate 8).zeroExtend 64 =
      if d.toInt < 0 then 1#64 else 0#64 := by revert d; decide

private theorem loop_cond_eq (k : Fin 9) (hk : 1 ≤ k.val) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 (k.val + 1)) 9#64) = decide (k.val < 8) := by
  revert k hk; decide

private theorem simd_dup_cond_f : ((!false && (1#4 == 7#4 || 1#4 == 5#4)) = false) := rfl
private theorem simd_dup_cond_t : ((!false && (1#4 == 1#4 || 1#4 == 3#4)) = true) := rfl
private theorem simd_umov_cond_t : ((!false && (7#4 == 7#4 || 7#4 == 5#4)) = true) := rfl

private theorem vdec_dup2d (x : BitVec 64) :
    VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 (x.zeroExtend 128) 0#128 = x ++ x := by
  unfold VDec.IR.evalSimdInsDupVecVal VDec.IR.simdInsDupEsize
  change Arm64.mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& 0xffffffffffffffff#128) = x ++ x
  exact dup_2d_const x

private theorem vdec_umov_d1 (hi lo : BitVec 64) :
    VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) = hi := by
  have hev : VDec.IR.evalSimdInsDupGprVal 24#5 7#4 (hi ++ lo) =
      (((hi ++ lo : BitVec 128) >>> 64) &&& 0xffffffffffffffff#128).truncate 64 := by
    simp [VDec.IR.evalSimdInsDupGprVal, VDec.IR.simdInsDupEsize, VDec.IR.simdInsDupDstIdx, Arm64.getSimdLane]
  rw [hev]; bv_bits

private theorem ite_and_ff (b : Bool) :
    ((if b then 1#64 else 0#64) &&& 0xff#64 : BitVec 64) = if b then 1#64 else 0#64 := by cases b <;> rfl

private theorem vdec_bit_cond (b : Bool) (vn vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 2#2 3#5 vn
      ((0#64 - if b then 1#64 else 0#64) ++ (0#64 - if b then 1#64 else 0#64)) vd =
      if b then vn else vd := by
  cases b
  · change vd ^^^ ((vd ^^^ vn) &&& 0#128) = vd; bv_bits
  · change vd ^^^ ((vd ^^^ vn) &&& (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64)) = vn; bv_bits

private theorem mask_sel64_lr (b : Bool) (a n : BitVec 64) :
    (n &&& (0#64 - if b then 1#64 else 0#64)) ||| (a &&& ((if b then 1#64 else 0#64) - 1#64)) =
      if b then n else a := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show (0#64 - 0#64 : BitVec 64) = 0#64 from rfl,
      show (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 from rfl]; bv_bits
  · rw [show (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 from rfl,
      show (1#64 - 1#64 : BitVec 64) = 0#64 from rfl]; bv_bits

private theorem vdec_bsl_zero (vn vm : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 vn vm 0#128 = vm := by
  change ((vn ^^^ vm) &&& 0#128) ^^^ vm = vm; bv_bits
private theorem vdec_bsl_ones (vn vm : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 vn vm (BitVec.allOnes 64 ++ BitVec.allOnes 64) = vn := by
  change ((vn ^^^ vm) &&& (BitVec.allOnes 64 ++ BitVec.allOnes 64)) ^^^ vm = vn; bv_bits
private theorem vdec_bif_zero (vn vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 vn 0#128 vd = vn := by
  change vd ^^^ ((vd ^^^ vn) &&& ~~~0#128) = vn; bv_bits
private theorem vdec_bif_ones (vn vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 vn (BitVec.allOnes 64 ++ BitVec.allOnes 64) vd = vd := by
  change vd ^^^ ((vd ^^^ vn) &&& ~~~(BitVec.allOnes 64 ++ BitVec.allOnes 64)) = vd; bv_bits
private theorem vdec_eor (a b c : BitVec 128) : VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 a b c = a ^^^ b := rfl
private theorem vdec_and (a b c : BitVec 128) : VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 a b c = a &&& b := rfl
private theorem vdec_orr (a b c : BitVec 128) : VDec.IR.evalSimdThreeSameVal true false 2#2 3#5 a b c = a ||| b := rfl
private theorem vdec_sub2d (x1 x0 y1 y0 : BitVec 64) (c : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 16#5 (x1 ++ x0) (y1 ++ y0) c = (x1 - y1) ++ (x0 - y0) :=
  zipSimdLanes_sub_2d x1 x0 y1 y0
private theorem vdec_ext8 (b1 b0 a1 a0 : BitVec 64) :
    VDec.IR.evalSimdExtVal true 8#4 (a1 ++ a0) (b1 ++ b0) = b0 ++ a1 := by
  simp only [VDec.IR.evalSimdExtVal, ↓reduceIte, show (8#4 : BitVec 4).toNat * 8 = 64 from rfl]; bv_bits
private theorem vdec_ext8_zero : VDec.IR.evalSimdExtVal true 8#4 0#128 0#128 = 0#128 := by
  simpa [show (0#64 ++ 0#64 : BitVec 128) = 0#128 from rfl] using vdec_ext8 0#64 0#64 0#64 0#64
private theorem hbias_lo_eq :
    ((0xfffffffffffffed0#64 &&& 0xffffffffffff#64) ||| 0x7000000000000#64) = 2251799813684944#64 := by decide
private theorem sub_bias0_m51 (x : BitVec 64) : (2251799813684944#64 - x) &&& mask51 = (bias16_0 - x) &&& mask51 := by
  apply BitVec.eq_of_toNat_eq
  have hb : bias16_0 - x = (2251799813684944#64 - x) + 33776997205278720#64 := by
    rw [show bias16_0 = 2251799813684944#64 + 33776997205278720#64 from rfl]; bv_omega
  rw [hb, BitVec.toNat_and, BitVec.toNat_and, show mask51.toNat = 2 ^ 51 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add,
      show (33776997205278720#64 : BitVec 64).toNat = 2 ^ 51 * 15 from rfl,
      show (2 : Nat) ^ 64 = 2 ^ 51 * 2 ^ 13 from rfl, Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left]

private theorem vdec_usra51 (a1 a0 b1 b0 : BitVec 64) :
    VDec.IR.evalSimdImmShiftVal true true 9#4 5#3 2#5 (a1 ++ a0) (b1 ++ b0) =
      (b1 + (a1 >>> 51)) ++ (b0 + (a0 >>> 51)) :=
  zipSimdLanes_usra51_2d a1 a0 b1 b0

private theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (q0 q1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 q0 ++ Arm64.leBytes128 q1) =
      (ptsToU128 ptr dq q0 ∗ ptsToU128 (ptr + 16#64) dq q1) := by
  dsimp only [ptsToU128]; rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes128]

private theorem pair128_off (base off : BitVec 64) (q0 q1 : BitVec 128) :
    (ptsToU128 (base + off) .full q0 ∗ ptsToU128 (base + (off + 16#64)) .full q1) =
      ptsTo (base + off) .full (Arm64.leBytes128 q0 ++ Arm64.leBytes128 q1) := by
  simpa [BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_pair128_eq (base + off) .full q0 q1).symm

private theorem ptsTo_pair64_eq (ptr : BitVec 64) (dq : Dfrac) (w0 w1 : BitVec 64) :
    ptsTo ptr dq (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) =
      (ptsToU64 ptr dq w0 ∗ ptsToU64 (ptr + 8#64) dq w1) := by
  dsimp only [ptsToU64]; rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes64]

private theorem take16_le128 (a b : BitVec 128) :
    (Arm64.leBytes128 a ++ Arm64.leBytes128 b).take 16 = Arm64.leBytes128 a :=
  List.take_left' (by simp [Arm64.leBytes128, Arm64.leBytes64])
private theorem drop16_le128 (a b : BitVec 128) :
    (Arm64.leBytes128 a ++ Arm64.leBytes128 b).drop 16 = Arm64.leBytes128 b :=
  List.drop_left' (by simp [Arm64.leBytes128, Arm64.leBytes64])

private theorem fe51_split_pair_4 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes128 (fe.l1 ++ fe.l0) ++ Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
       ptsToU64 (p + 32#64) dq fe.l4) := by
  rw [fe51Bytes_ptsToU128_eq, ← AtomSep.sepConj_assoc, ← ptsTo_pair128_eq]

private theorem fe51_split_0_pair (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU64 p dq fe.l0 ∗
       ptsTo (p + 8#64) dq (Arm64.leBytes128 (fe.l2 ++ fe.l1) ++ Arm64.leBytes128 (fe.l4 ++ fe.l3))) := by
  have h : fe51Bytes fe = Arm64.leBytes64 fe.l0 ++
      (Arm64.leBytes128 (fe.l2 ++ fe.l1) ++ Arm64.leBytes128 (fe.l4 ++ fe.l3)) := by
    simp [fe51Bytes, List.append_assoc]
  rw [h, AtomSep.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64]), AtomSep.length_leBytes64]; rfl

private theorem bupd_u128_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  (AtomSep.length_leBytes128 v) ▸ ptsTo_uninit_of_full p (Arm64.leBytes128 v)

local macro "sel_b1_simp" k:ident "," hk:ident : tactic => `(tactic| (
  have hk_add : BitVec.ofNat 64 ($k).val + 1#64 = BitVec.ofNat 64 (($k).val + 1) := by
    apply BitVec.eq_of_toNat_eq; have := ($k).isLt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp +zetaDelta only [simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some, Option.getD_none,
    vdec_dup2d, ite_and_ff, vdec_bit_cond, mask_sel64_lr,
    take16_le128, drop16_le128, AtomSep.Pure.word128OfBytesLE_leBytes128,
    hk_add, loop_cond_eq $k $hk, BitVec.add_assoc, BitVec.reduceAdd]))

local macro "sel_b2_finish" d:ident "," hr0:ident : tactic => `(tactic| (
  simp +zetaDelta only [simd_dup_cond_f, simd_dup_cond_t, simd_umov_cond_t, Bool.false_eq_true, ↓reduceIte,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some, Option.getD_none,
    take16_le128, drop16_le128, AtomSep.Pure.word128OfBytesLE_leBytes128, vdec_dup2d, vdec_umov_d1,
    vdec_sub2d, vdec_ext8, vdec_eor, vdec_and, vdec_orr, BitVec.or_self, bv128_lo64]
  simp only [bv128_zext64, vdec_ext8]
  have hm51 : (0x7ffffffffffff#64 : BitVec 64) = mask51 := rfl
  have h19 : (19#32 : BitVec 32).zeroExtend 64 = 19#64 := rfl
  have hall64 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  by_cases hneg : ($d).toInt < 0 <;>
    (simp only [hneg, ↓reduceIte] at $hr0:ident; subst $hr0
     simp only [BitVec.ofNat_eq_ofNat, hneg, ↓reduceIte,
       selectOutAffine, affineNielsNeg, ptsTo_affineNiels51Bytes_select,
       selectOutProj, projNielsNeg, ptsTo_projNiels51Bytes_select,
       ptsTo_pair128_eq, ptsTo_pair64_eq, ptsToU128, ptsToU64,
       BitVec.add_assoc, BitVec.reduceAdd, fe51Sub, fe51Zero, fe51WeakReduce, vdec_usra51,
       vdec_ext8, vdec_ext8_zero, vdec_bif_ones, vdec_bif_zero, vdec_bsl_ones, vdec_bsl_zero,
       bv128_lo64, hbias_lo_eq, hm51, sub_bias0_m51, h19, umaddl_ushr51_19, Nat.reduceMod,
       show (1#64 &&& 0xff#64 : BitVec 64) = 1#64 from rfl,
       show (0#64 &&& 0xff#64 : BitVec 64) = 0#64 from rfl,
       show (0#64 - 0#64 : BitVec 64) = 0#64 from rfl,
       show (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 from rfl,
       show (1#64 - 1#64 : BitVec 64) = 0#64 from rfl,
       show (0#64 ++ 0#64 : BitVec 128) = 0#128 from rfl,
       show (0#(64 + 64) : BitVec 128) = 0#128 from rfl,
       bv128_and_pair, bv128_xor_pair, hall64, BitVec.and_zero, BitVec.and_allOnes,
       BitVec.or_zero, BitVec.zero_or, BitVec.zero_add, BitVec.zero_xor,
       bv64_xor_cancel_left, bv64_xor_cancel_right]
     sep_cancel)))

private theorem select_loop_rec {α : Type} {fn : VDec.IR.IRFn} {callees : CalleeEnv}
    {ab : VDec.IR.AllocaId → BitVec 64} {Q Qtail : List VDec.IR.Val → SepProp}
    {d : BitVec 8} {stride : Nat} {dq : Dfrac} {elemBytes : α → List (BitVec 8)}
    {stateOf : Nat → α → BitVec 64 → List VDec.IR.Val}
    {slotsPre slotsExit : α → SepProp} {exitArgs : α → List VDec.IR.Val}
    (hsz : ∀ x : α, (elemBytes x).length = stride)
    (hstep : ∀ (k : Fin 9) (_ : 1 ≤ k.val) (acc nk : α) (ep : BitVec 64) (R : SepProp),
      (let acc' := selectStep d k.val acc nk
       if k.val < 8 then
         IRReaches fn callees ab Q 1 (stateOf (k.val + 1) acc' (ep + BitVec.ofNat 64 stride))
           (slotsPre acc' ∗ ptsTo ep dq (elemBytes nk) ∗ R) Qtail
       else
         IRReaches fn callees ab Q 2 (exitArgs acc')
           (slotsExit acc' ∗ ptsTo ep dq (elemBytes nk) ∗ R) Qtail) →
      IRReaches fn callees ab Q 1 (stateOf k.val acc ep)
        (slotsPre acc ∗ ptsTo ep dq (elemBytes nk) ∗ R) Qtail) :
    ∀ (rem : List α) (k : Nat), 1 ≤ k → k ≤ 8 → k + rem.length = 9 →
      ∀ (acc : α) (ep : BitVec 64) (R : SepProp), rem.length * stride ≤ 2 ^ 64 →
      let res := (rem.foldl (fun (p : Nat × α) x => (p.1 + 1, selectStep d p.1 p.2 x)) (k, acc)).2
      IRReaches fn callees ab Q 2 (exitArgs res)
        (slotsExit res ∗ ptsTo ep dq (rem.flatMap elemBytes) ∗ R) Qtail →
      IRReaches fn callees ab Q 1 (stateOf k acc ep)
        (slotsPre acc ∗ ptsTo ep dq (rem.flatMap elemBytes) ∗ R) Qtail := by
  intro rem
  induction rem with
  | nil => intro k _ hk8 hk9; simp at hk9; omega
  | cons nk rest ih =>
    intro k hk1 hk8 hk9 acc ep R hbnd res hexit
    have hlen_rest : (rest.flatMap elemBytes).length = rest.length * stride := by
      clear ih hstep hexit hk1 hk8 hk9 hbnd res
      induction rest with | nil => simp | cons y ys ihy => simp [List.flatMap_cons, hsz, ihy, Nat.succ_mul]; omega
    have hcons : ptsTo ep dq ((nk :: rest).flatMap elemBytes) =
        (ptsTo ep dq (elemBytes nk) ∗ ptsTo (ep + BitVec.ofNat 64 stride) dq (rest.flatMap elemBytes)) := by
      change ptsTo ep dq (elemBytes nk ++ rest.flatMap elemBytes) = _
      rw [AtomSep.ptsTo_append (by rw [hsz, hlen_rest]; simp [Nat.succ_mul] at hbnd; omega), hsz]
    rw [hcons] at hexit ⊢
    refine IRReaches.conseq (by sep_cancel)
      (hstep ⟨k, by omega⟩ hk1 acc nk ep (ptsTo (ep + BitVec.ofNat 64 stride) dq (rest.flatMap elemBytes) ∗ R) ?_)
    dsimp only
    cases rest with
    | nil =>
      have hkeq : k = 8 := by simp at hk9; omega
      subst hkeq; simp only [Nat.lt_irrefl, ↓reduceIte]
      exact IRReaches.conseq (by sep_cancel) hexit
    | cons nk' rest' =>
      have hklt : k < 8 := by simp at hk9; omega
      simp only [hklt, ↓reduceIte]
      exact IRReaches.conseq (by sep_cancel)
        (ih (k + 1) (by omega) (by omega) (by simp at hk9 ⊢; omega) (selectStep d k acc nk)
          (ep + BitVec.ofNat 64 stride) (ptsTo ep dq (elemBytes nk) ∗ R)
          (by simp [Nat.succ_mul] at hbnd ⊢; omega) (IRReaches.conseq (by sep_cancel) hexit))

private theorem select_atom_ok_bridge {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxBB : SepProp} [SepPersistent ctxBB] {entryBin : VDec.Lift.FnBlockInHint}
    (atom : AtomSep.ObjLink.CodeAtom) (cfg : VDec.Lift.FnMachCFG) (hints : VDec.Lift.FnHints)
    (ir : VDec.IR.IRFn) (c0 c1 : ObjDataAtom) (offs : List Nat) (spec : AbiSpec)
    (hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctxBB subtleBlackBoxU8Spec)
    (hrel : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ offs)
    (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hdec : VDec.Lift.checkFnDecompiled atom cfg hints ir = true) (hall64 : hints.allBlockIn64 = true)
    (hentry : hints.blockIns[cfg.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = VDec.Lift.abiEntryLocs 3)
    (hrets : hints.retRegs = VDec.Lift.abiRetRegs 0)
    (hstack : (AbiSpec.withPersCtx (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl) spec).stackNeed =
      hints.layout.frameSize + 16)
    (honly : VDec.Lift.OnlyArgsRets 3 0 (AbiSpec.withPersCtx (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl) spec))
    (hsym0 : cfg.symSigs[0]? = some (.sym subtleBlackBoxU8Sym false, 1, 1))
    (hsret : cfg.sretSyms = []) (hsimd : cfg.symSimdSigs = [])
    (hbody : VDec.IR.IRFnOk ir (selCallees pl cfg)
      (abiCallSpec 3 0 (AbiSpec.withPersCtx (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl) spec))) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl ∗ (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl ∗ ctxBB)) spec := by
  refine AbiCallOk.mono_ctx (by sep_cancel :
      (CodeAtomLoaded atom pl ∗ (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl ∗ ctxBB)) ⊢
      ((CodeAtomLoaded atom pl ∗ ctxBB) ∗ (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl)))
    (AbiCallOk.absorb_pers_ctx ?_)
  have hBB' : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) (CodeAtomLoaded atom pl ∗ ctxBB) subtleBlackBoxU8Spec :=
    AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right _ _) hBB
  have hcallees : CalleeAbiEnv onExit atom pl (CodeAtomLoaded atom pl ∗ ctxBB) 16
      cfg.symSigs (selCallees pl cfg) cfg.sretSyms .sysv cfg.symSimdSigs := by
    rw [hsret, hsimd]
    exact calleeAbiEnv_3
      (calleeEntryOk_abi hsym0 (fun r hr hk _ => hven r.offset (hrel r hr hk))
        (by rintro _ rfl; exact ⟨_, rfl, {}, by dsimp [subtleBlackBoxU8Spec]; decide, hBB'⟩))
      calleeEntryOk_data calleeEntryOk_data
  exact liftFnAtom_abi_sound_withMaxCalleeStack atom cfg hints ir (selCallees pl cfg)
    (AbiSpec.withPersCtx (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl) spec) 3 0 16
    (AtomSep.sepConj_elim_left _ _) hdec hall64 hentry hlocs hrets hstack honly hcallees hbody

/-! ## 2. `LookupTable<AffineNielsPoint>::select` -/

private def affAccSlots (base : BitVec 64) (acc : AffineNiels51) : SepProp :=
  ptsToU128 base .full (acc.xy2d.l3 ++ acc.xy2d.l2) ∗
  ptsToUninit (base + 16#64) 16 ∗
  ptsToU128 (base + 32#64) .full (acc.y_plus_x.l1 ++ acc.y_plus_x.l0) ∗
  ptsToU128 (base + 48#64) .full (acc.y_minus_x.l1 ++ acc.y_minus_x.l0) ∗
  ptsToU128 (base + 64#64) .full (acc.y_plus_x.l3 ++ acc.y_plus_x.l2) ∗
  ptsToU128 (base + 80#64) .full (acc.y_minus_x.l3 ++ acc.y_minus_x.l2) ∗
  ptsToU128 (base + 96#64) .full (acc.xy2d.l4 ++ acc.xy2d.l3) ∗
  ptsToU128 (base + 112#64) .full (acc.xy2d.l2 ++ acc.xy2d.l1)

private theorem affine_b1_step {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (outPtr entryPtr : BitVec 64) (dqTab : Dfrac)
    (d : BitVec 8) (k : Fin 9) (hk : 1 ≤ k.val) (acc nk : AffineNiels51)
    (R : SepProp) (Q Qtail : List VDec.IR.Val → SepProp)
    (hnext :
      let acc' := selectStep d k.val acc nk
      if k.val < 8 then
        IRReaches affineNielsSelectIR (selCallees pl affineNielsSelectMachCFG) ab Q 1
          [.i64 (w24OfByte d), .i64 (BitVec.ofNat 64 (k.val + 1)),
           .v128 (acc'.xy2d.l1 ++ acc'.xy2d.l0), .i64 (w23OfByte d),
           .i64 (entryPtr + 120#64 + 88#64), .i64 acc'.y_plus_x.l4,
           .i64 acc'.y_minus_x.l4, .i64 (w22OfByte d), .i64 outPtr]
          (affAccSlots (ab 0) acc' ∗ ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ R) Qtail
      else
        IRReaches affineNielsSelectIR (selCallees pl affineNielsSelectMachCFG) ab Q 2
          [.i64 (w22OfByte d), .v128 (acc'.xy2d.l1 ++ acc'.xy2d.l0),
           .i64 acc'.y_plus_x.l4, .i64 acc'.y_minus_x.l4, .i64 outPtr]
          (affAccSlots (ab 0) acc' ∗ ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ R) Qtail) :
    IRReaches affineNielsSelectIR (selCallees pl affineNielsSelectMachCFG) ab Q 1
      [.i64 (w24OfByte d), .i64 (BitVec.ofNat 64 k.val),
       .v128 (acc.xy2d.l1 ++ acc.xy2d.l0), .i64 (w23OfByte d),
       .i64 (entryPtr + 88#64), .i64 acc.y_plus_x.l4,
       .i64 acc.y_minus_x.l4, .i64 (w22OfByte d), .i64 outPtr]
      (affAccSlots (ab 0) acc ∗ ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ R) Qtail := by
  dsimp only [affAccSlots]
  ir_enter; ir_steps; ir_call subtleBlackBoxU8Spec; ir_pure_left hr0
  rw [loop_csinc_eq d k hk] at hr0; subst hr0
  ir_sep_rw [ptsTo_affineNiels51Bytes_3 entryPtr dqTab nk,
    fe51Bytes_ptsToU128_eq entryPtr dqTab nk.y_plus_x,
    fe51_split_pair_4 (entryPtr + 40#64) dqTab nk.y_minus_x,
    fe51Bytes_ptsToU128_eq (entryPtr + 80#64) dqTab nk.xy2d]
  ir_steps
  ir_sep_rw [← fe51Bytes_ptsToU128_eq (entryPtr + 80#64) dqTab nk.xy2d,
    fe51_split_0_pair (entryPtr + 80#64) dqTab nk.xy2d]
  repeat ir_step_mem
  ir_sep_rw [← fe51_split_0_pair (entryPtr + 80#64) dqTab nk.xy2d,
    ← fe51_split_pair_4 (entryPtr + 40#64) dqTab nk.y_minus_x,
    ← fe51Bytes_ptsToU128_eq entryPtr dqTab nk.y_plus_x,
    ← ptsTo_affineNiels51Bytes_3 entryPtr dqTab nk]
  ir_sep_apply (bupd_u128_uninit (ab 0 + 16#64) (acc.xy2d.l1 ++ acc.xy2d.l0))
  ir_steps; sel_b1_simp k, hk
  rw [show entryPtr + 120#64 + 88#64 = entryPtr + 208#64 by simp [BitVec.add_assoc]] at hnext
  cases hmatch : (d.toInt.natAbs == k.val) <;>
    (simp only [selectStep, hmatch, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
     by_cases hk8 : k.val < 8
     · simp only [hk8, ↓reduceIte, decide_true] at hnext ⊢
       exact ⟨fun _ => IRReaches.conseq (by dsimp only [affAccSlots]; sep_cancel) hnext, fun h => by simp at h⟩
     · simp only [hk8, ↓reduceIte, decide_false] at hnext ⊢
       exact ⟨fun h => by simp at h, fun _ => IRReaches.conseq (by dsimp only [affAccSlots]; sep_cancel) hnext⟩)

private theorem affine_b2_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (outPtr : BitVec 64) (d : BitVec 8)
    (P : EdPoint) (acc : AffineNiels51)
    (hacc_val : AffineNiels51Valid acc (edSmul d.toInt.natAbs P))
    (tabProps : SepProp) (Q Qtail : List VDec.IR.Val → SepProp)
    (hQ : Q [] = ((AtomSep.sepExists fun out : AffineNiels51 =>
        ⌜AffineNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗ ptsTo outPtr .full (affineNiels51Bytes out)) ∗
      tabProps) ∗ ptsToUninit (ab 0) 128 ∗ emp) :
    IRReaches affineNielsSelectIR (selCallees pl affineNielsSelectMachCFG) ab Q 2
      [.i64 (w22OfByte d), .v128 (acc.xy2d.l1 ++ acc.xy2d.l0),
       .i64 acc.y_plus_x.l4, .i64 acc.y_minus_x.l4, .i64 outPtr]
      (affAccSlots (ab 0) acc ∗
       ptsToU128 (pl.atomAddr cst16_off1c0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
       ptsToUninit outPtr 120 ∗ tabProps) Qtail := by
  dsimp only [affAccSlots]
  ir_enter; ir_steps; ir_call subtleBlackBoxU8Spec; ir_pure_left hr0
  rw [sign_lsr_eq d] at hr0
  have hp0 := (ptsTo_pair128_eq (ab 0) .full (acc.xy2d.l3 ++ acc.xy2d.l2) (acc.xy2d.l1 ++ acc.xy2d.l0)).symm
  have hp48 := pair128_off (ab 0) 48#64 (acc.y_minus_x.l1 ++ acc.y_minus_x.l0) (acc.y_plus_x.l3 ++ acc.y_plus_x.l2)
  have hp96 := pair128_off (ab 0) 96#64 (acc.xy2d.l4 ++ acc.xy2d.l3) (acc.xy2d.l2 ++ acc.xy2d.l1)
  ir_sep_rw [hp0, hp48, hp96, ptsToUninit_120_select outPtr]
  repeat ir_step_mem
  rw [show (selCallees pl affineNielsSelectMachCFG).symAddr 2 = pl.atomAddr cst16_off1c0Atom.id from BitVec.add_zero _]
  repeat ir_step_mem
  ir_sep_rw [← hp0, ← hp48, ← hp96]
  ir_alloca_reclaim (ab 0); ir_steps; rw [hQ]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left (selectOutAffine_valid hacc_val) (Entails.refl _))
      (sepExists_intro (fun out =>
        ⌜AffineNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
        ptsTo outPtr .full (affineNiels51Bytes out)) (selectOutAffine d acc)))))
  sel_b2_finish d, hr0

theorem affine_lookup_select_atom_ok_of_bb (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBB : SepProp} [SepPersistent ctxBB]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8)
    (hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctxBB subtleBlackBoxU8Spec)
    (hven : ∀ off ∈ affineSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1b0Atom pl ∗ RODataAtomLoaded cst16_off1c0Atom pl ∗ ctxBB))
      (affineLookupSelectSpec outPtr tablePtr dqTab ns P d) := by
  refine select_atom_ok_bridge affSelAtom affineNielsSelectMachCFG affineNielsSelectHints
    affineNielsSelectIR cst16_off1b0Atom cst16_off1c0Atom affineSelectCallOffsets _
    hBB (by decide) hven affineNielsSelect_decompiled affineNielsSelect_all64 rfl rfl rfl
    (by dsimp [AbiSpec.withPersCtx, affineLookupSelectSpec]; decide) {} rfl rfl rfl ?_
  apply irFnOk_abi3; intro ab a0 a1 a2
  have halloc : allocasUninit ab affineNielsSelectIR.allocas 0 = ptsToUninit (ab 0) 128 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, affineLookupSelectSpec]; rw [halloc]
  ir_sep_apply (sepConj_mono (roData_cst16_ent cst16_off1b0Atom pl (0#64 ++ 1#64) cst16_off1b0_eq)
    (roData_cst16_ent cst16_off1c0Atom pl (bias16_k ++ bias16_0) cst16_off1c0_eq))
  ir_pure_left ⟨rfl, rfl, hx2, hd_lo, hd_hi, hP, htab, hout_bnd, htab_bnd⟩
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (have := htab.1; simp at this)
  ir_alloca_split (ab 0) [16, 16, 32, 16, 32, 16]
  ir_enter; ir_steps
  rw [show (selCallees pl affineNielsSelectMachCFG).symAddr 1 = pl.atomAddr cst16_off1b0Atom.id from BitVec.add_zero _]
  ir_steps
  simp only [sbfm32_0_7_tr a2 d hx2, sbfm32_7_7_tr a2 d hx2, zext64_trunc32_w22, zext64_trunc32_w23,
    w24_ir_eq, BitVec.add_assoc, BitVec.reduceAdd]
  refine IRReaches.conseq (by dsimp only [affAccSlots, fe51AffineNielsZero, fe51One, fe51Zero, affineNielsTableBytes]; sep_cancel)
    (select_loop_rec (stride := 120) (dq := dqTab) (elemBytes := affineNiels51Bytes)
      (stateOf := fun k acc ep => [.i64 (w24OfByte d), .i64 (BitVec.ofNat 64 k),
        .v128 (acc.xy2d.l1 ++ acc.xy2d.l0), .i64 (w23OfByte d), .i64 (ep + 88#64),
        .i64 acc.y_plus_x.l4, .i64 acc.y_minus_x.l4, .i64 (w22OfByte d), .i64 a0])
      (slotsPre := affAccSlots (ab 0)) (slotsExit := affAccSlots (ab 0))
      (exitArgs := fun acc => [.i64 (w22OfByte d), .v128 (acc.xy2d.l1 ++ acc.xy2d.l0),
        .i64 acc.y_plus_x.l4, .i64 acc.y_minus_x.l4, .i64 a0])
      length_affineNiels51Bytes
      (fun k hk acc nk ep R hnext => affine_b1_step ab a0 ep dqTab d k hk acc nk R _ _ hnext)
      [n0, n1, n2, n3, n4, n5, n6, n7] 1 (by decide) (by decide) rfl fe51AffineNielsZero a1
      (ptsToU128 (pl.atomAddr cst16_off1c0Atom.id) .discarded (bias16_k ++ bias16_0) ∗ ptsToUninit a0 120)
      (by simp) ?_)
  exact IRReaches.conseq (by dsimp only [affineNielsTableBytes]; sep_cancel)
    (affine_b2_ok ab a0 d P _ (selectAffine8_valid hd_lo hd_hi hP htab)
      (ptsTo a1 dqTab (affineNielsTableBytes [n0, n1, n2, n3, n4, n5, n6, n7])) _ _
      (by dsimp only [VDec.Lift.abiCallPost, AbiSpec.withPersCtx, affineLookupSelectSpec]; rfl))

theorem affine_lookup_select_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide)
    (hven : ∀ off ∈ affineSelectCallOffsets, pl.veneerAt
      rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id
      off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom pl ∗
        (RODataAtomLoaded cst16_off1b0Atom pl ∗ RODataAtomLoaded cst16_off1c0Atom pl ∗
          CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl))
      (affineLookupSelectSpec outPtr tablePtr dqTab ns P d) :=
  affine_lookup_select_atom_ok_of_bb onExit pl outPtr tablePtr dqTab ns P d
    (by rw [hsym_bb]; exact subtle_black_box_u8_atom_ok onExit pl) hven

/-! ## 3. `LookupTable<ProjectiveNielsPoint>::select` -/

private def projAccSlotsCore (base : BitVec 64) (acc : ProjNiels51) : SepProp :=
  ptsToU128 base .full (acc.T2d.l3 ++ acc.T2d.l2) ∗
  ptsToU128 (base + 16#64) .full (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) ∗
  ptsToU128 (base + 32#64) .full (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ∗
  ptsToU128 (base + 48#64) .full (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2) ∗
  ptsToU128 (base + 64#64) .full (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2) ∗
  ptsToU128 (base + 80#64) .full (acc.Z.l1 ++ acc.Z.l0) ∗
  ptsToU128 (base + 96#64) .full (acc.T2d.l4 ++ acc.T2d.l3) ∗
  ptsToU128 (base + 112#64) .full (acc.T2d.l2 ++ acc.T2d.l1) ∗
  ptsToU128 (base + 128#64) .full (acc.Z.l3 ++ acc.Z.l2)

private def projAccSlotsPre (base : BitVec 64) (acc : ProjNiels51) : SepProp :=
  projAccSlotsCore base acc ∗ ptsToUninit (base + 144#64) 16

private def projAccSlotsExit (base : BitVec 64) (acc : ProjNiels51) : SepProp :=
  projAccSlotsCore base acc ∗ ptsToU128 (base + 144#64) .full (acc.T2d.l1 ++ acc.T2d.l0)

private theorem proj_b1_step {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (outPtr entryPtr : BitVec 64) (dqTab : Dfrac)
    (d : BitVec 8) (k : Fin 9) (hk : 1 ≤ k.val) (acc nk : ProjNiels51)
    (R : SepProp) (Q Qtail : List VDec.IR.Val → SepProp)
    (hnext :
      let acc' := selectStep d k.val acc nk
      if k.val < 8 then
        IRReaches projNielsSelectIR (selCallees pl projNielsSelectMachCFG) ab Q 1
          [.i64 (w24OfByte d), .i64 (BitVec.ofNat 64 (k.val + 1)),
           .v128 (acc'.T2d.l1 ++ acc'.T2d.l0), .i64 (w23OfByte d),
           .i64 (entryPtr + 160#64 + 128#64), .i64 acc'.Y_plus_X.l4,
           .i64 acc'.Y_minus_X.l4, .i64 acc'.Z.l4, .i64 (w22OfByte d), .i64 outPtr]
          (projAccSlotsPre (ab 0) acc' ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ R) Qtail
      else
        IRReaches projNielsSelectIR (selCallees pl projNielsSelectMachCFG) ab Q 2
          [.i64 (w22OfByte d), .v128 (acc'.T2d.l1 ++ acc'.T2d.l0),
           .i64 acc'.Y_plus_X.l4, .i64 acc'.Y_minus_X.l4, .i64 outPtr, .i64 acc'.Z.l4]
          (projAccSlotsExit (ab 0) acc' ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ R) Qtail) :
    IRReaches projNielsSelectIR (selCallees pl projNielsSelectMachCFG) ab Q 1
      [.i64 (w24OfByte d), .i64 (BitVec.ofNat 64 k.val),
       .v128 (acc.T2d.l1 ++ acc.T2d.l0), .i64 (w23OfByte d),
       .i64 (entryPtr + 128#64), .i64 acc.Y_plus_X.l4,
       .i64 acc.Y_minus_X.l4, .i64 acc.Z.l4, .i64 (w22OfByte d), .i64 outPtr]
      (projAccSlotsPre (ab 0) acc ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ R) Qtail := by
  dsimp only [projAccSlotsPre, projAccSlotsCore]
  ir_enter; ir_steps; ir_call subtleBlackBoxU8Spec; ir_pure_left hr0
  rw [loop_csinc_eq d k hk] at hr0; subst hr0
  have ha32 := pair128_off (ab 0) 32#64 (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2)
  ir_sep_rw [ptsTo_projNiels51Bytes_4 entryPtr dqTab nk,
    fe51_split_pair_4 entryPtr dqTab nk.Y_plus_X,
    fe51Bytes_ptsToU128_eq (entryPtr + 40#64) dqTab nk.Y_minus_X,
    fe51_split_pair_4 (entryPtr + 80#64) dqTab nk.Z,
    fe51Bytes_ptsToU128_eq (entryPtr + 120#64) dqTab nk.T2d, ha32]
  repeat ir_step_mem
  ir_sep_rw [← fe51Bytes_ptsToU128_eq (entryPtr + 120#64) dqTab nk.T2d,
    fe51_split_0_pair (entryPtr + 120#64) dqTab nk.T2d]
  ir_step_mem
  ir_sep_rw [← fe51_split_0_pair (entryPtr + 120#64) dqTab nk.T2d,
    fe51Bytes_ptsToU128_eq (entryPtr + 120#64) dqTab nk.T2d]
  repeat ir_step_mem
  ir_sep_rw [← fe51Bytes_ptsToU128_eq (entryPtr + 120#64) dqTab nk.T2d,
    ← fe51_split_pair_4 (entryPtr + 80#64) dqTab nk.Z,
    ← fe51Bytes_ptsToU128_eq (entryPtr + 40#64) dqTab nk.Y_minus_X,
    ← fe51_split_pair_4 entryPtr dqTab nk.Y_plus_X,
    ← ptsTo_projNiels51Bytes_4 entryPtr dqTab nk]
  ir_steps; sel_b1_simp k, hk
  rw [show entryPtr + 160#64 + 128#64 = entryPtr + 288#64 by simp [BitVec.add_assoc]] at hnext
  cases hmatch : (d.toInt.natAbs == k.val) <;>
    (simp only [selectStep, hmatch, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
     by_cases hk8 : k.val < 8
     · simp only [hk8, ↓reduceIte, decide_true] at hnext ⊢
       refine ⟨fun _ => ?_, fun h => by simp at h⟩
       ir_alloca_reclaim (ab 0 + 144#64) 16
       exact IRReaches.conseq (by dsimp only [projAccSlotsPre, projAccSlotsCore]; sep_cancel) hnext
     · simp only [hk8, ↓reduceIte, decide_false] at hnext ⊢
       exact ⟨fun h => by simp at h, fun _ => IRReaches.conseq (by dsimp only [projAccSlotsExit, projAccSlotsCore]; sep_cancel) hnext⟩)

private theorem proj_b2_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (outPtr : BitVec 64) (d : BitVec 8)
    (P : EdPoint) (acc : ProjNiels51)
    (hacc_val : ProjNiels51Valid acc (edSmul d.toInt.natAbs P))
    (tabProps : SepProp) (Q Qtail : List VDec.IR.Val → SepProp)
    (hQ : Q [] = ((AtomSep.sepExists fun out : ProjNiels51 =>
        ⌜ProjNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗ ptsTo outPtr .full (projNiels51Bytes out)) ∗
      tabProps) ∗ ptsToUninit (ab 0) 160 ∗ emp) :
    IRReaches projNielsSelectIR (selCallees pl projNielsSelectMachCFG) ab Q 2
      [.i64 (w22OfByte d), .v128 (acc.T2d.l1 ++ acc.T2d.l0),
       .i64 acc.Y_plus_X.l4, .i64 acc.Y_minus_X.l4, .i64 outPtr, .i64 acc.Z.l4]
      (projAccSlotsExit (ab 0) acc ∗
       ptsToU128 (pl.atomAddr cst16_off1e0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
       ptsToUninit outPtr 160 ∗ tabProps) Qtail := by
  dsimp only [projAccSlotsExit, projAccSlotsCore]
  ir_enter; ir_steps; ir_call subtleBlackBoxU8Spec; ir_pure_left hr0
  rw [sign_lsr_eq d] at hr0
  have hp16 := pair128_off (ab 0) 16#64 (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0)
  have hp48 := pair128_off (ab 0) 48#64 (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2) (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2)
  have hp96 := pair128_off (ab 0) 96#64 (acc.T2d.l4 ++ acc.T2d.l3) (acc.T2d.l2 ++ acc.T2d.l1)
  ir_sep_rw [hp16, hp48, hp96, ptsToUninit_160_select outPtr]
  repeat ir_step_mem
  rw [show (selCallees pl projNielsSelectMachCFG).symAddr 2 = pl.atomAddr cst16_off1e0Atom.id from BitVec.add_zero _]
  repeat ir_step_mem
  ir_sep_rw [← hp16, ← hp48, ← hp96]
  ir_alloca_reclaim (ab 0); ir_steps; rw [hQ]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left (selectOutProj_valid hacc_val) (Entails.refl _))
      (sepExists_intro (fun out =>
        ⌜ProjNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
        ptsTo outPtr .full (projNiels51Bytes out)) (selectOutProj d acc)))))
  sel_b2_finish d, hr0

theorem proj_lookup_select_atom_ok_of_bb (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBB : SepProp} [SepPersistent ctxBB]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8)
    (hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctxBB subtleBlackBoxU8Spec)
    (hven : ∀ off ∈ projSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl ∗ ctxBB))
      (projLookupSelectSpec outPtr tablePtr dqTab ns P d) := by
  refine select_atom_ok_bridge projSelAtom projNielsSelectMachCFG projNielsSelectHints
    projNielsSelectIR cst16_off1d0Atom cst16_off1e0Atom projSelectCallOffsets _
    hBB (by decide) hven projNielsSelect_decompiled projNielsSelect_all64 rfl rfl rfl
    (by dsimp [AbiSpec.withPersCtx, projLookupSelectSpec]; decide) {} rfl rfl rfl ?_
  apply irFnOk_abi3; intro ab a0 a1 a2
  have halloc : allocasUninit ab projNielsSelectIR.allocas 0 = ptsToUninit (ab 0) 160 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, projLookupSelectSpec]; rw [halloc]
  ir_sep_apply (sepConj_mono (roData_cst16_ent cst16_off1d0Atom pl (0#64 ++ 1#64) cst16_off1d0_eq)
    (roData_cst16_ent cst16_off1e0Atom pl (bias16_k ++ bias16_0) cst16_off1e0_eq))
  ir_pure_left ⟨rfl, rfl, hx2, hd_lo, hd_hi, hP, htab, hout_bnd, htab_bnd⟩
  rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (have := htab.1; simp at this)
  ir_alloca_split (ab 0) [16, 32, 32, 16, 32, 16, 16]
  ir_enter; ir_steps
  rw [show (selCallees pl projNielsSelectMachCFG).symAddr 1 = pl.atomAddr cst16_off1d0Atom.id from BitVec.add_zero _]
  ir_steps
  simp only [sbfm32_0_7_tr a2 d hx2, sbfm32_7_7_tr a2 d hx2, zext64_trunc32_w22, zext64_trunc32_w23,
    w24_ir_eq, BitVec.add_assoc, BitVec.reduceAdd]
  refine IRReaches.conseq (by dsimp only [projAccSlotsPre, projAccSlotsCore, fe51ProjNielsZero, fe51One, fe51Zero, projNielsTableBytes]; sep_cancel)
    (select_loop_rec (stride := 160) (dq := dqTab) (elemBytes := projNiels51Bytes)
      (stateOf := fun k acc ep => [.i64 (w24OfByte d), .i64 (BitVec.ofNat 64 k),
        .v128 (acc.T2d.l1 ++ acc.T2d.l0), .i64 (w23OfByte d), .i64 (ep + 128#64),
        .i64 acc.Y_plus_X.l4, .i64 acc.Y_minus_X.l4, .i64 acc.Z.l4, .i64 (w22OfByte d), .i64 a0])
      (slotsPre := projAccSlotsPre (ab 0)) (slotsExit := projAccSlotsExit (ab 0))
      (exitArgs := fun acc => [.i64 (w22OfByte d), .v128 (acc.T2d.l1 ++ acc.T2d.l0),
        .i64 acc.Y_plus_X.l4, .i64 acc.Y_minus_X.l4, .i64 a0, .i64 acc.Z.l4])
      length_projNiels51Bytes
      (fun k hk acc nk ep R hnext => proj_b1_step ab a0 ep dqTab d k hk acc nk R _ _ hnext)
      [n0, n1, n2, n3, n4, n5, n6, n7] 1 (by decide) (by decide) rfl fe51ProjNielsZero a1
      (ptsToU128 (pl.atomAddr cst16_off1e0Atom.id) .discarded (bias16_k ++ bias16_0) ∗ ptsToUninit a0 160)
      (by simp) ?_)
  exact IRReaches.conseq (by dsimp only [projNielsTableBytes]; sep_cancel)
    (proj_b2_ok ab a0 d P _ (selectProj8_valid hd_lo hd_hi hP htab)
      (ptsTo a1 dqTab (projNielsTableBytes [n0, n1, n2, n3, n4, n5, n6, n7])) _ _
      (by dsimp only [VDec.Lift.abiCallPost, AbiSpec.withPersCtx, projLookupSelectSpec]; rfl))

theorem proj_lookup_select_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide)
    (hven : ∀ off ∈ projSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl ∗
          CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl))
      (projLookupSelectSpec outPtr tablePtr dqTab ns P d) :=
  proj_lookup_select_atom_ok_of_bb onExit pl outPtr tablePtr dqTab ns P d
    (by rw [hsym_bb]; exact subtle_black_box_u8_atom_ok onExit pl) hven

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect
