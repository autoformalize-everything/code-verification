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
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.EdwardsMulScalarDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `EdwardsPoint * Scalar` (`EdwardsMulScalar`)

Proves `0-sorry` `AbiCallOk` contract `edwards_mul_scalar_atom_ok` (`LibsignalBinary`)
for `<&EdwardsPoint as Mul<&Scalar>>::mul` via verified decompilation
(`GeneratedLean.VDec.EdwardsMulScalarDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToUninit_add sepConj_mono sepConj_mono_left sepConj_mono_right pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edZero edAdd edSmul edOnCurve leBytesToNat)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (fe51Bytes fe51One fe51MulSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes fe51EdZero fe51EdZero_valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddProjNielsSpec projLookupSelectSpec projLookupFromSpec
  edwardsMulScalarSpec edSignedSmul projNielsTableBytes ProjNielsTable8
  projDoubleSym edAddProjNielsSym projLookupFromSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (
  scalarAsRadix16 scalarAsRadix16_props radix16Eval
  byte31_lt_128_of_leBytesToNat_lt_two_pow_255
  scalarAsRadix16Spec scalar_as_radix_16_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul edZSmul_eq_edSmul edZSmul_double edZSmul_add edSignedSmul_eq_edZSmul
  completed51_as_proj51_valid completed51_as_ed51_valid
  ptsTo_proj51_fields ptsTo_ed51_fields ptsTo_completed51_fields
  fe51Bytes_ptsTo16_eq proj51Bytes_ptsTo16_eq ed51Bytes_ptsTo16_eq ptsTo_ed51_fe51EdZero_16
  slot_bnd_of_userVa slot_bnd_of_le bupd_uninit
  ptsTo_bytes_split_at roDataAtomLoaded_ptsTo_bounds lanon_0Atom_bytes_eq
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (edAdd_comm edAdd_edZero)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)
open GeneratedLean.VDec.EdwardsMulScalarDecomp (
  edwardsMulScalarMachCFG edwardsMulScalarHints edwardsMulScalarIR edwardsMulScalar_ir_1
  edwardsMulScalar_decompiled edwardsMulScalar_all64
)
open VDec.IR (CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  CalleeAbiEnv calleeEnvOfList abiCallSpec abiCallSpecSret
  calleeAbiEnv_ofList calleeEntryOk_abi_sret calleeEntryOk_abi_atom calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack irFnOk_abiSret2
)

/-- Call-site byte offsets in `<&EdwardsPoint as Mul<&Scalar>>::mul`. -/
@[expose] def mulScalarCallOffsets : List Nat :=
  [0x2c, 0x3c, 0x90, 0xa4, 0xb8, 0xc8, 0xd8, 0x118, 0x128, 0x138, 0x148, 0x188,
   0x198, 0x1a8, 0x1b8, 0x1f8, 0x208, 0x218, 0x228, 0x268, 0x278, 0x288, 0x298, 0x2a8,
   0x2f4, 0x304, 0x320, 0x330, 0x340, 0x350]

private abbrev mulScalarAtom :=
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom

private def mulScalarCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl edwardsMulScalarMachCFG.symSigs
    [fun s => ∃ dst src dIn p Q, s = abiCallSpecSret 1 0 (projDoubleSpec dst src dIn p Q),
     fun s => ∃ dst pA pB dA dB a b, s = abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
     fun s => ∃ dst src dIn p Q, s = abiCallSpecSret 1 0 (projLookupFromSpec dst src dIn p Q),
     fun s => ∃ dst sPtr oPtr dS dO p n Q R, s = abiCallSpecSret 2 0 (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R),
     fun s => ∃ dst tPtr dTab tab Q d, s = abiCallSpec 3 0 (projLookupSelectSpec dst tPtr dTab tab Q d),
     fun s => ∃ dst src dIn bs, s = abiCallSpec 2 0 (scalarAsRadix16Spec dst src dIn bs),
     fun _ => False]

private theorem mulScalar_relocs_mem :
    ∀ r ∈ mulScalarAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ mulScalarCallOffsets := by decide

private theorem length_projNielsTableBytes_of_table8 {ns : List ProjNiels51} {P : EdPoint}
    (h : ProjNielsTable8 ns P) : (projNielsTableBytes ns).length = 1280 := by
  unfold projNielsTableBytes
  rw [EdwardsMulMath.length_flatMap_const _ _ 160 (fun _ _ => EdwardsDefs.length_projNiels51Bytes _), h.1]

private theorem radix16Eval_drop_step (ds : List (BitVec 8)) (idx : Nat) (h : idx < ds.length) :
    radix16Eval (ds.drop idx) = (ds.getD idx 0#8).toInt + 16 * radix16Eval (ds.drop (idx + 1)) := by
  rw [List.drop_eq_getElem_cons h, show ds.getD idx 0#8 = ds[idx] by simp [List.getD, List.getElem?_eq_getElem h]]
  rfl

private theorem edZSmul_init_63 (ds : List (BitVec 8)) (P : EdPoint) (hlen : ds.length = 64)
    (hbnd : -8 ≤ (ds.getD 63 0#8).toInt ∧ (ds.getD 63 0#8).toInt ≤ 8) (hon : edOnCurve P = true) :
    edAdd edZero (edSignedSmul (ds.getD 63 0#8).toInt P) = edZSmul (radix16Eval (ds.drop 63)) P := by
  rw [edSignedSmul_eq_edZSmul (by omega) hon, edAdd_comm,
      edAdd_edZero (EdwardsMulMath.edOnCurve_edZSmul _ hon),
      radix16Eval_drop_step ds 63 (by omega), List.drop_of_length_le (by omega)]
  simp [radix16Eval]

private theorem edZSmul_step_horner (z : Int) (d : BitVec 8) (P : EdPoint)
    (hd : -8 ≤ d.toInt ∧ d.toInt ≤ 8) (hon : edOnCurve P = true) :
    edAdd (edAdd (edZSmul (8 * z) P) (edZSmul (8 * z) P)) (edSignedSmul d.toInt P) =
      edZSmul (d.toInt + 16 * z) P := by
  rw [edZSmul_double (8 * z) hon, edSignedSmul_eq_edZSmul (by omega) hon, ← edZSmul_add _ _ hon]
  congr 1; omega

private theorem addFlags64_sub1_ne_iff (n : Nat) (hlt : n < 2 ^ 64) :
    Arm64.ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 n - 1#64) 1#64) = decide (n ≠ 0) := by
  have h1 : ((BitVec.ofNat 64 n - 1#64) + 1#64 != 0#64) = decide (n ≠ 0) := by
    rw [show (BitVec.ofNat 64 n - 1#64) + 1#64 = BitVec.ofNat 64 n by bv_omega]
    by_cases h : n = 0
    · subst h; rfl
    · simp [h, show BitVec.ofNat 64 n ≠ 0#64 by intro he; have := congrArg BitVec.toNat he; simp at this; omega]
  simpa using h1

private theorem ofNat64_sub1 (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

private theorem trunc8_zext32_zext8 (b : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)).truncate 8 = b := by bv_omega

private abbrev msState (ab : VDec.IR.AllocaId → BitVec 64) (sret ptPtr scalarPtr : BitVec 64)
    (dqPt dqScalar : Dfrac) (pt : Ed51Point) (sBytes ds : List (BitVec 8))
    (ns : List ProjNiels51) (slot1632 slot1792 : SepProp) : SepProp :=
  ptsTo (ab 0) .full (projNielsTableBytes ns) ∗ ptsTo (ab 0 + 1280#64) .full ds ∗
  ptsToUninit (ab 0 + 1344#64) 128 ∗ ptsToUninit (ab 0 + 1472#64) 160 ∗
  slot1632 ∗ slot1792 ∗ ptsToUninit sret 160 ∗
  ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo scalarPtr dqScalar sBytes

private abbrev msPost (ab : VDec.IR.AllocaId → BitVec 64) (sret ptPtr scalarPtr : BitVec 64)
    (dqPt dqScalar : Dfrac) (pt : Ed51Point) (sBytes : List (BitVec 8)) (Q : EdPoint) : SepProp :=
  ((AtomSep.sepExists fun out : Ed51Point =>
      ⌜Ed51Valid out Q⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
    ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo scalarPtr dqScalar sBytes) ∗
  ptsToUninit (ab 0) 1952 ∗ emp

local macro "ms_mul" ab:term "," dst:term "," oA:term "," oB:term "," fa:term "," fb:term ","
    ha:term "," hb:term "," hd:term "," hab:term "," x:ident "," ht:ident "," hfp:ident : tactic =>
  `(tactic| (
    ir_call (fe51MulSpec $dst ($ab 0 + BitVec.ofNat 64 $oA) ($ab 0 + BitVec.ofNat 64 $oB) .full .full $fa $fb)
    rotate_left 1; exact ⟨rfl, rfl, rfl, $ha, $hb, $hd,
      slot_bnd_of_userVa $hab (off := $oA) (sz := 40),
      slot_bnd_of_userVa $hab (off := $oB) (sz := 40)⟩
    ir_exists $x; ir_pure_left ⟨$ht, $hfp⟩))

section MulScalarBlocks
variable {pl : LinkPlacement}
variable (ab : Nat → BitVec 64) (sret ptPtr scalarPtr : BitVec 64)
variable (dqPt dqScalar : Dfrac) (pt : Ed51Point) (P : EdPoint)
variable (sBytes ds : List (BitVec 8)) (ns : List ProjNiels51)
variable (hab : (ab 0).toNat + 1952 ≤ Arm64.USER_VA_LIMIT) (hout_bnd : sret.toNat + 160 ≤ 2 ^ 64)
variable (hon : edOnCurve P = true) (hns : ProjNielsTable8 ns P) (hds_len : ds.length = 64)
variable (hds_bnds : ∀ i, i < 64 → -8 ≤ (ds.getD i 0#8).toInt ∧ (ds.getD i 0#8).toInt ≤ 8)

include hab hout_bnd hns hds_len in
private theorem mulScalar_b3_ok (Qpost Qtail : List VDec.IR.Val → SepProp) (comp : Completed51Point) (Q : EdPoint)
    (hcomp : Completed51Valid comp Q)
    (hQ : Qpost [] = msPost ab sret ptPtr scalarPtr dqPt dqScalar pt sBytes Q) :
    IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 3 [VDec.IR.Val.i64 sret]
      (msState ab sret ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns
        (ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp)) (ptsToUninit (ab 0 + 1792#64) 160)) Qtail := by
  dsimp only [msState]; ir_enter; ir_steps
  ir_alloca_split sret [40, 40, 40, 40]
  ir_sep_rw [ptsTo_completed51_fields (ab 0 + 1632#64) .full comp]; simp only [BitVec.add_assoc]
  ms_mul ab, sret, 1632, 1752, comp.X, comp.T, hcomp.1.1, hcomp.1.2.2.2,
    (by simpa using slot_bnd_of_le hout_bnd (off := 0) (sz := 40)), hab, xOut, hxOut_t, hxOut_fp
  ir_steps
  ms_mul ab, (sret + 40#64), 1672, 1712, comp.Y, comp.Z, hcomp.1.2.1, hcomp.1.2.2.1,
    (slot_bnd_of_le hout_bnd (off := 40) (sz := 40)), hab, yOut, hyOut_t, hyOut_fp
  ir_steps
  ms_mul ab, (sret + 80#64), 1712, 1752, comp.Z, comp.T, hcomp.1.2.2.1, hcomp.1.2.2.2,
    (slot_bnd_of_le hout_bnd (off := 80) (sz := 40)), hab, zOut, hzOut_t, hzOut_fp
  ir_steps
  ms_mul ab, (sret + 120#64), 1632, 1672, comp.X, comp.Y, hcomp.1.1, hcomp.1.2.1,
    (slot_bnd_of_le hout_bnd (off := 120) (sz := 40)), hab, tOut, htOut_t, htOut_fp
  have hcomp_fold := (ptsTo_completed51_fields (ab 0 + 1632#64) .full comp).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomp_fold
  ir_sep_rw [hcomp_fold]
  ir_sep_apply (bupd_uninit (ab 0) (projNielsTableBytes ns) 1280 (length_projNielsTableBytes_of_table8 hns))
  ir_sep_apply (bupd_uninit (ab 0 + 1280#64) ds 64 hds_len)
  ir_sep_apply (bupd_uninit (ab 0 + 1632#64) (completed51Bytes comp) 160 (by simp [completed51Bytes]))
  ir_alloca_reclaim (ab 0); ir_steps
  have hout_val : Ed51Valid ⟨xOut, yOut, zOut, tOut⟩ Q :=
    completed51_as_ed51_valid hcomp hxOut_t hxOut_fp hyOut_t hyOut_fp hzOut_t hzOut_fp htOut_t htOut_fp
  rw [hQ]
  refine Entails.trans ?_
    (sepConj_mono (sepConj_mono_left _ (AtomSep.sepExists_intro _ ⟨xOut, yOut, zOut, tOut⟩)) (Entails.refl _))
  refine Entails.trans ?_
    (sepConj_mono (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hout_val (Entails.refl _))) (Entails.refl _))
  rw [ptsTo_ed51_fields sret .full ⟨xOut, yOut, zOut, tOut⟩]; sep_cancel

include hab hon hns hds_len in
private theorem mulScalar_b2_ok (Qpost Qtail : List VDec.IR.Val → SepProp)
    (idx : Nat) (edAcc : Ed51Point) (z : Int) (hidx : idx < 63)
    (hd_bnd : -8 ≤ (ds.getD idx 0#8).toInt ∧ (ds.getD idx 0#8).toInt ≤ 8)
    (hed : Ed51Valid edAcc (edAdd (edZSmul (8 * z) P) (edZSmul (8 * z) P)))
    (hcont_loop : idx ≠ 0 → ∀ nextComp : Completed51Point,
      Completed51Valid nextComp (edZSmul ((ds.getD idx 0#8).toInt + 16 * z) P) →
      IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 1
        [VDec.IR.Val.i64 (BitVec.ofNat 64 (idx - 1)), VDec.IR.Val.i64 sret]
        (msState ab sret ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns
          (ptsTo (ab 0 + 1632#64) .full (completed51Bytes nextComp)) (ptsToUninit (ab 0 + 1792#64) 160)) Qtail)
    (hcont_done : idx = 0 → ∀ nextComp : Completed51Point,
      Completed51Valid nextComp (edZSmul ((ds.getD idx 0#8).toInt + 16 * z) P) →
      IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 3 [VDec.IR.Val.i64 sret]
        (msState ab sret ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns
          (ptsTo (ab 0 + 1632#64) .full (completed51Bytes nextComp)) (ptsToUninit (ab 0 + 1792#64) 160)) Qtail) :
    IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 2
      [VDec.IR.Val.i64 (BitVec.ofNat 64 idx), VDec.IR.Val.i64 sret]
      (msState ab sret ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns
        (ptsToUninit (ab 0 + 1632#64) 160) (ptsTo (ab 0 + 1792#64) .full (ed51Bytes edAcc))) Qtail := by
  have hds_bnd : (ab 0 + 1280#64).toNat + ds.length ≤ 2 ^ 64 := by
    rw [hds_len]; exact slot_bnd_of_userVa hab (off := 1280) (sz := 64)
  have hds_split := ptsTo_bytes_split_at (ab 0 + 1280#64) .full ds idx (by omega) hds_bnd
  dsimp only [msState]; ir_enter
  ir_alloca_split (ab 0 + 1472#64) [16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  ir_sep_rw [ed51Bytes_ptsTo16_eq (ab 0 + 1792#64) .full edAcc, hds_split]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have h1472_join := (ed51Bytes_ptsTo16_eq (ab 0 + 1472#64) .full edAcc).symm
  have hds_join := hds_split.symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1472_join hds_join
  ir_sep_rw [h1472_join, hds_join]
  ir_alloca_reclaim (ab 0 + 1792#64) 160
  ir_call (projLookupSelectSpec (ab 0 + 1792#64) (ab 0) .full ns P (ds.getD idx 0#8))
  rotate_left 1; exact ⟨rfl, rfl, trunc8_zext32_zext8 _, hd_bnd.1, hd_bnd.2, hon, hns,
    slot_bnd_of_userVa hab (off := 1792) (sz := 160), by simpa using slot_bnd_of_userVa hab (off := 0) (sz := 1280)⟩
  ir_exists sel; ir_pure_left hsel; ir_steps
  apply EdwardsTablesFromBase.wpOps_call_edAddProjNiels
    (dst := ab 0 + 1632#64) (sPtr := ab 0 + 1472#64) (oPtr := ab 0 + 1792#64)
    (dqS := .full) (dqO := .full) (p := edAcc) (n := sel)
    hed hsel (slot_bnd_of_userVa hab (off := 1632) (sz := 160))
    (slot_bnd_of_userVa hab (off := 1472) (sz := 160)) (slot_bnd_of_userVa hab (off := 1792) (sz := 160))
    (hargs := rfl) (hent := by sep_cancel; exact Entails.rfl)
  intro nextComp hnext_raw
  have hnext : Completed51Valid nextComp (edZSmul ((ds.getD idx 0#8).toInt + 16 * z) P) := by
    rwa [edZSmul_step_horner z (ds.getD idx 0#8) P hd_bnd hon] at hnext_raw
  ir_sep_apply (bupd_uninit (ab 0 + 1472#64) (ed51Bytes edAcc) 160 (EdwardsDefs.length_ed51Bytes edAcc))
  ir_sep_apply (bupd_uninit (ab 0 + 1792#64) (projNiels51Bytes sel) 160 (EdwardsDefs.length_projNiels51Bytes sel))
  ir_steps; rw [addFlags64_sub1_ne_iff idx (by omega)]
  cases idx with
  | zero =>
    refine ⟨fun h => by simp at h, fun _ => IRReaches.conseq (by dsimp only [msState]; sep_cancel) (hcont_done rfl nextComp hnext)⟩
  | succ idx' =>
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    rw [ofNat64_sub1 (idx' + 1) (by omega) (by omega)]
    exact IRReaches.conseq (by dsimp only [msState]; sep_cancel) (hcont_loop (by omega) nextComp hnext)

private def doubleRoundOps : List VDec.IR.Op := edwardsMulScalar_ir_1.ops.take 67
private def finalEdOps : List VDec.IR.Op := edwardsMulScalar_ir_1.ops.drop 268

private theorem ir1_ops_split :
    edwardsMulScalar_ir_1.ops =
      doubleRoundOps ++ (doubleRoundOps ++ (doubleRoundOps ++ (doubleRoundOps ++ finalEdOps))) := by
  have h1 : (edwardsMulScalar_ir_1.ops.drop 67).take 67 = doubleRoundOps := by decide +kernel
  have h2 : (edwardsMulScalar_ir_1.ops.drop 134).take 67 = doubleRoundOps := by decide +kernel
  have h3 : (edwardsMulScalar_ir_1.ops.drop 201).take 67 = doubleRoundOps := by decide +kernel
  have hs := (List.take_append_drop 67 edwardsMulScalar_ir_1.ops).symm
  rw [← List.take_append_drop 67 (edwardsMulScalar_ir_1.ops.drop 67), List.drop_drop,
      ← List.take_append_drop 67 (edwardsMulScalar_ir_1.ops.drop 134), List.drop_drop,
      ← List.take_append_drop 67 (edwardsMulScalar_ir_1.ops.drop 201), List.drop_drop] at hs
  simpa only [doubleRoundOps, finalEdOps, h1, h2, h3] using hs

include hab in
private theorem mulScalar_double_round_ok {R : SepProp}
    {env : List VDec.IR.Val} {rest : List VDec.IR.Op} {k : List VDec.IR.Val → SepProp → Prop}
    (comp : Completed51Point) (Q : EdPoint) (hcomp : Completed51Valid comp Q)
    (hcont : ∀ (env' : List VDec.IR.Val) (comp' : Completed51Point),
      (∀ i, VDec.IR.envGet env' (i + 58) = VDec.IR.envGet env i) →
      Completed51Valid comp' (edAdd Q Q) →
      VDec.IR.wpOps (mulScalarCallees pl) ab rest env'
        (ptsToUninit (ab 0 + 1344#64) 128 ∗ ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp') ∗
         ptsToUninit (ab 0 + 1792#64) 160 ∗ R) k) :
    VDec.IR.wpOps (mulScalarCallees pl) ab (doubleRoundOps ++ rest) env
      (ptsToUninit (ab 0 + 1344#64) 128 ∗ ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp) ∗
       ptsToUninit (ab 0 + 1792#64) 160 ∗ R) k := by
  dsimp only [doubleRoundOps, edwardsMulScalar_ir_1, List.take, List.cons_append, List.nil_append]
  have hcomp_exp := ptsTo_completed51_fields (ab 0 + 1632#64) .full comp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomp_exp
  ir_alloca_split (ab 0 + 1792#64) [40, 40, 40, 40]
  ir_sep_rw [hcomp_exp]; ir_steps
  ms_mul ab, (ab 0 + 1792#64), 1632, 1752, comp.X, comp.T, hcomp.1.1, hcomp.1.2.2.2,
    (slot_bnd_of_userVa hab (off := 1792) (sz := 40)), hab, rx, hrx_t, hrx_fp
  ir_steps
  ms_mul ab, (ab 0 + 1832#64), 1672, 1712, comp.Y, comp.Z, hcomp.1.2.1, hcomp.1.2.2.1,
    (slot_bnd_of_userVa hab (off := 1832) (sz := 40)), hab, ry, hry_t, hry_fp
  ir_steps
  ms_mul ab, (ab 0 + 1872#64), 1712, 1752, comp.Z, comp.T, hcomp.1.2.2.1, hcomp.1.2.2.2,
    (slot_bnd_of_userVa hab (off := 1872) (sz := 40)), hab, rz, hrz_t, hrz_fp
  let rproj : Proj51Point := ⟨rx, ry, rz⟩
  have hrproj_val : Proj51Valid rproj Q := completed51_as_proj51_valid hcomp hrx_t hrx_fp hry_t hry_fp hrz_t hrz_fp
  have hrproj_join := (ptsTo_proj51_fields (ab 0 + 1792#64) .full rproj).symm
  have hrproj_1792 := proj51Bytes_ptsTo16_eq (ab 0 + 1792#64) .full rproj
  have hrproj_1344 := (proj51Bytes_ptsTo16_eq (ab 0 + 1344#64) .full rproj).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrproj_join hrproj_1792 hrproj_1344
  ir_alloca_split (ab 0 + 1344#64) [16, 16, 16, 16, 16, 16, 16, 8, 8]
  ir_sep_rw [hrproj_join, hrproj_1792, ← hcomp_exp]; ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_sep_rw [hrproj_1344]
  ir_sep_apply (bupd_uninit (ab 0 + 1632#64) (completed51Bytes comp) 160 (by simp [completed51Bytes]))
  ir_alloca_reclaim (ab 0 + 1792#64) 160
  ir_call (projDoubleSpec (ab 0 + 1632#64) (ab 0 + 1344#64) .full rproj Q)
  rotate_left 1; exact ⟨rfl, rfl, hrproj_val, slot_bnd_of_userVa hab (off := 1632) (sz := 160),
    slot_bnd_of_userVa hab (off := 1344) (sz := 120)⟩
  ir_exists comp'; ir_pure_left hcomp'
  ir_sep_apply (bupd_uninit (ab 0 + 1344#64) (proj51Bytes rproj) 120 (by simp [proj51Bytes]))
  ir_alloca_reclaim (ab 0 + 1344#64) 128
  exact VDec.IR.wpOps.conseq (by sep_cancel) (hcont _ comp' (fun _ => rfl) hcomp')

include hab hon hns hds_len in
private theorem mulScalar_b1_step_ok (Qpost Qtail : List VDec.IR.Val → SepProp)
    (idx : Nat) (comp : Completed51Point) (hidx : idx < 63)
    (hd_bnd : -8 ≤ (ds.getD idx 0#8).toInt ∧ (ds.getD idx 0#8).toInt ≤ 8)
    (hcomp : Completed51Valid comp (edZSmul (radix16Eval (ds.drop (idx + 1))) P))
    (hcont_loop : idx ≠ 0 → ∀ nextComp : Completed51Point,
      Completed51Valid nextComp (edZSmul (radix16Eval (ds.drop idx)) P) →
      IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 1
        [VDec.IR.Val.i64 (BitVec.ofNat 64 (idx - 1)), VDec.IR.Val.i64 sret]
        (msState ab sret ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns
          (ptsTo (ab 0 + 1632#64) .full (completed51Bytes nextComp)) (ptsToUninit (ab 0 + 1792#64) 160)) Qtail)
    (hcont_done : idx = 0 → ∀ nextComp : Completed51Point,
      Completed51Valid nextComp (edZSmul (radix16Eval (ds.drop idx)) P) →
      IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 3 [VDec.IR.Val.i64 sret]
        (msState ab sret ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns
          (ptsTo (ab 0 + 1632#64) .full (completed51Bytes nextComp)) (ptsToUninit (ab 0 + 1792#64) 160)) Qtail) :
    IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 1
      [VDec.IR.Val.i64 (BitVec.ofNat 64 idx), VDec.IR.Val.i64 sret]
      (msState ab sret ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns
        (ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp)) (ptsToUninit (ab 0 + 1792#64) 160)) Qtail := by
  let z := radix16Eval (ds.drop (idx + 1))
  have h248 : ∀ k : Int, edAdd (edZSmul k P) (edZSmul k P) = edZSmul (2 * k) P :=
    fun k => edZSmul_double k hon
  refine IRReaches.step_block (b := edwardsMulScalar_ir_1) rfl ?_ (fun _ _ _ h => h)
  dsimp only [VDec.IR.wpBlock, List.reverse, List.reverseAux, msState]
  rw [ir1_ops_split]
  refine VDec.IR.wpOps.conseq
    (Q := ptsToUninit (ab 0 + 1344#64) 128 ∗ ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp) ∗
           ptsToUninit (ab 0 + 1792#64) 160 ∗
           (ptsTo (ab 0) .full (projNielsTableBytes ns) ∗ ptsTo (ab 0 + 1280#64) .full ds ∗
            ptsToUninit (ab 0 + 1472#64) 160 ∗ ptsToUninit sret 160 ∗
            ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo scalarPtr dqScalar sBytes))
    (by sep_perm) ?_
  apply mulScalar_double_round_ok ab hab comp (edZSmul z P) hcomp
  intro e1 c1 he1 hc1
  apply mulScalar_double_round_ok ab hab c1 (edZSmul (2 * z) P) (by rwa [h248] at hc1)
  intro e2 c2 he2 hc2
  apply mulScalar_double_round_ok ab hab c2 (edZSmul (4 * z) P)
    (by rw [h248, show 2 * (2 * z) = 4 * z by omega] at hc2; exact hc2)
  intro e3 c3 he3 hc3
  apply mulScalar_double_round_ok ab hab c3 (edZSmul (8 * z) P)
    (by rw [h248, show 2 * (4 * z) = 8 * z by omega] at hc3; exact hc3)
  intro e4 c4 he4 hc4
  dsimp only [finalEdOps, edwardsMulScalar_ir_1, List.drop]
  ir_alloca_split (ab 0 + 1792#64) [40, 40, 40, 40]
  ir_sep_rw [ptsTo_completed51_fields (ab 0 + 1632#64) .full c4]; simp only [BitVec.add_assoc]; ir_steps
  ms_mul ab, (ab 0 + 1792#64), 1632, 1752, c4.X, c4.T, hc4.1.1, hc4.1.2.2.2,
    (slot_bnd_of_userVa hab (off := 1792) (sz := 40)), hab, ex, hex_t, hex_fp
  ir_steps
  ms_mul ab, (ab 0 + 1832#64), 1672, 1712, c4.Y, c4.Z, hc4.1.2.1, hc4.1.2.2.1,
    (slot_bnd_of_userVa hab (off := 1832) (sz := 40)), hab, ey, hey_t, hey_fp
  ir_steps
  ms_mul ab, (ab 0 + 1872#64), 1712, 1752, c4.Z, c4.T, hc4.1.2.2.1, hc4.1.2.2.2,
    (slot_bnd_of_userVa hab (off := 1872) (sz := 40)), hab, ez, hez_t, hez_fp
  ir_steps
  ms_mul ab, (ab 0 + 1912#64), 1632, 1672, c4.X, c4.Y, hc4.1.1, hc4.1.2.1,
    (slot_bnd_of_userVa hab (off := 1912) (sz := 40)), hab, et, het_t, het_fp
  ir_steps
  let edAcc : Ed51Point := ⟨ex, ey, ez, et⟩
  have hed_val : Ed51Valid edAcc (edAdd (edZSmul (8 * z) P) (edZSmul (8 * z) P)) :=
    completed51_as_ed51_valid hc4 hex_t hex_fp hey_t hey_fp hez_t hez_fp het_t het_fp
  have hed_1792 := (ptsTo_ed51_fields (ab 0 + 1792#64) .full edAcc).symm
  have hcomp_fold := (ptsTo_completed51_fields (ab 0 + 1632#64) .full c4).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hed_1792 hcomp_fold
  ir_sep_rw [hed_1792, hcomp_fold]
  ir_sep_apply (bupd_uninit (ab 0 + 1632#64) (completed51Bytes c4) 160 (by simp [completed51Bytes]))
  have hargs : ∀ i, VDec.IR.envGet e4 (i + 232) =
      VDec.IR.envGet [.i64 sret, .i64 (BitVec.ofNat 64 idx)] i := fun i => by
    rw [show i + 232 = (i + 174) + 58 by omega, he4, show i + 174 = (i + 116) + 58 by omega, he3,
        show i + 116 = (i + 58) + 58 by omega, he2, he1]
  change IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 2
    [VDec.IR.envGet e4 (1 + 232), VDec.IR.envGet e4 (0 + 232)] _ Qtail
  rw [hargs 1, hargs 0]
  have hstep := radix16Eval_drop_step ds idx (by omega)
  exact IRReaches.conseq (by dsimp only [msState]; sep_cancel)
    (mulScalar_b2_ok ab sret ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns hab hon hns hds_len Qpost Qtail
      idx edAcc z hidx hd_bnd hed_val
      (fun hne nextComp hnext => hcont_loop hne nextComp (by rwa [← hstep] at hnext))
      (fun heq nextComp hnext => hcont_done heq nextComp (by rwa [← hstep] at hnext)))

include hab hout_bnd hon hns hds_len hds_bnds in
private theorem mulScalar_b1_loop_ok (Qpost Qtail : List VDec.IR.Val → SepProp) :
    ∀ (idx : Nat) (comp : Completed51Point), idx < 63 →
      Completed51Valid comp (edZSmul (radix16Eval (ds.drop (idx + 1))) P) →
      (Qpost [] = msPost ab sret ptPtr scalarPtr dqPt dqScalar pt sBytes (edZSmul (radix16Eval ds) P)) →
      IRReaches edwardsMulScalarIR (mulScalarCallees pl) ab Qpost 1
        [VDec.IR.Val.i64 (BitVec.ofNat 64 idx), VDec.IR.Val.i64 sret]
        (msState ab sret ptPtr scalarPtr dqPt dqScalar pt sBytes ds ns
          (ptsTo (ab 0 + 1632#64) .full (completed51Bytes comp)) (ptsToUninit (ab 0 + 1792#64) 160)) Qtail := by
  intro idx; induction idx with
  | zero =>
    intro comp hidx hcomp hQ
    exact mulScalar_b1_step_ok ab sret ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns hab hon hns hds_len
      Qpost Qtail 0 comp hidx (hds_bnds 0 (by omega)) hcomp (fun h => absurd rfl h)
      (fun _ nextComp hnext => mulScalar_b3_ok ab sret ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns
        hab hout_bnd hns hds_len Qpost Qtail nextComp (edZSmul (radix16Eval ds) P) (by simpa using hnext) hQ)
  | succ idx' ih =>
    intro comp hidx hcomp hQ
    exact mulScalar_b1_step_ok ab sret ptPtr scalarPtr dqPt dqScalar pt P sBytes ds ns hab hon hns hds_len
      Qpost Qtail (idx' + 1) comp hidx (hds_bnds (idx' + 1) (by omega)) hcomp
      (fun _ nextComp hnext => ih nextComp (by omega) hnext hQ) (fun _ => by omega)

end MulScalarBlocks

/-- `AbiCallOk` contract for `<&EdwardsPoint as Mul<&Scalar>>::mul`. -/
theorem edwards_mul_scalar_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hven : ∀ off ∈ mulScalarCallOffsets,
      pl.veneerAt rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none := by
      decide)
    (hproj_from : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projLookupFromSym) ctx (projLookupFromSpec dst src dIn p Q))
    (hproj_sel : ∀ dst tPtr dTab tab Q d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
        ctx (projLookupSelectSpec dst tPtr dTab tab Q d))
    (hadd_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id)
      ctx (edwardsMulScalarSpec outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes) := by
  have hdup : ctx ⊢ ctx ∗ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hro_one)
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hven' : ∀ r ∈ mulScalarAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = r.target → pl.veneerAt mulScalarAtom.id r.offset = none :=
    fun r hr hk _ => hven r.offset (mulScalar_relocs_mem r hr hk)
  have hcallees : CalleeAbiEnv onExit mulScalarAtom pl ctx 2480
      edwardsMulScalarMachCFG.symSigs (mulScalarCallees pl) edwardsMulScalarMachCFG.sretSyms :=
    calleeAbiEnv_ofList fun i _ h => by
      match i with
      | 0 =>
        cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven' r hr hk rfl)
          (by rintro _ ⟨_, _, _, _, _, rfl⟩; exact ⟨_, rfl, {}, by dsimp [projDoubleSpec]; decide, hdouble _ _ _ _ _⟩)
      | 1 =>
        cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven' r hr hk rfl)
          (by rintro _ ⟨_, _, _, _, _, _, _, rfl⟩; exact ⟨_, rfl, {}, by dsimp [fe51MulSpec]; decide, hmul _ _ _ _ _ _ _⟩)
      | 2 =>
        cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven' r hr hk rfl)
          (by rintro _ ⟨_, _, _, _, _, rfl⟩; exact ⟨_, rfl, {}, by dsimp [projLookupFromSpec]; decide, hproj_from _ _ _ _ _⟩)
      | 3 =>
        cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hven' r hr hk rfl)
          (by rintro _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact ⟨_, rfl, {}, by dsimp [edAddProjNielsSpec]; decide, hadd_proj _ _ _ _ _ _ _ _ _⟩)
      | 4 =>
        cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hven' r hr hk rfl)
          (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; exact ⟨_, rfl, {}, by dsimp [projLookupSelectSpec]; decide, hproj_sel _ _ _ _ _ _⟩)
      | 5 =>
        cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hven' r hr hk rfl)
          (by rintro _ ⟨_, _, _, _, rfl⟩; exact ⟨_, rfl, {}, by dsimp [scalarAsRadix16Spec]; decide,
                AbiCallOk.mono_ctx hcode_radix16 (scalar_as_radix_16_atom_ok onExit pl _ _ _ _)⟩)
      | 6 => cases h; exact calleeEntryOk_data
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack
    mulScalarAtom edwardsMulScalarMachCFG edwardsMulScalarHints edwardsMulScalarIR (mulScalarCallees pl)
    (AbiSpec.withPersCtx (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
      (edwardsMulScalarSpec outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes))
    2 0 2480 hcode edwardsMulScalar_decompiled edwardsMulScalar_all64 rfl rfl rfl
    (by dsimp [AbiSpec.withPersCtx, edwardsMulScalarSpec]; decide) {} hcallees ?_
  apply irFnOk_abiSret2; intro ab sret a0 a1
  have halloc : allocasUninit ab edwardsMulScalarIR.allocas 0 = ptsToUninit (ab 0) 1952 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, edwardsMulScalarSpec]; rw [halloc]
  ir_sep_apply (roDataAtomLoaded_ptsTo_bounds (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom) (pl := pl) rfl (by decide))
  ir_pure_left ⟨_hro_al, _hro_bnd⟩
  ir_pure_left ⟨rfl, rfl, rfl, hpt_val, hs_len, hs_lt, hout_bnd, hpt_bnd, hscalar_bnd⟩
  have hon : edOnCurve P = true := hpt_val.2.1
  refine IRReaches.conseq
    (P' := ptsToUninit (ab 0) 1952 ∗
           ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded
             lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.bytes ∗
           ptsToUninit sret 160 ∗ ptsTo a0 dqPt (ed51Bytes pt) ∗ ptsTo a1 dqScalar sBytes)
    (by sep_cancel) (IRReaches.ptsToUninit_va_bound (len := 1952) (by decide) fun hab => ?_)
  ir_alloca_split (ab 0) [8, 1272, 64, 128, 16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 160, 160]
  ir_enter; ir_steps
  ir_alloca_reclaim (ab 0) 1280
  ir_call (projLookupFromSpec (ab 0) a0 dqPt pt P)
  rotate_left 1; exact ⟨rfl, rfl, hpt_val, by simpa using slot_bnd_of_userVa hab (off := 0) (sz := 1280), hpt_bnd⟩
  ir_exists ns; ir_pure_left hns; ir_steps
  ir_call (scalarAsRadix16Spec (ab 0 + 1280#64) a1 dqScalar sBytes)
  rotate_left 1; exact ⟨rfl, rfl, hs_len, slot_bnd_of_userVa hab (off := 1280) (sz := 64), hscalar_bnd⟩
  obtain ⟨hds_len, hds_bnds, hds_eval⟩ :=
    scalarAsRadix16_props hs_len (byte31_lt_128_of_leBytesToNat_lt_two_pow_255 hs_len hs_lt)
  let ds := scalarAsRadix16 sBytes
  have hds63 := ptsTo_bytes_split_at (ab 0 + 1280#64) .full ds 63 (by rw [hds_len]; omega)
    (by rw [hds_len]; exact slot_bnd_of_userVa hab (off := 1280) (sz := 64))
  have hro_id : pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id = (mulScalarCallees pl).symAddr 6 := by
    simp [mulScalarCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, edwardsMulScalarMachCFG,
      AtomSep.ObjLink.LinkPlacement.targetBase]; rfl
  rw [lanon_0Atom_bytes_eq, hro_id]
  ir_sep_rw [fe51Bytes_ptsTo16_eq ((mulScalarCallees pl).symAddr 6) .discarded fe51One, hds63]
  simp only [BitVec.add_assoc]; ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have h1472_zero := ptsTo_ed51_fe51EdZero_16 (ab 0 + 1472#64) .full
  have hds63_join := hds63.symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1472_zero hds63_join
  ir_sep_rw [h1472_zero, hds63_join]
  have hd63_bnd := hds_bnds 63 (by decide)
  ir_call (projLookupSelectSpec (ab 0 + 1792#64) (ab 0) .full ns P (ds.getD 63 0#8))
  rotate_left 1; exact ⟨rfl, rfl, trunc8_zext32_zext8 _, hd63_bnd.1, hd63_bnd.2, hon, hns,
    slot_bnd_of_userVa hab (off := 1792) (sz := 160), by simpa using slot_bnd_of_userVa hab (off := 0) (sz := 1280)⟩
  ir_exists sel63; ir_pure_left hsel63; ir_steps
  apply EdwardsTablesFromBase.wpOps_call_edAddProjNiels
    (dst := ab 0 + 1632#64) (sPtr := ab 0 + 1472#64) (oPtr := ab 0 + 1792#64)
    (dqS := .full) (dqO := .full) (p := fe51EdZero) (n := sel63)
    fe51EdZero_valid hsel63
    (slot_bnd_of_userVa hab (off := 1632) (sz := 160)) (slot_bnd_of_userVa hab (off := 1472) (sz := 160))
    (slot_bnd_of_userVa hab (off := 1792) (sz := 160)) (hargs := rfl) (hent := by sep_cancel; exact Entails.rfl)
  intro comp63 hcomp63_raw
  have hcomp63 : Completed51Valid comp63 (edZSmul (radix16Eval (ds.drop 63)) P) := by
    rwa [edZSmul_init_63 ds P hds_len hd63_bnd hon] at hcomp63_raw
  ir_sep_apply (bupd_uninit (ab 0 + 1472#64) (ed51Bytes fe51EdZero) 160 (EdwardsDefs.length_ed51Bytes fe51EdZero))
  ir_sep_apply (bupd_uninit (ab 0 + 1792#64) (projNiels51Bytes sel63) 160 (EdwardsDefs.length_projNiels51Bytes sel63))
  ir_steps
  have hsmul_eq : edZSmul (radix16Eval ds) P = edSmul (leBytesToNat sBytes) P := by
    rw [hds_eval, edZSmul_eq_edSmul (by omega) hon]
  exact IRReaches.conseq (by dsimp only [msState]; sep_cancel)
    (mulScalar_b1_loop_ok ab sret a0 a1 dqPt dqScalar pt P sBytes ds ns
      hab hout_bnd hon hns hds_len hds_bnds _ _ 62 comp63 (by decide) hcomp63
      (by ir_abi_simp; rw [hsmul_eq]))

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar
