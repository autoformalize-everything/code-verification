/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow -- proof-setup: allow-public-import
import GeneratedLean.VDec.Field51Pow2kDecomp
import GeneratedLean.VDec.Field51Pow22501Decomp
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs

/-!
# Verification of `FieldElement51::{pow2k, pow22501}` (`Field51Pow`)

Proves `0-sorry` `AbiCallOk` contracts for iterated field squaring and exponentiation by
$2^{250} - 1$ in `curve25519-dalek` (`LibsignalBinary`):
1. `FieldElement51::pow2k` (`fe51_pow2k_atom_ok`, `fe51_pow2k_sym_ok`), and
2. `FieldElement51::pow22501` (`fe51_pow22501_atom_ok`, `fe51_pow22501_sym_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Field51Pow

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac AbiCallOk ptsTo ptsToUninit ptsToU64 ptsToU128 emp sepExists
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt AtomVeneersLoaded abiCallOk_of_fnSpecAt_conseq
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  fe51PtsToPair64 fe51Bytes_eq_ptsToPair64 fe51Bytes_split_pair64 fe51Uninit40_pair64
  fe51PtsToQ fe51Bytes_eq_ptsToQ fe51Bytes_split_q fe51_reclaim ab_slot_bnd
  atomVeneersLoaded_of_offsets sret2_readArgs c2_readArgs wpOps_call_fe51Mul
)
open VerifiedLibraries.Common (p25519 fpMul fpSq fpPow)
open LibsignalBinary.Generated.Crypto (
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes fe51ToFp fe51ToFp_mod_p Fe51Tight Fe51Wide
  fe51MulSym fe51Pow2kSym pow22501CallOffsets
  iterFpSq fpPow_eq_pow_mod iterFpSq_fpPow fpMul_fpPow_add
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow (
  pair128 umh colStep colStep_props mul19_toNat extr51_toNat and51_pair128
  mulCol0 mulCol1 mulCol2 mulCol3 mulCol4 mulCols_mod_p25519 radix51_carry_chain
  sqCol_sum fe51_mul_atom_ok
)
open GeneratedLean.VDec.Field51Pow2kDecomp (
  field51Pow2kMachCFG field51Pow2kHints field51Pow2kIR field51Pow2k_decompiled
  field51Pow2k_ir_0 field51Pow2k_ir_1 field51Pow2k_ir_2 field51Pow2k_ir_3
)
open GeneratedLean.VDec.Field51Pow22501Decomp (
  field51Pow22501MachCFG field51Pow22501Hints field51Pow22501IR field51Pow22501_decompiled
  field51Pow22501_ir_0 field51Pow22501_ir_1 field51Pow22501_ir_2
)

/-! ## 1. `FieldElement51::pow2k` (`fe51_pow2k_atom_ok`) -/

private abbrev mulAtom :=
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom

private abbrev pow2kAtom :=
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom

private abbrev pow22501Atom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom

private abbrev pow2kCfg (pl : LinkPlacement) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl field51Pow2kMachCFG field51Pow2kHints 0 .sysv

private abbrev pow22501Cfg (pl : LinkPlacement) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl field51Pow22501MachCFG field51Pow22501Hints 224 .sysv

private def sqCol (xd yd xp yp xq yq : BitVec 64) : BitVec 64 × BitVec 64 :=
  let pqlo := xp * yp + xq * yq
  let pqhi := AtomSep.adcVal (umh xp yp) (umh xq yq) (AtomSep.addPState (xp * yp) (xq * yq)).c
  let pqhi2 := ((pqhi ++ pqlo) >>> 63).truncate 64
  let pqlo2 := pqlo <<< 1
  (AtomSep.adcVal pqhi2 (umh xd yd) (AtomSep.addPState (xd * yd) pqlo2).c, xd * yd + pqlo2)

private def fe51SqStep (cur : Fe51) : Fe51 :=
  let l3_19 := cur.l3 * 19#64
  let l4_19 := cur.l4 * 19#64
  let s0 := sqCol cur.l0 cur.l0 cur.l1 l4_19 cur.l2 l3_19
  let s1 := sqCol l3_19 cur.l3 cur.l0 cur.l1 cur.l2 l4_19
  let s2 := sqCol cur.l1 cur.l1 cur.l0 cur.l2 l3_19 cur.l4
  let s3 := sqCol l4_19 cur.l4 cur.l0 cur.l3 cur.l1 cur.l2
  let s4 := sqCol cur.l2 cur.l2 cur.l0 cur.l4 cur.l1 cur.l3
  let p1 := colStep s1.1 s1.2 (((s0.1 ++ s0.2) >>> 51).truncate 64)
  let p2 := colStep s2.1 s2.2 p1.1
  let p3 := colStep s3.1 s3.2 p2.1
  let p4 := colStep s4.1 s4.2 p3.1
  let w := (s0.2 &&& 0x7ffffffffffff#64) + p4.1 * 19#64
  ⟨w &&& 0x7ffffffffffff#64,
   (p1.2 &&& 0x7ffffffffffff#64) + (w >>> 51),
   p2.2 &&& 0x7ffffffffffff#64,
   p3.2 &&& 0x7ffffffffffff#64,
   p4.2 &&& 0x7ffffffffffff#64⟩

private def iterFe51Sq : Nat → Fe51 → Fe51
  | 0, cur => cur
  | k + 1, cur => iterFe51Sq k (fe51SqStep cur)

private theorem pair128_sqCol {xd yd xp yp xq yq : BitVec 64}
    (hpq : xp.toNat * yp.toNat + xq.toNat * yq.toNat < 2 ^ 127)
    (hb : xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) < 2 ^ 128) :
    pair128 (sqCol xd yd xp yp xq yq).1 (sqCol xd yd xp yp xq yq).2 =
      xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) := by
  have h := sqCol_sum hpq hb
  change pair128 (Arm64.AddWithCarry64 _ _ _).1 _ = _ at h
  simp only [AtomSep.AddWithCarry64_eq] at h
  exact h

private theorem fe51SqStep_sound {cur : Fe51} (hwide : Fe51Wide cur) :
    Fe51Tight (fe51SqStep cur) ∧ fe51ToFp (fe51SqStep cur) = fpSq (fe51ToFp cur) := by
  rcases hwide with ⟨hc0, hc1, hc2, hc3, hc4⟩
  have hm3 := mul19_toNat hc3
  have hm4 := mul19_toNat hc4
  have hml {u v : Nat} (hu : u < 2 ^ 54) (hv : v < 2 ^ 54) : u * v < 2 ^ 108 := by
    simpa [← Nat.pow_add] using Nat.mul_lt_mul'' hu hv
  have hm19 {u v : Nat} (hu : u < 2 ^ 54) (hv : v < 2 ^ 54) : u * (19 * v) < 19 * 2 ^ 108 := by
    have := hml hu hv; rw [← Nat.mul_assoc, Nat.mul_comm u 19, Nat.mul_assoc]; omega
  have hm19c (x y : Nat) : x * (19 * y) = y * (19 * x) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm x 19, Nat.mul_comm y 19,
        Nat.mul_assoc 19, Nat.mul_comm x y, ← Nat.mul_assoc]
  have b00 := hml hc0 hc0; have b14 := hm19 hc1 hc4; have b23 := hm19 hc2 hc3
  have b33 := hm19 hc3 hc3; have b01 := hml hc0 hc1; have b24 := hm19 hc2 hc4
  have b11 := hml hc1 hc1; have b02 := hml hc0 hc2; have b34 := hm19 hc3 hc4
  have b44 := hm19 hc4 hc4; have b03 := hml hc0 hc3; have b12 := hml hc1 hc2
  have b22 := hml hc2 hc2; have b04 := hml hc0 hc4; have b13 := hml hc1 hc3
  have hS0 : mulCol0 cur cur < 77 * 2 ^ 108 := by
    unfold mulCol0; rw [hm19c cur.l4.toNat, hm19c cur.l3.toNat]; omega
  have hS1 : mulCol1 cur cur < 59 * 2 ^ 108 := by
    unfold mulCol1; rw [hm19c cur.l4.toNat, Nat.mul_comm cur.l1.toNat]; omega
  have hS2 : mulCol2 cur cur < 41 * 2 ^ 108 := by
    unfold mulCol2; rw [hm19c cur.l4.toNat, Nat.mul_comm cur.l2.toNat]; omega
  have hS3 : mulCol3 cur cur < 23 * 2 ^ 108 := by
    unfold mulCol3; rw [Nat.mul_comm cur.l3.toNat, Nat.mul_comm cur.l2.toNat]; omega
  have hS4 : mulCol4 cur cur < 5 * 2 ^ 108 := by
    unfold mulCol4; rw [Nat.mul_comm cur.l4.toNat, Nat.mul_comm cur.l3.toNat]; omega
  let l3_19 := cur.l3 * 19#64
  let l4_19 := cur.l4 * 19#64
  let s0 := sqCol cur.l0 cur.l0 cur.l1 l4_19 cur.l2 l3_19
  let s1 := sqCol l3_19 cur.l3 cur.l0 cur.l1 cur.l2 l4_19
  let s2 := sqCol cur.l1 cur.l1 cur.l0 cur.l2 l3_19 cur.l4
  let s3 := sqCol l4_19 cur.l4 cur.l0 cur.l3 cur.l1 cur.l2
  let s4 := sqCol cur.l2 cur.l2 cur.l0 cur.l4 cur.l1 cur.l3
  have hs0 : pair128 s0.1 s0.2 = mulCol0 cur cur := by
    dsimp only [s0, l3_19, l4_19]
    rw [pair128_sqCol (by rw [hm4, hm3]; omega) (by rw [hm4, hm3]; omega), hm4, hm3]
    unfold mulCol0; rw [hm19c cur.l4.toNat, hm19c cur.l3.toNat]; omega
  have hq0 : (((s0.1 ++ s0.2) >>> 51).truncate 64).toNat = mulCol0 cur cur / 2 ^ 51 := by
    rw [extr51_toNat _ _ (by rw [hs0]; omega), hs0]
  have hr0 : (s0.2 &&& 0x7ffffffffffff#64).toNat = mulCol0 cur cur % 2 ^ 51 := by
    rw [and51_pair128 s0.1, hs0]
  have hs1 : pair128 s1.1 s1.2 = mulCol1 cur cur := by
    dsimp only [s1, l3_19, l4_19]
    rw [pair128_sqCol (by rw [hm4]; omega)
        (by rw [hm3, hm4, Nat.mul_comm (19 * _)]; omega), hm3, hm4]
    unfold mulCol1
    rw [Nat.mul_comm (19 * _), hm19c cur.l4.toNat, Nat.mul_comm cur.l1.toNat]
    omega
  have ⟨hq1, hr1⟩ := colStep_props hs1 hq0 (by omega)
  have hs2 : pair128 s2.1 s2.2 = mulCol2 cur cur := by
    have h34 : (19 * cur.l3.toNat) * cur.l4.toNat = cur.l3.toNat * (19 * cur.l4.toNat) := by
      rw [Nat.mul_comm 19, Nat.mul_assoc]
    dsimp only [s2, l3_19]
    rw [pair128_sqCol (by rw [hm3, h34]; omega) (by rw [hm3, h34]; omega), hm3, h34]
    unfold mulCol2; rw [hm19c cur.l4.toNat, Nat.mul_comm cur.l2.toNat]; omega
  have ⟨hq2, hl2⟩ := colStep_props hs2 hq1 (by omega)
  have hs3 : pair128 s3.1 s3.2 = mulCol3 cur cur := by
    dsimp only [s3, l4_19]
    rw [pair128_sqCol (by omega) (by rw [hm4, Nat.mul_comm (19 * _)]; omega), hm4]
    unfold mulCol3
    rw [Nat.mul_comm (19 * _), Nat.mul_comm cur.l3.toNat, Nat.mul_comm cur.l2.toNat]
    omega
  have ⟨hq3, hl3⟩ := colStep_props hs3 hq2 (by omega)
  have hs4 : pair128 s4.1 s4.2 = mulCol4 cur cur := by
    dsimp only [s4]
    rw [pair128_sqCol (by omega) (by omega)]
    unfold mulCol4; rw [Nat.mul_comm cur.l4.toNat, Nat.mul_comm cur.l3.toNat]; omega
  have ⟨hq4, hl4⟩ := colStep_props hs4 hq3 (by omega)
  have hcc := radix51_carry_chain (out := fe51SqStep cur)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hr0 hr1 hl2 hl3 hl4 hq4 rfl rfl
  exact ⟨hcc.1, by rw [hcc.2, mulCols_mod_p25519]; rfl⟩

private theorem iterFe51Sq_sound {k : Nat} (hk : 0 < k) {fe : Fe51} (hw : Fe51Wide fe) :
    Fe51Tight (iterFe51Sq k fe) ∧ fe51ToFp (iterFe51Sq k fe) = iterFpSq k (fe51ToFp fe) := by
  induction k generalizing fe with
  | zero => omega
  | succ m ih =>
    have h1 := fe51SqStep_sound hw
    cases m with
    | zero =>
      rw [iterFe51Sq.eq_2, iterFe51Sq.eq_1, iterFpSq.eq_2, iterFpSq.eq_1]
      refine ⟨h1.1, ?_⟩
      rw [h1.2]; unfold fpSq fpMul
      exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by unfold p25519; decide))).symm
    | succ m' =>
      have h2 := ih (Nat.succ_pos m') h1.1.toWide
      rw [iterFe51Sq.eq_2, iterFpSq.eq_2]
      exact ⟨h2.1, by rw [h2.2, h1.2]⟩

private abbrev fe51Pow2kCallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    CallSpec :=
  CallSpec.sret2 (stackNeed := 96)
    (pre := fun x8 x0 x1 =>
      ⌜x8 = outPtr ∧ x0 = inPtr ∧ x1.truncate 32 = BitVec.ofNat 32 k ∧
        0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe⌝ ∗
      ptsToUninit outPtr 40 ∗ ptsTo inPtr dqIn (fe51Bytes fe))
    (post := fun _ _ _ =>
      (sepExists fun out : Fe51 =>
        ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
        ptsTo outPtr .full (fe51Bytes out)) ∗ ptsTo inPtr dqIn (fe51Bytes fe))

private theorem fe51_pow2k_v2_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    CodeAtomLoaded pow2kAtom pl ⊢
      FnSpecAt onExit (pl.atomAddr pow2kAtom.id)
        (fe51Pow2kCallSpec outPtr inPtr dqIn fe k) := by
  refine VDec.V2.liftFn_sound_decompiled_noRelocs
    pow2kAtom field51Pow2kMachCFG field51Pow2kHints field51Pow2kIR
    (fe51Pow2kCallSpec outPtr inPtr dqIn fe k)
    AtomSep.Entails.rfl field51Pow2k_decompiled ?_
    (hchkSpec := by dsimp only [fe51Pow2kCallSpec, CallSpec.sret2]; decide)
  dsimp only [fe51Pow2kCallSpec]
  v2_start as [#hctx [%hp [hout hin]]]
  rcases hp with ⟨rfl, rfl, hk32, hk_pos, hk_lt, hwide⟩
  iDestruct (AtomSep.Entails.of_eq (fe51Uninit40_pair64 a0)) with [hout] as [ho0 [ho16 ho32]]
  iDestruct (fe51Bytes_split_pair64 a1 dqIn fe) with [hin] as [hi0 [hi8 [hi16 [hi24 hi32]]]]
  wp_steps_dag
  rw [show a1 + BitVec.ofNat 64 (16 + 8) = (a1 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  wp_steps_dag
  dsimp only [field51Pow2k_ir_0]; wp_jump
  rw [show (19#32 : BitVec 32).zeroExtend 64 = 19#64 from rfl]
  obtain ⟨m0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
  let post : List VDec.IR.Val → SepProp := fun _ =>
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq (m0 + 1) (fe51ToFp fe)⌝ ∗
      ptsTo a0 .full (fe51Bytes out)) ∗ ptsTo a1 dqIn (fe51Bytes fe)
  let blkWp (bid : Nat) (args : List VDec.IR.Val) : SepProp :=
    VDec.V2.wpBlock onExit (pow2kCfg pl) field51Pow2kIR allocaBase (fun r => post r ∗ emp) bid args post
  let b1Args (c : Fe51) (k64 : BitVec 64) : List VDec.IR.Val :=
    [.i64 c.l3, .i64 19#64, .i64 c.l4, .i64 c.l0, .i64 c.l2, .i64 c.l1, .i64 k64, .i64 a0]
  suffices hloop : ∀ (rem : Nat) (cur : Fe51) (k64 : BitVec 64),
      rem + 1 < 2 ^ 32 → k64.truncate 32 = BitVec.ofNat 32 (rem + 1) →
      (Fe51Tight (iterFe51Sq (rem + 1) cur) ∧
        fe51ToFp (iterFe51Sq (rem + 1) cur) = iterFpSq (m0 + 1) (fe51ToFp fe)) →
      (ptsToUninit a0 16 ∗ ptsToUninit (a0 + 16#64) 16 ∗ ptsToUninit (a0 + 32#64) 8 ∗
       ptsTo a1 dqIn (Arm64.leBytes64 fe.l0) ∗ ptsTo (a1 + 8#64) dqIn (Arm64.leBytes64 fe.l1) ∗
       ptsTo (a1 + 16#64) dqIn (Arm64.leBytes64 fe.l2) ∗
       ptsTo (a1 + BitVec.ofNat 64 (16 + 8)) dqIn (Arm64.leBytes64 fe.l3) ∗
       ptsTo (a1 + 32#64) dqIn (Arm64.leBytes64 fe.l4)) ⊢
        blkWp 1 (b1Args cur k64) by
    iApply (hloop m0 fe a2 hk_lt hk32 (iterFe51Sq_sound hk_pos hwide)); iFrame
  have hbody : ∀ (cur : Fe51) (k64 : BitVec 64) (Q : AtomSep.SepProp),
      (Arm64.ConditionHolds .NE (AtomSep.subPState (k64.truncate 32) 1#32) = true →
        Q ⊢ blkWp 1 (b1Args (fe51SqStep cur) ((k64.truncate 32 - 1#32).zeroExtend 64))) →
      (Arm64.ConditionHolds .NE (AtomSep.subPState (k64.truncate 32) 1#32) = false →
        Q ⊢ blkWp 4
          [.i64 a0, .i64 (fe51SqStep cur).l0, .i64 (fe51SqStep cur).l1,
           .i64 (fe51SqStep cur).l2, .i64 (fe51SqStep cur).l3, .i64 (fe51SqStep cur).l4]) →
      Q ⊢ blkWp 1 (b1Args cur k64) := by
    intro cur k64 Q hTrue hFalse
    iStart as hQ'
    dsimp only [blkWp, b1Args]
    wp_steps_dag; dsimp only [field51Pow2k_ir_1]; wp_jump
    wp_steps_dag; dsimp only [field51Pow2k_ir_2]; wp_jump
    wp_steps_dag; dsimp only [field51Pow2k_ir_3]
    have hmod : (1 % 64 : Nat) = 1 ∧ (51 % 64 : Nat) = 51 ∧ (63 % 64 : Nat) = 63 := ⟨rfl, rfl, rfl⟩
    have hs0 : (d12, d9) = sqCol cur.l0 cur.l0 cur.l1 (cur.l4 * 19#64) cur.l2 (cur.l3 * 19#64) := by
      simp only [sqCol, umh, hd12, hd11, hd9, hd8, hd7, hd5, hd4, hd3, hd2, hd1, hd0, hmod]
    have hs1 : (d21, d20) = sqCol (cur.l3 * 19#64) cur.l3 cur.l0 cur.l1 cur.l2 (cur.l4 * 19#64) := by
      simp only [sqCol, umh, hd21, hd20, hd19, hd18, hd16, hd15, hd14, hd10, hd6, hd1, hd0, hmod]
    have hs2 : (d35, d29) = sqCol cur.l1 cur.l1 cur.l0 cur.l2 (cur.l3 * 19#64) cur.l4 := by
      simp only [sqCol, umh, hd35, hd29, hd28, hd27, hd26, hd25, hd24, hd23, hd22, hd17, hd0, hmod]
    have hs3 : (d42, d41) = sqCol (cur.l4 * 19#64) cur.l4 cur.l0 cur.l3 cur.l1 cur.l2 := by
      simp only [sqCol, umh, hd42, hd41, hd40, hd39, hd37, hd36, hd33, hd32, hd30, hd1, hmod]
    have hs4 : (d48, d47) = sqCol cur.l2 cur.l2 cur.l0 cur.l4 cur.l1 cur.l3 := by
      simp only [sqCol, umh, hd48, hd47, hd46, hd45, hd44, hd43, hd38, hd34, hd31, hmod]
    have hc1 : (d51, d49) = colStep d21 d20 d13 := by simp only [colStep, hd51, hd50, hd49, hmod]
    have hc2 : (d54, d52) = colStep d35 d29 d51 := by simp only [colStep, hd54, hd53, hd52, hmod]
    have hc3 : (d57, d55) = colStep d42 d41 d54 := by simp only [colStep, hd57, hd56, hd55, hmod]
    have hc4 : (d61, d59) = colStep d48 d47 d57 := by simp only [colStep, hd61, hd60, hd59, hmod]
    have hsq : Fe51.mk d66 d65 d63 d58 d64 = fe51SqStep cur := by
      dsimp only [fe51SqStep]
      rw [← hs0, ← hs1, ← hs2, ← hs3, ← hs4]; dsimp only
      rw [← hmod.2.1, ← hd13, ← hc1, ← hc2, ← hc3, ← hc4]; dsimp only
      rw [← hd62, ← hd66, ← hd65, ← hd63, ← hd58, ← hd64]
    rw [← hsq] at hTrue hFalse; dsimp only [b1Args] at hTrue hFalse
    wp_branch hcond
    · iApply (hTrue hcond); iExact hQ'
    · iApply (hFalse hcond); iExact hQ'
  intro rem; induction rem with
  | zero =>
    intro cur k64 _ hk32' hres'
    refine hbody cur k64 _ (fun hne => ?_) (fun _ => ?_)
    · rw [hk32'] at hne; exact absurd hne (by decide)
    · iStart as [ho0 [ho16 [ho32 [hi0 [hi8 [hi16 [hi24 hi32]]]]]]]
      dsimp only [blkWp]
      wp_steps_dag; wp_ret
      have hp24 (p : BitVec 64) : (p + 16#64) + 8#64 = p + BitVec.ofNat 64 (16 + 8) := by
        rw [BitVec.add_assoc]; rfl
      dsimp only [post]
      iSplitR [hi0 hi8 hi16 hi24 hi32]
      · iExists (fe51SqStep cur)
        iSplitL []; · iPureIntro; exact hres'
        rw [fe51Bytes_eq_ptsToPair64]; dsimp only [fe51PtsToPair64]; rw [hp24 a0]; iFrame
      · rw [fe51Bytes_eq_ptsToPair64]; dsimp only [fe51PtsToPair64]; rw [hp24 a1]; iFrame
  | succ m ih =>
    intro cur k64 hlt' hk32' hres'
    refine hbody cur k64 _ (fun _ => ?_) (fun hne => ?_)
    · have hk' : ((k64.truncate 32 - 1#32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 (m + 1) := by
        rw [hk32', BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
            BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq,
            show m + 2 = (m + 1) + 1 from rfl, BitVec.ofNat_add, BitVec.add_sub_cancel]
      exact ih (fe51SqStep cur) ((k64.truncate 32 - 1#32).zeroExtend 64) (by omega) hk' hres'
    · exfalso
      rw [hk32', AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hne
      have ht := congrArg BitVec.toNat hne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt (by decide)] at ht
      omega

theorem fe51_pow2k_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id)
      (CodeAtomLoaded
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
        pl)
      (fe51Pow2kSpec outPtr inPtr dqIn fe k) := by
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => AtomSep.Entails.rfl)
    (fe51_pow2k_v2_ok onExit pl outPtr inPtr dqIn fe k)
  dsimp only [fe51Pow2kSpec, fe51Pow2kCallSpec, CallSpec.sret2]
  rw [sret2_readArgs]
  dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iStart as [%hp [hout hin]]
  rcases hp with ⟨hx8, hx0, hx1, hk1, hk2, hw, _, _⟩
  iSplitL []; · iPureIntro; exact ⟨hx8, hx0, hx1, hk1, hk2, hw⟩
  iFrame

#derive_fn_specs sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k"
  from fe51_pow2k_atom_ok as fe51_pow2k_sym_ok

/-! ## 2. `FieldElement51::pow22501` (`fe51_pow22501_atom_ok`) -/

private theorem uninit760_entry (p : BitVec 64) :
    ptsToUninit p 760 =
      (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40 ∗
       ptsToUninit (p + 120#64) 40 ∗ ptsToUninit (p + 160#64) 40 ∗
       ptsToUninit (p + 200#64) 520 ∗ ptsToUninit (p + 720#64) 40) := by
  rw [show (760 : Nat) = 40 + (40 + (40 + (40 + (40 + (520 + 40))))) from rfl]
  iterate 6 (rw [AtomSep.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit_4x40 (p : BitVec 64) (off tail : Nat) (h : 160 + tail ≤ 2 ^ 64) :
    ptsToUninit (p + BitVec.ofNat 64 off) (160 + tail) =
      (ptsToUninit (p + BitVec.ofNat 64 off) 40 ∗
       ptsToUninit (p + BitVec.ofNat 64 (off + 40)) 40 ∗
       ptsToUninit (p + BitVec.ofNat 64 (off + 80)) 40 ∗
       ptsToUninit (p + BitVec.ofNat 64 (off + 120)) 40 ∗
       ptsToUninit (p + BitVec.ofNat 64 (off + 160)) tail) := by
  rw [show 160 + tail = 40 + (40 + (40 + (40 + tail))) by omega]
  iterate 4 (rw [AtomSep.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem uninit_j2 (p : BitVec 64) :
    ptsToUninit p 80 = (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40) :=
  AtomSep.ptsToUninit_add (n := 40) (m := 40) (by decide)

private theorem uninit_j3 (p : BitVec 64) (off : Nat) :
    ptsToUninit (p + BitVec.ofNat 64 off) 120 =
      (ptsToUninit (p + BitVec.ofNat 64 off) 40 ∗
       ptsToUninit (p + BitVec.ofNat 64 (off + 40)) 40 ∗
       ptsToUninit (p + BitVec.ofNat 64 (off + 80)) 40) := by
  rw [show (120 : Nat) = 40 + (40 + 40) from rfl]
  iterate 2 (rw [AtomSep.ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem uninit_j4 (p : BitVec 64) (off : Nat) :
    ptsToUninit (p + BitVec.ofNat 64 off) 160 =
      (ptsToUninit (p + BitVec.ofNat 64 off) 40 ∗
       ptsToUninit (p + BitVec.ofNat 64 (off + 40)) 40 ∗
       ptsToUninit (p + BitVec.ofNat 64 (off + 80)) 40 ∗
       ptsToUninit (p + BitVec.ofNat 64 (off + 120)) 40) := by
  rw [show (160 : Nat) = 40 + (40 + (40 + 40)) from rfl]
  iterate 3 (rw [AtomSep.ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem uninit760_reassemble (p : BitVec 64) :
    ptsToUninit p 760 =
      (ptsToUninit p 80 ∗ ptsToUninit (p + 80#64) 40 ∗ ptsToUninit (p + 120#64) 40 ∗
       ptsToUninit (p + 160#64) 120 ∗ ptsToUninit (p + 280#64) 40 ∗
       ptsToUninit (p + 320#64) 160 ∗ ptsToUninit (p + 480#64) 40 ∗
       ptsToUninit (p + 520#64) 40 ∗ ptsToUninit (p + 560#64) 40 ∗
       ptsToUninit (p + 600#64) 40 ∗ ptsToUninit (p + 640#64) 40 ∗
       ptsToUninit (p + 680#64) 40 ∗ ptsToUninit (p + 720#64) 40) := by
  rw [show (760 : Nat) =
      80 + (40 + (40 + (120 + (40 + (160 + (40 + (40 + (40 + (40 + (40 + (40 + 40))))))))))) from rfl]
  iterate 12 (rw [AtomSep.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit80_split (p : BitVec 64) :
    ptsToUninit p 80 =
      (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 16 ∗
       ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8) := by
  rw [show (80 : Nat) = 40 + (16 + (16 + 8)) from rfl]
  iterate 3 (rw [AtomSep.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem wpOps_call_pow2k {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {cfg : VDec.V2.CallCfg} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {sym i0 i1 i2 : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp}
    (dqIn : Dfrac) {fe : Fe51} (k : Nat)
    (haddr : cfg.symAddr sym = pl.atomAddr pow2kAtom.id)
    (hchk : cfg.checkCall (some sym) 3 0 (CallSig.sret 2 96 .sysv) false (cfg.symSimdSig sym).1 0 = true)
    (hk1 : 0 < k) (hk2 : k < 2 ^ 32) (hw : Fe51Wide fe) :
    (⌜(VDec.V2.abiValOfVal (VDec.IR.envGet env i2)).as64.truncate 32 = BitVec.ofNat 32 k⌝ ∗
     CodeAtomLoaded pow2kAtom pl ∗
     ptsToUninit (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 40 ∗
     ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn (fe51Bytes fe) ∗
     (∀ₛ out : Fe51, ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64 .full (fe51Bytes out) -∗
       ptsTo (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn (fe51Bytes fe) -∗
       VDec.V2.wpOps onExit cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOps onExit cfg allocaBase (.call sym [i0, i1, i2] 0 0 :: rest) env K := by
  refine AtomSep.Entails.trans ?_
    (VDec.V2.wpOps_call_0
      (fe51Pow2kCallSpec (VDec.V2.abiValOfVal (VDec.IR.envGet env i0)).as64
        (VDec.V2.abiValOfVal (VDec.IR.envGet env i1)).as64 dqIn fe k) hchk)
  rw [haddr]
  dsimp only [VDec.V2.abiValsOfVals, VDec.IR.envGetList, List.map, fe51Pow2kCallSpec, CallSpec.sret2,
    CallSpec.a64, CallSpec.listGetD]
  iStart as [%hkval [#hcode [hout [hin hK]]]]
  iSplitL []; · iApply (fe51_pow2k_v2_ok onExit pl _ _ dqIn fe k); iExact hcode
  iSplitL [hout hin]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hkval, hk1, hk2, hw⟩
    iFrame
  · iIntros [⟨out, %houtp, hO⟩ hI]
    iSpecialize hK with out %houtp hO hI; iExact hK

private def fe51Pow22501CallSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : CallSpec :=
  CallSpec.fn2_void (stackNeed := 1040)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = inPtr ∧ Fe51Wide fe ∧
        outPtr.toNat + 80 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 80 ∗ ptsTo inPtr dqIn (fe51Bytes fe))
    (post := fun _ _ =>
      (sepExists fun t19 : Fe51 => sepExists fun t3 : Fe51 =>
        ⌜Fe51Tight t19 ∧ Fe51Tight t3 ∧ fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
          fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ ∗
        ptsTo outPtr .full (fe51Bytes t19) ∗ ptsTo (outPtr + 40#64) .full (fe51Bytes t3)) ∗
      ptsTo inPtr dqIn (fe51Bytes fe))

private theorem call_pow2k_pair {fe t a : Fe51} {k e : Nat}
    (he : fe51ToFp a = fpPow (fe51ToFp fe) e)
    (ht : Fe51Tight t ∧ fe51ToFp t = iterFpSq k (fe51ToFp a)) (hb : e * 2 ^ k < 2 ^ 256) :
    Fe51Tight t ∧ fe51ToFp t = fpPow (fe51ToFp fe) (e * 2 ^ k) :=
  ⟨ht.1, by rw [ht.2, he, iterFpSq_fpPow hb]⟩

private theorem call_mul_pair {fe t a b : Fe51} {e1 e2 : Nat}
    (he1 : fe51ToFp a = fpPow (fe51ToFp fe) e1) (he2 : fe51ToFp b = fpPow (fe51ToFp fe) e2)
    (ht : Fe51Tight t ∧ fe51ToFp t = fpMul (fe51ToFp a) (fe51ToFp b)) (hb : e1 + e2 < 2 ^ 256) :
    Fe51Tight t ∧ fe51ToFp t = fpPow (fe51ToFp fe) (e1 + e2) :=
  ⟨ht.1, by rw [ht.2, he1, he2, fpMul_fpPow_add hb]⟩

local macro "p250_sq_raw " dq:term:arg k:term:arg hP:ident hcode:ident
    hw:term:arg he:term:arg dst:ident src:ident " => " t:ident ht:ident : tactic =>
  `(tactic| (
    wp_steps_dag
    iApply ($hP $dq $k (by decide) (by decide) $hw)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; rfl
    iSplitL []; · iExact $hcode:ident
    iSplitL [$dst:ident]; · iExact $dst:ident
    iSplitL [$src:ident]; · iExact $src:ident
    iIntros $t:ident %$ht:ident $dst:ident $src:ident
    replace $ht:ident := call_pow2k_pair $he $ht:ident (by decide)))

local macro "p250_sq " k:term:arg hP:ident hcode:ident
    hprev:ident dst:ident src:ident " => " t:ident ht:ident : tactic =>
  `(tactic| p250_sq_raw .full $k $hP $hcode ($hprev).1.toWide ($hprev).2 $dst $src => $t $ht)

local macro "p250_ml_raw " dqA:term:arg dqB:term:arg hM:ident hcode:ident
    hwA:term:arg hwB:term:arg heA:term:arg heB:term:arg hb:term:arg
    dst:ident srcA:ident srcB:ident " => " t:ident ht:ident : tactic =>
  `(tactic| (
    wp_steps_dag
    iApply ($hM $dqA $dqB $hwA $hwB)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact $hb
    iSplitL []; · iExact $hcode:ident
    iSplitL [$dst:ident]; · iExact $dst:ident
    iSplitL [$srcA:ident]; · iExact $srcA:ident
    iSplitL [$srcB:ident]; · iExact $srcB:ident
    iIntros $t:ident %$ht:ident $dst:ident $srcA:ident $srcB:ident
    replace $ht:ident := call_mul_pair $heA $heB $ht:ident (by decide)))

local macro "p250_ml " hM:ident hcode:ident hA:ident hB:ident hb:term:arg
    dst:ident srcA:ident srcB:ident " => " t:ident ht:ident : tactic =>
  `(tactic| p250_ml_raw .full .full $hM $hcode ($hA).1.toWide ($hB).1.toWide ($hA).2 ($hB).2 $hb $dst $srcA $srcB => $t $ht)

theorem fe51_pow22501_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51)
    (hven : ∀ off ∈ pow22501CallOffsets, pl.veneerAt
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id off = none)
    (hsym_mul : pl.symAddr fe51MulSym = pl.atomAddr
      rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id)
    (hsym_pow2k : pl.symAddr fe51Pow2kSym = pl.atomAddr
      rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
      (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
        CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
        CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
      (fe51Pow22501Spec outPtr inPtr dqIn fe) := by
  let ctx := CodeAtomLoaded pow22501Atom pl ∗ CodeAtomLoaded mulAtom pl ∗ CodeAtomLoaded pow2kAtom pl
  have hcov : ∀ r ∈ pow22501Atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ pow22501CallOffsets := by decide
  have hv2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr pow22501Atom.id)
      (fe51Pow22501CallSpec outPtr inPtr dqIn fe) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      pow22501Atom field51Pow22501MachCFG field51Pow22501Hints field51Pow22501IR
      (fe51Pow22501CallSpec outPtr inPtr dqIn fe)
      224 (by dsimp only [ctx]; iStart as [[#h0 _]]; iExact h0)
      (atomVeneersLoaded_of_offsets pow22501CallOffsets hcov hven)
      field51Pow22501_decompiled ?_
      (hstack := by dsimp only [fe51Pow22501CallSpec, CallSpec.fn2_void, CallSig.c, field51Pow22501Hints])
      (hnonnull := by decide) (hchkShape := by dsimp only [fe51Pow22501CallSpec, CallSpec.fn2_void]; decide)
    dsimp only [ctx, fe51Pow22501CallSpec]
    v2_start as [[#hSelf [#hMul #hPow2k]] [[%hp [hout hin]] halloca]]
    rcases hp with ⟨rfl, rfl, hwide, hout_bnd, hin_bnd⟩
    have hbnd_ab : (allocaBase 0).toNat + 760 ≤ Arm64.USER_VA_LIMIT := (hab 0 760 rfl).2
    have sb (off : Nat) (ho : off + 40 ≤ 760 := by decide) :
        (allocaBase 0 + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 :=
      ab_slot_bnd hbnd_ab (off := off) (sz := 40) ho
    have b0 : (allocaBase 0).toNat + 40 ≤ 2 ^ 64 := by simpa using sb 0
    have hout40 : a0.toNat + 40 ≤ 2 ^ 64 := by omega
    have hchkP : (pow22501Cfg pl).checkCall (some 0) 3 0 (CallSig.sret 2 96 .sysv) false
        ((pow22501Cfg pl).symSimdSig 0).1 0 = true := by
      dsimp only [pow22501Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl
    have hchkM : (pow22501Cfg pl).checkCall (some 1) 3 0 (CallSig.sret 2 224 .sysv) false
        ((pow22501Cfg pl).symSimdSig 1).1 0 = true := by
      dsimp only [pow22501Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs]; rfl
    have hP {i0 i1 i2 rest env K} (dq : Dfrac) {f : Fe51} (k : Nat)
        (hk1 : 0 < k) (hk2 : k < 2 ^ 32) (hw : Fe51Wide f) :=
      @wpOps_call_pow2k onExit pl (pow22501Cfg pl) allocaBase 0 i0 i1 i2 rest env K dq f k hsym_pow2k hchkP hk1 hk2 hw
    have hM {i0 i1 i2 rest env K} (dqA dqB : Dfrac) {a b : Fe51} (hwA : Fe51Wide a) (hwB : Fe51Wide b) :=
      @wpOps_call_fe51Mul onExit (pow22501Cfg pl) allocaBase 1 i0 i1 i2 rest env K
        (CodeAtomLoaded mulAtom pl) inferInstance (pl.atomAddr mulAtom.id) dqA dqB a b
        hsym_mul hchkM (fe51_mul_atom_ok onExit pl) hwA hwB
    have recl (off : Nat) (t : Fe51) := fe51_reclaim (allocaBase 0 + BitVec.ofNat 64 off) t
    have efe : fe51ToFp fe = fpPow (fe51ToFp fe) 1 := by
      rw [fpPow_eq_pow_mod _ 1 (by decide), Nat.pow_one, fe51ToFp_mod_p]
    iDestruct (AtomSep.Entails.of_eq (uninit760_entry (allocaBase 0))) with [halloca] as
      [hs0 [hs1 [hs2 [hs3 [hs4 [hMid hs18]]]]]]
    -- Block 0: 6 calls
    p250_sq_raw dqIn 1 hP hPow2k hwide efe hs0 hin => t0 ht0
    p250_sq 1 hP hPow2k ht0 hs18 hs0 => t1 ht1
    p250_sq 1 hP hPow2k ht1 hs1 hs18 => t1s ht1s
    p250_ml_raw dqIn .full hM hMul hwide ht1s.1.toWide efe ht1s.2 ⟨sb 80, hin_bnd, sb 40⟩ hs2 hin hs1 => t2 ht2
    p250_ml hM hMul ht0 ht2 ⟨sb 120, b0, sb 80⟩ hs3 hs0 hs2 => t3 ht3
    p250_sq 1 hP hPow2k ht3 hs4 hs3 => t4 ht4
    wp_steps_dag; dsimp only [field51Pow22501_ir_0]; wp_jump
    -- Reclaim hs0, hs1 and split hMid into slots 5..8 + hMid2
    iMod (fe51_reclaim (allocaBase 0) t0) with [hs0] as hs0
    iMod (recl 40 t1s) with [hs1] as hs1
    iDestruct (AtomSep.Entails.of_eq (uninit_j2 (allocaBase 0)).symm) with [hs0 hs1] as hDead01
    iDestruct (AtomSep.Entails.of_eq (uninit_4x40 (allocaBase 0) 200 360 (by decide))) with [hMid] as
      [hs5 [hs6 [hs7 [hs8 hMid2]]]]
    -- Block 1 (first 4 calls)
    p250_ml hM hMul ht2 ht4 ⟨sb 200, sb 80, sb 160⟩ hs5 hs2 hs4 => t5 ht5
    p250_sq 5 hP hPow2k ht5 hs6 hs5 => t6 ht6
    p250_ml hM hMul ht6 ht5 ⟨sb 280, sb 240, sb 200⟩ hs7 hs6 hs5 => t7 ht7
    p250_sq 10 hP hPow2k ht7 hs8 hs7 => t8 ht8
    -- Reclaim hs2, hs4, hs5, hs6 and split hMid2 into slots 9..12 + hTail
    iMod (recl 80 t2) with [hs2] as hs2
    iMod (recl 160 t4) with [hs4] as hs4
    iMod (recl 200 t5) with [hs5] as hs5
    iMod (recl 240 t6) with [hs6] as hs6
    iDestruct (AtomSep.Entails.of_eq (uninit_j3 (allocaBase 0) 160).symm) with [hs4 hs5 hs6] as hDead46
    iDestruct (AtomSep.Entails.of_eq (uninit_4x40 (allocaBase 0) 360 200 (by decide))) with [hMid2] as
      [hs9 [hs10 [hs11 [hs12 hTail]]]]
    -- Block 1 (last 4 calls)
    p250_ml hM hMul ht8 ht7 ⟨sb 360, sb 320, sb 280⟩ hs9 hs8 hs7 => t9 ht9
    p250_sq 20 hP hPow2k ht9 hs10 hs9 => t10 ht10
    p250_ml hM hMul ht10 ht9 ⟨sb 440, sb 400, sb 360⟩ hs11 hs10 hs9 => t11 ht11
    p250_sq 10 hP hPow2k ht11 hs12 hs11 => t12 ht12
    wp_steps_dag; dsimp only [field51Pow22501_ir_1]; wp_jump
    -- Reclaim hs8..hs11 and split hTail into slots 13..17
    iMod (recl 320 t8) with [hs8] as hs8
    iMod (recl 360 t9) with [hs9] as hs9
    iMod (recl 400 t10) with [hs10] as hs10
    iMod (recl 440 t11) with [hs11] as hs11
    iDestruct (AtomSep.Entails.of_eq (uninit_j4 (allocaBase 0) 320).symm) with [hs8 hs9 hs10 hs11] as hDead811
    iDestruct (AtomSep.Entails.of_eq (uninit_4x40 (allocaBase 0) 520 40 (by decide))) with [hTail] as
      [hs13 [hs14 [hs15 [hs16 hs17]]]]
    -- Block 2: 7 calls + copy t3
    p250_ml hM hMul ht12 ht7 ⟨sb 520, sb 480, sb 280⟩ hs13 hs12 hs7 => t13 ht13
    iMod (recl 280 t7) with [hs7] as hs7
    iMod (recl 480 t12) with [hs12] as hs12
    p250_sq 50 hP hPow2k ht13 hs14 hs13 => t14 ht14
    p250_ml hM hMul ht14 ht13 ⟨sb 600, sb 560, sb 520⟩ hs15 hs14 hs13 => t15 ht15
    p250_sq 100 hP hPow2k ht15 hs16 hs15 => t16 ht16
    p250_ml hM hMul ht16 ht15 ⟨sb 680, sb 640, sb 600⟩ hs17 hs16 hs15 => t17 ht17
    iMod (recl 720 t1) with [hs18] as hs18
    p250_sq 50 hP hPow2k ht17 hs18 hs17 => t18 ht18
    iDestruct (AtomSep.Entails.of_eq (uninit80_split a0)) with [hout] as [ho0 [ho40 [ho56 ho72]]]
    p250_ml hM hMul ht18 ht13 ⟨hout40, sb 720, sb 520⟩ ho0 hs18 hs13 => t19 ht19
    -- Copy t3 from allocaBase 0 + 120 to a0 + 40
    iDestruct (fe51Bytes_split_q (allocaBase 0 + 120#64) .full t3) with [hs3] as [hq0 [hq16 hq32]]
    wp_steps_dag; dsimp only [field51Pow22501_ir_2]; wp_jump
    wp_steps_dag
    have hq_eq : ptsTo (allocaBase 0 + 120#64) .full (fe51Bytes t3) =
        (ptsTo (allocaBase 0 + 120#64) .full (Arm64.leBytes128 (t3.l1 ++ t3.l0)) ∗
         ptsTo (allocaBase 0 + BitVec.ofNat 64 (120 + 16)) .full (Arm64.leBytes128 (t3.l3 ++ t3.l2)) ∗
         ptsTo (allocaBase 0 + BitVec.ofNat 64 (120 + 32)) .full (Arm64.leBytes64 t3.l4)) := by
      rw [fe51Bytes_eq_ptsToQ]; dsimp only [fe51PtsToQ]; simp only [BitVec.add_assoc]; rfl
    iMod (AtomSep.Entails.trans (AtomSep.Entails.of_eq hq_eq.symm) (recl 120 t3)) with [hq0 hq16 hq32] as hs3
    iMod (recl 520 t13) with [hs13] as hs13
    iMod (recl 560 t14) with [hs14] as hs14
    iMod (recl 600 t15) with [hs15] as hs15
    iMod (recl 640 t16) with [hs16] as hs16
    iMod (recl 680 t17) with [hs17] as hs17
    iMod (recl 720 t18) with [hs18] as hs18
    wp_ret
    iSplitR [hDead01 hs2 hs3 hDead46 hs7 hDead811 hs12 hs13 hs14 hs15 hs16 hs17 hs18]
    · iExists t19; iExists t3
      iSplitL []; · iPureIntro; exact ⟨ht19.1, ht3.1, ht19.2, ht3.2⟩
      rw [fe51Bytes_eq_ptsToQ (a0 + 40#64) .full t3]; dsimp only [fe51PtsToQ]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.word128OfBytesLE_leBytes128]
      iFrame
    · rw [uninit760_reassemble (allocaBase 0)]; iFrame
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => AtomSep.Entails.rfl) hv2
  dsimp only [fe51Pow22501Spec, fe51Pow22501CallSpec, CallSpec.fn2_void]
  rw [c2_readArgs]
  exact AtomSep.Entails.rfl

#derive_fn_specs sym "_RNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501"
  from fe51_pow22501_atom_ok as fe51_pow22501_sym_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.Field51Pow
