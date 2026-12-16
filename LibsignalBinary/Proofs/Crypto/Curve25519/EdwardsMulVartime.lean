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
import GeneratedLean.VDec.EdwardsVartimeDoubleMulDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulNafBase
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `EdwardsPoint::vartime_double_scalar_mul_basepoint` (`EdwardsMulVartime`)

Proves `edwards_vartime_double_scalar_mul_atom_ok` (`0-sorry`) via VDec
(`GeneratedLean.VDec.EdwardsVartimeDoubleMulDecomp`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulVartime

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk AbiSpec Entails emp
  ptsTo ptsToUninit ptsToU64
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (
  EdPoint edZero edBasepoint edOnCurve edAdd edSub edSmul leBytesToNat fpMul
)
open LibsignalBinary.Generated.Crypto (
  rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom
)
open GeneratedLean.VDec.EdwardsVartimeDoubleMulDecomp (
  edwardsVartimeDoubleMulIR edwardsVartimeDoubleMulMachCFG edwardsVartimeDoubleMulHints
  edwardsVartimeDoubleMul_decompiled edwardsVartimeDoubleMul_all64
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight Fe51Wide fe51Bytes length_fe51Bytes fe51ToFp
  fe51Zero fe51One fe51MulSym fe51Pow2kSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid length_ed51Bytes
  Proj51Point proj51Bytes Proj51Valid length_proj51Bytes
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid length_projNiels51Bytes
  AffineNiels51 affineNiels51Bytes AffineNiels51Valid length_affineNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec projDoubleSpec
  edAddProjNielsSpec edSubProjNielsSpec edAddAffineNielsSpec edSubAffineNielsSpec
  nafLookup5FromSpec edwardsVartimeDoubleScalarMulSpec
  ProjNielsNafTable8 AffineNielsNafTable64 projNielsTableBytes affineNielsTableBytes
  fe51ProjNielsZero fe51AffineNielsZero
  projDoubleSym edAddProjNielsSym edSubProjNielsSym edAddAffineNielsSym edSubAffineNielsSym
  nafLookup5FromSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase (
  ed51Valid_onCurve completed51Valid_wide ab_slot_bnd
  ptsTo_2u64_le128 irReaches_nat_loop_tail
  wpOps_call_fe51Mul wpOps_call_projDouble wpOps_completed_to_ed51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulNafBase (
  ValidNafDigit getD_replicate_zero nafEval_set_of_getD_zero nafEval_drop_step
  naf_set_props naf_odd_exit_eval naf_byte_eq_zero_of_zext32
  ptsTo_scalar32_u128_pair
  addr_off_word_pos extract_single_word_bits extract_seam_word_bits mask5_eq_window uxtb8_eq_window
  even_naf_div_step odd_naf_div_step
  naf5Digit naf5Carry naf8Digit naf8Carry naf5_odd_props naf8_odd_props
  naf5_ir_step naf8_ir_carry naf_bit0_iff
  pos_cc_lt59_iff pos_cc_lt56_iff pos_ne_256_iff pos_cc_lt251_iff pos_cc_lt248_iff
  length_projNielsNaf8 length_affineNielsNaf64
  straus_double_eq straus_a_step straus_b_step
  signTag32 signTag32_dispatch naf5_pos_vdec naf5_neg_vdec naf8_pos_vdec naf8_neg_vdec
  ptsTo_zero256_16le128 roData_fe51One_ent roData_oddTab_ent
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul nafEval nafEval_replicate_zero nafEval_drop_all_zero
  edZSmul_eq_edSmul fe51ProjZero fe51ProjZero_valid
  ptsTo_ed51_fields ptsTo_completed51_fields ptsTo_proj51_fields
  fe51Bytes_ptsToU128_eq fe51Bytes_ptsTo16_eq proj51Bytes_ptsTo16_eq
  ptsTo_flatMap_split_at bupd_uninit
  completed51_as_proj51_valid proj51_as_ed51_valid
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edOnCurve_edZero edOnCurve_edBasepoint edAdd_edZero
)

/-- Call-site byte offsets in `EdwardsPoint::vartime_double_scalar_mul_basepoint` (29 calls). -/
@[expose] def vartimeCallOffsets : List Nat :=
  [0x1b8, 0x218, 0x248, 0x258, 0x268, 0x278, 0x294, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x318,
   0x348, 0x358, 0x368, 0x378, 0x390, 0x3a4, 0x3b4, 0x3c4, 0x3d4, 0x3f4,
   0x404, 0x414, 0x424, 0x47c, 0x48c, 0x49c, 0x4ac]

attribute [local irreducible]
  Ed51Valid Proj51Valid Completed51Valid ProjNiels51Valid AffineNiels51Valid
  ProjNielsNafTable8 AffineNielsNafTable64 edSmul edZSmul edOnCurve

private abbrev vtAtom :=
  rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom

private abbrev vtSpec (pl : LinkPlacement)
    (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint)
    (bBytes : List (BitVec 8)) : AbiSpec :=
  AbiSpec.withPersCtx
    (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl ∗
     RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (edwardsVartimeDoubleScalarMulSpec outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes)

private abbrev vtWords5 (ab : VDec.IR.AllocaId → BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsToU64 (ab 0 + 512#64) .full (Arm64.word64OfBytesLE bs 0) ∗
  ptsToU64 (ab 0 + 520#64) .full (Arm64.word64OfBytesLE bs 8) ∗
  ptsToU64 (ab 0 + 528#64) .full (Arm64.word64OfBytesLE bs 16) ∗
  ptsToU64 (ab 0 + 536#64) .full (Arm64.word64OfBytesLE bs 24) ∗
  ptsToU64 (ab 0 + 544#64) .full 0#64

private abbrev vtTail (ab : VDec.IR.AllocaId → BitVec 64)
    (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (aBytes : List (BitVec 8)) (pt : Ed51Point) (bBytes : List (BitVec 8)) : SepProp :=
  ptsToUninit (ab 0 + 1912#64) 8 ∗ ptsToUninit (ab 0 + 2240#64) 16 ∗
  ptsToUninit outPtr 160 ∗ ptsTo aPtr dqA aBytes ∗
  ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo bPtr dqB bBytes

private abbrev nafLoopInv (ab : VDec.IR.AllocaId → BitVec 64) (bufAddr : BitVec 64)
    (bound : Nat) (bs : List (BitVec 8)) (R : SepProp) : Nat × Nat × List (BitVec 8) → SepProp :=
  fun s =>
    ⌜s.1 < 256 ∧ s.2.1 ≤ 1 ∧ s.2.2.length = 256 ∧
      (∀ j < 256, ValidNafDigit bound (s.2.2.getD j 0#8)) ∧
      (∀ j, s.1 ≤ j → j < 256 → s.2.2.getD j 0#8 = 0#8) ∧
      nafEval s.2.2 + (((leBytesToNat bs) / 2 ^ s.1 + s.2.1 : Nat) : Int) * (2 ^ s.1 : Int) =
        (leBytesToNat bs : Int)⌝ ∗
    ptsTo bufAddr .full s.2.2 ∗ vtWords5 ab bs ∗ R

private theorem vt_relocs_mem {sym : String}
    (hne : sym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check") :
    ∀ r ∈ vtAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym sym false → r.offset ∈ vartimeCallOffsets := by
  have hall : ∀ r ∈ vtAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ vartimeCallOffsets ∨
        r.target = .sym "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false := by
    decide +kernel
  intro r hr hk htg
  rcases hall r hr hk with hmem | hpanic
  · exact hmem
  · rw [hpanic] at htg; exact absurd (by injection htg) hne.symm

private def vtCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl edwardsVartimeDoubleMulMachCFG.symSigs [
    fun s => ∃ dst src dIn fe k, s = VDec.Lift.abiCallSpecSret 2 0 (fe51Pow2kSpec dst src dIn fe k),
    fun s => ∃ dst src dIn p Q, s = VDec.Lift.abiCallSpecSret 1 0 (projDoubleSpec dst src dIn p Q),
    fun s => ∃ dst src dIn p Q, s = VDec.Lift.abiCallSpecSret 1 0 (nafLookup5FromSpec dst src dIn p Q),
    fun s => ∃ dst pA pB dA dB a b, s = VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R,
      s = VDec.Lift.abiCallSpecSret 2 0 (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R,
      s = VDec.Lift.abiCallSpecSret 2 0 (edSubProjNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R,
      s = VDec.Lift.abiCallSpecSret 2 0 (edAddAffineNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R,
      s = VDec.Lift.abiCallSpecSret 2 0 (edSubAffineNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun _ => False,
    fun _ => False
  ]

/-! ## 1. Callee Wrappers & `Completed51Point::as_extended` Helper -/

local macro "vt_mul_ab" hab:term "," ha:term "," hb:term "," dOff:term "," aOff:term "," bOff:term : tactic =>
  `(tactic|
    apply wpOps_call_fe51Mul $ha $hb
      (ab_slot_bnd $hab (off := $dOff) (by decide))
      (ab_slot_bnd $hab (off := $aOff) (by decide))
      (ab_slot_bnd $hab (off := $bOff) (by decide))
      (hargs := rfl) (hent := by sep_frame; exact Entails.rfl))

private theorem wpOps_call_pow2k {pl ab argIdxs rest env P R dst src dqIn fe k kCont}
    (hk0 : 0 < k) (hk32 : k < 2 ^ 32) (hfe : Fe51Wide fe)
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hsrc : src.toNat + 40 ≤ 2 ^ 64)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 src, .i64 (BitVec.ofNat 64 k)])
    (hent : P ⊢ ptsToUninit dst 40 ∗ ptsTo src dqIn (fe51Bytes fe) ∗ R)
    (hnext : ∀ t : Fe51, Fe51Tight t → fe51ToFp t = iterFpSq k (fe51ToFp fe) →
      VDec.IR.wpOps (vtCallees pl) ab rest env
        (ptsTo dst .full (fe51Bytes t) ∗ ptsTo src dqIn (fe51Bytes fe) ∗ R) kCont) :
    VDec.IR.wpOps (vtCallees pl) ab (.call 0 argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0
    (spec := VDec.Lift.abiCallSpecSret 2 0 (fe51Pow2kSpec dst src dqIn fe k)) (R := R)
    ⟨dst, src, dqIn, fe, k, rfl⟩ ?_ ?_
  · rw [hargs]; ir_abi_simp; dsimp only [fe51Pow2kSpec]
    have htr : (BitVec.ofNat 64 k).truncate 32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq; simp
    exact Entails.trans hent (Entails.trans (by sep_perm)
      (sepConj_mono_left R (AtomSep.pure_sepConj_intro_left
        ⟨rfl, rfl, htr, hk0, hk32, hfe, hdst, hsrc⟩ Entails.rfl)))
  · rw [hargs]; ir_abi_simp; dsimp only [fe51Pow2kSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro t
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; rintro ⟨ht, hfp⟩
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext t ht hfp)

private theorem wpOps_table_op {α : Type} {pl ab rest env P R_extra kCont}
    {tabAddr : BitVec 64} {dqTab : Dfrac} {tab : List α} {toBytes : α → List (BitVec 8)}
    {dflt : α} {stride j symIdx : Nat} {ed : Ed51Point} {argIdxs : List Nat}
    {spec : AtomSep.AbiSpec} {outPt : EdPoint}
    (hlen_el : ∀ x ∈ tab, (toBytes x).length = stride)
    (hj_lt : j < tab.length) (htab_bnd : tabAddr.toNat + tab.length * stride ≤ 2 ^ 64)
    (hmem : (vtCallees pl).2 symIdx (VDec.Lift.abiCallSpecSret 2 0 spec))
    (hpre : ∀ rb, rb.x8 = ab 0 + 1920#64 → rb.x0 = ab 0 + 2080#64 →
      rb.x1 = tabAddr + BitVec.ofNat 64 (j * stride) →
      (ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsTo (ab 0 + 2080#64) .full (ed51Bytes ed) ∗
       ptsTo (tabAddr + BitVec.ofNat 64 (j * stride)) dqTab (toBytes (tab.getD j dflt))) ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢
      (sepExists fun c : Completed51Point =>
        ⌜Completed51Valid c outPt⌝ ∗ ptsTo (ab 0 + 1920#64) .full (completed51Bytes c)) ∗
      ptsTo (ab 0 + 2080#64) .full (ed51Bytes ed) ∗
      ptsTo (tabAddr + BitVec.ofNat 64 (j * stride)) dqTab (toBytes (tab.getD j dflt)))
    (hargs : VDec.IR.envGetList env argIdxs =
      [.i64 (ab 0 + 1920#64), .i64 (ab 0 + 2080#64), .i64 (tabAddr + BitVec.ofNat 64 (j * stride))])
    (hent : P ⊢ ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsTo (ab 0 + 2080#64) .full (ed51Bytes ed) ∗
      ptsTo tabAddr dqTab (tab.flatMap toBytes) ∗ R_extra)
    (hnext : ∀ c' : Completed51Point, Completed51Valid c' outPt →
      VDec.IR.wpOps (vtCallees pl) ab rest env
        (ptsTo (ab 0 + 1920#64) .full (completed51Bytes c') ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
         ptsTo tabAddr dqTab (tab.flatMap toBytes) ∗ R_extra) kCont) :
    VDec.IR.wpOps (vtCallees pl) ab (.call symIdx argIdxs 0 :: rest) env P kCont := by
  have hsplit := ptsTo_flatMap_split_at tabAddr dqTab tab toBytes dflt stride j hlen_el hj_lt htab_bnd
  let R' := ptsTo tabAddr dqTab ((tab.take j).flatMap toBytes) ∗
    ptsTo (tabAddr + BitVec.ofNat 64 ((j + 1) * stride)) dqTab ((tab.drop (j + 1)).flatMap toBytes) ∗ R_extra
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 2 0 spec) (R := R') hmem ?_ ?_
  · rw [hargs]; ir_abi_simp
    exact Entails.trans hent (Entails.trans (by rw [hsplit]; dsimp only [R']; sep_perm)
      (sepConj_mono_left R' (hpre _ rfl rfl rfl)))
  · rw [hargs]; ir_abi_simp
    refine VDec.IR.wpOps.conseq (Entails.trans (sepConj_mono_left R' (hpost _ _)) (by sep_perm)) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro c'
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; intro hc'
    refine VDec.IR.wpOps_bupd (Q :=
      ptsTo (ab 0 + 1920#64) .full (completed51Bytes c') ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
      ptsTo tabAddr dqTab (tab.flatMap toBytes) ∗ R_extra)
      (by rw [hsplit]; dsimp only [R']; sep_frame <;> simp [length_ed51Bytes]) (hnext c' hc')

local macro "vt_comp_to_ed" hab:term "," hc:term : tactic =>
  `(tactic|
    refine wpOps_completed_to_ed51 (dstOff := 2080) (compOff := 1920) $hab (by decide) (by decide) $hc
      (fun _ _ _ _ _ _ _ => ⟨_, _, _, _, _, _, _, rfl⟩) (by sep_perm) ?_)

/-! ## 2. Width-5 NAF (`BLK 1..7`), Width-8 NAF (`BLK 9..15`), & Scan (`BLK 16..19`) -/

private theorem words5_load_at {callees ab rest env P R bs q kCont addrIdx}
    (hq : q ≤ 4)
    (haddr : (VDec.IR.envGet env addrIdx).as64 = (ab 0 + 512#64) + BitVec.ofNat 64 (q * 8))
    (hent : P ⊢ vtWords5 ab bs ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest
      (.i64 ([Arm64.word64OfBytesLE bs 0, Arm64.word64OfBytesLE bs 8,
              Arm64.word64OfBytesLE bs 16, Arm64.word64OfBytesLE bs 24, 0#64].getD q 0#64) :: env)
      (vtWords5 ab bs ∗ R) kCont) :
    VDec.IR.wpOps callees ab (.load .X64 false true addrIdx :: rest) env P kCont := by
  refine VDec.IR.wpOps.conseq hent ?_
  dsimp only [vtWords5] at hnext ⊢
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl
  · exact VDec.IR.wpOps_load64_at (dq := .full) (v := Arm64.word64OfBytesLE bs 0)
      (by simpa [BitVec.add_zero] using haddr) (by sep_perm) (VDec.IR.wpOps.conseq (by sep_perm) hnext)
  all_goals
    exact VDec.IR.wpOps_load64_at (dq := .full)
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using haddr)
      (by sep_perm) (VDec.IR.wpOps.conseq (by sep_perm) hnext)

private theorem naf_init_inv {ab bufAddr bound bs R} :
    (ptsTo bufAddr .full (List.replicate 256 0#8) ∗ vtWords5 ab bs ∗ R) ⊢
      nafLoopInv ab bufAddr bound bs R (0, 0, List.replicate 256 0#8) :=
  AtomSep.pure_sepConj_intro_left ⟨by decide, by decide, List.length_replicate,
    fun j _ => Or.inl (getD_replicate_zero 256 j), fun j _ _ => getD_replicate_zero 256 j,
    by rw [nafEval_replicate_zero]; simp⟩ Entails.rfl

private theorem naf_odd_inv {N pos w carry c' : Nat} {ds : List (BitVec 8)} {d : BitVec 8}
    (hpos : pos < 256) (hds_len : ds.length = 256)
    (hds_zero : ∀ j, pos ≤ j → j < 256 → ds.getD j 0#8 = 0#8)
    (hinv : nafEval ds + ((N / 2 ^ pos + carry : Nat) : Int) * (2 ^ pos : Int) = (N : Int))
    (hd_eq : d.toInt + 2 ^ w * (c' : Int) = (((N / 2 ^ pos) % 2 ^ w + carry : Nat) : Int)) :
    nafEval (ds.set pos d) + ((N / 2 ^ (pos + w) + c' : Nat) : Int) * (2 ^ (pos + w) : Int) =
      (N : Int) := by
  rw [nafEval_set_of_getD_zero ds pos _ (by omega) (hds_zero pos (by omega) hpos)]
  have := odd_naf_div_step N pos w carry c' d hd_eq
  omega

private theorem naf_even_exit_eval {N carry : Nat} {ds : List (BitVec 8)}
    (hN_lt : N < 2 ^ 255) (hcarry : carry ≤ 1)
    (heven : (N / 2 ^ 255 + carry) % 2 = 0)
    (hinv : nafEval ds + ((N / 2 ^ 255 + carry : Nat) : Int) * (2 ^ 255 : Int) = (N : Int)) :
    nafEval ds = (N : Int) := by
  have hdiv0 : N / 2 ^ 255 = 0 := Nat.div_eq_of_lt hN_lt
  have hc0 : carry = 0 := by rw [hdiv0] at heven; omega
  rw [hdiv0, hc0] at hinv; simpa using hinv

local macro "naf_word_loads" bs:term "," buf:term "," w:term "," hlen:term "," hlt:term ","
    pos:ident "," ds:ident "," R:ident "," hpos:term "," cc_iff:term "," hblk:ident : tactic => `(tactic| (
  ir_enter; ir_pure
  apply words5_load_at (bs := $bs) (q := $pos / 64)
    (R := ptsTo $buf .full $ds ∗ $R) (by omega)
    (by simp [VDec.IR.envGet, addr_off_word_pos $hpos]) (by sep_perm)
  ir_steps; constructor
  · intro hcc
    have hltW := ($cc_iff $hpos).1.mp hcc
    exact VDec.IR.IRReaches.conseq (by sep_perm)
      ($hblk _ fun b hb => extract_single_word_bits $hlen $hlt $pos $w $hpos (by omega) b hb)
  · intro hcc
    have hgeW := ($cc_iff $hpos).2.mp hcc
    ir_enter; ir_pure
    apply words5_load_at (bs := $bs) (q := $pos / 64 + 1)
      (R := ptsTo $buf .full $ds ∗ $R) (by omega) (by
        simp only [VDec.IR.Val.as64, addr_off_word_pos $hpos, BitVec.add_assoc]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_mod]) (by sep_perm)
    ir_steps
    exact VDec.IR.IRReaches.conseq (by sep_perm)
      ($hblk _ fun b hb => extract_seam_word_bits $hlen $hlt $pos $hpos (by omega) b (by omega))))

local macro "naf_odd_step" w:term "," wBv:term "," hlt:term "," pos:ident "," ds:ident ","
    buf:ident "," carryFn:term "," digFn:term "," hpos:term "," hcarry:term "," hds_len:term ","
    hds_val:term "," hds_zero:term "," hinv:term "," hc_le:term "," hd_val:term "," hd_eq:term ","
    hc_hi:term "," cc_iff:term "," ih:ident "," hcont:ident : tactic => `(tactic| (
  obtain ⟨hds'_len, hds'_val, hds'_zero⟩ := naf_set_props $hds_len $hpos $hd_val $hds_val $hds_zero
  have hinv' := naf_odd_inv (w := $w) $hpos $hds_len $hds_zero $hinv (by simpa [$buf:ident] using $hd_eq)
  constructor
  · intro hcc
    have hltW := ($cc_iff $hpos).1.mp hcc
    ir_enter; ir_steps
    rw [show BitVec.ofNat 64 $pos + $wBv = BitVec.ofNat 64 ($pos + $w) by
      apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]]
    refine VDec.IR.IRReaches.conseq ?_
      ($ih ($pos + $w, $carryFn $buf, ($ds).set $pos ($digFn $buf)) (by dsimp; omega))
    exact AtomSep.pure_sepConj_intro_left ⟨by omega, $hc_le, hds'_len, hds'_val,
      fun j hge hj => hds'_zero j (by omega) hj, hinv'⟩ Entails.rfl
  · intro hcc
    have heval := naf_odd_exit_eval (w := $w) $hlt (($cc_iff $hpos).2.mp hcc)
      (by decide) (by decide) $hcarry hinv' $hc_hi
    exact VDec.IR.IRReaches.conseq (by sep_perm) ($hcont _ hds'_len hds'_val heval)))

local macro "naf_even_branch" bs:term "," hlt:term "," pos:ident "," carry:ident "," ds:ident ","
    buf:term "," hpos:term "," hcarry:term "," hds_len:term "," hds_val:term "," hds_zero:term ","
    hinv:term "," hbuf_lt:term "," hbuf_def:term "," ih:ident "," hcont:ident : tactic => `(tactic| (
  intro heven_b
  have heven := (naf_bit0_iff $hbuf_lt).2.mp heven_b
  have hinv' : nafEval $ds +
      (((leBytesToNat $bs) / 2 ^ ($pos + 1) + $carry : Nat) : Int) * (2 ^ ($pos + 1) : Int) =
      (leBytesToNat $bs : Int) := by
    rw [← even_naf_div_step (leBytesToNat $bs) $pos $carry $hcarry (by omega)]; exact $hinv
  ir_enter; ir_steps; constructor
  · intro hne
    have hlt256 := (pos_ne_256_iff $hpos).1.mp hne
    have hp1 : BitVec.ofNat 64 $pos + 1#64 = BitVec.ofNat 64 ($pos + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
    rw [hp1, show 0#64 - BitVec.ofNat 64 $pos - 1#64 = 0#64 - BitVec.ofNat 64 ($pos + 1) by
      rw [← hp1, BitVec.sub_sub]]
    refine VDec.IR.IRReaches.conseq ?_ ($ih ($pos + 1, $carry, $ds) (by dsimp; omega))
    exact AtomSep.pure_sepConj_intro_left ⟨hlt256, $hcarry, $hds_len, $hds_val,
      fun j hge hj => $hds_zero j (by omega) hj, hinv'⟩ Entails.rfl
  · intro hne
    have hp255 := (pos_ne_256_iff $hpos).2.mp hne
    have hbuf_eq' : $buf = $hbuf_def := rfl
    have heval := naf_even_exit_eval $hlt $hcarry (by rw [hbuf_eq'] at heven; subst hp255; omega)
      (by subst hp255; exact $hinv)
    ir_enter; ir_steps; exact $hcont $ds $hds_len $hds_val heval))

private theorem naf5_vdec_reaches {pl ab post tailPost}
    (bPtr ptPtr outPtr : BitVec 64) (aBytes : List (BitVec 8)) (R : SepProp)
    (ha_len : aBytes.length = 32) (ha_lt : leBytesToNat aBytes < 2 ^ 255)
    (hcont : ∀ aNaf : List (BitVec 8),
      aNaf.length = 256 → (∀ j < 256, ValidNafDigit 16 (aNaf.getD j 0#8)) →
      nafEval aNaf = (leBytesToNat aBytes : Int) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 8
        [.i64 bPtr, .i64 ptPtr, .i64 outPtr]
        (ptsTo (ab 0) .full aNaf ∗ vtWords5 ab aBytes ∗ R) tailPost) :
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 1
      [.i64 0#64, .i64 0#64, .i64 (BitVec.zeroExtend 64 (0xffffffe0#32 : BitVec 32)),
       .i64 bPtr, .i64 ptPtr, .i64 outPtr]
      (ptsTo (ab 0) .full (List.replicate 256 0#8) ∗ vtWords5 ab aBytes ∗ R) tailPost := by
  ir_enter; ir_steps
  refine VDec.IR.IRReaches.conseq (naf_init_inv (bound := 16)) ?_
  refine irReaches_nat_loop_tail (measure := fun s => 256 - s.1)
    (argsOf := fun s => [.i64 (BitVec.ofNat 64 s.1), .i64 (BitVec.ofNat 64 s.2.1),
      .i64 (0#64 - BitVec.ofNat 64 s.1), .i64 (BitVec.zeroExtend 64 (0xffffffe0#32 : BitVec 32)),
      .i64 bPtr, .i64 ptPtr, .i64 outPtr])
    (invOf := nafLoopInv ab (ab 0) 16 aBytes R) ?_ (0, 0, List.replicate 256 0#8)
  rintro ⟨pos, carry, ds⟩ ih; dsimp only [nafLoopInv]
  apply VDec.IR.IRReaches.pure_left; rintro ⟨hpos, hcarry, hds_len, hds_val, hds_zero, hinv⟩
  have hblk4 : ∀ (win : BitVec 64),
      (∀ b < 5, win.getLsbD b = (leBytesToNat aBytes).testBit (pos + b)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 4
        [.i64 win, .i64 (BitVec.ofNat 64 carry), .i64 (BitVec.ofNat 64 pos),
         .i64 (BitVec.zeroExtend 64 (0xffffffe0#32 : BitVec 32)),
         .i64 (0#64 - BitVec.ofNat 64 pos), .i64 bPtr, .i64 ptPtr, .i64 outPtr]
        (ptsTo (ab 0) .full ds ∗ vtWords5 ab aBytes ∗ R) tailPost := fun win hwin => by
    let buf := (leBytesToNat aBytes / 2 ^ pos) % 32 + carry
    have hbuf_lt : buf < 33 := by omega
    have hbuf_eq : (win &&& 0x1f#64) + BitVec.ofNat 64 carry = BitVec.ofNat 64 buf := by
      rw [mask5_eq_window hwin]; apply BitVec.eq_of_toNat_eq; simp [buf, Nat.add_mod]
    ir_enter; ir_steps; rw [hbuf_eq]; constructor
    · intro hodd_b
      obtain ⟨hc'_le, hd_val, hd_eq, hc'_hi⟩ :=
        naf5_odd_props hbuf_lt ((naf_bit0_iff (by omega)).1.mp hodd_b)
      obtain ⟨_, hc'_ir, hd_ir⟩ := naf5_ir_step hbuf_lt
      ir_enter; ir_pure
      apply VDec.IR.wpOps_store8_byte (base := ab 0) (off := pos) (fullBs := ds)
        (by sep_perm) (by simp [VDec.IR.envGet]) (by omega)
      ir_steps; simp only [hd_ir, hc'_ir]
      naf_odd_step 5, 5#64, ha_lt, pos, ds, buf, naf5Carry, naf5Digit,
        hpos, hcarry, hds_len, hds_val, hds_zero, hinv, hc'_le, hd_val, hd_eq, hc'_hi,
        pos_cc_lt251_iff, ih, hcont
    · naf_even_branch aBytes, ha_lt, pos, carry, ds, buf, hpos, hcarry, hds_len, hds_val, hds_zero, hinv,
        (by omega), ((leBytesToNat aBytes / 2 ^ pos) % 32 + carry), ih, hcont
  naf_word_loads aBytes, (ab 0), 5, ha_len, ha_lt, pos, ds, R, hpos, pos_cc_lt59_iff, hblk4

private theorem naf8_vdec_reaches {pl ab post tailPost}
    (ptPtr outPtr : BitVec 64) (bBytes : List (BitVec 8)) (R : SepProp)
    (hb_len : bBytes.length = 32) (hb_lt : leBytesToNat bBytes < 2 ^ 255)
    (hcont : ∀ bNaf : List (BitVec 8),
      bNaf.length = 256 → (∀ j < 256, ValidNafDigit 128 (bNaf.getD j 0#8)) →
      nafEval bNaf = (leBytesToNat bBytes : Int) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 16
        [.i64 ptPtr, .i64 outPtr]
        (ptsTo (ab 0 + 256#64) .full bNaf ∗ vtWords5 ab bBytes ∗ R) tailPost) :
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 9
      [.i64 0#64, .i64 0#64, .i64 ptPtr, .i64 outPtr]
      (ptsTo (ab 0 + 256#64) .full (List.replicate 256 0#8) ∗ vtWords5 ab bBytes ∗ R) tailPost := by
  ir_enter; ir_steps
  refine VDec.IR.IRReaches.conseq (naf_init_inv (bound := 128)) ?_
  refine irReaches_nat_loop_tail (measure := fun s => 256 - s.1)
    (argsOf := fun s => [.i64 (BitVec.ofNat 64 s.1), .i64 (BitVec.ofNat 64 s.2.1),
      .i64 (0#64 - BitVec.ofNat 64 s.1), .i64 ptPtr, .i64 outPtr])
    (invOf := nafLoopInv ab (ab 0 + 256#64) 128 bBytes R) ?_ (0, 0, List.replicate 256 0#8)
  rintro ⟨pos, carry, ds⟩ ih; dsimp only [nafLoopInv]
  apply VDec.IR.IRReaches.pure_left; rintro ⟨hpos, hcarry, hds_len, hds_val, hds_zero, hinv⟩
  have hblk12 : ∀ (win : BitVec 64),
      (∀ b < 8, win.getLsbD b = (leBytesToNat bBytes).testBit (pos + b)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 12
        [.i64 (BitVec.ofNat 64 carry), .i64 win, .i64 (BitVec.ofNat 64 pos),
         .i64 (0#64 - BitVec.ofNat 64 pos), .i64 ptPtr, .i64 outPtr]
        (ptsTo (ab 0 + 256#64) .full ds ∗ vtWords5 ab bBytes ∗ R) tailPost := fun win hwin => by
    let buf := (leBytesToNat bBytes / 2 ^ pos) % 256 + carry
    have hbuf_lt : buf < 257 := by omega
    have hbuf_eq : BitVec.ofNat 64 carry + BitVec.zeroExtend 64 (win.truncate 8) =
        BitVec.ofNat 64 buf := by
      rw [uxtb8_eq_window hwin]; apply BitVec.eq_of_toNat_eq; simp [buf, Nat.add_comm, Nat.add_mod]
    ir_enter; ir_steps; rw [hbuf_eq]; constructor
    · intro hodd_b
      obtain ⟨hc'_le, hd_val, hd_eq, hc'_hi⟩ :=
        naf8_odd_props hbuf_lt ((naf_bit0_iff hbuf_lt).1.mp hodd_b)
      ir_enter; ir_pure
      apply VDec.IR.wpOps_store8_byte (base := ab 0 + 256#64) (off := pos) (fullBs := ds)
        (by sep_perm) (by simp [VDec.IR.envGet]) (by omega)
      ir_steps
      have hval_st : ((BitVec.ofNat 64 buf).truncate 32).truncate 8 = naf8Digit buf := by
        unfold naf8Digit; bv_omega
      simp only [hval_st, naf8_ir_carry hbuf_lt]
      naf_odd_step 8, 8#64, hb_lt, pos, ds, buf, naf8Carry, naf8Digit,
        hpos, hcarry, hds_len, hds_val, hds_zero, hinv, hc'_le, hd_val, hd_eq, hc'_hi,
        pos_cc_lt248_iff, ih, hcont
    · naf_even_branch bBytes, hb_lt, pos, carry, ds, buf, hpos, hcarry, hds_len, hds_val, hds_zero, hinv,
        hbuf_lt, ((leBytesToNat bBytes / 2 ^ pos) % 256 + carry), ih, hcont
  naf_word_loads bBytes, (ab 0 + 256#64), 8, hb_len, hb_lt, pos, ds, R, hpos, pos_cc_lt56_iff, hblk12

private theorem scan_top_vdec_reaches {pl ab post tailPost}
    (ptPtr outPtr : BitVec 64) (aNaf bNaf : List (BitVec 8)) (R : SepProp)
    (ha_len : aNaf.length = 256) (hb_len : bNaf.length = 256)
    (hcont : ∀ topIdx : Nat, topIdx < 256 →
      nafEval (aNaf.drop (topIdx + 1)) = 0 → nafEval (bNaf.drop (topIdx + 1)) = 0 →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 20
        [.i64 ptPtr, .i64 (BitVec.ofNat 64 topIdx), .i64 outPtr]
        (ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗ R) tailPost) :
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 16
      [.i64 ptPtr, .i64 outPtr]
      (ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗ R) tailPost := by
  let invOf : Nat → SepProp := fun idx =>
    ⌜idx < 256 ∧ (∀ j, idx < j → j < 256 → aNaf.getD j 0#8 = 0#8) ∧
      (∀ j, idx < j → j < 256 → bNaf.getD j 0#8 = 0#8)⌝ ∗
    ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗ R
  ir_enter; ir_steps
  rw [show BitVec.zeroExtend 64 (0xff#32 : BitVec 32) = BitVec.ofNat 64 255 by decide]
  refine VDec.IR.IRReaches.conseq (P' := invOf 255)
    (AtomSep.pure_sepConj_intro_left ⟨by decide, fun _ h1 h2 => by omega,
      fun _ h1 h2 => by omega⟩ Entails.rfl) ?_
  refine irReaches_nat_loop_tail (measure := id)
    (argsOf := fun idx => [.i64 (BitVec.ofNat 64 idx), .i64 ptPtr, .i64 outPtr])
    (invOf := invOf) ?_ 255
  intro idx ih; dsimp only [invOf]
  apply VDec.IR.IRReaches.pure_left; rintro ⟨hidx, hza, hzb⟩
  have hdone := hcont idx hidx
    (nafEval_drop_all_zero aNaf (idx + 1) fun j h1 h2 => hza j (by omega) (by omega))
    (nafEval_drop_all_zero bNaf (idx + 1) fun j h1 h2 => hzb j (by omega) (by omega))
  ir_enter; ir_pure
  apply VDec.IR.wpOps_load8_u32_byte (base := ab 0) (dq := .full) (off := idx) (fullBs := aNaf)
    (by sep_perm) (by simp [VDec.IR.envGet]) (by omega)
  ir_steps; constructor
  · intro _; exact VDec.IR.IRReaches.conseq (by sep_perm) hdone
  · intro ha0_b
    have ha0 := naf_byte_eq_zero_of_zext32 (by omega : idx < aNaf.length) (by simpa using ha0_b)
    ir_enter; ir_steps; constructor
    · intro _; exact VDec.IR.IRReaches.conseq (by sep_perm) hdone
    · intro hnz
      have hidx_pos : 0 < idx := by
        cases idx with | zero => exact absurd hnz (by decide) | succ _ => omega
      ir_enter; ir_pure
      apply VDec.IR.wpOps_load8_u32_byte (base := ab 0 + 256#64) (dq := .full) (off := idx)
        (fullBs := bNaf) (by sep_perm) (by simp [VDec.IR.envGet]) (by omega)
      ir_steps; constructor
      · intro hb0_b
        have hb0 := naf_byte_eq_zero_of_zext32 (by omega : idx < bNaf.length) (by simpa using hb0_b)
        rw [show BitVec.ofNat 64 idx - 1#64 = BitVec.ofNat 64 (idx - 1) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega]
        refine VDec.IR.IRReaches.conseq ?_ (ih (idx - 1) (by dsimp; omega))
        refine Entails.trans (by sep_perm)
          (AtomSep.pure_sepConj_intro_left ⟨by omega,
            fun j h1 h2 => if hj : j = idx then hj ▸ ha0 else hza j (by omega) h2,
            fun j h1 h2 => if hj : j = idx then hj ▸ hb0 else hzb j (by omega) h2⟩
            Entails.rfl)
      · intro _; exact VDec.IR.IRReaches.conseq (by sep_perm) hdone

/-! ## 3. Modular Straus Loop Blocks (`BLK 36`, `BLK 34`, `BLK 29`, `BLK 21..28`) -/

private theorem wpOps_b_table_op {pl ab rest env P R_extra kCont}
    (isNeg : Bool) (oddAddr : BitVec 64) (oddNs : List AffineNiels51)
    (ed : Ed51Point) (P_pt : EdPoint) (zA' zB : Int) (j : Nat) (dB : BitVec 8)
    (honP : edOnCurve P_pt = true) (hodd : AffineNielsNafTable64 oddNs edBasepoint)
    (hj_lt : j < 64)
    (hj_eq : (if isNeg then -((2 * j + 1 : Nat) : Int) else ((2 * j + 1 : Nat) : Int)) = dB.toInt)
    (hed : Ed51Valid ed (edAdd (edZSmul zA' P_pt) (edZSmul (2 * zB) edBasepoint)))
    (hab : (ab 0).toNat + 2256 ≤ Arm64.USER_VA_LIMIT) (hodd_bnd : oddAddr.toNat + 7680 ≤ 2 ^ 64)
    {argIdxs : List Nat}
    (hargs : VDec.IR.envGetList env argIdxs =
      [.i64 (ab 0 + 1920#64), .i64 (ab 0 + 2080#64), .i64 (oddAddr + BitVec.ofNat 64 (j * 120))])
    (hent : P ⊢ ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsTo (ab 0 + 2080#64) .full (ed51Bytes ed) ∗
      ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ R_extra)
    (hnext : ∀ c' : Completed51Point,
      Completed51Valid c' (edAdd (edZSmul zA' P_pt) (edZSmul (dB.toInt + 2 * zB) edBasepoint)) →
      VDec.IR.wpOps (vtCallees pl) ab rest env
        (ptsTo (ab 0 + 1920#64) .full (completed51Bytes c') ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
         ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ R_extra) kCont) :
    VDec.IR.wpOps (vtCallees pl) ab (.call (if isNeg then 7 else 6) argIdxs 0 :: rest) env P kCont := by
  have ⟨hodd_len, hodd_at⟩ : oddNs.length = 64 ∧
      ∀ k < 64, AffineNiels51Valid (oddNs.getD k fe51AffineNielsZero) (edSmul (2 * k + 1) edBasepoint) := by
    unfold AffineNielsNafTable64 at hodd; exact hodd
  have hsub_bnd : (oddAddr + BitVec.ofNat 64 (j * 120)).toNat + 120 ≤ 2 ^ 64 := by
    have := oddAddr.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := j * 120) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hstep := straus_b_step isNeg zA' (2 * zB) j dB honP (by omega) hj_eq
  cases isNeg <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
     exact wpOps_table_op (toBytes := affineNiels51Bytes) (dflt := fe51AffineNielsZero) (stride := 120)
       (fun _ _ => length_affineNiels51Bytes _) (by omega) (by omega) ⟨_, _, _, _, _, _, _, _, _, rfl⟩
       (fun _ h8 h0 h1 => AtomSep.pure_sepConj_intro_left ⟨h8, h0, h1, hed, hodd_at j hj_lt,
         ab_slot_bnd hab (off := 1920) (by decide), ab_slot_bnd hab (off := 2080) (by decide), hsub_bnd⟩ Entails.rfl)
       (fun _ _ => Entails.rfl) hargs hent (fun c' hc' => hnext c' (by rwa [← hstep])))

private theorem wpOps_a_table_op {pl ab rest env P R_extra kCont}
    (isNeg : Bool) (ns : List ProjNiels51) (ed : Ed51Point) (P_pt : EdPoint)
    (zA zB : Int) (j : Nat) (dA : BitVec 8)
    (honP : edOnCurve P_pt = true) (hns : ProjNielsNafTable8 ns P_pt)
    (hj_lt : j < 8)
    (hj_eq : (if isNeg then -((2 * j + 1 : Nat) : Int) else ((2 * j + 1 : Nat) : Int)) = dA.toInt)
    (hed : Ed51Valid ed (edAdd (edZSmul (2 * zA) P_pt) (edZSmul (2 * zB) edBasepoint)))
    (hab : (ab 0).toNat + 2256 ≤ Arm64.USER_VA_LIMIT)
    {argIdxs : List Nat}
    (hargs : VDec.IR.envGetList env argIdxs =
      [.i64 (ab 0 + 1920#64), .i64 (ab 0 + 2080#64), .i64 ((ab 0 + 512#64) + BitVec.ofNat 64 (j * 160))])
    (hent : P ⊢ ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsTo (ab 0 + 2080#64) .full (ed51Bytes ed) ∗
      ptsTo (ab 0 + 512#64) .full (projNielsTableBytes ns) ∗ R_extra)
    (hnext : ∀ c' : Completed51Point,
      Completed51Valid c' (edAdd (edZSmul (dA.toInt + 2 * zA) P_pt) (edZSmul (2 * zB) edBasepoint)) →
      VDec.IR.wpOps (vtCallees pl) ab rest env
        (ptsTo (ab 0 + 1920#64) .full (completed51Bytes c') ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
         ptsTo (ab 0 + 512#64) .full (projNielsTableBytes ns) ∗ R_extra) kCont) :
    VDec.IR.wpOps (vtCallees pl) ab (.call (if isNeg then 5 else 4) argIdxs 0 :: rest) env P kCont := by
  have ⟨hns_len, hns_at⟩ : ns.length = 8 ∧
      ∀ k < 8, ProjNiels51Valid (ns.getD k fe51ProjNielsZero) (edSmul (2 * k + 1) P_pt) := by
    unfold ProjNielsNafTable8 at hns; exact hns
  have hns_bnd : (ab 0 + 512#64).toNat + 1280 ≤ 2 ^ 64 := ab_slot_bnd hab (off := 512) (sz := 1280) (by decide)
  have hsub_bnd : ((ab 0 + 512#64) + BitVec.ofNat 64 (j * 160)).toNat + 160 ≤ 2 ^ 64 := by
    rw [BitVec.add_assoc, show (512#64 : BitVec 64) + BitVec.ofNat 64 (j * 160) =
      BitVec.ofNat 64 (512 + j * 160) by apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]]
    exact ab_slot_bnd hab (off := 512 + j * 160) (sz := 160) (by omega)
  have hstep := straus_a_step isNeg (2 * zA) (2 * zB) j dA honP (by omega) hj_eq
  cases isNeg <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
     exact wpOps_table_op (toBytes := projNiels51Bytes) (dflt := fe51ProjNielsZero) (stride := 160)
       (fun _ _ => length_projNiels51Bytes _) (by omega) (by omega) ⟨_, _, _, _, _, _, _, _, _, rfl⟩
       (fun _ h8 h0 h1 => AtomSep.pure_sepConj_intro_left ⟨h8, h0, h1, hed, hns_at j hj_lt,
         ab_slot_bnd hab (off := 1920) (by decide), ab_slot_bnd hab (off := 2080) (by decide), hsub_bnd⟩ Entails.rfl)
       (fun _ _ => Entails.rfl) hargs hent (fun c' hc' => hnext c' (by rwa [← hstep])))

private abbrev vtPost (pl : LinkPlacement) (ab : VDec.IR.AllocaId → BitVec 64)
    (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint) (bBytes : List (BitVec 8)) :
    List VDec.IR.Val → SepProp :=
  fun rv =>
    VDec.Lift.abiCallPostSret (vtSpec pl outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes)
      [.i64 outPtr, .i64 aPtr, .i64 ptPtr, .i64 bPtr] 0 rv ∗ ptsToUninit (ab 0) 2256 ∗ emp

private abbrev vtTailPost (pl : LinkPlacement)
    (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint) (bBytes : List (BitVec 8)) :
    List VDec.IR.Val → SepProp :=
  VDec.Lift.abiCallPostSret (vtSpec pl outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes)
    [.i64 outPtr, .i64 aPtr, .i64 ptPtr, .i64 bPtr] 0

private theorem vtWords5_bupd_uninit (ab : Nat → BitVec 64) (bs : List (BitVec 8)) :
    vtWords5 ab bs ⊢ |==> (ptsToUninit (ab 0 + 512#64) 32 ∗ ptsToUninit (ab 0 + 544#64) 8) := by
  have h32 : (ptsToUninit (ab 0 + 512#64) 32 ∗ ptsToUninit (ab 0 + 544#64) 8) =
      (ptsToUninit (ab 0 + 512#64) 8 ∗ ptsToUninit (ab 0 + 520#64) 8 ∗
       ptsToUninit (ab 0 + 528#64) 8 ∗ ptsToUninit (ab 0 + 536#64) 8 ∗ ptsToUninit (ab 0 + 544#64) 8) := by
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl]
    iterate 3 (rw [AtomSep.ptsToUninit_add (by omega)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  rw [h32]; dsimp only [vtWords5]; sep_frame

section StrausBlocks
variable {pl : LinkPlacement} {ab : Nat → BitVec 64}
variable (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
variable (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint) (bBytes : List (BitVec 8))
variable (aNaf bNaf : List (BitVec 8)) (ns : List ProjNiels51) (oddNs : List AffineNiels51)

private theorem straus_blk36_exit (nextR : Proj51Point)
    (haNaf_len : aNaf.length = 256) (hbNaf_len : bNaf.length = 256)
    (hns : ProjNielsNafTable8 ns P)
    (hfinal : Proj51Valid nextR
      (edAdd (edSmul (leBytesToNat aBytes) P) (edSmul (leBytesToNat bBytes) edBasepoint)))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64) (hab : (ab 0).toNat + 2256 ≤ Arm64.USER_VA_LIMIT) :
    let oddAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab
      (vtPost pl ab outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes) 36 [.i64 outPtr]
      (ptsTo (ab 0 + 1792#64) .full (proj51Bytes nextR) ∗
       ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
       ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗
       ptsTo (ab 0 + 512#64) .full (projNielsTableBytes ns) ∗
       ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
       vtTail ab outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt bBytes)
      (vtTailPost pl outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes) := by
  intro oddAddr
  have ⟨hXt, hYt, hZt⟩ : Fe51Tight nextR.X ∧ Fe51Tight nextR.Y ∧ Fe51Tight nextR.Z := by
    unfold Proj51Valid at hfinal; exact hfinal.1
  have hXw := hXt.toWide; have hYw := hYt.toWide; have hZw := hZt.toWide
  have ho_bnd : ∀ off, off ≤ 120 → (outPtr + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 :=
    fun off hoff => by
      have := outPtr.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  ir_enter
  dsimp only [vtTail]
  ir_alloca_split outPtr [40, 40, 40, 40]
  ir_sep_rw [ptsTo_proj51_fields (ab 0 + 1792#64) .full nextR]
  conv => arg 5; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  apply wpOps_call_fe51Mul (dst := outPtr) hXw hZw (by omega)
    (ab_slot_bnd hab (off := 1792) (by decide)) (ab_slot_bnd hab (off := 1872) (by decide))
    (hargs := by simp [VDec.IR.envGetList, VDec.IR.envGet]) (hent := by sep_frame; exact Entails.rfl)
  intro Xo hXot hXofp; ir_steps
  apply wpOps_call_fe51Mul (dst := outPtr + 40#64) hYw hZw (ho_bnd 40 (by decide))
    (ab_slot_bnd hab (off := 1832) (by decide)) (ab_slot_bnd hab (off := 1872) (by decide))
    (hargs := by simp [VDec.IR.envGetList, VDec.IR.envGet]) (hent := by sep_frame; exact Entails.rfl)
  intro Yo hYot hYofp; ir_steps
  apply wpOps_call_pow2k (dst := outPtr + 80#64) (k := 1) (by decide) (by decide) hZw
    (ho_bnd 80 (by decide)) (ab_slot_bnd hab (off := 1872) (by decide))
    (hargs := by simp [VDec.IR.envGetList, VDec.IR.envGet]) (hent := by sep_frame; exact Entails.rfl)
  intro Zo hZot hZofp; ir_steps
  apply wpOps_call_fe51Mul (dst := outPtr + 120#64) hXw hYw (ho_bnd 120 (by decide))
    (ab_slot_bnd hab (off := 1792) (by decide)) (ab_slot_bnd hab (off := 1832) (by decide))
    (hargs := by simp [VDec.IR.envGetList, VDec.IR.envGet]) (hent := by sep_frame; exact Entails.rfl)
  intro To hTot hTofp
  let outPt : Ed51Point := ⟨Xo, Yo, Zo, To⟩
  have hout_val : Ed51Valid outPt
      (edAdd (edSmul (leBytesToNat aBytes) P) (edSmul (leBytesToNat bBytes) edBasepoint)) :=
    proj51_as_ed51_valid hfinal hXot hXofp hYot hYofp hZot hZofp hTot hTofp
  ir_sep_apply (bupd_uninit (ab 0) aNaf 256 haNaf_len)
  ir_sep_apply (bupd_uninit (ab 0 + 256#64) bNaf 256 hbNaf_len)
  ir_sep_apply (bupd_uninit (ab 0 + 512#64) (projNielsTableBytes ns) 1280 (length_projNielsNaf8 hns))
  ir_sep_apply (bupd_uninit (ab 0 + 1792#64) (fe51Bytes nextR.X) 40 (length_fe51Bytes _))
  ir_sep_apply (bupd_uninit (ab 0 + 1832#64) (fe51Bytes nextR.Y) 40 (length_fe51Bytes _))
  ir_sep_apply (bupd_uninit (ab 0 + 1872#64) (fe51Bytes nextR.Z) 40 (length_fe51Bytes _))
  ir_alloca_reclaim (ab 0)
  apply VDec.IR.wpOps_nil_ret_intro
  dsimp only [vtPost, vtSpec, AbiSpec.withPersCtx, edwardsVartimeDoubleScalarMulSpec]
  ir_abi_simp
  have hex : ptsTo outPtr .full (ed51Bytes outPt) ⊢
      sepExists fun out : Ed51Point =>
        ⌜Ed51Valid out (edAdd (edSmul (leBytesToNat aBytes) P)
          (edSmul (leBytesToNat bBytes) edBasepoint))⌝ ∗ ptsTo outPtr .full (ed51Bytes out) :=
    Entails.trans (AtomSep.pure_sepConj_intro_left hout_val Entails.rfl)
      (AtomSep.sepExists_intro (fun out : Ed51Point =>
        ⌜Ed51Valid out (edAdd (edSmul (leBytesToNat aBytes) P)
          (edSmul (leBytesToNat bBytes) edBasepoint))⌝ ∗ ptsTo outPtr .full (ed51Bytes out)) outPt)
  rw [ptsTo_ed51_fields outPtr .full outPt] at hex
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ hex))
  dsimp only [outPt]; sep_cancel

private theorem straus_blk34_proj {post tailPost}
    (oddAddr : BitVec 64) (idx : Nat) (rPt : Proj51Point) (comp : Completed51Point)
    (Q : EdPoint) (R_const : SepProp) (hidx : idx < 256) (hcomp : Completed51Valid comp Q)
    (hab : (ab 0).toNat + 2256 ≤ Arm64.USER_VA_LIMIT)
    (hZero : ∀ nextR : Proj51Point, idx = 0 → Proj51Valid nextR Q →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 36 [.i64 outPtr]
        (ptsTo (ab 0 + 1792#64) .full (proj51Bytes nextR) ∗
         ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const) tailPost)
    (hStep : ∀ nextR : Proj51Point, 0 < idx → Proj51Valid nextR Q →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 21
        [.i64 (BitVec.ofNat 64 (idx - 1)), .i64 160#64, .i64 120#64, .i64 oddAddr, .i64 outPtr]
        (ptsTo (ab 0 + 1792#64) .full (proj51Bytes nextR) ∗
         ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const) tailPost) :
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 34
      [.i64 (BitVec.ofNat 64 idx), .i64 outPtr, .i64 160#64, .i64 120#64, .i64 oddAddr]
      (ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
       ptsTo (ab 0 + 1920#64) .full (completed51Bytes comp) ∗
       ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const) tailPost := by
  obtain ⟨hcX, hcY, hcZ, hcT⟩ := completed51Valid_wide hcomp
  ir_enter
  ir_sep_rw [ptsTo_completed51_fields (ab 0 + 1920#64) .full comp]
  ir_alloca_split (ab 0 + 2080#64) [40, 40, 40, 40]
  conv => arg 5; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  vt_mul_ab hab, hcX, hcT, 2080, 1920, 2040; intro Xr hXrt hXrfp; ir_steps
  vt_mul_ab hab, hcY, hcZ, 2120, 1960, 2000; intro Yr hYrt hYrfp; ir_steps
  vt_mul_ab hab, hcZ, hcT, 2160, 2000, 2040; intro Zr hZrt hZrfp
  let nextR : Proj51Point := ⟨Xr, Yr, Zr⟩
  have hnextR : Proj51Valid nextR Q :=
    completed51_as_proj51_valid hcomp hXrt hXrfp hYrt hYrfp hZrt hZrfp
  have hjoin := (ptsTo_proj51_fields (ab 0 + 2080#64) .full nextR).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
  ir_sep_rw [hjoin, proj51Bytes_ptsTo16_eq (ab 0 + 2080#64) .full nextR]
  ir_sep_apply (bupd_uninit (ab 0 + 1792#64) (proj51Bytes rPt) 120 (length_proj51Bytes rPt))
  ir_alloca_split (ab 0 + 1792#64) [16, 16, 16, 16, 16, 16, 16, 8]
  conv => arg 5; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  repeat ir_step_mem
  conv => arg 5; simp only [BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
    AtomSep.Pure.word128OfBytesLE_leBytes128]
  have h1792_fold := (proj51Bytes_ptsTo16_eq (ab 0 + 1792#64) .full nextR).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1792_fold
  ir_sep_rw [h1792_fold]
  ir_sep_apply (bupd_uninit (ab 0 + 1920#64) (fe51Bytes comp.X) 40 (length_fe51Bytes _))
  ir_sep_apply (bupd_uninit (ab 0 + 1960#64) (fe51Bytes comp.Y) 40 (length_fe51Bytes _))
  ir_sep_apply (bupd_uninit (ab 0 + 2000#64) (fe51Bytes comp.Z) 40 (length_fe51Bytes _))
  ir_sep_apply (bupd_uninit (ab 0 + 2040#64) (fe51Bytes comp.T) 40 (length_fe51Bytes _))
  ir_alloca_reclaim (ab 0 + 1920#64) 160
  ir_alloca_reclaim (ab 0 + 2080#64) 160
  ir_steps; constructor
  · intro h0_b
    have hidx0 : idx = 0 := by
      have ht := congrArg BitVec.toNat (by simpa using h0_b : BitVec.ofNat 64 idx = 0#64)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hZero nextR hidx0 hnextR)
  · intro hnz
    have hidx_pos : 0 < idx := by
      cases idx with | zero => exact absurd hnz (by decide) | succ _ => omega
    ir_enter; ir_steps
    rw [show BitVec.ofNat 64 idx - 1#64 = BitVec.ofNat 64 (idx - 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hStep nextR hidx_pos hnextR)

private theorem straus_blk29_b_step {post tailPost}
    (oddAddr : BitVec 64) (idx : Nat) (zA' zB : Int) (dB : BitVec 8)
    (comp : Completed51Point) (R_noOdd : SepProp)
    (honP : edOnCurve P = true) (hodd : AffineNielsNafTable64 oddNs edBasepoint)
    (hdB_val : ValidNafDigit 128 dB) (hdB_ne : dB ≠ 0#8)
    (hcomp : Completed51Valid comp (edAdd (edZSmul zA' P) (edZSmul (2 * zB) edBasepoint)))
    (hab : (ab 0).toNat + 2256 ≤ Arm64.USER_VA_LIMIT) (hodd_bnd : oddAddr.toNat + 7680 ≤ 2 ^ 64)
    (hblk34 : ∀ c' : Completed51Point,
      Completed51Valid c' (edAdd (edZSmul zA' P) (edZSmul (dB.toInt + 2 * zB) edBasepoint)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 34
        [.i64 (BitVec.ofNat 64 idx), .i64 outPtr, .i64 160#64, .i64 120#64, .i64 oddAddr]
        (ptsTo (ab 0 + 1920#64) .full (completed51Bytes c') ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
         ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ R_noOdd) tailPost) :
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 29
      [.i64 ((signTag32 dB &&& 0xff#32).zeroExtend 64), .i64 (dB.signExtend 64),
       .i64 120#64, .i64 oddAddr, .i64 (BitVec.ofNat 64 idx), .i64 outPtr, .i64 160#64]
      (ptsTo (ab 0 + 1920#64) .full (completed51Bytes comp) ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
       ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ R_noOdd) tailPost := by
  obtain ⟨_, _, hdB_sign⟩ := signTag32_dispatch dB
  obtain ⟨hdB_pos_iff, hdB_neg_iff⟩ := hdB_sign hdB_ne
  ir_enter; ir_steps; constructor
  · intro hneg_b
    obtain ⟨hj_lt, hj_eq, hbit, hj_off⟩ := naf8_neg_vdec dB hdB_val (hdB_neg_iff.1 hneg_b)
    ir_enter; vt_comp_to_ed hab, hcomp
    intro ed hed; ir_steps; constructor
    · intro hbad; rw [hbit] at hbad; cases hbad
    · intro _; ir_enter; ir_steps
      apply wpOps_b_table_op (R_extra := R_noOdd) true oddAddr oddNs ed P zA' zB
        ((dB.toInt.natAbs - 1) / 2) dB honP hodd hj_lt hj_eq hed hab hodd_bnd
        (by simp only [VDec.IR.envGetList, VDec.IR.envGet, BitVec.add_comm oddAddr, hj_off]) (by sep_perm)
      intro c' hc'; ir_steps; exact hblk34 c' hc'
  · intro hpos_b
    obtain ⟨hj_lt, hj_eq, hbit, hj_off⟩ := naf8_pos_vdec dB hdB_val (hdB_pos_iff.1 hpos_b)
    ir_enter; vt_comp_to_ed hab, hcomp
    intro ed hed; ir_steps; constructor
    · intro hbad; rw [hbit] at hbad; cases hbad
    · intro _; ir_enter; ir_steps
      apply wpOps_b_table_op (R_extra := R_noOdd) false oddAddr oddNs ed P zA' zB
        ((dB.toInt.natAbs - 1) / 2) dB honP hodd hj_lt hj_eq hed hab hodd_bnd
        (by simp only [VDec.IR.envGetList, VDec.IR.envGet, BitVec.add_comm oddAddr, hj_off]) (by sep_perm)
      intro c' hc'; ir_steps; exact hblk34 c' hc'

private theorem straus_vdec_reaches (topIdx : Nat) (r0 : Proj51Point)
    (honP : edOnCurve P = true) (ha_lt : leBytesToNat aBytes < 2 ^ 255)
    (hb_lt : leBytesToNat bBytes < 2 ^ 255)
    (haNaf_len : aNaf.length = 256) (hbNaf_len : bNaf.length = 256)
    (haNaf_val : ∀ j < 256, ValidNafDigit 16 (aNaf.getD j 0#8))
    (hbNaf_val : ∀ j < 256, ValidNafDigit 128 (bNaf.getD j 0#8))
    (haNaf_eval : nafEval aNaf = (leBytesToNat aBytes : Int))
    (hbNaf_eval : nafEval bNaf = (leBytesToNat bBytes : Int))
    (hns : ProjNielsNafTable8 ns P) (hodd : AffineNielsNafTable64 oddNs edBasepoint)
    (htop : topIdx < 256)
    (hr0 : Proj51Valid r0
      (edAdd (edZSmul (nafEval (aNaf.drop (topIdx + 1))) P)
             (edZSmul (nafEval (bNaf.drop (topIdx + 1))) edBasepoint)))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 2256 ≤ Arm64.USER_VA_LIMIT)
    (hodd_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id).toNat + 7680 ≤ 2 ^ 64) :
    let oddAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab
      (vtPost pl ab outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes)
      21 [.i64 (BitVec.ofNat 64 topIdx), .i64 160#64, .i64 120#64, .i64 oddAddr, .i64 outPtr]
      (ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗
       ptsTo (ab 0 + 512#64) .full (projNielsTableBytes ns) ∗
       ptsTo (ab 0 + 1792#64) .full (proj51Bytes r0) ∗
       ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
       ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
       vtTail ab outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt bBytes)
      (vtTailPost pl outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes) := by
  intro oddAddr
  let Qp := vtPost pl ab outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes
  let Qt := vtTailPost pl outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes
  let tail := vtTail ab outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt bBytes
  let R_const := ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗
    ptsTo (ab 0 + 512#64) .full (projNielsTableBytes ns) ∗
    ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗ tail
  let invOf : Nat × Proj51Point → SepProp := fun s =>
    ⌜s.1 < 256 ∧ Proj51Valid s.2
      (edAdd (edZSmul (nafEval (aNaf.drop (s.1 + 1))) P)
             (edZSmul (nafEval (bNaf.drop (s.1 + 1))) edBasepoint))⌝ ∗
    ptsTo (ab 0 + 1792#64) .full (proj51Bytes s.2) ∗
    ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const
  refine VDec.IR.IRReaches.conseq (P' := invOf (topIdx, r0))
    (Entails.trans (by dsimp only [R_const, tail]; sep_perm)
      (AtomSep.pure_sepConj_intro_left ⟨htop, hr0⟩ Entails.rfl)) ?_
  refine irReaches_nat_loop_tail (measure := Prod.fst)
    (argsOf := fun s =>
      [.i64 (BitVec.ofNat 64 s.1), .i64 160#64, .i64 120#64, .i64 oddAddr, .i64 outPtr])
    (invOf := invOf) ?_ (topIdx, r0)
  rintro ⟨idx, rPt⟩ ih; dsimp only [invOf]
  apply VDec.IR.IRReaches.pure_left; rintro ⟨hidx, hrPt⟩
  let zA := nafEval (aNaf.drop (idx + 1)); let zB := nafEval (bNaf.drop (idx + 1))
  let dA := aNaf.getD idx 0#8; let dB := bNaf.getD idx 0#8
  have hdA_eq : aNaf[idx]'(by omega) = dA := by
    simp [dA, List.getElem?_eq_getElem (by omega : idx < aNaf.length)]
  have hdB_eq : bNaf[idx]'(by omega) = dB := by
    simp [dB, List.getElem?_eq_getElem (by omega : idx < bNaf.length)]
  have hdropA : nafEval (aNaf.drop idx) = dA.toInt + 2 * zA := nafEval_drop_step aNaf idx (by omega)
  have hdropB : nafEval (bNaf.drop idx) = dB.toInt + 2 * zB := nafEval_drop_step bNaf idx (by omega)
  have hblk34 : ∀ comp : Completed51Point,
      Completed51Valid comp
        (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (nafEval (bNaf.drop idx)) edBasepoint)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab Qp
        34 [.i64 (BitVec.ofNat 64 idx), .i64 outPtr, .i64 160#64, .i64 120#64, .i64 oddAddr]
        (ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
         ptsTo (ab 0 + 1920#64) .full (completed51Bytes comp) ∗
         ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const) Qt := fun comp hcomp =>
    straus_blk34_proj outPtr oddAddr idx rPt comp _ R_const hidx hcomp hab
      (fun nextR hidx0 hnextR => by
        have hfinal : Proj51Valid nextR
            (edAdd (edSmul (leBytesToNat aBytes) P) (edSmul (leBytesToNat bBytes) edBasepoint)) := by
          rw [hidx0] at hnextR
          simpa [haNaf_eval, hbNaf_eval,
            edZSmul_eq_edSmul (by omega : leBytesToNat aBytes < 2 ^ 256) honP,
            edZSmul_eq_edSmul (by omega : leBytesToNat bBytes < 2 ^ 256) edOnCurve_edBasepoint]
            using hnextR
        exact VDec.IR.IRReaches.conseq (by dsimp only [R_const, tail]; sep_perm)
          (straus_blk36_exit outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes aNaf bNaf
            ns oddNs nextR haNaf_len hbNaf_len hns hfinal hout_bnd hab))
      (fun nextR hpos hnextR =>
        VDec.IR.IRReaches.conseq (AtomSep.pure_sepConj_intro_left
          ⟨by omega, by simpa [show idx - 1 + 1 = idx by omega] using hnextR⟩ Entails.rfl)
          (ih (idx - 1, nextR) (by dsimp; omega)))
  let R_noOdd := ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
    ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗
    ptsTo (ab 0 + 512#64) .full (projNielsTableBytes ns) ∗ tail
  have hblk29 : ∀ comp : Completed51Point, dB ≠ 0#8 →
      Completed51Valid comp
        (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (2 * zB) edBasepoint)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab Qp
        29 [.i64 ((signTag32 dB &&& 0xff#32).zeroExtend 64), .i64 (dB.signExtend 64),
            .i64 120#64, .i64 oddAddr, .i64 (BitVec.ofNat 64 idx), .i64 outPtr, .i64 160#64]
        (ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
         ptsTo (ab 0 + 1920#64) .full (completed51Bytes comp) ∗
         ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const) Qt := fun comp hdB_ne hcomp =>
    VDec.IR.IRReaches.conseq (by dsimp only [R_const, R_noOdd]; sep_perm)
      (straus_blk29_b_step outPtr P oddNs oddAddr idx (nafEval (aNaf.drop idx)) zB dB comp R_noOdd
        honP hodd (hbNaf_val idx hidx) hdB_ne hcomp hab hodd_bnd
        (fun c' hc' => VDec.IR.IRReaches.conseq (by dsimp only [R_const, R_noOdd]; sep_perm)
          (hblk34 c' (by rwa [← hdropB] at hc'))))
  have hblk25 : ∀ comp : Completed51Point,
      Completed51Valid comp
        (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (2 * zB) edBasepoint)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab Qp
        25 [.i64 (BitVec.ofNat 64 idx), .i64 120#64, .i64 oddAddr, .i64 outPtr, .i64 160#64]
        (ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
         ptsTo (ab 0 + 1920#64) .full (completed51Bytes comp) ∗
         ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const) Qt := fun comp hcomp => by
    obtain ⟨_, hdB_ne_iff, _⟩ := signTag32_dispatch dB
    ir_enter; ir_pure
    apply VDec.IR.wpOps_load8_s64_byte (base := ab 0 + 256#64) (dq := .full) (off := idx)
      (fullBs := bNaf) (by dsimp only [R_const]; sep_perm) (by simp [VDec.IR.envGet]) (by omega)
    rw [hdB_eq]; ir_steps
    change (Arm64.ConditionHolds .NE (AtomSep.logicalPState (signTag32 dB &&& 0xff#32)) = true → _) ∧
           (Arm64.ConditionHolds .NE (AtomSep.logicalPState (signTag32 dB &&& 0xff#32)) = false → _)
    constructor
    · intro hne
      exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm)
        (hblk29 comp (hdB_ne_iff.1 hne) hcomp)
    · intro hne_f
      have hdB0 : dB = 0#8 := Classical.byContradiction fun hne =>
        absurd (hdB_ne_iff.2 hne) (by rw [hne_f]; decide)
      ir_enter; ir_steps
      exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm)
        (hblk34 comp (by rw [hdropB, hdB0]; simpa using hcomp))
  ir_enter; ir_steps
  apply wpOps_call_projDouble hrPt (ab_slot_bnd hab (off := 1920) (by decide))
    (ab_slot_bnd hab (off := 1792) (by decide)) (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro c0 hc0
  have hc0' : Completed51Valid c0 (edAdd (edZSmul (2 * zA) P) (edZSmul (2 * zB) edBasepoint)) := by
    rw [← straus_double_eq zA zB honP]; exact hc0
  ir_pure
  apply VDec.IR.wpOps_load8_s64_byte (base := ab 0) (dq := .full) (off := idx) (fullBs := aNaf)
    (by dsimp only [R_const]; sep_perm) (by simp [VDec.IR.envGet]) (by omega)
  rw [hdA_eq]; ir_steps
  obtain ⟨hdA_eq_iff, _, hdA_sign⟩ := signTag32_dispatch dA
  change (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 dA &&& 0xff#32)) = true → _) ∧
         (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 dA &&& 0xff#32)) = false → _)
  constructor
  · intro heq_b
    exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm)
      (hblk25 c0 (by rw [hdropA, hdA_eq_iff.1 heq_b]; simpa using hc0'))
  · intro heq_f
    have hdA_ne : dA ≠ 0#8 := fun h0 => absurd (hdA_eq_iff.2 h0) (by rw [heq_f]; decide)
    obtain ⟨hdA_pos_iff, hdA_neg_iff⟩ := hdA_sign hdA_ne
    ir_enter; ir_steps; constructor
    · intro hneg_b
      obtain ⟨hj_lt, hj_eq, hcs_f, hj_off⟩ := naf5_neg_vdec dA (haNaf_val idx hidx) (hdA_neg_iff.1 hneg_b)
      ir_enter; vt_comp_to_ed hab, hc0'
      intro ed hed; ir_steps; constructor
      · intro hbad; rw [hcs_f] at hbad; cases hbad
      · intro _; ir_enter; ir_steps
        apply wpOps_a_table_op true ns ed P zA zB ((dA.toInt.natAbs - 1) / 2) dA honP hns
          hj_lt hj_eq hed hab (by dsimp only [VDec.IR.envGetList, VDec.IR.envGet]; rw [hj_off]) (by sep_perm)
        intro c1 hc1
        have hc1' : Completed51Valid c1
            (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (2 * zB) edBasepoint)) := by
          rwa [← hdropA] at hc1
        ir_pure
        apply VDec.IR.wpOps_load8_s64_byte (base := ab 0 + 256#64) (dq := .full) (off := idx)
          (fullBs := bNaf) (by sep_perm) (by simp [VDec.IR.envGet]) (by omega)
        rw [hdB_eq]; ir_steps
        obtain ⟨hdB_eq_iff, _, _⟩ := signTag32_dispatch dB
        change (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 dB &&& 0xff#32)) = true → _) ∧
               (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 dB &&& 0xff#32)) = false → _)
        constructor
        · intro hb0_b
          exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm)
            (hblk34 c1 (by rw [hdropB, hdB_eq_iff.1 hb0_b]; simpa using hc1'))
        · intro hb0_f
          have hdB_ne : dB ≠ 0#8 := fun h0 => absurd (hdB_eq_iff.2 h0) (by rw [hb0_f]; decide)
          exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm) (hblk29 c1 hdB_ne hc1')
    · intro hpos_b
      obtain ⟨hj_lt, hj_eq, hcs_f, hj_off⟩ := naf5_pos_vdec dA (haNaf_val idx hidx) (hdA_pos_iff.1 hpos_b)
      ir_enter; vt_comp_to_ed hab, hc0'
      intro ed hed; ir_steps; constructor
      · intro hbad; rw [hcs_f] at hbad; cases hbad
      · intro _; ir_enter; ir_steps
        apply wpOps_a_table_op false ns ed P zA zB ((dA.toInt.natAbs - 1) / 2) dA honP hns
          hj_lt hj_eq hed hab (by dsimp only [VDec.IR.envGetList, VDec.IR.envGet]; rw [hj_off]) (by sep_perm)
        intro c1 hc1; ir_steps
        exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm)
          (hblk25 c1 (by rwa [← hdropA] at hc1))

/-! ## 4. Entry Phases (`BLK 0..20`) & Top-Level `AbiCallOk` Theorem -/

private theorem vartime_entry_reaches
    (hpt : Ed51Valid pt P) (ha_len : aBytes.length = 32) (hb_len : bBytes.length = 32)
    (ha_lt : leBytesToNat aBytes < 2 ^ 255) (hb_lt : leBytesToNat bBytes < 2 ^ 255)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64) (hpt_bnd : ptPtr.toNat + 160 ≤ 2 ^ 64)
    (hodd_val : AffineNielsNafTable64 oddNs edBasepoint)
    (hodd_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id).toNat + 7680 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 2256 ≤ Arm64.USER_VA_LIMIT) :
    let oneAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id
    let oddAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab
      (vtPost pl ab outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes)
      edwardsVartimeDoubleMulIR.entry [.i64 outPtr, .i64 aPtr, .i64 ptPtr, .i64 bPtr]
      (ptsToUninit (ab 0) 2256 ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
       ptsTo oneAddr .discarded (fe51Bytes fe51One) ∗
       ptsToUninit outPtr 160 ∗ ptsTo aPtr dqA aBytes ∗
       ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo bPtr dqB bBytes)
      (vtTailPost pl outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes) := by
  intro oneAddr oddAddr
  have honP : edOnCurve P = true := ed51Valid_onCurve hpt
  let tail := vtTail ab outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt bBytes
  let R_rest := ptsToUninit (ab 0 + 1792#64) 120 ∗ ptsToUninit (ab 0 + 1920#64) 160 ∗
    ptsToUninit (ab 0 + 2080#64) 160 ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
    ptsTo oneAddr .discarded (fe51Bytes fe51One) ∗ tail
  ir_enter
  ir_alloca_split (ab 0) [32, 32, 32, 32, 32, 32, 32, 32, 256, 32, 8, 1240, 120, 8, 160, 160, 16]
  ir_sep_rw [ptsTo_scalar32_u128_pair aPtr dqA aBytes ha_len]
  ir_steps
  conv => arg 7; simp only [BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
    AtomSep.Pure.word128OfBytesLE_leBytes128]
  refine VDec.IR.IRReaches.conseq ?_
    (naf5_vdec_reaches bPtr ptPtr outPtr aBytes
      (ptsToUninit (ab 0 + 256#64) 256 ∗ ptsToUninit (ab 0 + 552#64) 1240 ∗ R_rest) ha_len ha_lt ?_)
  · dsimp only [R_rest, tail, vtTail, vtWords5]
    rw [← ptsTo_zero256_16le128 (ab 0), ptsTo_scalar32_u128_pair aPtr dqA aBytes ha_len,
        ← ptsTo_2u64_le128 (ab 0 + 512#64) .full, ← ptsTo_2u64_le128 (ab 0 + 528#64) .full]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  intro aNaf haNaf_len haNaf_val haNaf_eval
  ir_sep_apply (vtWords5_bupd_uninit ab aBytes)
  ir_enter
  ir_alloca_split (ab 0 + 256#64) [32, 32, 32, 32, 32, 32, 32, 32]
  dsimp only [R_rest, tail, vtTail]
  ir_sep_rw [ptsTo_scalar32_u128_pair bPtr dqB bBytes hb_len]
  conv => arg 5; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  conv => arg 7; simp only [BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
    AtomSep.Pure.word128OfBytesLE_leBytes128]
  refine VDec.IR.IRReaches.conseq ?_
    (naf8_vdec_reaches ptPtr outPtr bBytes
      (ptsTo (ab 0) .full aNaf ∗ ptsToUninit (ab 0 + 552#64) 1240 ∗ R_rest) hb_len hb_lt ?_)
  · dsimp only [R_rest, tail, vtTail, vtWords5]
    rw [← ptsTo_zero256_16le128 (ab 0 + 256#64), ptsTo_scalar32_u128_pair bPtr dqB bBytes hb_len,
        ← ptsTo_2u64_le128 (ab 0 + 512#64) .full, ← ptsTo_2u64_le128 (ab 0 + 528#64) .full]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  intro bNaf hbNaf_len hbNaf_val hbNaf_eval
  ir_sep_apply (vtWords5_bupd_uninit ab bBytes)
  ir_alloca_reclaim (ab 0 + 512#64) 1280
  refine VDec.IR.IRReaches.conseq (by sep_perm)
    (scan_top_vdec_reaches ptPtr outPtr aNaf bNaf (ptsToUninit (ab 0 + 512#64) 1280 ∗ R_rest)
      haNaf_len hbNaf_len ?_)
  intro topIdx htop hza hzb
  ir_enter; ir_steps
  refine VDec.IR.wpOps_call0
    (spec := VDec.Lift.abiCallSpecSret 1 0 (nafLookup5FromSpec (ab 0 + 512#64) ptPtr dqPt pt P))
    (R := ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗
          ptsToUninit (ab 0 + 1792#64) 120 ∗ ptsToUninit (ab 0 + 1912#64) 8 ∗
          ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
          ptsToUninit (ab 0 + 2240#64) 16 ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
          ptsTo oneAddr .discarded (fe51Bytes fe51One) ∗
          ptsToUninit outPtr 160 ∗ ptsTo aPtr dqA aBytes ∗ ptsTo bPtr dqB bBytes)
    ⟨ab 0 + 512#64, ptPtr, dqPt, pt, P, rfl⟩ ?_ ?_
  · ir_abi_simp; dsimp only [nafLookup5FromSpec, R_rest, tail, vtTail]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left
      ⟨rfl, rfl, hpt, ab_slot_bnd hab (off := 512) (sz := 1280) (by decide), hpt_bnd⟩ Entails.rfl))
  · ir_abi_simp; dsimp only [nafLookup5FromSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro ns
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; intro hns
    ir_sep_rw [fe51Bytes_ptsToU128_eq oneAddr .discarded fe51One]
    ir_alloca_split (ab 0 + 1792#64) [16, 16, 8, 16, 16, 8, 16, 16, 8]
    conv => arg 5; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps
    have hsym8 : (vtCallees pl).1 8 = oneAddr := BitVec.add_zero _
    have hsym9 : (vtCallees pl).1 9 = oddAddr := BitVec.add_zero _
    simp only [hsym8, hsym9]
    ir_steps
    conv => arg 7; simp only [BitVec.reduceOfInt, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
      AtomSep.Pure.word128OfBytesLE_leBytes128]
    have hr0_val : Proj51Valid fe51ProjZero
        (edAdd (edZSmul (nafEval (aNaf.drop (topIdx + 1))) P)
               (edZSmul (nafEval (bNaf.drop (topIdx + 1))) edBasepoint)) := by
      have hz0 : ∀ Q, edZSmul 0 Q = edZero := fun Q => by unfold edZSmul; rfl
      rw [hza, hzb, hz0, hz0, edAdd_edZero edOnCurve_edZero]; exact fe51ProjZero_valid
    refine VDec.IR.IRReaches.conseq ?_
      (straus_vdec_reaches outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes
        aNaf bNaf ns oddNs topIdx fe51ProjZero honP ha_lt hb_lt
        haNaf_len hbNaf_len haNaf_val hbNaf_val haNaf_eval hbNaf_eval
        hns hodd_val htop hr0_val hout_bnd hab hodd_bnd)
    rw [ptsTo_proj51_fields (ab 0 + 1792#64) .full fe51ProjZero]; dsimp only [fe51ProjZero, vtTail]
    rw [fe51Bytes_ptsTo16_eq (ab 0 + 1792#64) .full fe51Zero,
        fe51Bytes_ptsTo16_eq (ab 0 + 1792#64 + 40#64) .full fe51One,
        fe51Bytes_ptsTo16_eq (ab 0 + 1792#64 + 80#64) .full fe51One]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show fe51Zero.l1 ++ fe51Zero.l0 = 0#128 from rfl,
      show fe51Zero.l3 ++ fe51Zero.l2 = 0#128 from rfl, show fe51Zero.l4 = 0#64 from rfl,
      show fe51One.l4 = 0#64 from rfl]
    sep_cancel

end StrausBlocks

/-- `0-sorry` `AbiCallOk` contract for `EdwardsPoint::vartime_double_scalar_mul_basepoint`. -/
theorem edwards_vartime_double_scalar_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint) (bBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom pl)
    (hro_odd : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hOddTab : ∃ oddNs,
      affineNielsTableBytes oddNs = lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes ∧
      AffineNielsNafTable64 oddNs edBasepoint)
    (hven : ∀ off ∈ vartimeCallOffsets,
      pl.veneerAt rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom.id off = none := by
      decide)
    (hnaf5_from : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr nafLookup5FromSym) ctx (nafLookup5FromSpec dst src dIn p Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hadd_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hsub_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edSubProjNielsSym) ctx (edSubProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hsub_aff : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edSubAffineNielsSym) ctx (edSubAffineNielsSpec dst sPtr oPtr dS dO p n Q R)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom.id)
      ctx
      (edwardsVartimeDoubleScalarMulSpec outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes) := by
  rcases hOddTab with ⟨oddNs, hodd_bytes, hodd_val⟩
  have hdup : ctx ⊢ ctx ∗
      (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl ∗
       RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl) :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx
      (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hro_odd hro_one)))
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hvenSym : ∀ {sym : String}, sym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" →
      ∀ r ∈ vtAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
        r.target = .sym sym false → pl.veneerAt vtAtom.id r.offset = none :=
    fun hne r hr hk htg => hven r.offset (vt_relocs_mem hne r hr hk htg)
  have hcallees : VDec.Lift.CalleeAbiEnv onExit vtAtom pl ctx 2640
      edwardsVartimeDoubleMulMachCFG.symSigs (vtCallees pl) edwardsVartimeDoubleMulMachCFG.sretSyms :=
    VDec.Lift.calleeAbiEnv_ofList fun i _ h => by
      match i with
      | 0 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (hvenSym (by decide +kernel))
          (fun _ ⟨_, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [fe51Pow2kSpec]; decide, hpow2k _ _ _ _ _⟩)
      | 1 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (hvenSym (by decide +kernel))
          (fun _ ⟨_, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [projDoubleSpec]; decide, hdouble _ _ _ _ _⟩)
      | 2 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (hvenSym (by decide +kernel))
          (fun _ ⟨_, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [nafLookup5FromSpec]; decide, hnaf5_from _ _ _ _ _⟩)
      | 3 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (hvenSym (by decide +kernel))
          (fun _ ⟨_, _, _, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [fe51MulSpec]; decide, hmul _ _ _ _ _ _ _⟩)
      | 4 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (hvenSym (by decide +kernel))
          (fun _ ⟨_, _, _, _, _, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [edAddProjNielsSpec]; decide, hadd_proj _ _ _ _ _ _ _ _ _⟩)
      | 5 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (hvenSym (by decide +kernel))
          (fun _ ⟨_, _, _, _, _, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [edSubProjNielsSpec]; decide, hsub_proj _ _ _ _ _ _ _ _ _⟩)
      | 6 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (hvenSym (by decide +kernel))
          (fun _ ⟨_, _, _, _, _, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [edAddAffineNielsSpec]; decide, hadd_aff _ _ _ _ _ _ _ _ _⟩)
      | 7 =>
        cases h; exact VDec.Lift.calleeEntryOk_abi_sret rfl (hvenSym (by decide +kernel))
          (fun _ ⟨_, _, _, _, _, _, _, _, _, hs⟩ => ⟨_, hs, {}, by dsimp [edSubAffineNielsSpec]; decide, hsub_aff _ _ _ _ _ _ _ _ _⟩)
      | 8 | 9 => cases h; exact VDec.Lift.calleeEntryOk_data
      | _ + 10 => cases h
  refine VDec.Lift.liftFnAtom_abi_sret_sound vtAtom edwardsVartimeDoubleMulMachCFG
    { edwardsVartimeDoubleMulHints with
        layout := { edwardsVartimeDoubleMulHints.layout with maxCalleeStack := 2640 } }
    edwardsVartimeDoubleMulIR (vtCallees pl)
    (vtSpec pl outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes)
    3 0 hcode
    (VDec.Lift.checkFnDecompiled_withMaxCalleeStack 2640 edwardsVartimeDoubleMul_decompiled)
    (VDec.Lift.allBlockIn64_withMaxCalleeStack 2640 edwardsVartimeDoubleMul_all64)
    rfl rfl rfl (by dsimp [vtSpec, AbiSpec.withPersCtx, edwardsVartimeDoubleScalarMulSpec]; decide)
    {} hcallees ?_
  apply VDec.Lift.irFnOk_abiSret3; intro ab a8 a0 a1 a2
  have halloc : VDec.IR.allocasUninit ab edwardsVartimeDoubleMulIR.allocas 0 =
      ptsToUninit (ab 0) 2256 ∗ emp := rfl
  dsimp only [vtSpec, AbiSpec.withPersCtx, edwardsVartimeDoubleScalarMulSpec]; rw [halloc]
  ir_pure_left ⟨rfl, rfl, rfl, rfl, hpt, ha_len, hb_len, ha_lt, hb_lt, hout_bnd, _ha_bnd, hpt_bnd, _hb_bnd⟩
  ir_sep_apply (roData_oddTab_ent pl hodd_bytes hodd_val)
  ir_sep_apply (roData_fe51One_ent pl)
  ir_pure_left _hone_bnd; ir_pure_left hodd_bnd
  refine VDec.IR.IRReaches.conseq (P' :=
      ptsToUninit (ab 0) 2256 ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id) .discarded (affineNielsTableBytes oddNs) ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded (fe51Bytes fe51One) ∗
      ptsToUninit a8 160 ∗ ptsTo a0 dqA aBytes ∗ ptsTo a1 dqPt (ed51Bytes pt) ∗ ptsTo a2 dqB bBytes)
    (by sep_perm) (VDec.IR.IRReaches.ptsToUninit_va_bound (len := 2256) (by decide) fun hab =>
      vartime_entry_reaches a8 a0 a1 a2 dqA dqPt dqB aBytes pt P bBytes oddNs
        hpt ha_len hb_len ha_lt hb_lt hout_bnd hpt_bnd hodd_val hodd_bnd hab)

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulVartime
