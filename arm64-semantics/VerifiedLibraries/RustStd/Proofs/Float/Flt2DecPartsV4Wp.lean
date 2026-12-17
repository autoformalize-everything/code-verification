/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisu
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecFormatParts
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecFloatToDecShortestV4
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecDragon
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common

/-!
# ProofLib V4 WP Proof for `float_to_decimal_common_shortest::<f64>`
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecPartsV4Wp`)

Proves the `wpBlockTerm` correctness theorem for `floatToDecShortest_l2` over an arbitrary
`FmtBufWriter` and parametric `cfg : Arm64CallCfg`, connecting `grisu::format_shortest_opt`,
`dragon::format_shortest`, `digits_to_dec_str`, and `Formatter::pad_formatted_parts`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.FloatV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure.Float

/-! ## Callee V4 Specifications -/

public section

@[expose] def grisuUninitV4Spec (sretPtr decPtr bufPtr : BitVec 64) (d : Decoded) :
    V4CallSpec SepProp where
  cc := 53
  pre := fun args =>
    ⌜args = [.int .w64 decPtr, .int .w64 bufPtr, .int .w64 17#64, .int .w64 sretPtr] ∧
      DecodedValid d ∧
      bufPtr ≠ 0#64 ∧
      bufPtr.toNat + 17 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24 ∗
    FltDecodedOwn decPtr .full d ∗
    ptsToUninit bufPtr 17
  post := fun _ rets =>
    ⌜rets = []⌝ ∗
    FltDecodedOwn decPtr .full d ∗
    (∃ₛ sretInit : List (BitVec 8), ⌜sretInit.length = 24⌝ ∗
      GrisuOptOutOwn sretPtr bufPtr 17 sretInit (grisuShortest d))

@[expose] def dragonShortestV4Spec (sretPtr decPtr bufPtr : BitVec 64) (d : Decoded) :
    V4CallSpec SepProp where
  cc := 53
  pre := fun args =>
    ⌜args = [.int .w64 decPtr, .int .w64 bufPtr, .int .w64 17#64, .int .w64 sretPtr] ∧
      (∃ dbits dsign, decodeF64 dbits = (dsign, .finite d)) ∧
      sretPtr.toNat + 18 ≤ 2 ^ 64 ∧
      bufPtr.toNat + 17 ≤ 2 ^ 64⌝ ∗
    FltDecodedOwn decPtr .full d ∗
    ptsToUninit sretPtr 18 ∗
    ptsToUninit bufPtr 17
  post := fun _ rets =>
    let res := dragonShortest d
    let ds := res.1.map (fun c => BitVec.ofNat 8 (0x30 + c))
    let kFinal := BitVec.ofInt 16 res.2
    ⌜rets = []⌝ ∗
    FltDecodedOwn decPtr .full d ∗
    ptsToU64 sretPtr .full bufPtr ∗
    ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 ds.length) ∗
    ptsTo (sretPtr + 16#64) .full (Arm64.leBytes16 kFinal) ∗
    ptsTo bufPtr .full ds ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 ds.length) (17 - ds.length)

@[expose] def digitsToDecStrReclaimV4Spec (pl : LinkPlacement) (digitsPtr partsPtr : BitVec 64)
    (gBs : List (BitVec 8)) (ds : List Nat) (exp : Int) : V4CallSpec SepProp where
  cc := 32
  pre := fun args =>
    ⌜args = [.int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 ds.length),
        .int .w64 ((BitVec.ofInt 16 exp).zeroExtend 64), .int .w64 0#64,
        .int .w64 partsPtr, .int .w64 4#64] ∧
      gBs.length = 24 ∧
      ds ≠ [] ∧ 1 ≤ ds.head! ∧ ds.head! < 10 ∧ ds.length ≤ 17 ∧
      -1000 ≤ exp ∧ exp ≤ 1000 ∧
      digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧
      partsPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
    ptsTo digitsPtr .full (digitsToAscii ds) ∗
    ptsTo partsPtr .full gBs ∗
    ptsToUninit (partsPtr + 24#64) 72
  post := fun _ rets =>
    let parts := digitsToDecStrParts (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) digitsPtr ds exp
    ⌜rets = [.int .w64 partsPtr, .int .w64 (BitVec.ofNat 64 parts.length)]⌝ ∗
    FmtPartsOwn partsPtr parts ∗
    ptsToUninit (partsPtr + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length)

@[expose] def padFormattedPartsV4Spec {onExit : ProcessOutcome → Prop} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx) (fmtPtr bufPtr fPtr signPtr : BitVec 64) (sdq : Dfrac)
    (signBs : List (BitVec 8)) (partsPtr : BitVec 64) (parts : List FmtPart)
    (curBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 11
  pre := fun args =>
    ⌜args = [.int .w64 fmtPtr, .int .w64 fPtr] ∧
      curBs.length + signBs.length + (fmtPartsBytes parts).length ≤ w.limit⌝ ∗
    UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
    FormattedOwn fPtr signPtr sdq signBs partsPtr parts ∗
    w.state bufPtr curBs
  post := fun _ rets =>
    ∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
    UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
    FormattedOwn fPtr signPtr sdq signBs partsPtr parts ∗
    w.state bufPtr (curBs ++ signBs ++ fmtPartsBytes parts)

end

/-! ## Pure Bitvector & Stack-Reclamation Helpers -/

private theorem discarded_to_emp {a : BitVec 64} {bs : List (BitVec 8)} :
    ptsTo a .discarded bs ⊢ emp :=
  Entails.trans (by sep_perm : ptsTo a .discarded bs ⊢ emp ∗ ptsTo a .discarded bs) (sepConj_elim_left _ _)

@[simp] private theorem flt_length_leBytes64 (x : BitVec 64) : (Arm64.leBytes64 x).length = 8 := rfl
@[simp] private theorem flt_length_leBytes16 (x : BitVec 16) : (Arm64.leBytes16 x).length = 2 := rfl

private theorem flt_subnorm_shl1_even (bits : BitVec 64) :
    ((bits &&& 0xfffffffffffff#64) <<< 1) &&& 0x1#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  cases i with
  | zero => simp
  | succ j =>
    simp [show (0x1#64 : BitVec 64).getLsbD (j + 1) = false by
      change (1 : Nat).testBit (j + 1) = false
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]; rfl]

private theorem flt_norm_mant_or_eq_add (bits : BitVec 64) :
    (bits &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 =
      (bits &&& 0xfffffffffffff#64) + 0x10000000000000#64 := by
  have hdisj : (bits &&& 0xfffffffffffff#64) &&& 0x10000000000000#64 = 0#64 := by
    rw [BitVec.and_assoc, show (0xfffffffffffff#64 : BitVec 64) &&& 0x10000000000000#64 = 0#64 by decide, BitVec.and_zero]
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm

private theorem flt_and1_eq_one_of_ne_zero (x : BitVec 64) (hne : x &&& 0x1#64 ≠ 0#64) :
    x &&& 0x1#64 = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have hle : (x &&& 0x1#64).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (0x1#64 : BitVec 64).toNat = 1 by decide]; exact Nat.and_le_right
  have hnz : (x &&& 0x1#64).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
  have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
  omega

private theorem flt_mant_eq_pow2_imp_frac0 (bits : BitVec 64)
    (hm : ((bits &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) = 0x10000000000000#64) :
    bits &&& 0xfffffffffffff#64 = 0#64 := by
  bv_solve

private theorem flt_exp32_add_trunc16 (c : BitVec 32) (n : Nat) :
    ((c + BitVec.ofNat 32 n).zeroExtend 64).truncate 16 =
      BitVec.ofNat 16 n + c.truncate 16 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem flt_expField_eq (bits : BitVec 64) :
    ((bits >>> 52).truncate 32 &&& 0x7ff#32).toNat = ((bits >>> 52) &&& 0x7ff#64).toNat := by
  have h : (((bits >>> 52).truncate 32 &&& 0x7ff#32).zeroExtend 64) = ((bits >>> 52) &&& 0x7ff#64) := by
    bv_solve
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth] at h1
  have hlt : ((bits >>> 52).truncate 32 &&& 0x7ff#32).toNat < 2 ^ 64 :=
    Nat.lt_trans (((bits >>> 52).truncate 32 &&& 0x7ff#32).isLt) (by decide)
  rw [Nat.mod_eq_of_lt hlt] at h1
  exact h1

private theorem flt_expMask_eq_7ff (bits : BitVec 64) :
    ((bits &&& 0x7ff0000000000000#64) == 0x7ff0000000000000#64) =
      (((bits >>> 52) &&& 0x7ff#64).toNat == 0x7ff) := by
  cases h : ((bits &&& 0x7ff0000000000000#64) == 0x7ff0000000000000#64) <;>
    cases h2 : (((bits >>> 52) &&& 0x7ff#64).toNat == 0x7ff)
  · rfl
  · exfalso
    have h1 := beq_iff_eq.mp h2
    have hbv : ((bits >>> 52) &&& 0x7ff#64) = 0x7ff#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
    have heq : (bits &&& 0x7ff0000000000000#64) = 0x7ff0000000000000#64 := by bv_solve
    simp [heq] at h
  · exfalso
    have heq := beq_iff_eq.mp h
    have hbv : ((bits >>> 52) &&& 0x7ff#64) = 0x7ff#64 := by bv_solve
    have h1 := congrArg BitVec.toNat hbv
    simp [h1] at h2
  · rfl

private theorem flt_expMask_eq_zero (bits : BitVec 64) :
    ((bits &&& 0x7ff0000000000000#64) == 0#64) =
      (((bits >>> 52) &&& 0x7ff#64).toNat == 0) := by
  cases h : ((bits &&& 0x7ff0000000000000#64) == 0#64) <;>
    cases h2 : (((bits >>> 52) &&& 0x7ff#64).toNat == 0)
  · rfl
  · exfalso
    have h1 := beq_iff_eq.mp h2
    have hbv : ((bits >>> 52) &&& 0x7ff#64) = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
    have heq : (bits &&& 0x7ff0000000000000#64) = 0#64 := by bv_solve
    simp [heq] at h
  · exfalso
    have heq := beq_iff_eq.mp h
    have hbv : ((bits >>> 52) &&& 0x7ff#64) = 0#64 := by bv_solve
    have h1 := congrArg BitVec.toNat hbv
    simp [h1] at h2
  · rfl

private theorem flt_frac_eq_zero (bits : BitVec 64) :
    ((bits &&& 0xfffffffffffff#64) == 0#64) =
      ((bits &&& 0x000f_ffff_ffff_ffff#64).toNat == 0) := by
  cases h : ((bits &&& 0xfffffffffffff#64) == 0#64) <;>
    cases h2 : ((bits &&& 0x000f_ffff_ffff_ffff#64).toNat == 0)
  · rfl
  · exfalso
    have h1 := beq_iff_eq.mp h2
    have hbv : (bits &&& 0xfffffffffffff#64) = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
    simp [hbv] at h
  · exfalso
    have heq := beq_iff_eq.mp h
    have h1 := congrArg BitVec.toNat heq
    simp [h1] at h2
  · rfl

private theorem flt_slt_zero_eq_msb (bits : BitVec 64) :
    (bits - 0#64).slt 0#64 = bits.msb := by
  rw [BitVec.sub_zero, BitVec.slt_zero_eq_msb]

private theorem flt_shr63 (bits : BitVec 64) :
    bits >>> ((0x3f#64 : BitVec 64).toNat % 64) = if bits.msb then 1#64 else 0#64 := by
  change bits >>> 63 = _
  cases h : bits.msb <;> bv_solve

private theorem flt_sign_len (sign : Bool) :
    BitVec.ofNat 64 (if sign then [0x2D#8] else []).length =
      if sign then 1#64 else 0#64 := by
  cases sign <;> decide

private theorem flt_ab_off_bnd {ab0 : BitVec 64} (hbnd : ab0.toNat + 192 ≤ 2 ^ 64)
    (off len : Nat) (hfit : off + len ≤ 192) (hoff : off < 192 := by omega) :
    (ab0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ab0.toNat + off < 2 ^ 64)]
  omega

private theorem flt_ab15_ne_zero {ab0 : BitVec 64} (hbnd : ab0.toNat + 192 ≤ 2 ^ 64) :
    ab0 + 15#64 ≠ 0#64 := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, show (15#64 : BitVec 64).toNat = 15 by decide,
      Nat.mod_eq_of_lt (by omega : ab0.toNat + 15 < 2 ^ 64)] at ht
  simp at ht

private theorem flt_ptsToUninit_split (base : BitVec 64) (m n : Nat)
    (hbnd : base.toNat + (m + n) ≤ 2 ^ 64) :
    ptsToUninit base (m + n) ⊢ ptsToUninit base m ∗ ptsToUninit (base + BitVec.ofNat 64 m) n :=
  Entails.of_eq (AtomSep.ptsToUninit_add (addr := base) (m := m) (n := n) (by omega))

private theorem flt_ptsToUninit_join (base : BitVec 64) (m n : Nat)
    (hbnd : base.toNat + (m + n) ≤ 2 ^ 64) :
    ptsToUninit base m ∗ ptsToUninit (base + BitVec.ofNat 64 m) n ⊢ ptsToUninit base (m + n) :=
  Entails.of_eq (AtomSep.ptsToUninit_add (addr := base) (m := m) (n := n) (by omega)).symm

private theorem flt_bupd_sepConj2 {A B A' B' : SepProp}
    (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
    A ∗ B ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono hA hB) (bupd_sepConj A' B')

private theorem flt_reclaim_full {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  rw [← hlen]; exact AtomSep.ptsTo_uninit_of_full addr bs

private theorem flt_reclaim_u64 (addr v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 :=
  flt_reclaim_full (by simp [Arm64.leBytes64])

private theorem flt_reclaim_slot_zero (p : BitVec 64) (n : Nat) (hp : p.toNat + 24 ≤ 2 ^ 64) :
    FmtPartSlotOwn p (.zero n) ⊢ |==> ptsToUninit p 24 := by
  unfold FmtPartSlotOwn
  refine pure_sepConj_elim_left fun _ => ?_
  have h0 : ptsTo p .full (Arm64.leBytes16 0#16) ⊢ |==> ptsToUninit p 2 := flt_reclaim_full (by decide)
  have h8 : ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 n) ⊢ |==> ptsToUninit (p + 8#64) 8 := flt_reclaim_u64 _ _
  refine Entails.trans (flt_bupd_sepConj2 h0
    (flt_bupd_sepConj2 (bupd_intro _) (flt_bupd_sepConj2 h8 (bupd_intro _)))) ?_
  refine bupd_mono ?_
  have j1 := flt_ptsToUninit_join p 2 6 (by omega)
  have j2 := flt_ptsToUninit_join p 8 8 (by omega)
  have j3 := flt_ptsToUninit_join p 16 8 (by omega)
  have a2 : p + BitVec.ofNat 64 2 = p + 2#64 := rfl
  have a8 : p + BitVec.ofNat 64 8 = p + 8#64 := rfl
  have a16 : p + BitVec.ofNat 64 16 = p + 16#64 := rfl
  rw [a2] at j1; rw [a8] at j2; rw [a16] at j3
  refine Entails.trans (by sep_perm :
      ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 6 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ⊢
      ((ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 6) ∗ ptsToUninit (p + 8#64) 8) ∗ ptsToUninit (p + 16#64) 8) ?_
  exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono j1 Entails.rfl) j2) Entails.rfl) j3

private theorem flt_reclaim_slot_copy_header (p ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    FmtPartSlotOwn p (.copy ptr dq bs) ⊢
      |==> (ptsToUninit p 24 ∗ (if 0 < bs.length then ptsTo ptr dq bs else emp)) := by
  unfold FmtPartSlotOwn
  refine pure_sepConj_elim_left fun _ => ?_
  have h0 : ptsTo p .full (Arm64.leBytes16 2#16) ⊢ |==> ptsToUninit p 2 := flt_reclaim_full (by decide)
  have h8 : ptsToU64 (p + 8#64) .full ptr ⊢ |==> ptsToUninit (p + 8#64) 8 := flt_reclaim_u64 _ _
  have h16 : ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ⊢ |==> ptsToUninit (p + 16#64) 8 := flt_reclaim_u64 _ _
  refine Entails.trans (flt_bupd_sepConj2 h0
    (flt_bupd_sepConj2 (bupd_intro _)
      (flt_bupd_sepConj2 h8 (flt_bupd_sepConj2 h16 (bupd_intro _))))) ?_
  refine bupd_mono ?_
  have j1 := flt_ptsToUninit_join p 2 6 (by omega)
  have j2 := flt_ptsToUninit_join p 8 8 (by omega)
  have j3 := flt_ptsToUninit_join p 16 8 (by omega)
  have a2 : p + BitVec.ofNat 64 2 = p + 2#64 := rfl
  have a8 : p + BitVec.ofNat 64 8 = p + 8#64 := rfl
  have a16 : p + BitVec.ofNat 64 16 = p + 16#64 := rfl
  rw [a2] at j1; rw [a8] at j2; rw [a16] at j3
  refine Entails.trans (by sep_perm :
      ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 6 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
        (if 0 < bs.length then ptsTo ptr dq bs else emp) ⊢
      (((ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 6) ∗ ptsToUninit (p + 8#64) 8) ∗ ptsToUninit (p + 16#64) 8) ∗
        (if 0 < bs.length then ptsTo ptr dq bs else emp)) ?_
  exact sepConj_mono (Entails.trans (sepConj_mono (Entails.trans (sepConj_mono j1 Entails.rfl) j2) Entails.rfl) j3) Entails.rfl

private theorem flt_reclaim_slot_copy_discarded (p ptr : BitVec 64) (bs : List (BitVec 8))
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    FmtPartSlotOwn p (.copy ptr .discarded bs) ⊢ |==> ptsToUninit p 24 := by
  refine Entails.trans (flt_reclaim_slot_copy_header p ptr .discarded bs hp) (bupd_mono ?_)
  by_cases h : 0 < bs.length
  · simp only [h, ↓reduceIte]
    exact Entails.trans (sepConj_mono Entails.rfl discarded_to_emp) (by sep_perm)
  · simp only [h, ↓reduceIte]; sep_perm

private theorem flt_reclaim_digitsToDecStrParts (dotAddr zeroDotAddr digitsPtr partsPtr : BitVec 64)
    (ds : List Nat) (exp : Int) (hne : ds ≠ [])
    (hdig_bnd : digitsPtr.toNat + ds.length ≤ 2 ^ 64)
    (hparts_bnd : partsPtr.toNat + 96 ≤ 2 ^ 64) :
    let parts := digitsToDecStrParts dotAddr zeroDotAddr digitsPtr ds exp
    FmtPartsOwn partsPtr parts ⊢
      |==> (ptsToUninit partsPtr (24 * parts.length) ∗ ptsToUninit digitsPtr ds.length) := by
  intro parts
  have had_len : (digitsToAscii ds).length = ds.length := by simp [digitsToAscii]
  have hpos : 0 < ds.length := List.length_pos_iff.mpr hne
  have hp24 : (partsPtr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
  have hp48 : (partsPtr + 48#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only [parts, digitsToDecStrParts]
  split
  · dsimp only [FmtPartsOwn, List.length_cons, List.length_nil]
    have ha48 : partsPtr + 24#64 + 24#64 = partsPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha48]
    have h0 := flt_reclaim_slot_copy_discarded partsPtr zeroDotAddr ([0x30#8, 0x2E#8]) (by omega)
    have h1 := flt_reclaim_slot_zero (partsPtr + 24#64) (-exp).toNat hp24
    have h2 := flt_reclaim_slot_copy_header (partsPtr + 48#64) digitsPtr .full (digitsToAscii ds) hp48
    rw [had_len] at h2; simp only [hpos, ↓reduceIte] at h2
    have h2' : FmtPartSlotOwn (partsPtr + 48#64) (.copy digitsPtr .full (digitsToAscii ds)) ⊢
        |==> (ptsToUninit (partsPtr + 48#64) 24 ∗ ptsToUninit digitsPtr ds.length) :=
      Entails.trans h2 (bupd_bind (flt_bupd_sepConj2 (bupd_intro _) (flt_reclaim_full had_len)))
    refine Entails.trans (flt_bupd_sepConj2 h0 (flt_bupd_sepConj2 h1 (flt_bupd_sepConj2 h2' (bupd_intro _)))) ?_
    refine bupd_mono ?_
    have j1 := flt_ptsToUninit_join partsPtr 24 24 (by omega)
    have j2 := flt_ptsToUninit_join partsPtr 48 24 (by omega)
    have a24 : partsPtr + BitVec.ofNat 64 24 = partsPtr + 24#64 := rfl
    have a48 : partsPtr + BitVec.ofNat 64 48 = partsPtr + 48#64 := rfl
    rw [a24] at j1; rw [a48] at j2
    refine Entails.trans (by sep_perm :
        ptsToUninit partsPtr 24 ∗ ptsToUninit (partsPtr + 24#64) 24 ∗
          (ptsToUninit (partsPtr + 48#64) 24 ∗ ptsToUninit digitsPtr ds.length) ∗ emp ⊢
        ((ptsToUninit partsPtr 24 ∗ ptsToUninit (partsPtr + 24#64) 24) ∗ ptsToUninit (partsPtr + 48#64) 24) ∗
          ptsToUninit digitsPtr ds.length) ?_
    exact sepConj_mono (Entails.trans (sepConj_mono j1 Entails.rfl) j2) Entails.rfl
  · rename_i hnot_le
    split
    · rename_i hlt_len
      have hexp_pos : 0 < exp.toNat := by omega
      have hrem_pos : 0 < ds.length - exp.toNat := by omega
      dsimp only [FmtPartsOwn, List.length_cons, List.length_nil]
      have ha48 : partsPtr + 24#64 + 24#64 = partsPtr + 48#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha48]
      have ht_len : ((digitsToAscii ds).take exp.toNat).length = exp.toNat := by
        rw [List.length_take, had_len]; omega
      have hd_len : ((digitsToAscii ds).drop exp.toNat).length = ds.length - exp.toNat := by
        rw [List.length_drop, had_len]
      have h0 := flt_reclaim_slot_copy_header partsPtr digitsPtr .full ((digitsToAscii ds).take exp.toNat) (by omega)
      rw [ht_len] at h0; simp only [hexp_pos, ↓reduceIte] at h0
      have h0' : FmtPartSlotOwn partsPtr (.copy digitsPtr .full ((digitsToAscii ds).take exp.toNat)) ⊢
          |==> (ptsToUninit partsPtr 24 ∗ ptsToUninit digitsPtr exp.toNat) :=
        Entails.trans h0 (bupd_bind (flt_bupd_sepConj2 (bupd_intro _) (flt_reclaim_full ht_len)))
      have h1 := flt_reclaim_slot_copy_discarded (partsPtr + 24#64) dotAddr ([0x2E#8]) hp24
      have h2 := flt_reclaim_slot_copy_header (partsPtr + 48#64) (digitsPtr + BitVec.ofNat 64 exp.toNat)
        .full ((digitsToAscii ds).drop exp.toNat) hp48
      rw [hd_len] at h2; simp only [hrem_pos, ↓reduceIte] at h2
      have h2' : FmtPartSlotOwn (partsPtr + 48#64)
            (.copy (digitsPtr + BitVec.ofNat 64 exp.toNat) .full ((digitsToAscii ds).drop exp.toNat)) ⊢
          |==> (ptsToUninit (partsPtr + 48#64) 24 ∗ ptsToUninit (digitsPtr + BitVec.ofNat 64 exp.toNat) (ds.length - exp.toNat)) :=
        Entails.trans h2 (bupd_bind (flt_bupd_sepConj2 (bupd_intro _) (flt_reclaim_full hd_len)))
      refine Entails.trans (flt_bupd_sepConj2 h0' (flt_bupd_sepConj2 h1 (flt_bupd_sepConj2 h2' (bupd_intro _)))) ?_
      refine bupd_mono ?_
      have j1 := flt_ptsToUninit_join partsPtr 24 24 (by omega)
      have j2 := flt_ptsToUninit_join partsPtr 48 24 (by omega)
      have jd := flt_ptsToUninit_join digitsPtr exp.toNat (ds.length - exp.toNat) (by omega)
      have hdsum : exp.toNat + (ds.length - exp.toNat) = ds.length := by omega
      rw [hdsum] at jd
      have a24 : partsPtr + BitVec.ofNat 64 24 = partsPtr + 24#64 := rfl
      have a48 : partsPtr + BitVec.ofNat 64 48 = partsPtr + 48#64 := rfl
      rw [a24] at j1; rw [a48] at j2
      refine Entails.trans (by sep_perm :
          (ptsToUninit partsPtr 24 ∗ ptsToUninit digitsPtr exp.toNat) ∗
          ptsToUninit (partsPtr + 24#64) 24 ∗
          (ptsToUninit (partsPtr + 48#64) 24 ∗ ptsToUninit (digitsPtr + BitVec.ofNat 64 exp.toNat) (ds.length - exp.toNat)) ∗ emp ⊢
          ((ptsToUninit partsPtr 24 ∗ ptsToUninit (partsPtr + 24#64) 24) ∗ ptsToUninit (partsPtr + 48#64) 24) ∗
          (ptsToUninit digitsPtr exp.toNat ∗ ptsToUninit (digitsPtr + BitVec.ofNat 64 exp.toNat) (ds.length - exp.toNat))) ?_
      exact sepConj_mono (Entails.trans (sepConj_mono j1 Entails.rfl) j2) jd
    · dsimp only [FmtPartsOwn, List.length_cons, List.length_nil]
      have h0 := flt_reclaim_slot_copy_header partsPtr digitsPtr .full (digitsToAscii ds) (by omega)
      rw [had_len] at h0; simp only [hpos, ↓reduceIte] at h0
      have h0' : FmtPartSlotOwn partsPtr (.copy digitsPtr .full (digitsToAscii ds)) ⊢
          |==> (ptsToUninit partsPtr 24 ∗ ptsToUninit digitsPtr ds.length) :=
        Entails.trans h0 (bupd_bind (flt_bupd_sepConj2 (bupd_intro _) (flt_reclaim_full had_len)))
      have h1 := flt_reclaim_slot_zero (partsPtr + 24#64) (exp.toNat - ds.length) hp24
      refine Entails.trans (flt_bupd_sepConj2 h0' (flt_bupd_sepConj2 h1 (bupd_intro _))) ?_
      refine bupd_mono ?_
      have j1 := flt_ptsToUninit_join partsPtr 24 24 (by omega)
      have a24 : partsPtr + BitVec.ofNat 64 24 = partsPtr + 24#64 := rfl
      rw [a24] at j1
      refine Entails.trans (by sep_perm :
          (ptsToUninit partsPtr 24 ∗ ptsToUninit digitsPtr ds.length) ∗
          ptsToUninit (partsPtr + 24#64) 24 ∗ emp ⊢
          (ptsToUninit partsPtr 24 ∗ ptsToUninit (partsPtr + 24#64) 24) ∗
          ptsToUninit digitsPtr ds.length) ?_
      exact sepConj_mono j1 Entails.rfl

private theorem flt_reclaim_formatted_discarded (fPtr signPtr : BitVec 64) (signBs : List (BitVec 8))
    (partsPtr : BitVec 64) (parts : List FmtPart) (hf : fPtr.toNat + 32 ≤ 2 ^ 64) :
    FormattedOwn fPtr signPtr .discarded signBs partsPtr parts ⊢
      |==> (ptsToUninit fPtr 32 ∗ FmtPartsOwn partsPtr parts) := by
  unfold FormattedOwn
  refine pure_sepConj_elim_left fun _ => ?_
  have h0 := flt_reclaim_u64 fPtr signPtr
  have h8 := flt_reclaim_u64 (fPtr + 8#64) (BitVec.ofNat 64 signBs.length)
  have h16 := flt_reclaim_u64 (fPtr + 16#64) partsPtr
  have h24 := flt_reclaim_u64 (fPtr + 24#64) (BitVec.ofNat 64 parts.length)
  have hdrop : (if 0 < signBs.length then ptsTo signPtr .discarded signBs else emp) ⊢ emp := by
    by_cases h : 0 < signBs.length
    · simp only [h, ↓reduceIte]; exact discarded_to_emp
    · simp only [h, ↓reduceIte]; exact Entails.rfl
  refine Entails.trans (flt_bupd_sepConj2 h0 (flt_bupd_sepConj2 h8
    (flt_bupd_sepConj2 h16 (flt_bupd_sepConj2 h24
      (flt_bupd_sepConj2 (Entails.trans hdrop (bupd_intro _)) (bupd_intro _)))))) ?_
  refine bupd_mono ?_
  have j1 := flt_ptsToUninit_join fPtr 8 8 (by omega)
  have j2 := flt_ptsToUninit_join fPtr 16 8 (by omega)
  have j3 := flt_ptsToUninit_join fPtr 24 8 (by omega)
  have a8 : fPtr + BitVec.ofNat 64 8 = fPtr + 8#64 := rfl
  have a16 : fPtr + BitVec.ofNat 64 16 = fPtr + 16#64 := rfl
  have a24 : fPtr + BitVec.ofNat 64 24 = fPtr + 24#64 := rfl
  rw [a8] at j1; rw [a16] at j2; rw [a24] at j3
  refine Entails.trans (by sep_perm :
      ptsToUninit fPtr 8 ∗ ptsToUninit (fPtr + 8#64) 8 ∗ ptsToUninit (fPtr + 16#64) 8 ∗
        ptsToUninit (fPtr + 24#64) 8 ∗ emp ∗ FmtPartsOwn partsPtr parts ⊢
      (((ptsToUninit fPtr 8 ∗ ptsToUninit (fPtr + 8#64) 8) ∗ ptsToUninit (fPtr + 16#64) 8) ∗
        ptsToUninit (fPtr + 24#64) 8) ∗ FmtPartsOwn partsPtr parts) ?_
  exact sepConj_mono (Entails.trans (sepConj_mono (Entails.trans (sepConj_mono j1 Entails.rfl) j2) Entails.rfl) j3) Entails.rfl

private theorem flt_join_ab0_192 (ab0 : BitVec 64) (hbnd : ab0.toNat + 192 ≤ 2 ^ 64) :
    ptsToUninit ab0 15 ∗ ptsToUninit (ab0 + 15#64) 17 ∗ ptsToUninit (ab0 + 32#64) 96 ∗
      ptsToUninit (ab0 + 128#64) 32 ∗ ptsToUninit (ab0 + 160#64) 32 ⊢
      ptsToUninit ab0 192 := by
  have j0 := flt_ptsToUninit_join ab0 15 17 (by omega)
  have j1 := flt_ptsToUninit_join ab0 32 96 (by omega)
  have j2 := flt_ptsToUninit_join ab0 128 32 (by omega)
  have j3 := flt_ptsToUninit_join ab0 160 32 (by omega)
  have a15 : ab0 + BitVec.ofNat 64 15 = ab0 + 15#64 := rfl
  have a32 : ab0 + BitVec.ofNat 64 32 = ab0 + 32#64 := rfl
  have a128 : ab0 + BitVec.ofNat 64 128 = ab0 + 128#64 := rfl
  have a160 : ab0 + BitVec.ofNat 64 160 = ab0 + 160#64 := rfl
  rw [a15] at j0; rw [a32] at j1; rw [a128] at j2; rw [a160] at j3
  refine Entails.trans (by sep_perm :
      ptsToUninit ab0 15 ∗ ptsToUninit (ab0 + 15#64) 17 ∗ ptsToUninit (ab0 + 32#64) 96 ∗
        ptsToUninit (ab0 + 128#64) 32 ∗ ptsToUninit (ab0 + 160#64) 32 ⊢
      (((ptsToUninit ab0 15 ∗ ptsToUninit (ab0 + 15#64) 17) ∗ ptsToUninit (ab0 + 32#64) 96) ∗
        ptsToUninit (ab0 + 128#64) 32) ∗ ptsToUninit (ab0 + 160#64) 32) ?_
  exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono (Entails.trans (sepConj_mono j0 Entails.rfl) j1) Entails.rfl) j2) Entails.rfl) j3

/-! ## Block WP Helpers (`blk 22`, `blk 18`, `blk 14`, `blk 10` special) -/

private theorem flt_v4_blk22_wp {onExit : ProcessOutcome → Prop} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx) {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {fmtPtr bufPtr signPtr : BitVec 64}
    {signBs : List (BitVec 8)} {parts : List FmtPart} {curBs outBs : List (BitVec 8)}
    {fBuf R : SepProp}
    (hab_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (hsign_len : signBs.length < 2 ^ 64)
    (hsign_bnd : 0 < signBs.length → signPtr.toNat + signBs.length ≤ 2 ^ 64)
    (hparts_le4 : parts.length ≤ 4)
    (hlim : curBs.length + signBs.length + (fmtPartsBytes parts).length ≤ w.limit)
    (hout : signBs ++ fmtPartsBytes parts = outBs)
    (hpad_call : envCtx.calls 3 11
      (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64) parts curBs))
    (hfBuf : fBuf ⊢ |==> ptsToUninit (ab 0 + 128#64) 32)
    (hreclaim : FmtPartsOwn (ab 0 + 32#64) parts ∗ R ⊢
      |==> (ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗
            ptsToUninit (ab 0 + 32#64) 96 ∗ ptsToUninit (ab 0 + 160#64) 32)) :
    let wpPost : List Val → SepProp := fun rets =>
      |==> (allocaRes floatToDecShortest_l2.allocas ab ∗
        (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ outBs)))
    (fBuf ∗
     (if 0 < signBs.length then ptsTo signPtr .discarded signBs else emp) ∗
     FmtPartsOwn (ab 0 + 32#64) parts ∗
     UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
     w.state bufPtr curBs ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg floatToDecShortest_l2 ab wpPost wpPost (fun out _ => onExit out) 22
        [.int .w64 fmtPtr, .int .w64 (BitVec.ofNat 64 parts.length), .int .w64 (ab 0 + 32#64),
         .int .w64 (ab 0 + 128#64), .int .w64 (BitVec.ofNat 64 signBs.length),
         .int .w64 signPtr, .int .w64 (ab 0 + 192#64)] := by
  intro wpPost
  have hf_bnd : (ab 0 + 128#64).toNat + 32 ≤ 2 ^ 64 := flt_ab_off_bnd hab_bnd 128 32 (by omega)
  have hparts_bnd : (ab 0 + 32#64).toNat + 24 * parts.length ≤ 2 ^ 64 :=
    flt_ab_off_bnd hab_bnd 32 (24 * parts.length) (by omega)
  have hs32 : ptsToUninit (ab 0 + 128#64) 32 ⊢
      ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 136#64) 8 ∗
      ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 := by
    have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 128#64) (m := 8) (n := 24) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 136#64) (m := 8) (n := 16) (by decide)
    have h3 := AtomSep.ptsToUninit_add (addr := ab 0 + 144#64) (m := 8) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
    rw [h1, h2, h3]; sep_perm
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 22 _ _ rfl _ ?_
  v4_skip_pure
  -- First store uses wpOps_cons_store_bupd_erased to execute hfBuf
  refine wpOps_cons_store_bupd_erased _ _ _ _ .w64 _ _ _ _ _ _
    (ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 136#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
     (if 0 < signBs.length then ptsTo signPtr .discarded signBs else emp) ∗
     FmtPartsOwn (ab 0 + 32#64) parts ∗ UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs ∗ R)
    (ab 0 + 144#64)
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl)
    (Entails.trans (flt_bupd_sepConj2 hfBuf (bupd_intro _))
      (bupd_mono (Entails.trans (sepConj_mono hs32 Entails.rfl) (by sep_perm)))) ?_
  v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 152#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 128#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 136#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w64_int64]
  refine wpOps_conseq ?_
    (wpOps_cons_call_erased _ _ _ _ 3 11 [16, 4] [] _ _
      (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64) parts curBs)
      R hpad_call ?_)
  · dsimp only [padFormattedPartsV4Spec, FormattedOwn, ptsToU64]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm :
        _ ⊢ (emp ∗
            (UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
             (emp ∗ ptsTo (ab 0 + 128#64) .full (Arm64.leBytes64 signPtr) ∗
              ptsTo (ab 0 + 136#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 signBs.length)) ∗
              ptsTo (ab 0 + 144#64) .full (Arm64.leBytes64 (ab 0 + 32#64)) ∗
              ptsTo (ab 0 + 152#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 parts.length)) ∗
              (if 0 < signBs.length then ptsTo signPtr .discarded signBs else emp) ∗
              FmtPartsOwn (ab 0 + 32#64) parts) ∗
             w.state bufPtr curBs)) ∗ R) ?_
    refine sepConj_mono (sepConj_mono (pure_intro ⟨by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, hlim⟩)
      (sepConj_mono Entails.rfl (sepConj_mono (sepConj_mono (pure_intro ⟨hsign_len, hsign_bnd, by omega, hparts_bnd, hf_bnd⟩) Entails.rfl) Entails.rfl))) Entails.rfl
  · intro rets
    dsimp only [padFormattedPartsV4Spec]
    rw [AtomSep.sepExists_sepConj_right]
    refine AtomSep.sepExists_elim fun r0 => ?_
    refine Entails.trans (by sep_perm :
        R ∗ (⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
          FormattedOwn (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64) parts ∗
          w.state bufPtr (curBs ++ signBs ++ fmtPartsBytes parts)) ⊢
        ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          (UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
           w.state bufPtr (curBs ++ signBs ++ fmtPartsBytes parts) ∗
           FormattedOwn (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64) parts ∗ R)) ?_
    refine pure_sepConj_elim_left fun ⟨hret, hr0⟩ => ?_
    subst hret
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_; v4_norm_args
    dsimp only [wpPost, floatToDecShortest_l2]
    rw [allocaRes_singleton, List.append_assoc, hout]
    have hrec_f := flt_reclaim_formatted_discarded (ab 0 + 128#64) signPtr signBs (ab 0 + 32#64) parts hf_bnd
    have hrec_all : FormattedOwn (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64) parts ∗ R ⊢
        |==> ptsToUninit (ab 0) 192 := by
      refine Entails.trans (flt_bupd_sepConj2 hrec_f (bupd_intro R)) (bupd_bind ?_)
      refine Entails.trans (by sep_perm :
          (ptsToUninit (ab 0 + 128#64) 32 ∗ FmtPartsOwn (ab 0 + 32#64) parts) ∗ R ⊢
          ptsToUninit (ab 0 + 128#64) 32 ∗ (FmtPartsOwn (ab 0 + 32#64) parts ∗ R)) ?_
      refine Entails.trans (flt_bupd_sepConj2 (bupd_intro _) hreclaim) (bupd_mono ?_)
      refine Entails.trans (by sep_perm :
          ptsToUninit (ab 0 + 128#64) 32 ∗
          (ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗
           ptsToUninit (ab 0 + 32#64) 96 ∗ ptsToUninit (ab 0 + 160#64) 32) ⊢
          ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗ ptsToUninit (ab 0 + 32#64) 96 ∗
          ptsToUninit (ab 0 + 128#64) 32 ∗ ptsToUninit (ab 0 + 160#64) 32) ?_
      exact flt_join_ab0_192 (ab 0) hab_bnd
    refine Entails.trans (by sep_perm :
        UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ outBs) ∗
        FormattedOwn (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64) parts ∗ R ⊢
        (FormattedOwn (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64) parts ∗ R) ∗
        (UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ outBs))) ?_
    refine Entails.trans (flt_bupd_sepConj2 hrec_all (bupd_intro _)) (bupd_mono ?_)
    refine Entails.trans (by sep_perm :
        ptsToUninit (ab 0) 192 ∗ (UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ outBs)) ⊢
        (emp ∗ ptsToUninit (ab 0) 192 ∗ emp) ∗
        (emp ∗ UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ outBs))) ?_
    refine sepConj_mono (sepConj_mono (pure_intro hab_bnd) Entails.rfl) ?_
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, Option.getD_some]
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ r0)
    exact sepConj_mono (pure_intro ⟨rfl, hr0⟩) Entails.rfl

private theorem flt_v4_blk18_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx) {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {fmtPtr bufPtr signPtr : BitVec 64}
    {signBs : List (BitVec 8)} {ds : List Nat} {exp : Int} {curBs outBs : List (BitVec 8)}
    {gBs : List (BitVec 8)} {d : Decoded} {sretRest : SepProp}
    (hab_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (hsign_len : signBs.length < 2 ^ 64)
    (hsign_bnd : 0 < signBs.length → signPtr.toNat + signBs.length ≤ 2 ^ 64)
    (hgBs_len : gBs.length = 24)
    (hsretRest : sretRest ⊢ |==> ptsToUninit (ab 0 + 146#64) 14)
    (hne : ds ≠ []) (hh1 : 1 ≤ ds.head!) (hh10 : ds.head! < 10) (hlen : ds.length ≤ 17)
    (helo : -1000 ≤ exp) (hehi : exp ≤ 1000)
    (hout : signBs ++ pureDigitsToDecStr false ds exp = outBs)
    (hlim : curBs.length + outBs.length ≤ w.limit)
    (hdig_call : envCtx.calls 2 32 (digitsToDecStrReclaimV4Spec pl (ab 0 + 15#64) (ab 0 + 32#64) gBs ds exp))
    (hpad_call : envCtx.calls 3 11
      (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64)
        (digitsToDecStrParts (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) (ab 0 + 15#64) ds exp) curBs)) :
    let wpPost : List Val → SepProp := fun rets =>
      |==> (allocaRes floatToDecShortest_l2.allocas ab ∗
        (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ outBs)))
    (ptsTo (ab 0 + 128#64) .full
        (Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length) ++
         Arm64.leBytes16 (BitVec.ofInt 16 exp)) ∗
     sretRest ∗
     ptsTo (ab 0 + 15#64) .full (digitsToAscii ds) ∗
     ptsToUninit (ab 0 + 15#64 + BitVec.ofNat 64 ds.length) (17 - ds.length) ∗
     ptsToUninit (ab 0) 15 ∗
     ptsTo (ab 0 + 32#64) .full gBs ∗
     ptsToUninit (ab 0 + 56#64) 72 ∗
     FltDecodedOwn (ab 0 + 160#64) .full d ∗
     ptsToUninit (ab 0 + 187#64) 5 ∗
     (if 0 < signBs.length then ptsTo signPtr .discarded signBs else emp) ∗
     UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
     w.state bufPtr curBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg floatToDecShortest_l2 ab wpPost wpPost (fun out _ => onExit out) 18
        [.int .w64 0#64, .int .w64 (ab 0 + 128#64), .int .w64 (BitVec.ofNat 64 signBs.length),
         .int .w64 signPtr, .int .w64 fmtPtr, .int .w64 (ab 0 + 192#64)] := by
  intro wpPost
  let sretBs := Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length) ++
      Arm64.leBytes16 (BitVec.ofInt 16 exp)
  have hsret_len : sretBs.length = 18 := by
    simp only [sretBs, List.length_append, flt_length_leBytes64, flt_length_leBytes16]
  have hr0 : AtomSep.Pure.readSlice sretBs 0 8 = Arm64.leBytes64 (ab 0 + 15#64) := by
    simp [sretBs, AtomSep.Pure.readSlice, Arm64.leBytes64]
  have hr8 : AtomSep.Pure.readSlice sretBs 8 8 = Arm64.leBytes64 (BitVec.ofNat 64 ds.length) := by
    simp [sretBs, AtomSep.Pure.readSlice, Arm64.leBytes64]
  have hr16 : AtomSep.Pure.readSlice sretBs 16 2 = Arm64.leBytes16 (BitVec.ofInt 16 exp) := by
    simp [sretBs, AtomSep.Pure.readSlice, Arm64.leBytes64, Arm64.leBytes16]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 18 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ (ab 0 + 128#64) .full sretBs 0
    (Arm64.leBytes64 (ab 0 + 15#64))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]
        simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero])
    (by simp [MemW.bytes, hsret_len]) hr0 ?_
  rw [decodeLE_w64_leBytes64]; v4_skip_pure
  refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ (ab 0 + 128#64) .full sretBs 8
    (Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]
        simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (by simp [MemW.bytes, hsret_len]) hr8 ?_
  rw [decodeLE_w64_leBytes64]; v4_skip_pure
  refine wpOps_cons_load_ro_erased _ _ _ _ .w16 _ _ _ _ _ (ab 0 + 128#64) .full sretBs 16
    (Arm64.leBytes16 (BitVec.ofInt 16 exp))
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int])
    (by simp [MemW.bytes, hsret_len]) hr16 ?_
  rw [decodeLE_w16_leBytes16]; v4_skip_pure
  let parts := digitsToDecStrParts (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) (ab 0 + 15#64) ds exp
  have hdig_bnd : (ab 0 + 15#64).toNat + ds.length ≤ 2 ^ 64 := flt_ab_off_bnd hab_bnd 15 ds.length (by omega)
  have hparts_bnd96 : (ab 0 + 32#64).toNat + 96 ≤ 2 ^ 64 := flt_ab_off_bnd hab_bnd 32 96 (by omega)
  refine wpOps_conseq ?_
    (wpOps_cons_call_erased _ _ _ _ 2 32 [12, 9, 3, 7, 2, 0] _ _ _
      (digitsToDecStrReclaimV4Spec pl (ab 0 + 15#64) (ab 0 + 32#64) gBs ds exp)
      (ptsTo (ab 0 + 128#64) .full sretBs ∗ sretRest ∗
       ptsToUninit (ab 0 + 15#64 + BitVec.ofNat 64 ds.length) (17 - ds.length) ∗
       ptsToUninit (ab 0) 15 ∗ FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 187#64) 5 ∗
       (if 0 < signBs.length then ptsTo signPtr .discarded signBs else emp) ∗
       UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)
      hdig_call ?_)
  · dsimp only [digitsToDecStrReclaimV4Spec]
    have ha56 : ab 0 + 32#64 + 24#64 = ab 0 + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha56]
    refine Entails.trans (by sep_perm :
        _ ⊢ (emp ∗ ptsTo (ab 0 + 15#64) .full (digitsToAscii ds) ∗ ptsTo (ab 0 + 32#64) .full gBs ∗ ptsToUninit (ab 0 + 56#64) 72) ∗ _) ?_
    exact sepConj_mono (sepConj_mono (pure_intro ⟨rfl, hgBs_len, hne, hh1, hh10, hlen, helo, hehi, hdig_bnd, hparts_bnd96⟩) Entails.rfl) Entails.rfl
  · intro rets
    dsimp only [digitsToDecStrReclaimV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rets = [.int .w64 (ab 0 + 32#64), .int .w64 (BitVec.ofNat 64 parts.length)]⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hret => ?_
    subst hret
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
    rw [BitVec.zero_or, BitVec.zero_or]
    have hfBuf : ptsTo (ab 0 + 128#64) .full sretBs ∗ sretRest ⊢
        |==> ptsToUninit (ab 0 + 128#64) 32 := by
      refine Entails.trans (flt_bupd_sepConj2 (flt_reclaim_full hsret_len) hsretRest) (bupd_mono ?_)
      have j := flt_ptsToUninit_join (ab 0 + 128#64) 18 14 (flt_ab_off_bnd hab_bnd 128 32 (by omega))
      have ha : ab 0 + 128#64 + BitVec.ofNat 64 18 = ab 0 + 146#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha] at j; exact j
    have hrec_dec : FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 187#64) 5 ⊢
        |==> ptsToUninit (ab 0 + 160#64) 32 := by
      unfold FltDecodedOwn
      refine Entails.trans (by sep_perm : (⌜(ab 0 + 160#64).toNat + 27 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 160#64) .full (fltDecodedBytes d)) ∗ ptsToUninit (ab 0 + 187#64) 5 ⊢
          ⌜(ab 0 + 160#64).toNat + 27 ≤ 2 ^ 64⌝ ∗ (ptsTo (ab 0 + 160#64) .full (fltDecodedBytes d) ∗ ptsToUninit (ab 0 + 187#64) 5)) ?_
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans (flt_bupd_sepConj2 (flt_reclaim_full (fltDecodedBytes_length d)) (bupd_intro _)) (bupd_mono ?_)
      have j := flt_ptsToUninit_join (ab 0 + 160#64) 27 5 (flt_ab_off_bnd hab_bnd 160 32 (by omega))
      have ha : ab 0 + 160#64 + BitVec.ofNat 64 27 = ab 0 + 187#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha] at j; exact j
    have hparts_le3 : parts.length ≤ 3 :=
      digitsToDecStrParts_length_le3 (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) (ab 0 + 15#64) ds exp
    have hparts_bs := digitsToDecStrParts_bytes (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) (ab 0 + 15#64) ds exp
    have hout' : signBs ++ fmtPartsBytes parts = outBs := by rw [hparts_bs]; exact hout
    have hlim' : curBs.length + signBs.length + (fmtPartsBytes parts).length ≤ w.limit := by
      rw [← List.length_append, ← List.length_append, List.append_assoc, hout', List.length_append]; exact hlim
    have hreclaim : FmtPartsOwn (ab 0 + 32#64) parts ∗
        (ptsToUninit (ab 0 + 32#64 + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length) ∗
         ptsToUninit (ab 0 + 15#64 + BitVec.ofNat 64 ds.length) (17 - ds.length) ∗
         ptsToUninit (ab 0) 15 ∗ FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 187#64) 5) ⊢
        |==> (ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗
              ptsToUninit (ab 0 + 32#64) 96 ∗ ptsToUninit (ab 0 + 160#64) 32) := by
      have hrp := flt_reclaim_digitsToDecStrParts (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id)
        (ab 0 + 15#64) (ab 0 + 32#64) ds exp hne hdig_bnd hparts_bnd96
      refine Entails.trans (by sep_perm :
          FmtPartsOwn (ab 0 + 32#64) parts ∗
          (ptsToUninit (ab 0 + 32#64 + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length) ∗
           ptsToUninit (ab 0 + 15#64 + BitVec.ofNat 64 ds.length) (17 - ds.length) ∗
           ptsToUninit (ab 0) 15 ∗ FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 187#64) 5) ⊢
          FmtPartsOwn (ab 0 + 32#64) parts ∗
          (FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 187#64) 5) ∗
          (ptsToUninit (ab 0 + 32#64 + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length) ∗
           ptsToUninit (ab 0 + 15#64 + BitVec.ofNat 64 ds.length) (17 - ds.length) ∗ ptsToUninit (ab 0) 15)) ?_
      refine Entails.trans (flt_bupd_sepConj2 hrp (flt_bupd_sepConj2 hrec_dec (bupd_intro _))) (bupd_mono ?_)
      have j96 := flt_ptsToUninit_join (ab 0 + 32#64) (24 * parts.length) (96 - 24 * parts.length) (by omega)
      have j17 := flt_ptsToUninit_join (ab 0 + 15#64) ds.length (17 - ds.length) (by have := flt_ab_off_bnd hab_bnd 15 17 (by omega); omega)
      have h96 : 24 * parts.length + (96 - 24 * parts.length) = 96 := by omega
      have h17 : ds.length + (17 - ds.length) = 17 := by omega
      rw [h96] at j96; rw [h17] at j17
      refine Entails.trans (by sep_perm :
          (ptsToUninit (ab 0 + 32#64) (24 * parts.length) ∗ ptsToUninit (ab 0 + 15#64) ds.length) ∗
          ptsToUninit (ab 0 + 160#64) 32 ∗
          (ptsToUninit (ab 0 + 32#64 + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length) ∗
           ptsToUninit (ab 0 + 15#64 + BitVec.ofNat 64 ds.length) (17 - ds.length) ∗ ptsToUninit (ab 0) 15) ⊢
          ptsToUninit (ab 0) 15 ∗
          (ptsToUninit (ab 0 + 15#64) ds.length ∗ ptsToUninit (ab 0 + 15#64 + BitVec.ofNat 64 ds.length) (17 - ds.length)) ∗
          (ptsToUninit (ab 0 + 32#64) (24 * parts.length) ∗ ptsToUninit (ab 0 + 32#64 + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length)) ∗
          ptsToUninit (ab 0 + 160#64) 32) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono j17 (sepConj_mono j96 Entails.rfl))
    refine wpBlockTerm_conseq (by sep_perm)
      (flt_v4_blk22_wp w hab_bnd hsign_len hsign_bnd (by omega) hlim' hout' hpad_call hfBuf hreclaim)

private theorem flt_v4_blk14_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx) {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {fmtPtr bufPtr bits : BitVec 64}
    {sign : Bool} {d : Decoded} {curBs : List (BitVec 8)}
    (hab_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (hsym4 : envCtx.symAddr 4 = pl.atomAddr fltMinusAtom.id)
    (hminus_bnd : (pl.atomAddr fltMinusAtom.id).toNat + 1 ≤ 2 ^ 64)
    (hdec : decodeF64 bits = (sign, .finite d))
    (hsign_msb : bits.msb = sign)
    (hlim : curBs.length + (pureF64Display bits).length ≤ w.limit)
    (hgrisu_call : envCtx.calls 0 53 (grisuUninitV4Spec (ab 0 + 32#64) (ab 0 + 160#64) (ab 0 + 15#64) d))
    (hdragon_call : envCtx.calls 1 53 (dragonShortestV4Spec (ab 0 + 128#64) (ab 0 + 160#64) (ab 0 + 15#64) d))
    (hdig_call : ∀ gBs ds exp,
      (grisuShortest d = some (ds, exp) ∨ (grisuShortest d = none ∧ dragonShortest d = (ds, exp))) →
      envCtx.calls 2 32 (digitsToDecStrReclaimV4Spec pl (ab 0 + 15#64) (ab 0 + 32#64) gBs ds exp))
    (hpad_call : ∀ ds exp,
      (grisuShortest d = some (ds, exp) ∨ (grisuShortest d = none ∧ dragonShortest d = (ds, exp))) →
      let signPtr := if sign then pl.atomAddr fltMinusAtom.id else 1#64
      let signBs := if sign then [0x2D#8] else []
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64)
          (digitsToDecStrParts (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) (ab 0 + 15#64) ds exp) curBs)) :
    let wpPost : List Val → SepProp := fun rets =>
      |==> (allocaRes floatToDecShortest_l2.allocas ab ∗
        (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ pureF64Display bits)))
    (ptsToUninit (ab 0) 15 ∗
     ptsToUninit (ab 0 + 15#64) 17 ∗
     ptsToUninit (ab 0 + 32#64) 96 ∗
     ptsToUninit (ab 0 + 128#64) 32 ∗
     FltDecodedOwn (ab 0 + 160#64) .full d ∗
     ptsToUninit (ab 0 + 187#64) 5 ∗
     ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
     UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
     w.state bufPtr curBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg floatToDecShortest_l2 ab wpPost wpPost (fun out _ => onExit out) 14
        [.int .w64 fmtPtr, .int .w64 0#64, .int .w64 bits, .int .w64 0#64,
         .int .w64 (ab 0 + 128#64), .int .w64 (ab 0 + 192#64)] := by
  intro wpPost
  have hd_valid : DecodedValid d := decodeF64_valid hdec
  have hab15_nn : ab 0 + 15#64 ≠ 0#64 := flt_ab15_ne_zero hab_bnd
  have hsp96 : ptsToUninit (ab 0 + 32#64) 96 ⊢ ptsToUninit (ab 0 + 32#64) 24 ∗ ptsToUninit (ab 0 + 56#64) 72 := by
    have h := flt_ptsToUninit_split (ab 0 + 32#64) 24 72 (flt_ab_off_bnd hab_bnd 32 96 (by omega))
    have ha : ab 0 + 32#64 + BitVec.ofNat 64 24 = ab 0 + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha] at h; exact h
  have hdisp_eq : pureF64Display bits =
      (if sign then [0x2D#8] else []) ++
      let (ds, exp) := match grisuShortest d with | some r => r | none => dragonShortest d
      pureDigitsToDecStr false ds exp := by
    have hneg : ∀ (s : Bool) (ds : List Nat) (e : Int),
        pureDigitsToDecStr s ds e = (if s then [0x2D#8] else []) ++ pureDigitsToDecStr false ds e := by
      intro s ds e
      by_cases h1 : e ≤ 0 <;> by_cases h2 : e.toNat < ds.length <;> cases s <;>
        simp [pureDigitsToDecStr, h1, h2, List.append_assoc]
    unfold pureF64Display pureF64DecimalDigits; rw [hdec]; dsimp only
    cases grisuShortest d with
    | some p => exact hneg sign p.1 p.2
    | none => exact hneg sign (dragonShortest d).1 (dragonShortest d).2
  let signPtr : BitVec 64 := if sign then pl.atomAddr fltMinusAtom.id else 1#64
  let signBs : List (BitVec 8) := if sign then [0x2D#8] else []
  have hsign_len : signBs.length < 2 ^ 64 := by cases sign <;> decide
  have hsign_bnd : 0 < signBs.length → signPtr.toNat + signBs.length ≤ 2 ^ 64 := by
    cases sign <;> simp [signPtr, signBs, hminus_bnd]
  have hsign_own : ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ⊢
      if 0 < signBs.length then ptsTo signPtr .discarded signBs else emp := by
    cases sign
    · simp only [signBs]; exact discarded_to_emp
    · simp only [signPtr, signBs, ↓reduceIte]; exact Entails.rfl
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 14 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_conseq
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono hsp96 Entails.rfl))) ?_)
    (wpOps_cons_call_erased _ _ _ _ 0 53 [5, 4, 2, 7] _ _ _
      (grisuUninitV4Spec (ab 0 + 32#64) (ab 0 + 160#64) (ab 0 + 15#64) d)
      (ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 56#64) 72 ∗ ptsToUninit (ab 0 + 128#64) 32 ∗
       ptsToUninit (ab 0 + 187#64) 5 ∗ ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
       UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)
      hgrisu_call ?_)
  · dsimp only [grisuUninitV4Spec]
    refine Entails.trans (by sep_perm :
        _ ⊢ (emp ∗ ptsToUninit (ab 0 + 32#64) 24 ∗ FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 15#64) 17) ∗ _) ?_
    exact sepConj_mono (sepConj_mono (pure_intro ⟨by
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, hd_valid, hab15_nn,
      flt_ab_off_bnd hab_bnd 15 17 (by omega), flt_ab_off_bnd hab_bnd 32 24 (by omega)⟩) Entails.rfl) Entails.rfl
  · intro rets
    dsimp only [grisuUninitV4Spec]
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜rets = []⌝ ∗ (∃ₛ sretInit : List (BitVec 8), ⌜sretInit.length = 24⌝ ∗
          GrisuOptOutOwn (ab 0 + 32#64) (ab 0 + 15#64) 17 sretInit (grisuShortest d)) ∗
          (FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 187#64) 5 ∗
           ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 56#64) 72 ∗ ptsToUninit (ab 0 + 128#64) 32 ∗
           ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
           UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)) ?_
    refine pure_sepConj_elim_left fun hret => ?_
    subst hret
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun sretInit => ?_
    refine Entails.trans (by sep_perm :
        (⌜sretInit.length = 24⌝ ∗ GrisuOptOutOwn (ab 0 + 32#64) (ab 0 + 15#64) 17 sretInit (grisuShortest d)) ∗ _ ⊢
        ⌜sretInit.length = 24⌝ ∗ (GrisuOptOutOwn (ab 0 + 32#64) (ab 0 + 15#64) 17 sretInit (grisuShortest d) ∗ _)) ?_
    refine pure_sepConj_elim_left fun hsretLen => ?_
    have hsign_sel :
        (if (if sign = true then Val.int W.w64 (envCtx.symAddr 4 + 0#64) else Val.int W.w64 1#64).ty = Ty.int W.w64 then
           if sign = true then Val.int W.w64 (envCtx.symAddr 4 + 0#64) else Val.int W.w64 1#64
         else Val.default (Ty.int W.w64)) = Val.int W.w64 signPtr := by
      cases sign <;> simp [Val.ty, hsym4, signPtr]
    have hlen_eq : (if sign = true then 1#64 else 0#64) = BitVec.ofNat 64 signBs.length :=
      (flt_sign_len sign).symm
    cases hgrisu : grisuShortest d with
    | some p =>
      rcases p with ⟨ds, exp⟩
      have hgp := grisuShortest_sound hdec hgrisu
      have hgp_h10 : ds.head! < 10 := by
        cases hds : ds with
        | nil => exact absurd hds hgp.1
        | cons x xs => exact hgp.2.1 x (by rw [hds]; simp)
      dsimp only [GrisuOptOutOwn]
      refine Entails.trans (by sep_perm :
          (⌜ds.length ≤ 17 ∧ -32768 ≤ exp ∧ exp < 32768⌝ ∗ _) ∗ _ ⊢
          ⌜ds.length ≤ 17 ∧ -32768 ≤ exp ∧ exp < 32768⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hds_le17, _, _⟩ => ?_
      let gBs := Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length) ++
          Arm64.leBytes16 (BitVec.ofInt 16 exp) ++ sretInit.drop 18
      have hgBs_len : gBs.length = 24 := by
        simp only [gBs, List.length_append, flt_length_leBytes64, flt_length_leBytes16, List.length_drop, hsretLen]
      have hgr0 : AtomSep.Pure.readSlice gBs 0 8 = Arm64.leBytes64 (ab 0 + 15#64) := by
        simp [gBs, AtomSep.Pure.readSlice, Arm64.leBytes64]
      v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ (ab 0 + 32#64) .full gBs 0
          (Arm64.leBytes64 (ab 0 + 15#64)) (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_zero]) (by simp [MemW.bytes, hgBs_len]) hgr0 ?_)
      rw [decodeLE_w64_leBytes64]; v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_false_of_ne hab15_nn) rfl ?_; v4_norm_args
      have htr0 : BitVec.truncate 32 0#64 = 0#32 := rfl
      simp only [BitVec.zero_or, Val.asBool, htr0, beq_self_eq_true, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, flt_slt_zero_eq_msb, flt_shr63, hsign_msb, hsign_sel, hlen_eq, Val.ty]
      -- blk 15: load 16 + 8 bytes from ab0+32, store to ab0+128 and ab0+144 -> blk 18
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 15 _ _ rfl _ ?_
      v4_skip_pure
      have hgr16 : AtomSep.Pure.readSlice gBs 0 16 =
          Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length) := by
        simp [gBs, AtomSep.Pure.readSlice, Arm64.leBytes64]
      have hgr8_16 : AtomSep.Pure.readSlice gBs 16 8 =
          Arm64.leBytes16 (BitVec.ofInt 16 exp) ++ sretInit.drop 18 := by
        simp only [gBs, AtomSep.Pure.readSlice, Arm64.leBytes64, Arm64.leBytes16, List.cons_append,
          List.nil_append, List.drop_succ_cons, List.drop_zero, List.take_succ_cons]
        exact congrArg (fun tl => _ :: _ :: tl) (List.take_of_length_le (by simp [hsretLen]))
      refine wpOps_cons_load_ro_erased _ _ _ _ .w128 _ _ _ _ _ (ab 0 + 32#64) .full gBs 0
        (Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_zero])
        (by simp [MemW.bytes, hgBs_len]) hgr16 ?_
      v4_skip_pure
      refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ (ab 0 + 32#64) .full gBs 16
        (Arm64.leBytes16 (BitVec.ofInt 16 exp) ++ sretInit.drop 18)
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl)
        (by simp [MemW.bytes, hgBs_len]) hgr8_16 ?_
      v4_skip_pure
      have hs32 : ptsToUninit (ab 0 + 128#64) 32 ⊢
          ptsToUninit (ab 0 + 128#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 := by
        have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 128#64) (m := 16) (n := 16) (by decide)
        have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 144#64) (m := 8) (n := 8) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
        rw [h1, h2]; sep_perm
      refine wpOps_conseq
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 128#64) 32 ∗ _)
          (Entails.trans (sepConj_mono hs32 Entails.rfl) (by sep_perm)))
        (wpOps_cons_store_uninit_erased _ _ _ _ .w128 _ _ _ _ _ _ (ab 0 + 128#64)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
      v4_eval_simp
      rw [Val.encodeLE_decodeLE .w128 (by simp [MemW.bytes])]
      v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 144#64)
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
      v4_eval_simp
      rw [Val.encodeLE_decodeLE .w64 (by simp [MemW.bytes, List.length_drop, hsretLen])]
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
      have hout_g : signBs ++ pureDigitsToDecStr false ds exp = pureF64Display bits := by
        rw [hdisp_eq, hgrisu]
      have hsp8 : ptsTo (ab 0 + 144#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 exp) ++ sretInit.drop 18) ⊢
          ptsTo (ab 0 + 144#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 exp)) ∗
          ptsTo (ab 0 + 146#64) .full (sretInit.drop 18) := by
        have h := AtomSep.ptsTo_append (addr := ab 0 + 144#64) (dq := .full)
          (bs1 := Arm64.leBytes16 (BitVec.ofInt 16 exp)) (bs2 := sretInit.drop 18)
          (by simp [hsretLen])
        have ha : ab 0 + 144#64 + BitVec.ofNat 64 (Arm64.leBytes16 (BitVec.ofInt 16 exp)).length = ab 0 + 146#64 := by
          simp only [flt_length_leBytes16]; rw [BitVec.add_assoc]; rfl
        rw [ha] at h; exact Entails.of_eq h
      have hmerge18 : ptsTo (ab 0 + 128#64) .full (Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length)) ∗
          ptsTo (ab 0 + 144#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 exp)) ⊢
          ptsTo (ab 0 + 128#64) .full
            (Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length) ++
             Arm64.leBytes16 (BitVec.ofInt 16 exp)) := by
        have h := AtomSep.ptsTo_append (addr := ab 0 + 128#64) (dq := .full)
          (bs1 := Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
          (bs2 := Arm64.leBytes16 (BitVec.ofInt 16 exp))
          (by simp)
        have ha : ab 0 + 128#64 + BitVec.ofNat 64 (Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length)).length =
            ab 0 + 144#64 := by
          simp only [List.length_append, flt_length_leBytes64]; rw [BitVec.add_assoc]; rfl
        rw [ha] at h; exact Entails.of_eq h.symm
      have hsretRest : ptsTo (ab 0 + 146#64) .full (sretInit.drop 18) ∗ ptsToUninit (ab 0 + 152#64) 8 ⊢
          |==> ptsToUninit (ab 0 + 146#64) 14 := by
        refine Entails.trans (flt_bupd_sepConj2 (flt_reclaim_full (n := 6) (by simp [hsretLen])) (bupd_intro _)) (bupd_mono ?_)
        have j := flt_ptsToUninit_join (ab 0 + 146#64) 6 8 (flt_ab_off_bnd hab_bnd 146 14 (by omega))
        have ha : ab 0 + 146#64 + BitVec.ofNat 64 6 = ab 0 + 152#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha] at j; exact j
      refine wpBlockTerm_conseq ?_
        (flt_v4_blk18_wp (d := d) w hab_bnd hsign_len hsign_bnd hgBs_len hsretRest
          hgp.1 hgp.2.2.1 hgp_h10 hgp.2.2.2.1 (by have := hgp.2.2.2.2.2.1; omega) (by have := hgp.2.2.2.2.1; omega) hout_g hlim
          (hdig_call gBs ds exp (Or.inl hgrisu))
          (hpad_call ds exp (Or.inl hgrisu)))
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo (ab 0 + 144#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 exp) ++ sretInit.drop 18) ∗
            ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
            (ptsTo (ab 0 + 128#64) .full (Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length)) ∗
             ptsToUninit (ab 0 + 152#64) 8 ∗ ptsTo (ab 0 + 15#64) .full (digitsToAscii ds) ∗
             ptsToUninit (ab 0 + 15#64 + BitVec.ofNat 64 ds.length) (17 - ds.length) ∗
             ptsToUninit (ab 0) 15 ∗ ptsTo (ab 0 + 32#64) .full gBs ∗ ptsToUninit (ab 0 + 56#64) 72 ∗
             FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 187#64) 5 ∗
             UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)) ?_
      refine Entails.trans (sepConj_mono hsp8 (sepConj_mono hsign_own Entails.rfl)) ?_
      refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo (ab 0 + 128#64) .full (Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length)) ∗
               ptsTo (ab 0 + 144#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 exp))) ∗
              (ptsTo (ab 0 + 146#64) .full (sretInit.drop 18) ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
               ptsTo (ab 0 + 15#64) .full (digitsToAscii ds) ∗
               ptsToUninit (ab 0 + 15#64 + BitVec.ofNat 64 ds.length) (17 - ds.length) ∗
               ptsToUninit (ab 0) 15 ∗ ptsTo (ab 0 + 32#64) .full gBs ∗ ptsToUninit (ab 0 + 56#64) 72 ∗
               FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 187#64) 5 ∗
               (if 0 < signBs.length then ptsTo signPtr .discarded signBs else emp) ∗
               UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)) ?_
      exact Entails.trans (sepConj_mono hmerge18 Entails.rfl) (by sep_perm)
    | none =>
      dsimp only [GrisuOptOutOwn]
      let gBs := Arm64.leBytes64 0#64 ++ sretInit.drop 8
      have hgBs_len : gBs.length = 24 := by
        simp only [gBs, List.length_append, flt_length_leBytes64, List.length_drop, hsretLen]
      have hgr0 : AtomSep.Pure.readSlice gBs 0 8 = Arm64.leBytes64 0#64 := by
        simp [gBs, AtomSep.Pure.readSlice, Arm64.leBytes64]
      v4_skip_pure
      refine wpOps_conseq (by sep_perm)
        (wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ (ab 0 + 32#64) .full gBs 0
          (Arm64.leBytes64 0#64) (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_zero]) (by simp [MemW.bytes, hgBs_len]) hgr0 ?_)
      rw [decodeLE_w64_leBytes64]; v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (show ((0#64 : BitVec 64) == 0#64) = true by decide) rfl ?_; v4_norm_args
      have htr0 : BitVec.truncate 32 0#64 = 0#32 := rfl
      simp only [BitVec.zero_or, Val.asBool, htr0, beq_self_eq_true, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, flt_slt_zero_eq_msb, flt_shr63, hsign_msb, hsign_sel, hlen_eq, Val.ty]
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 17 _ _ rfl _ ?_
      v4_skip_pure
      have hs32 : ptsToUninit (ab 0 + 128#64) 32 ⊢
          ptsToUninit (ab 0 + 128#64) 18 ∗ ptsToUninit (ab 0 + 146#64) 14 := by
        have h := flt_ptsToUninit_split (ab 0 + 128#64) 18 14 (flt_ab_off_bnd hab_bnd 128 32 (by omega))
        have ha : ab 0 + 128#64 + BitVec.ofNat 64 18 = ab 0 + 146#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha] at h; exact h
      refine wpOps_conseq
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 128#64) 32 ∗ _)
          (Entails.trans (sepConj_mono hs32 Entails.rfl) ?_))
        (wpOps_cons_call_erased _ _ _ _ 1 53 [3, 2, 0, 5] [] _ _
          (dragonShortestV4Spec (ab 0 + 128#64) (ab 0 + 160#64) (ab 0 + 15#64) d)
          (ptsTo (ab 0 + 32#64) .full gBs ∗ ptsToUninit (ab 0 + 56#64) 72 ∗
           ptsToUninit (ab 0 + 146#64) 14 ∗ ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 187#64) 5 ∗
           ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
           UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)
          hdragon_call ?_)
      · dsimp only [dragonShortestV4Spec]
        refine Entails.trans (by sep_perm :
            _ ⊢ (emp ∗ FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 128#64) 18 ∗ ptsToUninit (ab 0 + 15#64) 17) ∗
                (⌜sretInit.length = 24⌝ ∗
                 (ptsTo (ab 0 + 32#64) .full gBs ∗ ptsToUninit (ab 0 + 56#64) 72 ∗
                  ptsToUninit (ab 0 + 146#64) 14 ∗ ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 187#64) 5 ∗
                  ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
                  UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs))) ?_
        exact sepConj_mono (sepConj_mono (pure_intro ⟨by
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          have h15 : BitVec.ofInt 64 15 = 15#64 := rfl
          have hsub32 : ab 0 + 192#64 - 0x20#64 = ab 0 + 160#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
          have hsub64 : ab 0 + 192#64 - 0x40#64 = ab 0 + 128#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
          rw [h15, hsub32, hsub64], ⟨bits, sign, hdec⟩,
          flt_ab_off_bnd hab_bnd 128 18 (by omega), flt_ab_off_bnd hab_bnd 15 17 (by omega)⟩) Entails.rfl)
          (sepConj_elim_right _ _)
      · intro rets
        dsimp only [dragonShortestV4Spec]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜rets = []⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hret => ?_
        subst hret
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        rcases hdrag_eq : dragonShortest d with ⟨ds, exp⟩
        have hdp := dragonShortest_sound hdec
        rw [hdrag_eq] at hdp; dsimp only at hdp
        have hdp_h10 : ds.head! < 10 := by
          cases hds : ds with
          | nil => exact absurd hds hdp.1
          | cons x xs => exact hdp.2.1 x (by rw [hds]; simp)
        have hd_ascii : ds.map (fun c => BitVec.ofNat 8 (0x30 + c)) = digitsToAscii ds := by
          unfold digitsToAscii; rfl
        have hd_len : (ds.map (fun c => BitVec.ofNat 8 (0x30 + c))).length = ds.length := by simp
        dsimp only
        rw [hd_len, hd_ascii]
        have hmerge18 : ptsToU64 (ab 0 + 128#64) .full (ab 0 + 15#64) ∗
            ptsToU64 (ab 0 + 128#64 + 8#64) .full (BitVec.ofNat 64 ds.length) ∗
            ptsTo (ab 0 + 128#64 + 16#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 exp)) ⊢
            ptsTo (ab 0 + 128#64) .full
              (Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length) ++
               Arm64.leBytes16 (BitVec.ofInt 16 exp)) := by
          unfold ptsToU64
          have h1 := ptsTo_append (addr := ab 0 + 128#64) (dq := .full)
            (bs1 := Arm64.leBytes64 (ab 0 + 15#64)) (bs2 := Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
            (by simp)
          have h2 := ptsTo_append (addr := ab 0 + 128#64) (dq := .full)
            (bs1 := Arm64.leBytes64 (ab 0 + 15#64) ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
            (bs2 := Arm64.leBytes16 (BitVec.ofInt 16 exp))
            (by simp)
          simp only [flt_length_leBytes64, List.length_append, Nat.reduceAdd] at h1 h2
          rw [h2, h1]; sep_perm
        have hout_d : signBs ++ pureDigitsToDecStr false ds exp = pureF64Display bits := by
          rw [hdisp_eq, hgrisu, hdrag_eq]
        refine wpBlockTerm_conseq ?_
          (flt_v4_blk18_wp (d := d) w hab_bnd hsign_len hsign_bnd hgBs_len (bupd_intro _)
            hdp.1 hdp.2.2.1 hdp_h10 hdp.2.2.2.1 (by have := hdp.2.2.2.2.2.1; omega) (by have := hdp.2.2.2.2.1; omega) hout_d hlim
            (hdig_call gBs ds exp (Or.inr ⟨hgrisu, hdrag_eq⟩))
            (hpad_call ds exp (Or.inr ⟨hgrisu, hdrag_eq⟩)))
        refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU64 (ab 0 + 128#64) .full (ab 0 + 15#64) ∗
                 ptsToU64 (ab 0 + 128#64 + 8#64) .full (BitVec.ofNat 64 ds.length) ∗
                 ptsTo (ab 0 + 128#64 + 16#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 exp))) ∗
              ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
              (ptsToUninit (ab 0 + 146#64) 14 ∗ ptsTo (ab 0 + 15#64) .full (digitsToAscii ds) ∗
               ptsToUninit (ab 0 + 15#64 + BitVec.ofNat 64 ds.length) (17 - ds.length) ∗
               ptsToUninit (ab 0) 15 ∗ ptsTo (ab 0 + 32#64) .full gBs ∗ ptsToUninit (ab 0 + 56#64) 72 ∗
               FltDecodedOwn (ab 0 + 160#64) .full d ∗ ptsToUninit (ab 0 + 187#64) 5 ∗
               UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)) ?_
        exact Entails.trans (sepConj_mono hmerge18 (sepConj_mono hsign_own Entails.rfl)) (by sep_perm)

private theorem flt_v4_special_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx) {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {fmtPtr bufPtr bits tag : BitVec 64}
    {curBs : List (BitVec 8)} {decRest : SepProp}
    (hab_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (hsym4 : envCtx.symAddr 4 = pl.atomAddr fltMinusAtom.id)
    (hsym6 : envCtx.symAddr 6 = pl.atomAddr fltNanAtom.id)
    (hsym7 : envCtx.symAddr 7 = pl.atomAddr fltInfAtom.id)
    (hsym8 : envCtx.symAddr 8 = pl.atomAddr fltZeroAtom.id)
    (hminus_bnd : (pl.atomAddr fltMinusAtom.id).toNat + 1 ≤ 2 ^ 64)
    (hnan_bnd : (pl.atomAddr fltNanAtom.id).toNat + 3 ≤ 2 ^ 64)
    (hinf_bnd : (pl.atomAddr fltInfAtom.id).toNat + 3 ≤ 2 ^ 64)
    (hzero_bnd : (pl.atomAddr fltZeroAtom.id).toNat + 1 ≤ 2 ^ 64)
    (hdecRest : decRest ⊢ |==> ptsToUninit (ab 0 + 160#64) 32)
    (hkind : (tag = 2#64 ∧ decodeF64 bits = (bits.msb, .nan)) ∨
             (tag = 3#64 ∧ decodeF64 bits = (bits.msb, .infinite)) ∨
             (tag = 4#64 ∧ decodeF64 bits = (bits.msb, .zero)))
    (hlim : curBs.length + (pureF64Display bits).length ≤ w.limit)
    (hpad_nan : decodeF64 bits = (bits.msb, .nan) →
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) 1#64 .discarded [] (ab 0 + 32#64)
          [.copy (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8]] curBs))
    (hpad_inf : decodeF64 bits = (bits.msb, .infinite) →
      let signPtr := if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64
      let signBs := if bits.msb then [0x2D#8] else []
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64)
          [.copy (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8]] curBs))
    (hpad_zero : decodeF64 bits = (bits.msb, .zero) →
      let signPtr := if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64
      let signBs := if bits.msb then [0x2D#8] else []
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64)
          [.copy (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8]] curBs)) :
    let wpPost : List Val → SepProp := fun rets =>
      |==> (allocaRes floatToDecShortest_l2.allocas ab ∗
        (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ pureF64Display bits)))
    (ptsToUninit (ab 0) 15 ∗
     ptsToUninit (ab 0 + 15#64) 17 ∗
     ptsToUninit (ab 0 + 32#64) 96 ∗
     ptsToUninit (ab 0 + 128#64) 32 ∗
     decRest ∗
     ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
     ptsTo (pl.atomAddr fltNanAtom.id) .discarded ([0x4E#8, 0x61#8, 0x4E#8]) ∗
     ptsTo (pl.atomAddr fltInfAtom.id) .discarded ([0x69#8, 0x6E#8, 0x66#8]) ∗
     ptsTo (pl.atomAddr fltZeroAtom.id) .discarded ([0x30#8]) ∗
     UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
     w.state bufPtr curBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg floatToDecShortest_l2 ab wpPost wpPost (fun out _ => onExit out) 10
        [.int .w64 fmtPtr, .int .w64 0#64, .int .w64 bits, .int .w64 tag,
         .int .w64 0#64, .int .w64 (ab 0 + 128#64), .int .w64 (ab 0 + 192#64)] := by
  intro wpPost
  have hs96 : ptsToUninit (ab 0 + 32#64) 96 ⊢
      ptsToUninit (ab 0 + 32#64) 2 ∗ ptsToUninit (ab 0 + 34#64) 6 ∗
      ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
      ptsToUninit (ab 0 + 56#64) 72 := by
    have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 32#64) (m := 2) (n := 94) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 34#64) (m := 6) (n := 88) (by decide)
    have h3 := AtomSep.ptsToUninit_add (addr := ab 0 + 40#64) (m := 8) (n := 80) (by decide)
    have h4 := AtomSep.ptsToUninit_add (addr := ab 0 + 48#64) (m := 8) (n := 72) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]; sep_perm
  have hreclaim_one : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)),
      FmtPartsOwn (ab 0 + 32#64) [.copy ptr .discarded bs] ∗
      (ptsToUninit (ab 0 + 56#64) 72 ∗ ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗ decRest) ⊢
      |==> (ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗
            ptsToUninit (ab 0 + 32#64) 96 ∗ ptsToUninit (ab 0 + 160#64) 32) := by
    intro ptr bs
    unfold FmtPartsOwn
    have h1 := flt_reclaim_slot_copy_discarded (ab 0 + 32#64) ptr bs (flt_ab_off_bnd hab_bnd 32 24 (by omega))
    refine Entails.trans (by sep_perm :
        (FmtPartSlotOwn (ab 0 + 32#64) (.copy ptr .discarded bs) ∗ emp) ∗
        (ptsToUninit (ab 0 + 56#64) 72 ∗ ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗ decRest) ⊢
        FmtPartSlotOwn (ab 0 + 32#64) (.copy ptr .discarded bs) ∗ decRest ∗
        (ptsToUninit (ab 0 + 56#64) 72 ∗ ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17)) ?_
    refine Entails.trans (flt_bupd_sepConj2 h1 (flt_bupd_sepConj2 hdecRest (bupd_intro _))) (bupd_mono ?_)
    have j96 := flt_ptsToUninit_join (ab 0 + 32#64) 24 72 (flt_ab_off_bnd hab_bnd 32 96 (by omega))
    have ha : ab 0 + 32#64 + BitVec.ofNat 64 24 = ab 0 + 56#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha] at j96
    refine Entails.trans (by sep_perm :
        ptsToUninit (ab 0 + 32#64) 24 ∗ ptsToUninit (ab 0 + 160#64) 32 ∗
        (ptsToUninit (ab 0 + 56#64) 72 ∗ ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17) ⊢
        ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗
        (ptsToUninit (ab 0 + 32#64) 24 ∗ ptsToUninit (ab 0 + 56#64) 72) ∗
        ptsToUninit (ab 0 + 160#64) 32) ?_
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono j96 Entails.rfl))
  have hmk_slot : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)),
      bs.length < 2 ^ 64 → (0 < bs.length → ptr.toNat + bs.length ≤ 2 ^ 64) →
      ptsTo (ab 0 + 32#64) .full (Arm64.leBytes16 2#16) ∗
      ptsToUninit (ab 0 + 34#64) 6 ∗
      ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 ptr) ∗
      ptsTo (ab 0 + 48#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      (if 0 < bs.length then ptsTo ptr .discarded bs else emp) ⊢
      FmtPartsOwn (ab 0 + 32#64) [.copy ptr .discarded bs] := by
    intro ptr bs hlt hbnd
    unfold FmtPartsOwn FmtPartSlotOwn ptsToU64
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm : _ ⊢ (emp ∗ _) ∗ emp) ?_
    exact sepConj_mono (sepConj_mono (pure_intro ⟨hlt, hbnd⟩) Entails.rfl) Entails.rfl
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  rcases hkind with ⟨rfl, hdec⟩ | ⟨rfl, hdec⟩ | ⟨rfl, hdec⟩
  · -- NaN (tag = 2) -> blk 16 -> blk 22
    refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 16 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_conseq
      (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 32#64) 96 ∗ _)
        (Entails.trans (sepConj_mono hs96 Entails.rfl) (by sep_perm)))
      (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (ab 0 + 32#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w16_int16]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 40#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w64_int64, hsym6, BitVec.add_zero]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 48#64)
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
    v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
    have hout : ([] : List (BitVec 8)) ++ fmtPartsBytes [.copy (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8]] =
        pureF64Display bits := by
      unfold pureF64Display; rw [hdec]; rfl
    have hlim' : curBs.length + ([] : List (BitVec 8)).length +
        (fmtPartsBytes [.copy (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8]]).length ≤ w.limit := by
      rw [← List.length_append, ← List.length_append, List.append_assoc, hout, List.length_append]; exact hlim
    have hslot := hmk_slot (pl.atomAddr fltNanAtom.id) [0x4E#8, 0x61#8, 0x4E#8] (by decide) (fun _ => hnan_bnd)
    simp only [List.length_cons, List.length_nil, Nat.zero_lt_succ, ↓reduceIte] at hslot
    refine wpBlockTerm_conseq ?_
      (flt_v4_blk22_wp w hab_bnd (by decide) (by simp) (by simp) hlim' hout
        (hpad_nan hdec) (bupd_intro _) (hreclaim_one _ _))
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte]
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ab 0 + 32#64) .full (Arm64.leBytes16 2#16) ∗
             ptsToUninit (ab 0 + 34#64) 6 ∗
             ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 (pl.atomAddr fltNanAtom.id)) ∗
             ptsTo (ab 0 + 48#64) .full (Arm64.leBytes64 3#64) ∗
             ptsTo (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8]) ∗
            ptsTo (pl.atomAddr fltMinusAtom.id) .discarded [0x2D#8] ∗
            ptsTo (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8] ∗
            ptsTo (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8] ∗
            (ptsToUninit (ab 0 + 128#64) 32 ∗ ptsToUninit (ab 0 + 56#64) 72 ∗
             ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗ decRest ∗
             UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)) ?_
    exact Entails.trans (sepConj_mono hslot (sepConj_mono discarded_to_emp (sepConj_mono discarded_to_emp (sepConj_mono discarded_to_emp Entails.rfl))))
      (by sep_perm)
  · -- Inf (tag = 3) -> blk 11 -> blk 19 -> blk 21 -> blk 22
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
    let signPtr : BitVec 64 := if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64
    let signBs : List (BitVec 8) := if bits.msb then [0x2D#8] else []
    have hsign_len : signBs.length < 2 ^ 64 := by cases hmsb : bits.msb <;> simp [signBs, hmsb]
    have hsign_bnd : 0 < signBs.length → signPtr.toNat + signBs.length ≤ 2 ^ 64 := by
      cases hmsb : bits.msb
      · simp [signBs, hmsb]
      · simp [signPtr, signBs, hmsb, hminus_bnd]
    have hsign_own : ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ⊢
        if 0 < signBs.length then ptsTo signPtr .discarded signBs else emp := by
      cases hmsb : bits.msb
      · simp only [signBs, hmsb, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.lt_irrefl]; exact discarded_to_emp
      · simp only [signPtr, signBs, hmsb, ↓reduceIte, List.length_cons, List.length_nil]; exact Entails.rfl
    have hsign_sel :
        (if (if bits.msb = true then Val.int W.w64 (envCtx.symAddr 4 + 0#64) else Val.int W.w64 1#64).ty = Ty.int W.w64 then
           if bits.msb = true then Val.int W.w64 (envCtx.symAddr 4 + 0#64) else Val.int W.w64 1#64
         else Val.default (Ty.int W.w64)) = Val.int W.w64 signPtr := by
      cases hmsb : bits.msb <;> simp [Val.ty, hsym4, signPtr, hmsb]
    have hlen_eq : (if bits.msb = true then 1#64 else 0#64) = BitVec.ofNat 64 signBs.length :=
      (flt_sign_len bits.msb).symm
    have htr0 : BitVec.truncate 32 0#64 = 0#32 := rfl
    simp only [Val.asBool, htr0, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, flt_slt_zero_eq_msb, flt_shr63, hsign_sel, hlen_eq, Val.ty]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 19 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_conseq
      (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 32#64) 96 ∗ _)
        (Entails.trans (sepConj_mono hs96 Entails.rfl) (by sep_perm)))
      (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (ab 0 + 32#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w16_int16]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 40#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w64_int64, hsym7, BitVec.add_zero]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 48#64)
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
    v4_eval_simp; rw [encodeLE_w64_int64]
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 21 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
    have hout : signBs ++ fmtPartsBytes [.copy (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8]] =
        pureF64Display bits := by
      unfold pureF64Display; rw [hdec]; cases hmsb : bits.msb <;> simp [signBs, hmsb, fmtPartsBytes, FmtPart.bytes]
    have hlim' : curBs.length + signBs.length +
        (fmtPartsBytes [.copy (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8]]).length ≤ w.limit := by
      rw [← List.length_append, ← List.length_append, List.append_assoc, hout, List.length_append]; exact hlim
    have hslot := hmk_slot (pl.atomAddr fltInfAtom.id) [0x69#8, 0x6E#8, 0x66#8] (by decide) (fun _ => hinf_bnd)
    simp only [List.length_cons, List.length_nil, Nat.zero_lt_succ, ↓reduceIte] at hslot
    refine wpBlockTerm_conseq ?_
      (flt_v4_blk22_wp w hab_bnd hsign_len hsign_bnd (by simp) hlim' hout
        (hpad_inf hdec) (bupd_intro _) (hreclaim_one _ _))
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ab 0 + 32#64) .full (Arm64.leBytes16 2#16) ∗
             ptsToUninit (ab 0 + 34#64) 6 ∗
             ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 (pl.atomAddr fltInfAtom.id)) ∗
             ptsTo (ab 0 + 48#64) .full (Arm64.leBytes64 3#64) ∗
             ptsTo (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8]) ∗
            ptsTo (pl.atomAddr fltMinusAtom.id) .discarded [0x2D#8] ∗
            ptsTo (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8] ∗
            ptsTo (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8] ∗
            (ptsToUninit (ab 0 + 128#64) 32 ∗ ptsToUninit (ab 0 + 56#64) 72 ∗
             ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗ decRest ∗
             UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)) ?_
    exact Entails.trans (sepConj_mono hslot (sepConj_mono hsign_own (sepConj_mono discarded_to_emp (sepConj_mono discarded_to_emp Entails.rfl))))
      (by sep_perm)
  · -- Zero (tag = 4) -> blk 11 -> blk 12 -> blk 20 -> blk 21 -> blk 22
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
    let signPtr : BitVec 64 := if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64
    let signBs : List (BitVec 8) := if bits.msb then [0x2D#8] else []
    have hsign_len : signBs.length < 2 ^ 64 := by cases hmsb : bits.msb <;> simp [signBs, hmsb]
    have hsign_bnd : 0 < signBs.length → signPtr.toNat + signBs.length ≤ 2 ^ 64 := by
      cases hmsb : bits.msb
      · simp [signBs, hmsb]
      · simp [signPtr, signBs, hmsb, hminus_bnd]
    have hsign_own : ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ⊢
        if 0 < signBs.length then ptsTo signPtr .discarded signBs else emp := by
      cases hmsb : bits.msb
      · simp only [signBs, hmsb, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.lt_irrefl]; exact discarded_to_emp
      · simp only [signPtr, signBs, hmsb, ↓reduceIte, List.length_cons, List.length_nil]; exact Entails.rfl
    have hsign_sel :
        (if (if bits.msb = true then Val.int W.w64 (envCtx.symAddr 4 + 0#64) else Val.int W.w64 1#64).ty = Ty.int W.w64 then
           if bits.msb = true then Val.int W.w64 (envCtx.symAddr 4 + 0#64) else Val.int W.w64 1#64
         else Val.default (Ty.int W.w64)) = Val.int W.w64 signPtr := by
      cases hmsb : bits.msb <;> simp [Val.ty, hsym4, signPtr, hmsb]
    have hlen_eq : (if bits.msb = true then 1#64 else 0#64) = BitVec.ofNat 64 signBs.length :=
      (flt_sign_len bits.msb).symm
    have htr0 : BitVec.truncate 32 0#64 = 0#32 := rfl
    simp only [Val.asBool, htr0, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, flt_slt_zero_eq_msb, flt_shr63, hsign_sel, hlen_eq, Val.ty]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 12 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_conseq
      (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 32#64) 96 ∗ _)
        (Entails.trans (sepConj_mono hs96 Entails.rfl) (by sep_perm)))
      (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (ab 0 + 32#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w16_int16]
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 20 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 40#64) rfl ?_)
    v4_eval_simp; rw [encodeLE_w64_int64, hsym8, BitVec.add_zero]; v4_skip_pure
    refine wpOps_conseq (by sep_perm)
      (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 48#64)
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
    v4_eval_simp; rw [encodeLE_w64_int64]
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 21 _ _ rfl _ ?_
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
    have hout : signBs ++ fmtPartsBytes [.copy (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8]] =
        pureF64Display bits := by
      unfold pureF64Display; rw [hdec]; cases hmsb : bits.msb <;> simp [signBs, hmsb, fmtPartsBytes, FmtPart.bytes]
    have hlim' : curBs.length + signBs.length +
        (fmtPartsBytes [.copy (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8]]).length ≤ w.limit := by
      rw [← List.length_append, ← List.length_append, List.append_assoc, hout, List.length_append]; exact hlim
    have hslot := hmk_slot (pl.atomAddr fltZeroAtom.id) [0x30#8] (by decide) (fun _ => hzero_bnd)
    simp only [List.length_cons, List.length_nil, Nat.zero_lt_succ, ↓reduceIte] at hslot
    refine wpBlockTerm_conseq ?_
      (flt_v4_blk22_wp w hab_bnd hsign_len hsign_bnd (by simp) hlim' hout
        (hpad_zero hdec) (bupd_intro _) (hreclaim_one _ _))
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ab 0 + 32#64) .full (Arm64.leBytes16 2#16) ∗
             ptsToUninit (ab 0 + 34#64) 6 ∗
             ptsTo (ab 0 + 40#64) .full (Arm64.leBytes64 (pl.atomAddr fltZeroAtom.id)) ∗
             ptsTo (ab 0 + 48#64) .full (Arm64.leBytes64 1#64) ∗
             ptsTo (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8]) ∗
            ptsTo (pl.atomAddr fltMinusAtom.id) .discarded [0x2D#8] ∗
            ptsTo (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8] ∗
            ptsTo (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8] ∗
            (ptsToUninit (ab 0 + 128#64) 32 ∗ ptsToUninit (ab 0 + 56#64) 72 ∗
             ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗ decRest ∗
             UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)) ?_
    exact Entails.trans (sepConj_mono hslot (sepConj_mono hsign_own (sepConj_mono discarded_to_emp (sepConj_mono discarded_to_emp Entails.rfl))))
      (by sep_perm)

private theorem flt_v4_blk9_finite_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx) {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {fmtPtr bufPtr bits tag mant exp plus : BitVec 64}
    {d : Decoded} {curBs : List (BitVec 8)}
    (hab_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (hsym4 : envCtx.symAddr 4 = pl.atomAddr fltMinusAtom.id)
    (hminus_bnd : (pl.atomAddr fltMinusAtom.id).toNat + 1 ≤ 2 ^ 64)
    (hdec : decodeF64 bits = (bits.msb, .finite d))
    (hmant : mant = BitVec.ofNat 64 d.mant)
    (hminus : d.minus = 1)
    (hplus : plus = BitVec.ofNat 64 d.plus)
    (hexp : exp.truncate 16 = BitVec.ofInt 16 d.exp)
    (htag : tag = if d.inclusive then 1#64 else 0#64)
    (hlim : curBs.length + (pureF64Display bits).length ≤ w.limit)
    (hgrisu_call : envCtx.calls 0 53 (grisuUninitV4Spec (ab 0 + 32#64) (ab 0 + 160#64) (ab 0 + 15#64) d))
    (hdragon_call : envCtx.calls 1 53 (dragonShortestV4Spec (ab 0 + 128#64) (ab 0 + 160#64) (ab 0 + 15#64) d))
    (hdig_call : ∀ gBs ds exp',
      (grisuShortest d = some (ds, exp') ∨ (grisuShortest d = none ∧ dragonShortest d = (ds, exp'))) →
      envCtx.calls 2 32 (digitsToDecStrReclaimV4Spec pl (ab 0 + 15#64) (ab 0 + 32#64) gBs ds exp'))
    (hpad_call : ∀ ds exp',
      (grisuShortest d = some (ds, exp') ∨ (grisuShortest d = none ∧ dragonShortest d = (ds, exp'))) →
      let signPtr := if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64
      let signBs := if bits.msb then [0x2D#8] else []
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64)
          (digitsToDecStrParts (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) (ab 0 + 15#64) ds exp') curBs)) :
    let wpPost : List Val → SepProp := fun rets =>
      |==> (allocaRes floatToDecShortest_l2.allocas ab ∗
        (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ pureF64Display bits)))
    (ptsToUninit (ab 0) 15 ∗
     ptsToUninit (ab 0 + 15#64) 17 ∗
     ptsToUninit (ab 0 + 32#64) 96 ∗
     ptsToUninit (ab 0 + 128#64) 32 ∗
     ptsToUninit (ab 0 + 160#64) 32 ∗
     ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
     ptsTo (pl.atomAddr fltNanAtom.id) .discarded ([0x4E#8, 0x61#8, 0x4E#8]) ∗
     ptsTo (pl.atomAddr fltInfAtom.id) .discarded ([0x69#8, 0x6E#8, 0x66#8]) ∗
     ptsTo (pl.atomAddr fltZeroAtom.id) .discarded ([0x30#8]) ∗
     UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
     w.state bufPtr curBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg floatToDecShortest_l2 ab wpPost wpPost (fun out _ => onExit out) 9
        [.int .w64 fmtPtr, .int .w64 0#64, .int .w64 bits, .int .w64 tag,
         .int .w64 mant, .int .w64 exp, .int .w64 plus, .int .w64 0#64,
         .int .w64 (ab 0 + 128#64), .int .w64 (ab 0 + 192#64)] := by
  intro wpPost
  have hs32 : ptsToUninit (ab 0 + 160#64) 32 ⊢
      ptsToUninit (ab 0 + 160#64) 8 ∗ ptsToUninit (ab 0 + 168#64) 8 ∗
      ptsToUninit (ab 0 + 176#64) 8 ∗ ptsToUninit (ab 0 + 184#64) 2 ∗
      ptsToUninit (ab 0 + 186#64) 1 ∗ ptsToUninit (ab 0 + 187#64) 5 := by
    have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 160#64) (m := 8) (n := 24) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 168#64) (m := 8) (n := 16) (by decide)
    have h3 := AtomSep.ptsToUninit_add (addr := ab 0 + 176#64) (m := 8) (n := 8) (by decide)
    have h4 := AtomSep.ptsToUninit_add (addr := ab 0 + 184#64) (m := 2) (n := 6) (by decide)
    have h5 := AtomSep.ptsToUninit_add (addr := ab 0 + 186#64) (m := 1) (n := 5) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; sep_perm
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 9 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_conseq
    (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 160#64) 32 ∗ _)
      (Entails.trans (sepConj_mono hs32 Entails.rfl) (by sep_perm)))
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 176#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 160#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 168#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (ab 0 + 184#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w16_int16]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w8 _ _ _ _ _ _ (ab 0 + 186#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w8_int8]; v4_skip_pure
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  have hcond : (tag.truncate 32 &&& 0xff#32).ule 1#32 = true := by
    rw [htag]; cases d.inclusive <;> decide
  refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
  have hdec_own : ptsTo (ab 0 + 160#64) .full (Arm64.leBytes64 mant) ∗
      ptsTo (ab 0 + 168#64) .full (Arm64.leBytes64 1#64) ∗
      ptsTo (ab 0 + 176#64) .full (Arm64.leBytes64 plus) ∗
      ptsTo (ab 0 + 184#64) .full (Arm64.leBytes16 (exp.truncate 16)) ∗
      ptsTo (ab 0 + 186#64) .full [tag.truncate 8] ⊢
      FltDecodedOwn (ab 0 + 160#64) .full d := by
    unfold FltDecodedOwn fltDecodedBytes
    rw [hmant, hminus, hplus, hexp, show tag.truncate 8 = if d.inclusive then 1#8 else 0#8 by rw [htag]; cases d.inclusive <;> decide]
    have h1 := AtomSep.ptsTo_append (addr := ab 0 + 160#64) (dq := .full)
      (bs1 := Arm64.leBytes64 (BitVec.ofNat 64 d.mant)) (bs2 := Arm64.leBytes64 1#64) (by simp)
    have h2 := AtomSep.ptsTo_append (addr := ab 0 + 160#64) (dq := .full)
      (bs1 := Arm64.leBytes64 (BitVec.ofNat 64 d.mant) ++ Arm64.leBytes64 1#64)
      (bs2 := Arm64.leBytes64 (BitVec.ofNat 64 d.plus)) (by simp)
    have h3 := AtomSep.ptsTo_append (addr := ab 0 + 160#64) (dq := .full)
      (bs1 := Arm64.leBytes64 (BitVec.ofNat 64 d.mant) ++ Arm64.leBytes64 1#64 ++ Arm64.leBytes64 (BitVec.ofNat 64 d.plus))
      (bs2 := Arm64.leBytes16 (BitVec.ofInt 16 d.exp)) (by simp)
    have h4 := AtomSep.ptsTo_append (addr := ab 0 + 160#64) (dq := .full)
      (bs1 := Arm64.leBytes64 (BitVec.ofNat 64 d.mant) ++ Arm64.leBytes64 1#64 ++
              Arm64.leBytes64 (BitVec.ofNat 64 d.plus) ++ Arm64.leBytes16 (BitVec.ofInt 16 d.exp))
      (bs2 := [if d.inclusive then 1#8 else 0#8]) (by simp)
    simp only [List.length_append, flt_length_leBytes64, flt_length_leBytes16, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    have hmerge : ptsTo (ab 0 + 160#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 d.mant)) ∗
        ptsTo (ab 0 + 168#64) .full (Arm64.leBytes64 1#64) ∗
        ptsTo (ab 0 + 176#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 d.plus)) ∗
        ptsTo (ab 0 + 184#64) .full (Arm64.leBytes16 (BitVec.ofInt 16 d.exp)) ∗
        ptsTo (ab 0 + 186#64) .full [if d.inclusive then 1#8 else 0#8] ⊢
        ptsTo (ab 0 + 160#64) .full
          (Arm64.leBytes64 (BitVec.ofNat 64 d.mant) ++ Arm64.leBytes64 (BitVec.ofNat 64 1) ++
           Arm64.leBytes64 (BitVec.ofNat 64 d.plus) ++ Arm64.leBytes16 (BitVec.ofInt 16 d.exp) ++
           [if d.inclusive then 1#8 else 0#8]) := by
      rw [show (BitVec.ofNat 64 1 : BitVec 64) = 1#64 from rfl, h4, h3, h2, h1]; sep_perm
    exact pure_sepConj_intro_left (flt_ab_off_bnd hab_bnd 160 27 (by omega)) hmerge
  refine wpBlockTerm_conseq ?_
    (flt_v4_blk14_wp w hab_bnd hsym4 hminus_bnd hdec rfl hlim hgrisu_call hdragon_call hdig_call hpad_call)
  refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 160#64) .full (Arm64.leBytes64 mant) ∗
           ptsTo (ab 0 + 168#64) .full (Arm64.leBytes64 1#64) ∗
           ptsTo (ab 0 + 176#64) .full (Arm64.leBytes64 plus) ∗
           ptsTo (ab 0 + 184#64) .full (Arm64.leBytes16 (exp.truncate 16)) ∗
           ptsTo (ab 0 + 186#64) .full [tag.truncate 8]) ∗
          ptsTo (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8] ∗
          ptsTo (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8] ∗
          ptsTo (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8] ∗
          (ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗ ptsToUninit (ab 0 + 32#64) 96 ∗
           ptsToUninit (ab 0 + 128#64) 32 ∗ ptsToUninit (ab 0 + 187#64) 5 ∗
           ptsTo (pl.atomAddr fltMinusAtom.id) .discarded [0x2D#8] ∗
           UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)) ?_
  exact Entails.trans
    (sepConj_mono hdec_own (sepConj_mono discarded_to_emp (sepConj_mono discarded_to_emp (sepConj_mono discarded_to_emp Entails.rfl))))
    (by sep_perm)

private theorem flt_v4_blk9_special_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx) {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {fmtPtr bufPtr bits tag mant exp plus : BitVec 64}
    {curBs : List (BitVec 8)}
    (hab_bnd : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (hsym4 : envCtx.symAddr 4 = pl.atomAddr fltMinusAtom.id)
    (hsym6 : envCtx.symAddr 6 = pl.atomAddr fltNanAtom.id)
    (hsym7 : envCtx.symAddr 7 = pl.atomAddr fltInfAtom.id)
    (hsym8 : envCtx.symAddr 8 = pl.atomAddr fltZeroAtom.id)
    (hminus_bnd : (pl.atomAddr fltMinusAtom.id).toNat + 1 ≤ 2 ^ 64)
    (hnan_bnd : (pl.atomAddr fltNanAtom.id).toNat + 3 ≤ 2 ^ 64)
    (hinf_bnd : (pl.atomAddr fltInfAtom.id).toNat + 3 ≤ 2 ^ 64)
    (hzero_bnd : (pl.atomAddr fltZeroAtom.id).toNat + 1 ≤ 2 ^ 64)
    (hkind : (tag = 2#64 ∧ decodeF64 bits = (bits.msb, .nan)) ∨
             (tag = 3#64 ∧ decodeF64 bits = (bits.msb, .infinite)) ∨
             (tag = 4#64 ∧ decodeF64 bits = (bits.msb, .zero)))
    (hlim : curBs.length + (pureF64Display bits).length ≤ w.limit)
    (hpad_nan : decodeF64 bits = (bits.msb, .nan) →
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) 1#64 .discarded [] (ab 0 + 32#64)
          [.copy (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8]] curBs))
    (hpad_inf : decodeF64 bits = (bits.msb, .infinite) →
      let signPtr := if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64
      let signBs := if bits.msb then [0x2D#8] else []
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64)
          [.copy (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8]] curBs))
    (hpad_zero : decodeF64 bits = (bits.msb, .zero) →
      let signPtr := if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64
      let signBs := if bits.msb then [0x2D#8] else []
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64)
          [.copy (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8]] curBs)) :
    let wpPost : List Val → SepProp := fun rets =>
      |==> (allocaRes floatToDecShortest_l2.allocas ab ∗
        (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ pureF64Display bits)))
    (ptsToUninit (ab 0) 15 ∗
     ptsToUninit (ab 0 + 15#64) 17 ∗
     ptsToUninit (ab 0 + 32#64) 96 ∗
     ptsToUninit (ab 0 + 128#64) 32 ∗
     ptsToUninit (ab 0 + 160#64) 32 ∗
     ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
     ptsTo (pl.atomAddr fltNanAtom.id) .discarded ([0x4E#8, 0x61#8, 0x4E#8]) ∗
     ptsTo (pl.atomAddr fltInfAtom.id) .discarded ([0x69#8, 0x6E#8, 0x66#8]) ∗
     ptsTo (pl.atomAddr fltZeroAtom.id) .discarded ([0x30#8]) ∗
     UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
     w.state bufPtr curBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg floatToDecShortest_l2 ab wpPost wpPost (fun out _ => onExit out) 9
        [.int .w64 fmtPtr, .int .w64 0#64, .int .w64 bits, .int .w64 tag,
         .int .w64 mant, .int .w64 exp, .int .w64 plus, .int .w64 0#64,
         .int .w64 (ab 0 + 128#64), .int .w64 (ab 0 + 192#64)] := by
  intro wpPost
  have hs32 : ptsToUninit (ab 0 + 160#64) 32 ⊢
      ptsToUninit (ab 0 + 160#64) 8 ∗ ptsToUninit (ab 0 + 168#64) 8 ∗
      ptsToUninit (ab 0 + 176#64) 8 ∗ ptsToUninit (ab 0 + 184#64) 2 ∗
      ptsToUninit (ab 0 + 186#64) 1 ∗ ptsToUninit (ab 0 + 187#64) 5 := by
    have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 160#64) (m := 8) (n := 24) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 168#64) (m := 8) (n := 16) (by decide)
    have h3 := AtomSep.ptsToUninit_add (addr := ab 0 + 176#64) (m := 8) (n := 8) (by decide)
    have h4 := AtomSep.ptsToUninit_add (addr := ab 0 + 184#64) (m := 2) (n := 6) (by decide)
    have h5 := AtomSep.ptsToUninit_add (addr := ab 0 + 186#64) (m := 1) (n := 5) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; sep_perm
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 9 _ _ rfl _ ?_
  v4_skip_pure
  refine wpOps_conseq
    (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 160#64) 32 ∗ _)
      (Entails.trans (sepConj_mono hs32 Entails.rfl) (by sep_perm)))
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 176#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 160#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (ab 0 + 168#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w64_int64]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w16 _ _ _ _ _ _ (ab 0 + 184#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w16_int16]; v4_skip_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w8 _ _ _ _ _ _ (ab 0 + 186#64)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, val_as64_int]; rw [BitVec.add_assoc]; rfl) ?_)
  v4_eval_simp; rw [encodeLE_w8_int8]; v4_skip_pure
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  have hcond : (tag.truncate 32 &&& 0xff#32).ule 1#32 = false := by
    rcases hkind with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
  have hdecRest : ptsTo (ab 0 + 160#64) .full (Arm64.leBytes64 mant) ∗
      ptsTo (ab 0 + 168#64) .full (Arm64.leBytes64 1#64) ∗
      ptsTo (ab 0 + 176#64) .full (Arm64.leBytes64 plus) ∗
      ptsTo (ab 0 + 184#64) .full (Arm64.leBytes16 (exp.truncate 16)) ∗
      ptsTo (ab 0 + 186#64) .full [tag.truncate 8] ∗
      ptsToUninit (ab 0 + 187#64) 5 ⊢
      |==> ptsToUninit (ab 0 + 160#64) 32 := by
    refine Entails.trans (flt_bupd_sepConj2 (flt_reclaim_full (n := 8) rfl)
      (flt_bupd_sepConj2 (flt_reclaim_full (n := 8) rfl)
        (flt_bupd_sepConj2 (flt_reclaim_full (n := 8) rfl)
          (flt_bupd_sepConj2 (flt_reclaim_full (n := 2) rfl)
            (flt_bupd_sepConj2 (flt_reclaim_full (n := 1) rfl) (bupd_intro _)))))) (bupd_mono ?_)
    have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 160#64) (m := 8) (n := 24) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 168#64) (m := 8) (n := 16) (by decide)
    have h3 := AtomSep.ptsToUninit_add (addr := ab 0 + 176#64) (m := 8) (n := 8) (by decide)
    have h4 := AtomSep.ptsToUninit_add (addr := ab 0 + 184#64) (m := 2) (n := 6) (by decide)
    have h5 := AtomSep.ptsToUninit_add (addr := ab 0 + 186#64) (m := 1) (n := 5) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; sep_perm
  refine wpBlockTerm_conseq (by sep_perm)
    (flt_v4_special_wp w hab_bnd hsym4 hsym6 hsym7 hsym8 hminus_bnd hnan_bnd hinf_bnd hzero_bnd
      hdecRest hkind hlim hpad_nan hpad_inf hpad_zero)

public theorem floatToDecShortest_v4_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {Ctx : SepProp}
    (w : FmtBufWriter onExit Ctx) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (fmtPtr bufPtr bits : BitVec 64) (v0 : BitVec 128) (curBs : List (BitVec 8))
    (hv0 : v0.truncate 64 = bits)
    (hsym4 : envCtx.symAddr 4 = pl.atomAddr fltMinusAtom.id)
    (hsym6 : envCtx.symAddr 6 = pl.atomAddr fltNanAtom.id)
    (hsym7 : envCtx.symAddr 7 = pl.atomAddr fltInfAtom.id)
    (hsym8 : envCtx.symAddr 8 = pl.atomAddr fltZeroAtom.id)
    (hminus_bnd : (pl.atomAddr fltMinusAtom.id).toNat + 1 ≤ 2 ^ 64)
    (hnan_bnd : (pl.atomAddr fltNanAtom.id).toNat + 3 ≤ 2 ^ 64)
    (hinf_bnd : (pl.atomAddr fltInfAtom.id).toNat + 3 ≤ 2 ^ 64)
    (hzero_bnd : (pl.atomAddr fltZeroAtom.id).toNat + 1 ≤ 2 ^ 64)
    (hlim : curBs.length + (pureF64Display bits).length ≤ w.limit)
    (hgrisu_call : ∀ d, decodeF64 bits = (bits.msb, .finite d) →
      envCtx.calls 0 53 (grisuUninitV4Spec (ab 0 + 32#64) (ab 0 + 160#64) (ab 0 + 15#64) d))
    (hdragon_call : ∀ d, decodeF64 bits = (bits.msb, .finite d) →
      envCtx.calls 1 53 (dragonShortestV4Spec (ab 0 + 128#64) (ab 0 + 160#64) (ab 0 + 15#64) d))
    (hdig_call : ∀ d gBs ds exp', decodeF64 bits = (bits.msb, .finite d) →
      (grisuShortest d = some (ds, exp') ∨ (grisuShortest d = none ∧ dragonShortest d = (ds, exp'))) →
      envCtx.calls 2 32 (digitsToDecStrReclaimV4Spec pl (ab 0 + 15#64) (ab 0 + 32#64) gBs ds exp'))
    (hpad_fin : ∀ d ds exp', decodeF64 bits = (bits.msb, .finite d) →
      (grisuShortest d = some (ds, exp') ∨ (grisuShortest d = none ∧ dragonShortest d = (ds, exp'))) →
      let signPtr := if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64
      let signBs := if bits.msb then [0x2D#8] else []
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64)
          (digitsToDecStrParts (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) (ab 0 + 15#64) ds exp') curBs))
    (hpad_nan : decodeF64 bits = (bits.msb, .nan) →
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) 1#64 .discarded [] (ab 0 + 32#64)
          [.copy (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8]] curBs))
    (hpad_inf : decodeF64 bits = (bits.msb, .infinite) →
      let signPtr := if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64
      let signBs := if bits.msb then [0x2D#8] else []
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64)
          [.copy (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8]] curBs))
    (hpad_zero : decodeF64 bits = (bits.msb, .zero) →
      let signPtr := if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64
      let signBs := if bits.msb then [0x2D#8] else []
      envCtx.calls 3 11
        (padFormattedPartsV4Spec w fmtPtr bufPtr (ab 0 + 128#64) signPtr .discarded signBs (ab 0 + 32#64)
          [.copy (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8]] curBs)) :
    let wpPost : List Val → SepProp := fun rets =>
      |==> (allocaRes floatToDecShortest_l2.allocas ab ∗
        (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
          UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ pureF64Display bits)))
    (allocaRes floatToDecShortest_l2.allocas ab ∗
     ptsTo (pl.atomAddr fltMinusAtom.id) .discarded ([0x2D#8]) ∗
     ptsTo (pl.atomAddr fltNanAtom.id) .discarded ([0x4E#8, 0x61#8, 0x4E#8]) ∗
     ptsTo (pl.atomAddr fltInfAtom.id) .discarded ([0x69#8, 0x6E#8, 0x66#8]) ∗
     ptsTo (pl.atomAddr fltZeroAtom.id) .discarded ([0x30#8]) ∗
     UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
     w.state bufPtr curBs) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg floatToDecShortest_l2 ab wpPost wpPost (fun out _ => onExit out) 0
        [.int .w64 fmtPtr, .int .w64 0#64, .int .w64 0#64, .v128 v0] := by
  intro wpPost
  dsimp only [floatToDecShortest_l2]
  rw [allocaRes_singleton]
  refine Entails.trans (by sep_perm : (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 192 ∗ emp) ∗ _ ⊢
      ⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 192 ∗ _)) ?_
  refine pure_sepConj_elim_left fun hab_bnd => ?_
  have hs192 : ptsToUninit (ab 0) 192 ⊢
      ptsToUninit (ab 0) 15 ∗ ptsToUninit (ab 0 + 15#64) 17 ∗
      ptsToUninit (ab 0 + 32#64) 96 ∗ ptsToUninit (ab 0 + 128#64) 32 ∗
      ptsToUninit (ab 0 + 160#64) 32 := by
    have h1 := AtomSep.ptsToUninit_add (addr := ab 0) (m := 15) (n := 177) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 15#64) (m := 17) (n := 160) (by decide)
    have h3 := AtomSep.ptsToUninit_add (addr := ab 0 + 32#64) (m := 96) (n := 64) (by decide)
    have h4 := AtomSep.ptsToUninit_add (addr := ab 0 + 128#64) (m := 32) (n := 32) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]; sep_perm
  refine wpBlockTerm_conseq (sepConj_mono hs192 Entails.rfl) ?_
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
  v4_skip_pure
  refine ProofLib.Arm64.V4.Bridges.wpOps_cons_fmovXFromD_erased (v := 1) (vn := v0) rfl ?_
  rw [hv0]
  v4_skip_pure
  refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
  have hfp192 : BitVec.ofInt 64 192 = 192#64 := rfl
  have hfp_sub : ab 0 + 192#64 - 0x40#64 = ab 0 + 128#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have h52 : (0x34#64 : BitVec 64).toNat % 64 = 52 := by decide
  have h1s : (1#64 : BitVec 64).toNat % 64 = 1 := by decide
  simp only [Val.asBool, hfp192, hfp_sub, h52, h1s]
  have hdec_unfold : decodeF64 bits =
      let expField := ((bits >>> 52) &&& 0x7ff#64).toNat
      let frac := (bits &&& 0x000f_ffff_ffff_ffff#64).toNat
      if expField == 0x7ff then
        if frac == 0 then (bits.msb, .infinite) else (bits.msb, .nan)
      else if expField == 0 then
        if frac == 0 then (bits.msb, .zero)
        else (bits.msb, .finite { mant := frac * 2, minus := 1, plus := 1, exp := -1075, inclusive := true })
      else
        let mant0 := 2 ^ 52 + frac
        let exp0 : Int := (expField : Int) - 1075
        let even := mant0 % 2 == 0
        if frac == 0 then (bits.msb, .finite { mant := mant0 * 4, minus := 1, plus := 2, exp := exp0 - 2, inclusive := even })
        else (bits.msb, .finite { mant := mant0 * 2, minus := 1, plus := 1, exp := exp0 - 1, inclusive := even }) := rfl
  -- Case split on IEEE-754 exponent & fraction fields matching blk 0..8
  by_cases hexp7ff : (bits &&& 0x7ff0000000000000#64) = 0x7ff0000000000000#64
  · have hexp_eq : (((bits >>> 52) &&& 0x7ff#64).toNat == 0x7ff) = true := by
      rw [← flt_expMask_eq_7ff, hexp7ff]; decide
    have hexp32_ne0 : ((bits >>> 52).truncate 32 &&& 0x7ff#32) ≠ 0#32 := by
      intro h; have h1 := congrArg BitVec.toNat h; rw [flt_expField_eq] at h1
      have h2 := beq_iff_eq.mp hexp_eq; rw [h2] at h1; simp at h1
    by_cases hfrac0 : (bits &&& 0xfffffffffffff#64) = 0#64
    · -- Inf: cat32 = 1 -> blk 4 -> blk 5 -> blk 7 -> blk 9 (tag = 3)
      have hfrac_eq : ((bits &&& 0x000f_ffff_ffff_ffff#64).toNat == 0) = true := by
        rw [← flt_frac_eq_zero, hfrac0]; decide
      have hdec_inf : decodeF64 bits = (bits.msb, .infinite) := by
        rw [hdec_unfold]; simp only [hexp_eq, hfrac_eq, ↓reduceIte]
      simp only [hexp7ff, hfrac0, beq_self_eq_true, bne_self_eq_false,
        beq_false_of_ne hexp32_ne0, Bool.false_eq_true, ↓reduceIte, Val.ty, Val.asInt, ↓reduceDIte]
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 4 _ _ rfl _ ?_
      v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 5 _ _ rfl _ ?_
      v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 7 _ _ rfl _ ?_
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
      refine wpBlockTerm_conseq (by sep_perm)
        (flt_v4_blk9_special_wp w hab_bnd hsym4 hsym6 hsym7 hsym8 hminus_bnd hnan_bnd hinf_bnd hzero_bnd
          (Or.inr (Or.inl ⟨rfl, hdec_inf⟩)) hlim hpad_nan hpad_inf hpad_zero)
    · -- NaN: cat32 = 0 -> blk 4 -> blk 7 -> blk 9 (tag = 2)
      have hfrac_ne : ((bits &&& 0x000f_ffff_ffff_ffff#64).toNat == 0) = false := by
        rw [← flt_frac_eq_zero]; exact beq_false_of_ne hfrac0
      have hdec_nan : decodeF64 bits = (bits.msb, .nan) := by
        rw [hdec_unfold]; simp only [hexp_eq, hfrac_ne, Bool.false_eq_true, ↓reduceIte]
      have hfrac_bne : ((bits &&& 0xfffffffffffff#64) != 0#64) = true := by
        simp [bne, beq_false_of_ne hfrac0]
      simp only [hexp7ff, hfrac_bne, beq_self_eq_true, beq_false_of_ne hexp32_ne0,
        Bool.false_eq_true, ↓reduceIte, Val.ty, Val.asInt, ↓reduceDIte]
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 4 _ _ rfl _ ?_
      v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 7 _ _ rfl _ ?_
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
      refine wpBlockTerm_conseq (by sep_perm)
        (flt_v4_blk9_special_wp w hab_bnd hsym4 hsym6 hsym7 hsym8 hminus_bnd hnan_bnd hinf_bnd hzero_bnd
          (Or.inl ⟨rfl, hdec_nan⟩) hlim hpad_nan hpad_inf hpad_zero)
  · have hexp_ne7ff : (((bits >>> 52) &&& 0x7ff#64).toNat == 0x7ff) = false := by
      rw [← flt_expMask_eq_7ff]; exact beq_false_of_ne hexp7ff
    by_cases hexp0 : (bits &&& 0x7ff0000000000000#64) = 0#64
    · have hexp_eq0 : (((bits >>> 52) &&& 0x7ff#64).toNat == 0) = true := by
        rw [← flt_expMask_eq_zero, hexp0]; decide
      have hexp32_0 : ((bits >>> 52).truncate 32 &&& 0x7ff#32) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [flt_expField_eq]
        have := beq_iff_eq.mp hexp_eq0
        simpa using this
      by_cases hfrac0 : (bits &&& 0xfffffffffffff#64) = 0#64
      · -- Zero: cat32 = 2 -> blk 1 -> blk 6 -> blk 7 -> blk 9 (tag = 4)
        have hfrac_eq : ((bits &&& 0x000f_ffff_ffff_ffff#64).toNat == 0) = true := by
          rw [← flt_frac_eq_zero, hfrac0]; decide
        have hdec_zero : decodeF64 bits = (bits.msb, .zero) := by
          rw [hdec_unfold]; simp only [hexp_ne7ff, hexp_eq0, hfrac_eq, Bool.false_eq_true, ↓reduceIte]
        have h0_ne7ff : ((0#64 : BitVec 64) == 0x7ff0000000000000#64) = false := by decide
        simp only [hexp0, hfrac0, hexp32_0, h0_ne7ff, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, Val.ty, Val.asInt, ↓reduceDIte]
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
        v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 6 _ _ rfl _ ?_
        v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 7 _ _ rfl _ ?_
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        refine wpBlockTerm_conseq (by sep_perm)
          (flt_v4_blk9_special_wp w hab_bnd hsym4 hsym6 hsym7 hsym8 hminus_bnd hnan_bnd hinf_bnd hzero_bnd
            (Or.inr (Or.inr ⟨rfl, hdec_zero⟩)) hlim hpad_nan hpad_inf hpad_zero)
      · -- Subnormal: cat32 = 3 -> blk 1 -> blk 2 -> blk 3 -> blk 9
        have hfrac_ne : ((bits &&& 0x000f_ffff_ffff_ffff#64).toNat == 0) = false := by
          rw [← flt_frac_eq_zero]; exact beq_false_of_ne hfrac0
        let d : Decoded := { mant := (bits &&& 0x000f_ffff_ffff_ffff#64).toNat * 2, minus := 1, plus := 1, exp := -1075, inclusive := true }
        have hdec_sub : decodeF64 bits = (bits.msb, .finite d) := by
          rw [hdec_unfold]; simp only [hexp_ne7ff, hexp_eq0, hfrac_ne, Bool.false_eq_true, ↓reduceIte, d]
        have h0_ne7ff : ((0#64 : BitVec 64) == 0x7ff0000000000000#64) = false := by decide
        simp only [hexp0, beq_false_of_ne hfrac0, hexp32_0, h0_ne7ff, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, Val.ty, Val.asInt, ↓reduceDIte]
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
        v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
        v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 3 _ _ rfl _ ?_
        v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
        have hmant_val : (bits &&& 0xfffffffffffff#64) <<< 1 = BitVec.ofNat 64 d.mant := by
          apply BitVec.eq_of_toNat_eq
          simp only [d, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          rw [Nat.shiftLeft_eq]
        have htag_val : ((((bits &&& 0xfffffffffffff#64) <<< 1 &&& 1#64).truncate 32) ^^^ 1#32).zeroExtend 64 =
            if d.inclusive then 1#64 else 0#64 := by
          dsimp only [d]; rw [flt_subnorm_shl1_even]; rfl
        have hexp_val : (((((0#32 : BitVec 32).zeroExtend 64).truncate 32 - 0x433#32).zeroExtend 64)).truncate 16 =
            BitVec.ofInt 16 d.exp := by
          dsimp only [d]; decide
        refine wpBlockTerm_conseq (by sep_perm)
          (flt_v4_blk9_finite_wp w hab_bnd hsym4 hminus_bnd hdec_sub hmant_val rfl rfl hexp_val htag_val hlim
            (hgrisu_call d hdec_sub) (hdragon_call d hdec_sub)
            (fun gBs ds e h => hdig_call d gBs ds e hdec_sub h)
            (fun ds e h => hpad_fin d ds e hdec_sub h))
    · -- Normal: cat32 = 4 -> blk 1 -> blk 2 -> blk 8 -> blk 9
      have hexp_ne0 : (((bits >>> 52) &&& 0x7ff#64).toNat == 0) = false := by
        rw [← flt_expMask_eq_zero]; exact beq_false_of_ne hexp0
      have hexp32_ne0 : ((bits >>> 52).truncate 32 &&& 0x7ff#32) ≠ 0#32 := by
        intro h
        have h1 := congrArg BitVec.toNat h
        rw [flt_expField_eq] at h1
        have h2 : (((bits >>> 52) &&& 0x7ff#64).toNat == 0) = true := beq_iff_eq.mpr (by simpa using h1)
        rw [h2] at hexp_ne0; exact Bool.noConfusion hexp_ne0
      simp only [beq_false_of_ne hexp7ff, beq_false_of_ne hexp0, beq_false_of_ne hexp32_ne0,
        Bool.false_eq_true, ↓reduceIte, Val.ty, Val.asInt, ↓reduceDIte]
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
      v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
      v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; decide) rfl ?_; v4_norm_args
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 8 _ _ rfl _ ?_
      v4_skip_pure; refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
      let normMant : BitVec 64 := (bits &&& 0xfffffffffffff#64) ||| 0x10000000000000#64
      have hnormMant_nat : normMant.toNat = 2 ^ 52 + (bits &&& 0x000f_ffff_ffff_ffff#64).toNat := by
        dsimp only [normMant]
        rw [flt_norm_mant_or_eq_add, BitVec.toNat_add]
        have hlt : (bits &&& 0xfffffffffffff#64).toNat < 2 ^ 52 := by
          rw [BitVec.toNat_and]
          have : (0xfffffffffffff#64 : BitVec 64).toNat = 2 ^ 52 - 1 := by decide
          rw [this]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have h252 : (0x10000000000000#64 : BitVec 64).toNat = 2 ^ 52 := by decide
        rw [h252, Nat.mod_eq_of_lt (by omega)]; omega
      have heven_val : (((normMant &&& 1#64).truncate 32) ^^^ 1#32).zeroExtend 64 =
          if (2 ^ 52 + (bits &&& 0x000f_ffff_ffff_ffff#64).toNat) % 2 == 0 then 1#64 else 0#64 := by
        rw [← hnormMant_nat]
        have hmod : (normMant &&& 1#64).toNat = normMant.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 by decide, Nat.and_one_is_mod]
        by_cases hm : normMant &&& 1#64 = 0#64
        · rw [hm]; have : normMant.toNat % 2 = 0 := by rw [← hmod, hm]; rfl
          simp [this]
        · have h1' := flt_and1_eq_one_of_ne_zero normMant hm
          rw [h1']; have : normMant.toNat % 2 = 1 := by rw [← hmod, h1']; rfl
          simp [this]
      have hexp32_nat : ((bits >>> 52).truncate 32 &&& 0x7ff#32) =
          BitVec.ofNat 32 ((bits >>> 52) &&& 0x7ff#64).toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [flt_expField_eq, BitVec.toNat_ofNat]
        have hlt : ((bits >>> 52) &&& 0x7ff#64).toNat < 2 ^ 32 := by
          rw [BitVec.toNat_and]
          exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        rw [Nat.mod_eq_of_lt hlt]
      by_cases hfrac0 : (bits &&& 0xfffffffffffff#64) = 0#64
      · -- Normal, frac == 0 (power of 2)
        have hfrac_eq : ((bits &&& 0x000f_ffff_ffff_ffff#64).toNat == 0) = true := by
          rw [← flt_frac_eq_zero, hfrac0]; decide
        let expField := ((bits >>> 52) &&& 0x7ff#64).toNat
        let mant0 := 2 ^ 52 + (bits &&& 0x000f_ffff_ffff_ffff#64).toNat
        let d : Decoded := { mant := mant0 * 4, minus := 1, plus := 2, exp := ((expField : Int) - 1075) - 2, inclusive := (mant0 % 2 == 0) }
        have hdec_n0 : decodeF64 bits = (bits.msb, .finite d) := by
          rw [hdec_unfold]; simp only [hexp_ne7ff, hexp_ne0, hfrac_eq, Bool.false_eq_true, ↓reduceIte, d, mant0, expField]
        have hnm : (bits &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = 0x10000000000000#64 := by rw [hfrac0]; decide
        simp only [Val.asBool, hnm, beq_self_eq_true, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, Val.ty, Val.asInt, ↓reduceDIte]
        have hmant_val : (0x40000000000000#64 : BitVec 64) = BitVec.ofNat 64 d.mant := by
          have hfn : (bits &&& 0x000f_ffff_ffff_ffff#64).toNat = 0 := by rw [hfrac0]; rfl
          dsimp only [d, mant0]; rw [hfn]
        have heven_n0 : (((0x10000000000000#64 &&& 1#64).truncate 32) ^^^ 1#32).zeroExtend 64 =
            if d.inclusive then 1#64 else 0#64 := by
          rw [← hnm]; exact heven_val
        have hexp_val : (((0xfffffbcb#32 + (((bits >>> 52).truncate 32 &&& 0x7ff#32).zeroExtend 64).truncate 32).zeroExtend 64).truncate 16) =
            BitVec.ofInt 16 d.exp := by
          rw [hexp32_nat, show ((BitVec.ofNat 32 expField).zeroExtend 64).truncate 32 = BitVec.ofNat 32 expField by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]]
          rw [flt_exp32_add_trunc16]
          have he_lt : expField < 2048 := by
            dsimp only [expField]; rw [BitVec.toNat_and]
            exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
          have h1 : (0xfffffbcb#32 : BitVec 32).truncate 16 = BitVec.ofInt 16 (-1077) := by decide
          rw [h1]
          dsimp only [d]
          have hof : BitVec.ofNat 16 expField = BitVec.ofInt 16 (expField : Int) := rfl
          rw [hof, ← BitVec.ofInt_add]
          exact congrArg (BitVec.ofInt 16) (by omega)
        refine wpBlockTerm_conseq (by sep_perm)
          (flt_v4_blk9_finite_wp w hab_bnd hsym4 hminus_bnd hdec_n0 hmant_val rfl rfl hexp_val heven_n0 hlim
            (hgrisu_call d hdec_n0) (hdragon_call d hdec_n0)
            (fun gBs ds e h => hdig_call d gBs ds e hdec_n0 h)
            (fun ds e h => hpad_fin d ds e hdec_n0 h))
      · -- Normal, frac != 0
        have hfrac_ne : ((bits &&& 0x000f_ffff_ffff_ffff#64).toNat == 0) = false := by
          rw [← flt_frac_eq_zero]; exact beq_false_of_ne hfrac0
        let expField := ((bits >>> 52) &&& 0x7ff#64).toNat
        let mant0 := 2 ^ 52 + (bits &&& 0x000f_ffff_ffff_ffff#64).toNat
        let d : Decoded := { mant := mant0 * 2, minus := 1, plus := 1, exp := ((expField : Int) - 1075) - 1, inclusive := (mant0 % 2 == 0) }
        have hdec_n1 : decodeF64 bits = (bits.msb, .finite d) := by
          rw [hdec_unfold]; simp only [hexp_ne7ff, hexp_ne0, hfrac_ne, Bool.false_eq_true, ↓reduceIte, d, mant0, expField]
        have hnm_ne : ((bits &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) ≠ 0x10000000000000#64 :=
          fun heq => hfrac0 (flt_mant_eq_pow2_imp_frac0 bits heq)
        have hnm_bne : (((bits &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) != 0x10000000000000#64) = true := by
          simp [bne, beq_false_of_ne hnm_ne]
        simp only [Val.asBool, beq_false_of_ne hnm_ne, hnm_bne, h1s,
          Bool.false_eq_true, ↓reduceIte, Val.ty, Val.asInt, ↓reduceDIte]
        have hmant_val : (((bits &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<< 1) =
            BitVec.ofNat 64 d.mant := by
          apply BitVec.eq_of_toNat_eq
          simp only [d, mant0, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
          rw [Nat.shiftLeft_eq, hnormMant_nat]
        have hexp_val : (((0xfffffbcc#32 + (((bits >>> 52).truncate 32 &&& 0x7ff#32).zeroExtend 64).truncate 32).zeroExtend 64).truncate 16) =
            BitVec.ofInt 16 d.exp := by
          rw [hexp32_nat, show ((BitVec.ofNat 32 expField).zeroExtend 64).truncate 32 = BitVec.ofNat 32 expField by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]]
          rw [flt_exp32_add_trunc16]
          have he_lt : expField < 2048 := by
            dsimp only [expField]; rw [BitVec.toNat_and]
            exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
          have h1 : (0xfffffbcc#32 : BitVec 32).truncate 16 = BitVec.ofInt 16 (-1076) := by decide
          rw [h1]
          dsimp only [d]
          have hof : BitVec.ofNat 16 expField = BitVec.ofInt 16 (expField : Int) := rfl
          rw [hof, ← BitVec.ofInt_add]
          exact congrArg (BitVec.ofInt 16) (by omega)
        refine wpBlockTerm_conseq (by sep_perm)
          (flt_v4_blk9_finite_wp w hab_bnd hsym4 hminus_bnd hdec_n1 hmant_val rfl rfl hexp_val heven_val hlim
            (hgrisu_call d hdec_n1) (hdragon_call d hdec_n1)
            (fun gBs ds e h => hdig_call d gBs ds e hdec_n1 h)
            (fun ds e h => hpad_fin d ds e hdec_n1 h))

end VerifiedLibraries.RustStd.FloatV4
