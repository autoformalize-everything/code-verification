/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import GeneratedLean.VDec.MontMulScalarDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `MontgomeryPoint::{mul, mul_clamped}` (`MontgomeryLadder`)

Proves `0-sorry` `AbiCallOk` contracts for the RFC 7748 255-bit constant-time Kummer-line
Montgomery ladder (`<&MontgomeryPoint as Mul<&Scalar>>::mul` via `MontMulScalarDecomp` and
`MontgomeryPoint::mul_clamped`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryLadder

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 ptsTo_uninit_of_full emp Entails
  ptsTo_append sepConj_mono)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (p25519 fpMul fpInv clampScalarBytes clampScalar leBytesToNat natToLeBytes)
open VDec.IR (CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  CalleeAbiEnv calleeEnvOfList abiCallSpec abiCallSpecSret
  calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_abi_atom calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack irFnOk_abiSret2
)
open GeneratedLean.VDec.MontMulScalarDecomp (
  montMulScalarMachCFG montMulScalarHints montMulScalarIR
  montMulScalar_decompiled montMulScalar_all64
)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom cst16_off880Atom)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 mask51 fe51Bytes fe51PtsTo
  ptsTo_fe51Bytes_eq fe51ToFp Fe51Tight Fe51Wide fe51Zero fe51Zero_tight fe51ToFp_zero fe51One
  fe51One_tight fe51ToFp_one fe51FromBytes fe51FromBytes_tight fe51ToFp_fe51FromBytes
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (decodeU255 montDiffAddAndDoublePure
  montLadderLoopPure x25519LadderPure x25519Pure MontProj51 montProj51Bytes MontProj51Valid
  ptsTo_montProj51Bytes_split montProjectiveAsAffineSym montDiffAddAndDoubleSym montgomeryMulSym
  montgomeryMulCallOffsets montProjectiveAsAffineSpec montDiffAddAndDoubleSpec montgomeryMulSpec
  montgomeryMulSpec_frameX16 montgomeryMulSpec_frameX30 montgomeryMulClampedSpec)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok trunc8_zext64_trunc32)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (scalarBitsLeRevNthSpec scalar_bits_le_rev_nth_atom_ok)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath (dup_2d_const)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (leBytesToNat_cons)

attribute [local simp] montgomeryMulSpec_frameX16 montgomeryMulSpec_frameX30

/-! ## 1. Shared 32-Byte SIMD Helpers, Callee Environment, & Bitvector Lemmas -/

theorem ptsTo_32_split_u128 (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsToU128 ptr dq (Arm64.word128OfBytesLE bs 0) ∗
       ptsToU128 (ptr + 16#64) dq (Arm64.word128OfBytesLE bs 16)) := by
  have hbs : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 := by
    simp only [List.drop_zero]
    rw [List.take_of_length_le (by simp [hlen] : (bs.drop 16).length ≤ 16), List.take_append_drop]
  have happ := ptsTo_append (addr := ptr) (dq := dq)
    (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hlen])
  rw [← hbs, show ((bs.drop 0).take 16).length = 16 by simp [hlen],
      ← AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      ← AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)] at happ
  exact happ

theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) ++
      Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by simp [hlen] : (bs.drop 16).length ≤ 16), List.take_append_drop]

theorem clampScalarBytes_len32 {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    (clampScalarBytes bs).length = 32 := by
  unfold clampScalarBytes; simp [hlen]

private abbrev mulAtom :=
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
private abbrev bbAtom := rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
private abbrev nthAtom :=
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
private abbrev roOneAtom := lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom

private def mulCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl montMulScalarMachCFG.symSigs
    [fun s => s = abiCallSpec 1 1 subtleBlackBoxU8Spec,
     fun s => ∃ dst self dSelf pt, s = abiCallSpecSret 1 0 (montProjectiveAsAffineSpec dst self dSelf pt),
     fun s => ∃ pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1,
       s = abiCallSpec 3 0 (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1),
     fun s => ∃ iterPtr scP dq0 dqBs sIdx eIdx n bs,
       s = abiCallSpec 2 1 (scalarBitsLeRevNthSpec iterPtr scP dq0 dqBs sIdx eIdx n bs),
     fun _ => False, fun _ => False]

private theorem mul_relocs_mem :
    ∀ r ∈ mulAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (r.target = .sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false ∨
       r.target = .sym "_RNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affine" false ∨
       r.target = .sym "_RNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_double" false ∨
       r.target = .atom nthAtom.id 0) →
      r.offset ∈ montgomeryMulCallOffsets := by decide

private theorem ro_symAddr_4 (pl : LinkPlacement) : (mulCallees pl).symAddr 4 = pl.atomAddr roOneAtom.id := by
  simp [mulCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, montMulScalarMachCFG, LinkPlacement.targetBase]; rfl
private theorem ro_symAddr_5 (pl : LinkPlacement) : (mulCallees pl).symAddr 5 = pl.atomAddr cst16_off880Atom.id := by
  simp [mulCallees, calleeEnvOfList, VDec.Lift.symAddrOfSigs, montMulScalarMachCFG, LinkPlacement.targetBase]; rfl
private theorem ro_cst880_bytes : cst16_off880Atom.bytes = Arm64.leBytes128 (256#64 ++ 0#64) := by decide
private theorem ro_lanon0_bytes :
    roOneAtom.bytes = (Arm64.leBytes128 1#128 ++ Arm64.leBytes128 0#128) ++ Arm64.leBytes64 0#64 := by decide
private theorem ab_slot_bnd {base : BitVec 64} (hab : base.toNat + 264 ≤ 2 ^ 64) {off sz : Nat}
    (hle : off + sz ≤ 264 := by decide) : (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
private theorem bupd_ptsTo_uninit (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := h ▸ ptsTo_uninit_of_full p bs
private theorem trunc8_zext64 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by bv_bits

private theorem ptsToU128_pair64_eq (ptr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 64) :
    ptsToU128 ptr dq (hi ++ lo) = (ptsToU64 ptr dq lo ∗ ptsToU64 (ptr + 8#64) dq hi) := by
  rw [AtomSep.ptsToU128_split64 ptr,
      show (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo by bv_bits,
      show (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi by bv_bits]

private theorem ptsTo_pair128_eq_u128 (ptr : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 v0 ++ Arm64.leBytes128 v1) =
      (ptsToU128 ptr dq v0 ∗ ptsToU128 (ptr + 16#64) dq v1) := by
  rw [ptsTo_append (by rw [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length]; decide),
      AtomSep.Pure.leBytes128_length]; rfl

private theorem take16_le128 (a b : BitVec 128) :
    (Arm64.leBytes128 a ++ Arm64.leBytes128 b).take 16 = Arm64.leBytes128 a :=
  List.take_left' (by simp [Arm64.leBytes128, Arm64.leBytes64])
private theorem drop16_le128 (a b : BitVec 128) :
    (Arm64.leBytes128 a ++ Arm64.leBytes128 b).drop 16 = Arm64.leBytes128 b :=
  List.drop_left' (by simp [Arm64.leBytes128, Arm64.leBytes64])

private theorem fe51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) = (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
      ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗ ptsToU64 (ptr + 32#64) dq fe.l4) := by
  rw [ptsTo_fe51Bytes_eq, ptsToU128_pair64_eq, ptsToU128_pair64_eq]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

private theorem montProj51Bytes_ptsToU64_eq (ptr : BitVec 64) (dq : Dfrac) (pt : MontProj51) :
    ptsTo ptr dq (montProj51Bytes pt) =
      (ptsToU64 ptr dq pt.u.l0 ∗ ptsToU64 (ptr + 8#64) dq pt.u.l1 ∗
       ptsToU64 (ptr + 16#64) dq pt.u.l2 ∗ ptsToU64 (ptr + 24#64) dq pt.u.l3 ∗
       ptsToU64 (ptr + 32#64) dq pt.u.l4 ∗ ptsToU64 (ptr + 40#64) dq pt.w.l0 ∗
       ptsToU64 (ptr + 48#64) dq pt.w.l1 ∗ ptsToU64 (ptr + 56#64) dq pt.w.l2 ∗
       ptsToU64 (ptr + 64#64) dq pt.w.l3 ∗ ptsToU64 (ptr + 72#64) dq pt.w.l4) := by
  rw [ptsTo_montProj51Bytes_split, ptsTo_fe51Bytes_eq, ptsTo_fe51Bytes_eq]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

private theorem montProj51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (pt : MontProj51) :
    ptsTo ptr dq (montProj51Bytes pt) =
      (ptsToU128 ptr dq (pt.u.l1 ++ pt.u.l0) ∗ ptsToU128 (ptr + 16#64) dq (pt.u.l3 ++ pt.u.l2) ∗
       ptsToU128 (ptr + 32#64) dq (pt.w.l0 ++ pt.u.l4) ∗ ptsToU128 (ptr + 48#64) dq (pt.w.l2 ++ pt.w.l1) ∗
       ptsToU128 (ptr + 64#64) dq (pt.w.l4 ++ pt.w.l3)) := by
  rw [montProj51Bytes_ptsToU64_eq, ptsToU128_pair64_eq, ptsToU128_pair64_eq,
      ptsToU128_pair64_eq, ptsToU128_pair64_eq, ptsToU128_pair64_eq]
  simp only [BitVec.add_assoc]; sep_perm

private theorem wpOps_load64_slice {callees ab addrIdx rest env P R k}
    {base addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (off : Nat)
    (haddr : (VDec.IR.envGet env addrIdx).as64 = addr) (hoff : addr = base + BitVec.ofNat 64 off)
    (hbound : off + 8 ≤ bs.length) (hwrap : base.toNat + bs.length ≤ 2 ^ 64)
    (hent : P ⊢ ptsTo base dq bs ∗ R)
    (hk : VDec.IR.wpOps callees ab rest (.i64 (Arm64.word64OfBytesLE bs off) :: env) (ptsTo base dq bs ∗ R) k) :
    VDec.IR.wpOps callees ab (.load .X64 false true addrIdx :: rest) env P k := by
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen2 : ((bs.drop off).take 8).length = 8 := by simp; omega
  have hsplit : bs = bs.take off ++ (((bs.drop off).take 8) ++ bs.drop (off + 8)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hpts : ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take 8) ∗
       ptsTo (base + BitVec.ofNat 64 off + 8#64) dq (bs.drop (off + 8))) := by
    conv => lhs; rw [hsplit]
    rw [ptsTo_append (by rw [hlen1, List.length_append, hlen2, List.length_drop]; omega), hlen1,
        ptsTo_append (by rw [hlen2, List.length_drop]; omega), hlen2]
  have hw : Arm64.word64OfBytesLE ((bs.drop off).take 8) 0 = Arm64.word64OfBytesLE bs off := by
    rw [← AtomSep.Pure.leBytes64_word64OfBytesLE hbound, AtomSep.Pure.word64OfBytesLE_leBytes64]
  apply VDec.IR.wpOps_step; dsimp only [VDec.IR.wpOpStep]; rw [haddr, hoff]
  refine ⟨dq, (bs.drop off).take 8,
    ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 off + 8#64) dq (bs.drop (off + 8)) ∗ R,
    hlen2, Entails.trans hent (by rw [hpts]; sep_cancel), ?_⟩
  change VDec.IR.wpOps callees ab rest (.i64 (Arm64.word64OfBytesLE ((bs.drop off).take 8) 0) :: env) _ k
  rw [hw]; exact VDec.IR.wpOps_conseq (by rw [hpts]; sep_cancel) hk

private theorem ptsTo_split_at_idx (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (i : Nat) (hi : i < bs.length) (hbnd : p.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take i) ∗ ptsTo (p + BitVec.ofNat 64 i) dq [bs[i]'hi] ∗
       ptsTo (p + BitVec.ofNat 64 (i + 1)) dq (bs.drop (i + 1))) := by
  have hlen : (bs.take i).length = i := List.length_take_of_le (by omega)
  conv => lhs; rw [show bs = bs.take i ++ ([bs[i]'hi] ++ bs.drop (i + 1)) by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]]
  rw [ptsTo_append (by simp [hlen]; omega), hlen, ptsTo_append (by simp; omega),
      List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bit_of_byte_eq_leBytesToNat {bs : List (BitVec 8)} {k : Nat}
    (hlen : bs.length = 32) (hk : k < 256) :
    ((bs[k / 8]'(by omega)).toNat / 2 ^ (k % 8)) % 2 = (leBytesToNat bs / 2 ^ k) % 2 := by
  have hget : ∀ (l : List (BitVec 8)) (i : Nat) (hi : i < l.length),
      (l[i]'hi).toNat = (leBytesToNat l / 256 ^ i) % 256 := by
    intro l; induction l with
    | nil => intro i hi; contradiction
    | cons b r ih =>
      intro i hi; cases i with
      | zero => rw [List.getElem_cons_zero, leBytesToNat_cons, Nat.pow_zero, Nat.div_one]; have := b.isLt; omega
      | succ j =>
        rw [List.getElem_cons_succ, ih j (Nat.lt_of_succ_lt_succ hi), leBytesToNat_cons,
            Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        have := b.isLt; rw [show (leBytesToNat r * 256 + b.toNat) / 256 = leBytesToNat r by omega]
  rw [hget bs (k / 8) (by omega),
      show (256 : Nat) ^ (k / 8) = 2 ^ (8 * (k / 8)) by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]]
  have hmod : ∀ (m r : Nat), r < 8 → ((m % 256) / 2 ^ r) % 2 = (m / 2 ^ r) % 2 := by
    intro m r hr; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hmod _ (k % 8) (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod k 8]

private theorem shift32_lsr_and1_eq (b : BitVec 8) {r : Nat} (hr : r < 256) :
    BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 b >>> ((BitVec.truncate 32 (BitVec.ofNat 64 r &&& 7#64)).toNat % 32) &&& 1#32) =
      BitVec.ofNat 64 ((b.toNat / 2 ^ (r % 8)) % 2) := by
  have hsh : (BitVec.truncate 32 (BitVec.ofNat 64 r &&& 7#64)).toNat % 32 = r % 8 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    change ((r % 2 ^ 64 &&& 7) % 4294967296) % 32 = r % 8
    rw [Nat.mod_eq_of_lt (by omega : r < 2 ^ 64), show (7 : Nat) = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [hsh]; apply BitVec.eq_of_toNat_eq; have hb := b.isLt
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
      show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem montLadderLoopPure_step_swap (rem k u1Val swap : Nat) (x0 x1 : Nat × Nat)
    (hswap : swap < 2) :
    let curBit := (k / 2 ^ rem) % 2
    let dd := montDiffAddAndDoublePure u1Val (if swap == curBit then x0 else x1) (if swap == curBit then x1 else x0)
    montLadderLoopPure (rem + 1) k u1Val (if swap == 1 then x1 else x0) (if swap == 1 then x0 else x1) =
      montLadderLoopPure rem k u1Val (if curBit == 1 then dd.2 else dd.1) (if curBit == 1 then dd.1 else dd.2) := by
  dsimp only [montLadderLoopPure]
  have hcur : (k / 2 ^ rem) % 2 < 2 := Nat.mod_lt _ (by omega)
  rcases (by omega : swap = 0 ∨ swap = 1) with rfl | rfl <;>
    rcases (by omega : (k / 2 ^ rem) % 2 = 0 ∨ (k / 2 ^ rem) % 2 = 1) with hc | hc <;> simp [hc]

private theorem simd_dup_cond_f : ((!false && (1#4 == 7#4 || 1#4 == 5#4)) = false) := rfl
private theorem simd_dup_cond_t : ((!false && (1#4 == 1#4 || 1#4 == 3#4)) = true) := rfl
private theorem vdec_dup2d (x : BitVec 64) :
    VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 (x.zeroExtend 128) 0#128 = x ++ x := dup_2d_const x
private theorem vdec_bit_0 (vn vd : BitVec 128) : VDec.IR.evalSimdThreeSameVal true true 2#2 3#5 vn 0#128 vd = vd := by
  change vd ^^^ ((vd ^^^ vn) &&& 0#128) = vd; bv_bits
private theorem vdec_bit_1 (vn vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 2#2 3#5 vn (BitVec.allOnes 64 ++ BitVec.allOnes 64) vd = vn := by
  change vd ^^^ ((vd ^^^ vn) &&& (BitVec.allOnes 64 ++ BitVec.allOnes 64)) = vn; bv_bits
private theorem vdec_bif_0 (vn vd : BitVec 128) : VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 vn 0#128 vd = vn := by
  change vd ^^^ ((vd ^^^ vn) &&& ~~~0#128) = vn; bv_bits
private theorem vdec_bif_1 (vn vd : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 3#2 3#5 vn (BitVec.allOnes 64 ++ BitVec.allOnes 64) vd = vd := by
  change vd ^^^ ((vd ^^^ vn) &&& ~~~(BitVec.allOnes 64 ++ BitVec.allOnes 64)) = vd; bv_bits
private theorem vdec_bsl_0 (vn vm : BitVec 128) : VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 vn vm 0#128 = vm := by
  change ((vn ^^^ vm) &&& 0#128) ^^^ vm = vm; bv_bits
private theorem vdec_bsl_1 (vn vm : BitVec 128) :
    VDec.IR.evalSimdThreeSameVal true true 1#2 3#5 vn vm (BitVec.allOnes 64 ++ BitVec.allOnes 64) = vn := by
  change ((vn ^^^ vm) &&& (BitVec.allOnes 64 ++ BitVec.allOnes 64)) ^^^ vm = vn; bv_bits
private theorem xor_swap_1_l (p q : BitVec 64) : (q ^^^ p) &&& BitVec.allOnes 64 ^^^ p = q := by bv_bits
private theorem xor_swap_1_r (p q : BitVec 64) : (q ^^^ p) &&& BitVec.allOnes 64 ^^^ q = p := by bv_bits

/-! ## 2. VDec Exit (Block 7), Step (Block 4), & Loop (Blocks 1 → 2 → 3 → 4 / 7) -/

private abbrev mulTailFrame (ab0 outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) (iterStart iterEnd spill240 : BitVec 64) : SepProp :=
  ptsToUninit (ab0 + 200#64) 12 ∗ ptsToUninit (ab0 + 213#64) 3 ∗
  ptsToU64 (ab0 + 216#64) .full scalarPtr ∗ ptsToU64 (ab0 + 224#64) .full iterStart ∗
  ptsToU64 (ab0 + 232#64) .full iterEnd ∗ ptsToU64 (ab0 + 240#64) .full spill240 ∗
  ptsToUninit (ab0 + 248#64) 16 ∗
  ptsToUninit outPtr 32 ∗ ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes

private theorem mul_b7_ok {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (hab : (ab 0).toNat + 264 ≤ 2 ^ 64)
    (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac) (uBytes scalarBytes : List (BitVec 8))
    (u1 : Fe51) (ptP ptQ : MontProj51) (x0 x1 : Nat × Nat) (swap : Nat)
    (hswap : swap < 2) (hP : MontProj51Valid ptP x0) (hQ : MontProj51Valid ptQ x1)
    (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    (swapByte : BitVec 8) (iterStart iterEnd spill240 : BitVec 64)
    (QPost Qtail : List VDec.IR.Val → SepProp)
    (hQPost : QPost [] =
      (let res := if swap == 1 then x1 else x0
       ptsTo outPtr .full (natToLeBytes 32 (fpMul res.1 (fpInv res.2))) ∗
       ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes) ∗ ptsToUninit (ab 0) 264 ∗ emp) :
    IRReaches montMulScalarIR (mulCallees pl) ab QPost 7
      [.i64 (BitVec.ofNat 64 swap), .i64 outPtr]
      (ptsTo (ab 0) .full (fe51Bytes u1) ∗
       ptsTo (ab 0 + 40#64) .full (montProj51Bytes ptP) ∗
       ptsTo (ab 0 + 120#64) .full (montProj51Bytes ptQ) ∗
       ptsTo (ab 0 + 212#64) .full [swapByte] ∗
       mulTailFrame (ab 0) outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes iterStart iterEnd spill240) Qtail := by
  dsimp only [mulTailFrame]; ir_enter; ir_steps
  ir_call subtleBlackBoxU8Spec; ir_pure_left hr0
  have hpP : ptsTo (ab 0 + 40#64) .full (montProj51Bytes ptP) =
      (ptsTo (ab 0 + 40#64) .full (Arm64.leBytes128 (ptP.u.l1 ++ ptP.u.l0) ++ Arm64.leBytes128 (ptP.u.l3 ++ ptP.u.l2)) ∗
       ptsTo (ab 0 + 72#64) .full (Arm64.leBytes128 (ptP.w.l0 ++ ptP.u.l4) ++ Arm64.leBytes128 (ptP.w.l2 ++ ptP.w.l1)) ∗
       ptsToU128 (ab 0 + 104#64) .full (ptP.w.l4 ++ ptP.w.l3)) := by
    rw [montProj51Bytes_ptsToU128_eq, ptsTo_pair128_eq_u128, ptsTo_pair128_eq_u128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hpQ : ptsTo (ab 0 + 120#64) .full (montProj51Bytes ptQ) =
      (ptsToU128 (ab 0 + 120#64) .full (ptQ.u.l1 ++ ptQ.u.l0) ∗
       ptsTo (ab 0 + 136#64) .full (Arm64.leBytes128 (ptQ.u.l3 ++ ptQ.u.l2) ++ Arm64.leBytes128 (ptQ.w.l0 ++ ptQ.u.l4)) ∗
       ptsTo (ab 0 + 168#64) .full (Arm64.leBytes128 (ptQ.w.l2 ++ ptQ.w.l1) ++ Arm64.leBytes128 (ptQ.w.l4 ++ ptQ.w.l3))) := by
    rw [montProj51Bytes_ptsToU128_eq, ptsTo_pair128_eq_u128, ptsTo_pair128_eq_u128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  ir_sep_rw [hpP, hpQ]
  repeat ir_step_mem
  ir_sep_rw [← hpQ]
  have hre128 (pt : MontProj51) := by
    have h := montProj51Bytes_ptsToU128_eq (ab 0 + 40#64) .full pt
    unfold ptsToU128 at h; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.symm
  let ptSel : MontProj51 := if swap == 1 then ptQ else ptP
  let xSel : Nat × Nat := if swap == 1 then x1 else x0
  have hSel : MontProj51Valid ptSel xSel := by rcases (by omega : swap = 0 ∨ swap = 1) with rfl | rfl <;> assumption
  refine VDec.IR.wpOps_conseq
    (P2 := ptsTo (ab 0 + 40#64) .full (montProj51Bytes ptSel) ∗ ptsTo (ab 0) .full (fe51Bytes u1) ∗
           ptsTo (ab 0 + 120#64) .full (montProj51Bytes ptQ) ∗ ptsTo (ab 0 + 212#64) .full [BitVec.truncate 8 0#32] ∗
           mulTailFrame (ab 0) outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes iterStart iterEnd spill240) ?_ ?_
  · rcases (by omega : swap = 0 ∨ swap = 1) with rfl | rfl <;> (
      dsimp only [ptSel, mulTailFrame]
      simp +zetaDelta only [hr0, simd_dup_cond_f, simd_dup_cond_t, Bool.false_eq_true, ↓reduceIte,
        show ((0 == 1) = false) from rfl, show ((1 == 1) = true) from rfl,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_some, Option.getD_none, take16_le128, drop16_le128,
        AtomSep.Pure.word128OfBytesLE_leBytes128, vdec_dup2d,
        show (0#64 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 8 0#64))) = 0#64 from rfl,
        show (0#64 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 8 1#64))) = 0xffffffffffffffff#64 from rfl,
        show (0#64 ++ 0#64 : BitVec 128) = 0#128 from rfl, show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
        vdec_bif_0, vdec_bit_0, vdec_bsl_0, vdec_bif_1, vdec_bit_1, vdec_bsl_1,
        BitVec.add_assoc, show (40 : BitVec 64) + 16 = 56#64 from rfl, show (72 : BitVec 64) + 16 = 88#64 from rfl]
      dsimp only [ptsToU128]
      first | rw [← hre128 ptP] | rw [← hre128 ptQ]
      sep_cancel)
  · dsimp only [mulTailFrame]
    ir_call (montProjectiveAsAffineSpec outPtr (ab 0 + 40#64) .full ptSel)
    rotate_left 1; exact ⟨rfl, rfl, ⟨hSel.1.1.toWide, hSel.1.2.toWide⟩, hout_bnd, ab_slot_bnd hab (off := 40) (sz := 80)⟩
    ir_sep_apply (bupd_ptsTo_uninit (ab 0) (fe51Bytes u1) 40 (by simp [fe51Bytes]))
    ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 40#64) (montProj51Bytes ptSel) 80 (by simp [montProj51Bytes, fe51Bytes]))
    ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 120#64) (montProj51Bytes ptQ) 80 (by simp [montProj51Bytes, fe51Bytes]))
    ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 212#64) [BitVec.truncate 8 0#32] 1 rfl)
    ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 216#64) (Arm64.leBytes64 scalarPtr) 8 rfl)
    ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 224#64) (Arm64.leBytes64 iterStart) 8 rfl)
    ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 232#64) (Arm64.leBytes64 iterEnd) 8 rfl)
    ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 240#64) (Arm64.leBytes64 spill240) 8 rfl)
    ir_alloca_reclaim (ab 0); ir_steps; rw [hQPost]
    change _ ⊢ (ptsTo outPtr .full (natToLeBytes 32 (fpMul xSel.1 (fpInv xSel.2))) ∗ _) ∗ _
    rw [← hSel.2]; dsimp only [MontgomeryDefs.montProj51ToPure]; sep_cancel

private theorem mul_b4_step {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (hab : (ab 0).toNat + 264 ≤ 2 ^ 64)
    (outPtr : BitVec 64) (u1 : Fe51) (hu1 : Fe51Wide u1)
    (ptP ptQ : MontProj51) (x0 x1 : Nat × Nat) (swap curBit : Nat)
    (hswap : swap < 2) (hcur : curBit < 2)
    (hP : MontProj51Valid ptP x0) (hQ : MontProj51Valid ptQ x1)
    (R : SepProp) (QPost Qtail : List VDec.IR.Val → SepProp)
    (hnext : ∀ ptP' ptQ',
      MontProj51Valid ptP' (montDiffAddAndDoublePure (fe51ToFp u1)
        (if swap == curBit then x0 else x1) (if swap == curBit then x1 else x0)).1 →
      MontProj51Valid ptQ' (montDiffAddAndDoublePure (fe51ToFp u1)
        (if swap == curBit then x0 else x1) (if swap == curBit then x1 else x0)).2 →
      IRReaches montMulScalarIR (mulCallees pl) ab QPost 1
        [.i64 (BitVec.ofNat 64 curBit), .i64 outPtr, .i64 0#64]
        (ptsTo (ab 0) .full (fe51Bytes u1) ∗ ptsTo (ab 0 + 40#64) .full (montProj51Bytes ptP') ∗
         ptsTo (ab 0 + 120#64) .full (montProj51Bytes ptQ') ∗
         ptsTo (ab 0 + 212#64) .full [(BitVec.ofNat 64 curBit).truncate 8] ∗ R) Qtail) :
    IRReaches montMulScalarIR (mulCallees pl) ab QPost 4
      [.i64 (BitVec.ofNat 64 curBit), .i64 (BitVec.ofNat 64 swap), .i64 0#64, .i64 0#64, .i64 outPtr]
      (ptsTo (ab 0) .full (fe51Bytes u1) ∗ ptsTo (ab 0 + 40#64) .full (montProj51Bytes ptP) ∗
       ptsTo (ab 0 + 120#64) .full (montProj51Bytes ptQ) ∗ ptsToUninit (ab 0 + 212#64) 1 ∗ R) Qtail := by
  ir_enter; ir_steps; ir_call subtleBlackBoxU8Spec; ir_pure_left hr0
  ir_sep_rw [montProj51Bytes_ptsToU64_eq (ab 0 + 40#64) .full ptP,
             montProj51Bytes_ptsToU64_eq (ab 0 + 120#64) .full ptQ]
  simp only [BitVec.add_assoc]
  repeat ir_step_mem
  have hcur_eq : ((BitVec.ofNat 64 curBit).truncate 32).zeroExtend 64 = BitVec.ofNat 64 curBit := by
    rcases (by omega : curBit = 0 ∨ curBit = 1) with rfl | rfl <;> decide
  have hre40 (pt : MontProj51) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (montProj51Bytes_ptsToU64_eq (ab 0 + 40#64) .full pt).symm
  have hre120 (pt : MontProj51) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (montProj51Bytes_ptsToU64_eq (ab 0 + 120#64) .full pt).symm
  let ptA := if swap == curBit then ptP else ptQ; let ptB := if swap == curBit then ptQ else ptP
  let xA := if swap == curBit then x0 else x1; let xB := if swap == curBit then x1 else x0
  have hAB : MontProj51Valid ptA xA ∧ MontProj51Valid ptB xB := by
    rcases (by omega : swap = 0 ∨ swap = 1) with rfl | rfl <;>
      rcases (by omega : curBit = 0 ∨ curBit = 1) with rfl | rfl <;>
      (dsimp only [ptA, ptB, xA, xB]; first | exact ⟨hP, hQ⟩ | exact ⟨hQ, hP⟩)
  refine VDec.IR.wpOps_conseq
    (P2 := ptsTo (ab 0) .full (fe51Bytes u1) ∗ ptsTo (ab 0 + 40#64) .full (montProj51Bytes ptA) ∗
           ptsTo (ab 0 + 120#64) .full (montProj51Bytes ptB) ∗ ptsToUninit (ab 0 + 212#64) 1 ∗ R) ?_ ?_
  · rcases (by omega : swap = 0 ∨ swap = 1) with rfl | rfl <;>
      rcases (by omega : curBit = 0 ∨ curBit = 1) with rfl | rfl <;> (
        dsimp only [ptA, ptB]
        first
        | (have hr0' : r0 = 0#64 := by rw [hr0]; decide
           simp only [hr0', show ((0 == 0) = true) from rfl, show ((1 == 1) = true) from rfl, ↓reduceIte,
             show (0#64 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.truncate 8 0#64) = 0#64 from rfl,
             BitVec.and_zero, BitVec.zero_xor]; rw [← hre40 ptP, ← hre120 ptQ]; sep_cancel)
        | (have hr0' : r0 = 1#64 := by rw [hr0]; decide
           simp only [hr0', show ((0 == 1) = false) from rfl, show ((1 == 0) = false) from rfl,
             Bool.false_eq_true, ↓reduceIte,
             show (0#64 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.truncate 8 1#64) = BitVec.allOnes 64 from rfl,
             xor_swap_1_l, xor_swap_1_r]; rw [← hre40 ptQ, ← hre120 ptP]; sep_cancel))
  · ir_call (montDiffAddAndDoubleSpec (ab 0 + 40#64) (ab 0 + 120#64) (ab 0) .full ptA ptB xA xB u1)
    rotate_left 1
    exact ⟨rfl, rfl, rfl, hAB.1, hAB.2, hu1, ab_slot_bnd hab (off := 40) (sz := 80),
      ab_slot_bnd hab (off := 120) (sz := 80), by simpa using ab_slot_bnd hab (off := 0) (sz := 40)⟩
    ir_exists ptP'; ir_exists ptQ'; ir_pure_left ⟨hP', hQ'⟩
    ir_steps; refine ⟨fun _ => ?_, fun h => by simp at h⟩
    rw [hcur_eq]; exact IRReaches.conseq (by sep_cancel) (hnext ptP' ptQ' hP' hQ')

private theorem mul_b1_loop {pl : LinkPlacement}
    (ab : VDec.IR.AllocaId → BitVec 64) (hab : (ab 0).toNat + 264 ≤ 2 ^ 64)
    (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac) (uBytes scalarBytes : List (BitVec 8))
    (u1 : Fe51) (hu1 : Fe51Wide u1) (hlenSc : scalarBytes.length = 32)
    (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64) (hsc_bnd : scalarPtr.toNat + 32 ≤ 2 ^ 64)
    (QPost Qtail : List VDec.IR.Val → SepProp) :
    ∀ (rem : Nat) (ptP ptQ : MontProj51) (x0 x1 : Nat × Nat) (swap : Nat)
      (swapByte : BitVec 8) (spill240 : BitVec 64),
      rem ≤ 254 → swap < 2 → MontProj51Valid ptP x0 → MontProj51Valid ptQ x1 →
      (QPost [] =
        (let res := montLadderLoopPure rem (leBytesToNat scalarBytes) (fe51ToFp u1)
           (if swap == 1 then x1 else x0) (if swap == 1 then x0 else x1)
         ptsTo outPtr .full (natToLeBytes 32 (fpMul res.1 (fpInv res.2))) ∗
         ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes) ∗ ptsToUninit (ab 0) 264 ∗ emp) →
      IRReaches montMulScalarIR (mulCallees pl) ab QPost 1
        [.i64 (BitVec.ofNat 64 swap), .i64 outPtr, .i64 0#64]
        (ptsTo (ab 0) .full (fe51Bytes u1) ∗ ptsTo (ab 0 + 40#64) .full (montProj51Bytes ptP) ∗
         ptsTo (ab 0 + 120#64) .full (montProj51Bytes ptQ) ∗ ptsTo (ab 0 + 212#64) .full [swapByte] ∗
         mulTailFrame (ab 0) outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes 0#64 (BitVec.ofNat 64 rem) spill240)
        Qtail := by
  intro rem; induction rem with
  | zero =>
    intro ptP ptQ x0 x1 swap swapByte spill240 _ hswap hP hQ hQPost
    dsimp only [mulTailFrame]; ir_enter; ir_steps; refine ⟨fun _ => ?_, fun h => by simp at h⟩
    exact IRReaches.conseq (by dsimp only [mulTailFrame]; sep_cancel)
      (mul_b7_ok ab hab outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes u1 ptP ptQ x0 x1 swap
        hswap hP hQ hout_bnd swapByte 0#64 0#64 spill240 QPost Qtail (by simpa [montLadderLoopPure] using hQPost))
  | succ rem' ih =>
    intro ptP ptQ x0 x1 swap swapByte spill240 hrem hswap hP hQ hQPost
    have hcs1 : Arm64.ConditionHolds .CS (AtomSep.subPState 0#64 (BitVec.ofNat 64 (rem' + 1))) = false := by
      simp [BitVec.le_def]; omega
    have hsub1 : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hcs2 : Arm64.ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 (rem' + 1)) 257#64) = false := by
      simp [BitVec.le_def]; omega
    have hshr3 : (BitVec.ofNat 64 rem' >>> 3) = BitVec.ofNat 64 (rem' / 8) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega
    dsimp only [mulTailFrame]
    ir_enter; ir_steps; rw [hcs1]; refine ⟨fun h => by simp at h, fun _ => ?_⟩
    ir_enter; ir_steps; rw [hsub1, hcs2]; refine ⟨fun h => by simp at h, fun _ => ?_⟩
    ir_enter; ir_steps; rw [hshr3]
    have hidx : rem' / 8 < scalarBytes.length := by omega
    have hsplit := ptsTo_split_at_idx scalarPtr dqSc scalarBytes (rem' / 8) hidx (by rw [hlenSc]; exact hsc_bnd)
    ir_sep_rw [hsplit]; ir_steps; ir_sep_rw [← hsplit]
    ir_sep_apply (bupd_ptsTo_uninit (ab 0 + 212#64) [swapByte] 1 rfl)
    rw [shift32_lsr_and1_eq (scalarBytes[rem' / 8]'hidx) (by omega), bit_of_byte_eq_leBytesToNat hlenSc (by omega)]
    let curBit := (leBytesToNat scalarBytes / 2 ^ rem') % 2
    have hcur : curBit < 2 := Nat.mod_lt _ (by omega)
    let R_loop := mulTailFrame (ab 0) outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes 0#64 (BitVec.ofNat 64 rem') spill240
    refine IRReaches.conseq (by dsimp only [R_loop, mulTailFrame]; sep_cancel)
      (mul_b4_step ab hab outPtr u1 hu1 ptP ptQ x0 x1 swap curBit hswap hcur hP hQ R_loop QPost Qtail fun ptP' ptQ' hP' hQ' => ?_)
    have hQP' := hQPost.trans (by rw [montLadderLoopPure_step_swap rem' (leBytesToNat scalarBytes) (fe51ToFp u1) swap x0 x1 hswap])
    exact IRReaches.conseq (by dsimp only [R_loop, mulTailFrame]; sep_cancel)
      (ih ptP' ptQ' _ _ curBit ((BitVec.ofNat 64 curBit).truncate 8) spill240 (by omega) hcur hP' hQ' hQP')

/-! ## 3. Top-Level `MontgomeryPoint::{mul, mul_clamped}` -/

theorem montgomery_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hbb_code : ctx ⊢ CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl)
    (hnth_code : ctx ⊢ CodeAtomLoaded rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hro_cst : ctx ⊢ RODataAtomLoaded cst16_off880Atom pl)
    (hven : ∀ off ∈ montgomeryMulCallOffsets,
      pl.veneerAt rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id)
    (hdd_ok : ∀ pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1,
      AbiCallOk onExit (pl.symAddr montDiffAddAndDoubleSym) ctx
        (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1))
    (has_aff_ok : ∀ dst self dSelf pt,
      AbiCallOk onExit (pl.symAddr montProjectiveAsAffineSym) ctx
        (montProjectiveAsAffineSpec dst self dSelf pt)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id)
      ctx (montgomeryMulSpec outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes) := by
  have hctx_mono : ctx ⊢ ctx ∗ (RODataAtomLoaded roOneAtom pl ∗ RODataAtomLoaded cst16_off880Atom pl) :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono_right ctx
      (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono hro_one hro_cst)))
  refine AbiCallOk.mono_ctx hctx_mono (AbiCallOk.absorb_pers_ctx ?_)
  have hbb_ctx : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec := by
    rw [hsym_bb]; exact AbiCallOk.mono_ctx hbb_code (subtle_black_box_u8_atom_ok onExit pl)
  have hcallees : CalleeAbiEnv onExit mulAtom pl ctx 1312
      montMulScalarMachCFG.symSigs (mulCallees pl) montMulScalarMachCFG.sretSyms :=
    calleeAbiEnv_ofList fun i _ h => by
      match i with
      | 0 =>
        cases h; exact calleeEntryOk_abi rfl
          (fun r hr hk ht => hven r.offset (mul_relocs_mem r hr hk (Or.inl ht)))
          (by rintro _ rfl; exact ⟨_, rfl, {}, by dsimp [subtleBlackBoxU8Spec]; decide, hbb_ctx⟩)
      | 1 =>
        cases h; exact calleeEntryOk_abi_sret rfl
          (fun r hr hk ht => hven r.offset (mul_relocs_mem r hr hk (Or.inr (Or.inl ht))))
          (by rintro _ ⟨dst, self, dSelf, pt, rfl⟩
              exact ⟨_, rfl, {}, by dsimp [montProjectiveAsAffineSpec]; decide, has_aff_ok dst self dSelf pt⟩)
      | 2 =>
        cases h; exact calleeEntryOk_abi rfl
          (fun r hr hk ht => hven r.offset (mul_relocs_mem r hr hk (Or.inr (Or.inr (Or.inl ht)))))
          (by rintro _ ⟨pPtr, qPtr, u1Ptr, dqU1, ptP, ptQ, P, Q, u1, rfl⟩
              exact ⟨_, rfl, {}, by dsimp [montDiffAddAndDoubleSpec]; decide, hdd_ok pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1⟩)
      | 3 =>
        cases h; exact calleeEntryOk_abi_atom (calleeId := nthAtom.id) rfl
          (fun r hr hk ht => hven r.offset (mul_relocs_mem r hr hk (Or.inr (Or.inr (Or.inr (by simpa [nthAtom] using ht))))))
          (by rintro _ ⟨iterPtr, scP, dq0, dqBs, sIdx, eIdx, n, bs, rfl⟩
              exact ⟨_, rfl, {}, by dsimp [scalarBitsLeRevNthSpec]; decide,
                AbiCallOk.mono_ctx hnth_code (scalar_bits_le_rev_nth_atom_ok onExit pl iterPtr scP dq0 dqBs sIdx eIdx n bs)⟩)
      | 4 | 5 => cases h; exact calleeEntryOk_data
      | _ + 6 => simp at h
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack
    mulAtom montMulScalarMachCFG montMulScalarHints montMulScalarIR (mulCallees pl)
    (AbiSpec.withPersCtx (RODataAtomLoaded roOneAtom pl ∗ RODataAtomLoaded cst16_off880Atom pl)
      (montgomeryMulSpec outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes))
    2 0 1312 hcode montMulScalar_decompiled montMulScalar_all64 rfl rfl rfl
    (by dsimp [AbiSpec.withPersCtx, montgomeryMulSpec]; decide) {} hcallees ?_
  apply irFnOk_abiSret2; intro ab sret a0 a1
  dsimp only [AbiSpec.withPersCtx, montgomeryMulSpec]
  rw [show allocasUninit ab montMulScalarIR.allocas 0 = ptsToUninit (ab 0) 264 ∗ emp from rfl]
  ir_sep_apply (sepConj_mono
    (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := roOneAtom) (pl := pl) rfl (by decide))
    (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := cst16_off880Atom) (pl := pl) rfl (by decide)))
  ir_pure_left ⟨rfl, rfl, rfl, hlenU, hlenSc, hout_bnd, hu_bnd, hsc_bnd⟩
  refine IRReaches.conseq
    (P' := ptsToUninit (ab 0) 264 ∗ ptsTo (pl.atomAddr roOneAtom.id) .discarded roOneAtom.bytes ∗
           ptsTo (pl.atomAddr cst16_off880Atom.id) .discarded cst16_off880Atom.bytes ∗
           ptsToUninit sret 32 ∗ ptsTo a0 dqU uBytes ∗ ptsTo a1 dqSc scalarBytes) (by sep_cancel)
    (IRReaches.ptsToUninit_va_bound (len := 264) (by decide) fun hab_va => ?_)
  have hab : (ab 0).toNat + 264 ≤ 2 ^ 64 := Nat.le_trans hab_va (by decide)
  ir_alloca_split (ab 0) [16, 16, 8, 32, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 12, 1, 3, 8, 16, 8, 16]
  rw [ro_lanon0_bytes, ro_cst880_bytes]
  have hro_split : ptsTo (pl.atomAddr roOneAtom.id) .discarded
      ((Arm64.leBytes128 1#128 ++ Arm64.leBytes128 0#128) ++ Arm64.leBytes64 0#64) =
      (ptsTo (pl.atomAddr roOneAtom.id) .discarded (Arm64.leBytes128 1#128 ++ Arm64.leBytes128 0#128) ∗
       ptsTo (pl.atomAddr roOneAtom.id + 32#64) .discarded (Arm64.leBytes64 0#64)) :=
    ptsTo_append (by decide)
  ir_sep_rw [hro_split]
  ir_enter; ir_pure
  refine wpOps_load64_slice (base := a0) (bs := uBytes) 6 rfl rfl (by omega) (by omega) (by sep_frame; exact Entails.refl _) ?_
  ir_pure
  refine wpOps_load64_slice (base := a0) (bs := uBytes) 0 rfl (by simp) (by omega) (by omega) (by sep_frame; exact Entails.refl _) ?_
  ir_pure
  refine wpOps_load64_slice (base := a0) (bs := uBytes) 12 rfl rfl (by omega) (by omega) (by sep_frame; exact Entails.refl _) ?_
  ir_pure
  refine wpOps_load64_slice (base := a0) (bs := uBytes) 19 rfl rfl (by omega) (by omega) (by sep_frame; exact Entails.refl _) ?_
  repeat ir_step_mem
  ir_sep_rw [(ptsToU128_pair64_eq (ab 0) .full (Arm64.word64OfBytesLE uBytes 0 &&& 2251799813685247#64)
    (Arm64.evalBitfield .W64 .UBFM 0#64 (Arm64.word64OfBytesLE uBytes 6) 3 53)).symm]
  repeat ir_step_mem
  rw [ro_symAddr_4 pl]
  ir_sep_rw [show (ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (Arm64.evalBitfield .W64 .UBFM 0#64 (Arm64.word64OfBytesLE uBytes 12) 6 56)) ∗
      ptsTo (ab 0 + 24#64) .full (Arm64.leBytes64 (Arm64.evalBitfield .W64 .UBFM 0#64 (Arm64.word64OfBytesLE uBytes 19) 1 51))) =
      ptsToU128 (ab 0 + 16#64) .full (Arm64.evalBitfield .W64 .UBFM 0#64 (Arm64.word64OfBytesLE uBytes 19) 1 51 ++
        Arm64.evalBitfield .W64 .UBFM 0#64 (Arm64.word64OfBytesLE uBytes 12) 6 56) by
    have h := (ptsToU128_pair64_eq (ab 0 + 16#64) .full _ _).symm; unfold ptsToU64 at h; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h]
  repeat ir_step_mem
  rw [ro_symAddr_5 pl]
  ir_steps
  refine ⟨fun _ => ?_, fun h => by simp at h⟩
  -- Block 5: call `nth(iter, 1)`
  ir_enter; ir_steps
  ir_sep_rw [show ptsTo (ab 0 + 224#64) .full (Arm64.leBytes128 (256#64 ++ 0#64)) =
      (ptsToU64 (ab 0 + 224#64) .full 0#64 ∗ ptsToU64 (ab 0 + 232#64) .full 256#64) by
    have h := ptsToU128_pair64_eq (ab 0 + 224#64) .full 0#64 256#64; unfold ptsToU128 at h; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h]
  ir_call (scalarBitsLeRevNthSpec (ab 0 + 216#64) a1 .full dqSc 0 256 1 scalarBytes)
  rotate_left 1; exact ⟨rfl, rfl, by decide, by decide, by decide, hlenSc, ab_slot_bnd hab (off := 216) (sz := 24), hsc_bnd⟩
  ir_pure_left hr0_nth; ir_steps
  let bit254 := (leBytesToNat scalarBytes / 2 ^ 254) % 2
  have hbit254 : bit254 < 2 := Nat.mod_lt _ (by omega)
  have hne2 : Arm64.ConditionHolds .EQ (AtomSep.subPState (((BitVec.ofNat 64 bit254).truncate 32) &&& 0xff#32) 2#32) = false := by
    rcases (by omega : bit254 = 0 ∨ bit254 = 1) with hb | hb <;> simp [hb] <;> decide
  rw [hr0_nth, hne2]; refine ⟨fun h => by simp at h, fun _ => ?_⟩
  -- Block 6 → Block 4 → Loop
  ir_enter; ir_steps
  have hbit_eq : BitVec.zeroExtend 64 ((BitVec.ofNat 64 bit254).truncate 32 &&& 255#32) = BitVec.ofNat 64 bit254 := by
    rcases (by omega : bit254 = 0 ∨ bit254 = 1) with hb | hb <;> simp [hb] <;> decide
  rw [show 256 - (1 + 1) = 254 from rfl, hbit_eq, show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 0#32)) = 0#64 from rfl]
  let u1 := fe51FromBytes uBytes
  have hu1_tight : Fe51Tight u1 := fe51FromBytes_tight uBytes
  have hu1_fp : fe51ToFp u1 = decodeU255 uBytes % p25519 := by
    rw [fe51ToFp_fe51FromBytes hlenU]; unfold decodeU255; rw [List.take_of_length_le (by omega)]
  have hfold_proj (p : BitVec 64) (u w : Fe51) :
      (ptsTo p .full (Arm64.leBytes128 (u.l1 ++ u.l0)) ∗ ptsTo (p + 16#64) .full (Arm64.leBytes128 (u.l3 ++ u.l2)) ∗
       ptsToU64 (p + 32#64) .full u.l4 ∗ ptsTo (p + 40#64) .full (Arm64.leBytes128 (w.l1 ++ w.l0)) ∗
       ptsTo (p + 56#64) .full (Arm64.leBytes128 (w.l3 ++ w.l2)) ∗ ptsToU64 (p + 72#64) .full w.l4) =
      ptsTo p .full (montProj51Bytes ⟨u, w⟩) := by
    rw [ptsTo_montProj51Bytes_split, fe51Bytes_ptsToU128_eq, fe51Bytes_ptsToU128_eq]
    unfold ptsToU128; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hfold_P := hfold_proj (ab 0 + 40#64) fe51One fe51Zero
  have hfold_Q := hfold_proj (ab 0 + 120#64) u1 fe51One
  dsimp only [fe51One, fe51Zero] at hfold_P hfold_Q
  simp only [BitVec.add_assoc, BitVec.reduceAdd,
    show (0#64 ++ 1#64 : BitVec 128) = 1#128 from rfl, show (0#64 ++ 0#64 : BitVec 128) = 0#128 from rfl] at hfold_P hfold_Q
  have hw24 : Arm64.word64OfBytesLE (uBytes.drop 24) 0 = Arm64.word64OfBytesLE uBytes 24 := by
    have h8 : (uBytes.drop 24).take 8 = uBytes.drop 24 := List.take_of_length_le (by simp [hlenU])
    rw [← h8, ← AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.word64OfBytesLE_leBytes64]
  ir_sep_rw [ptsTo_pair128_eq_u128 (ab 0 + 40#64) .full 1#128 0#128]
  simp only [hw24, take16_le128, drop16_le128, AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc]
  let R_init := mulTailFrame (ab 0) sret a0 a1 dqU dqSc uBytes scalarBytes 0#64 254#64 0#64
  refine IRReaches.conseq (by
      have hfu := (fe51Bytes_ptsToU128_eq (ab 0) .full u1).symm
      dsimp only [R_init, mulTailFrame, u1, fe51FromBytes, fe51One, fe51Zero] at hfu hfold_Q ⊢
      rw [← hfu, ← hfold_P, ← hfold_Q]; sep_cancel)
    (mul_b4_step ab hab sret u1 hu1_tight.toWide ⟨fe51One, fe51Zero⟩ ⟨u1, fe51One⟩ (1, 0) (fe51ToFp u1, 1)
      0 bit254 (by decide) hbit254 ⟨⟨fe51One_tight, fe51Zero_tight⟩, Prod.ext fe51ToFp_one fe51ToFp_zero⟩
      ⟨⟨hu1_tight, fe51One_tight⟩, Prod.ext rfl fe51ToFp_one⟩ R_init _ _ fun ptP' ptQ' hP' hQ' => ?_)
  exact IRReaches.conseq (by dsimp only [R_init, mulTailFrame]; sep_cancel)
    (mul_b1_loop ab hab sret a0 a1 dqU dqSc uBytes scalarBytes u1 hu1_tight.toWide hlenSc hout_bnd hsc_bnd _ _
      254 ptP' ptQ' _ _ bit254 ((BitVec.ofNat 64 bit254).truncate 8) 0#64 (by decide) hbit254 hP' hQ' (by
        change (ptsTo sret .full (natToLeBytes 32 (x25519LadderPure (leBytesToNat scalarBytes) (decodeU255 uBytes))) ∗
          ptsTo a0 dqU uBytes ∗ ptsTo a1 dqSc scalarBytes) ∗ ptsToUninit (ab 0) 264 ∗ emp = _
        unfold x25519LadderPure; dsimp only; rw [← hu1_fp]
        simpa only [show ((0 == 1) = false) from rfl, Bool.false_eq_true, ↓reduceIte] using
          congrArg (fun r => (ptsTo sret .full (natToLeBytes 32 (fpMul r.1 (fpInv r.2))) ∗
            ptsTo a0 dqU uBytes ∗ ptsTo a1 dqSc scalarBytes) ∗ ptsToUninit (ab 0) 264 ∗ emp)
            (montLadderLoopPure_step_swap 254 (leBytesToNat scalarBytes) (fe51ToFp u1) 0 (1, 0) (fe51ToFp u1, 1) (by decide))))

/-! ## 4. `MontgomeryPoint::mul_clamped` (`montgomery_mul_clamped_atom_ok`) -/

private theorem ptsTo_ends32 (p : BitVec 64) (dq : Dfrac) (b0 b31 : BitVec 8) {mid : List (BitVec 8)}
    (hmid : mid.length = 30) :
    ptsTo p dq ([b0] ++ mid ++ [b31]) =
      (ptsTo p dq [b0] ∗ ptsTo (p + 1#64) dq mid ∗ ptsTo (p + 31#64) dq [b31]) := by
  rw [List.append_assoc, ptsTo_append (by simp [hmid]), ptsTo_append (by simp [hmid])]
  simp only [List.length_singleton, hmid, BitVec.add_assoc]; rfl

private theorem len32_ends {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    bs = [bs.getD 0 0#8] ++ (bs.drop 1).take 30 ++ [bs.getD 31 0#8] := by
  apply List.ext_getElem (by simp [hlen]); intro i hi _
  simp only [List.append_assoc, List.getElem_append, List.length_singleton, List.length_take, List.length_drop, hlen]
  by_cases h0 : i = 0
  · subst h0; simp [List.getD_eq_getElem?_getD, hlen]
  · by_cases h31 : i = 31
    · subst h31; simp [List.getD_eq_getElem?_getD, hlen]
    · simp [show ¬(i < 1) by omega, show i - 1 < 30 by omega]; congr 1; omega

private theorem clamp_b0_and_rep (src : BitVec 64) :
    (src &&& 0x000000f8_000000f8#64).truncate 8 = (src.truncate 8 &&& 0xf8#8) := by
  rw [BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.setWidth_and]; rfl
private theorem clamp_b31_sym_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
      BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)) = ((b &&& 0x7f#8) ||| 0x40#8) := by
  revert b; decide

theorem montgomery_mul_clamped_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr uPtr scalarPtr : BitVec 64) (dqU : Dfrac)
    (uBytes scalarBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom pl)
    (hven : pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id 0x34 = none)
    (hmul_ok : ∀ dst uP scP dU dSc uBs scBs,
      AbiCallOk onExit (pl.symAddr montgomeryMulSym) ctx
        (montgomeryMulSpec dst uP scP dU dSc uBs scBs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id)
      ctx (montgomeryMulClampedSpec outPtr uPtr scalarPtr dqU uBytes scalarBytes) := by
  have hcall_mul (dst uP scP : BitVec 64) (dU dSc : Dfrac) (uBs scBs : List (BitVec 8)) :
      AbiCallOk onExit
        (pl.callTarget rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id
          0x34 (.sym "_RNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mul" false))
        ctx (montgomeryMulSpec dst uP scP dU dSc uBs scBs) := by
    simpa [LinkPlacement.callTarget, hven, LinkPlacement.targetBase, montgomeryMulSym] using
      hmul_ok dst uP scP dU dSc uBs scBs
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [montgomeryMulClampedSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hlenU, hlenSc, hout_bnd, hu_bnd, hsc_bnd⟩
  have hmid : ((scalarBytes.drop 1).take 30).length = 30 := by simp [hlenSc]
  have hcl_len := clampScalarBytes_len32 hlenSc
  have hrb : rb = { rb with x0 := uPtr, x1 := scalarPtr, x8 := outPtr } := by
    cases rb; dsimp only at hx8 hx0 hx1; subst hx8 hx0 hx1; rfl
  rw [hrb, show ptsTo scalarPtr .full scalarBytes =
      (ptsTo scalarPtr .full [scalarBytes.getD 0 0#8] ∗ ptsTo (scalarPtr + 1#64) .full ((scalarBytes.drop 1).take 30) ∗
       ptsTo (scalarPtr + 31#64) .full [scalarBytes.getD 31 0#8]) by
    conv => lhs; rw [len32_ends hlenSc]
    exact ptsTo_ends32 scalarPtr .full _ _ hmid]
  sym_stack_alloc 48; stack_frame split (rb.sp - 48#64) [32, 16]; sym_block to 0x28
  simp only [trunc8_zext64_trunc32, clamp_b31_sym_eq, clamp_b0_and_rep, trunc8_zext64]
  sep_rw [show (ptsTo scalarPtr .full [(scalarBytes.getD 0 0#8) &&& 0xf8#8] ∗
        ptsTo (scalarPtr + 1#64) .full ((scalarBytes.drop 1).take 30) ∗
        ptsTo (scalarPtr + 31#64) .full [((scalarBytes.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8]) =
      (ptsToU128 scalarPtr .full (Arm64.word128OfBytesLE (clampScalarBytes scalarBytes) 0) ∗
       ptsToU128 (scalarPtr + 16#64) .full (Arm64.word128OfBytesLE (clampScalarBytes scalarBytes) 16)) by
    rw [← ptsTo_ends32 scalarPtr .full _ _ hmid]
    change ptsTo scalarPtr .full (clampScalarBytes scalarBytes) = _
    exact ptsTo_32_split_u128 scalarPtr .full hcl_len]
  sym_block; rw [leBytes128_pair_of_len32 hcl_len]; sep_rw [← ptsTo_32_split_u128 scalarPtr .full hcl_len]
  have hsc_sp : (rb.sp - 48#64).toNat + 32 ≤ 2 ^ 64 := by
    dsimp only at hsp_bound; have := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; simp; omega
  sym_call (hcall_mul outPtr uPtr (rb.sp - 48#64) dqU .full uBytes (clampScalarBytes scalarBytes))
  sym_block; sym_stack_free
  rw [show natToLeBytes 32 (x25519LadderPure (leBytesToNat (clampScalarBytes scalarBytes)) (decodeU255 uBytes)) =
      x25519Pure scalarBytes uBytes by unfold x25519Pure clampScalar; rw [List.take_of_length_le (by omega)]]
  sym_ret

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryLadder
