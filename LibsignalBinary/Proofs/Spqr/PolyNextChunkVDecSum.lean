/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Reduce -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.CpuCheck
import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure
import ProofLib.VDec.IR.Tactics

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` VDec Lagrange Sum & Slot Writeback (`B98..B99`, `B104..B144`)

Proves:
- `ir_slot_writeback_139` (`B139..B144 → B35 / B145`): frees the dummy 1-element staging `Poly`
  at `ab 0 + 468 + 24*j`, writes the new `PolyOwn`, optionally frees `ptPtr`, and branches to
  `B35` (`j + 1 < 16`) or `B145` (`j + 1 = 16`).
- `ir_empty_sum_98` (`B98..B99 → B139`): empty-point (`n = 0`) `Poly.zero` path.
- `ir_lagrange_sum_104` (`B104..B138 → B139`): clones each basis row, multiplies by `ys[k]` via
  `PMULL` + `REDUCE_BYTES` (`B109..B124`), XOR-accumulates into `sum` (`B126..B131`), frees the
  temporary row and all basis rows (`B105`, `B133..B138`), and joins `ir_slot_writeback_139`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecSum

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_add
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_elim sepExists_intro pers_dup
  length_leBytes16 length_leBytes32 length_leBytes64 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly PolyEncoder parallelMult)
open CryptoVerification.LibsignalSpqrV1.reduce (polyReduce reduceByteEntry)
open CryptoVerification.LibsignalSpqrV1.unaccelerated (polyMul)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
  PolyOwn PolySliceOwn
)
open LibsignalBinary.Proofs.Spqr.CpuCheck (
  storageAtom initAtom forceVtableAtom accelFlagByte_hw SpqrCpuStorageReadyAt
  spqrWritableInit_unpack
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  SpqrOnceStorageInv SpqrOnceStorageAt SpqrCpuStorageHwReady
  spqrOnceStorageInv_of_ready spqrCpuStorageReadyAt_hw
  mul2UnreducedOut polyReduce_polyMul_comm lsr56_unred_eq lsr32_unred_eq trunc32_unred_eq
)
open LibsignalBinary.Proofs.Spqr.Gf16Reduce (reduceBytesAtom roData_reduceBytes_entry)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (
  completeBasisPolys completeBasisPolys_lengths fromCompletePointsVal fromCompletePointsVal_length
  addAssignCoeffs_length_eq parallelMult_length enumeratePts_length
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecBase (
  pnIR pnCallees pnRetPost pnTailPost
  pnCallees_alloc pnCallees_dealloc pnCallees_noAlloc pnCallees_once pnCallees_memcpy pnCallees_mul2
  pnCallees_symAddr_28 pnCallees_symAddr_29 pnCallees_symAddr_30 pnCallees_symAddr_31
  SimdRegsOk simdRegsOk_fmov DummyPoly1Own OptPtVecBlock
  bv_add_ofNat_add ptsTo_u64_pair polySliceOwn_append polySliceOwn_focus
)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables (
  lagrangeSumPhysCost lagrangeSumSlotsCost BasisDoneCont
  ptsTo_weaken_uninit ptsToU64_weaken_uninit ptsToU64_3_weaken_uninit polyOwn_of_exact
)
open LibsignalBinary.Generated.Spqr (cst16_off250Atom cst16_off260Atom cst16_off270Atom)
open VDec.IR (IRReaches Val)

/-! ## 1. Pure List, BitVec & Separation-Logic Helpers -/

private theorem gf16ListLeBytes_append (xs ys : List GF16) :
    gf16ListLeBytes (xs ++ ys) = gf16ListLeBytes xs ++ gf16ListLeBytes ys := by
  simp [gf16ListLeBytes]

private theorem ptsTo_u128_pair64 (addr w0 w1 : BitVec 64) :
    ptsToU128 addr .full (w1 ++ w0) = (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) := by
  have hb : leBytes128 (w1 ++ w0) = leBytes64 w0 ++ leBytes64 w1 := by
    simp only [leBytes128, leBytes64, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro b hb
       simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
       simp [show b < 64 by omega, show 8 + b < 64 by omega, show 16 + b < 64 by omega,
         show 24 + b < 64 by omega, show 32 + b < 64 by omega, show 40 + b < 64 by omega,
         show 48 + b < 64 by omega, show 56 + b < 64 by omega,
         show ¬ (64 + b < 64) by omega, show ¬ (64 + (8 + b) < 64) by omega,
         show ¬ (64 + (16 + b) < 64) by omega, show ¬ (64 + (24 + b) < 64) by omega,
         show ¬ (64 + (32 + b) < 64) by omega, show ¬ (64 + (40 + b) < 64) by omega,
         show ¬ (64 + (48 + b) < 64) by omega, show ¬ (64 + (56 + b) < 64) by omega])
  unfold ptsToU128 ptsToU64; rw [hb, ptsTo_append (by simp), length_leBytes64]

private theorem ptsTo_gf16_focus (base : BitVec 64) (cs : List GF16) {i : Nat}
    (hi : i < cs.length) (hlen : cs.length ≤ 65536) :
    ptsTo base .full (gf16ListLeBytes cs) =
      (ptsTo base .full (gf16ListLeBytes (cs.take i)) ∗
       ptsToU16 (base + BitVec.ofNat 64 (2 * i)) .full (cs[i]'hi).value ∗
       ptsTo (base + BitVec.ofNat 64 (2 * (i + 1))) .full (gf16ListLeBytes (cs.drop (i + 1)))) := by
  have hsp : cs = cs.take i ++ [cs[i]'hi] ++ cs.drop (i + 1) := by simp
  conv_lhs => rw [hsp, List.append_assoc, gf16ListLeBytes_append,
    ptsTo_append (by simp [gf16ListLeBytes_length]; omega)]
  rw [gf16ListLeBytes_length, List.length_take_of_le (by omega), show i * 2 = 2 * i by omega]
  congr 1
  rw [gf16ListLeBytes_append, ptsTo_append (by simp [gf16ListLeBytes_length]; omega),
      gf16ListLeBytes_length, show ([cs[i]'hi] : List GF16).length * 2 = 2 by rfl,
      show (base + BitVec.ofNat 64 (2 * i)) + 2#64 = base + BitVec.ofNat 64 (2 * (i + 1)) by
        rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
            ← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]]
  simp [gf16ListLeBytes, ptsToU16]

private theorem ptsTo_gf16_pair_focus (base : BitVec 64) (cs : List GF16) {i : Nat}
    (hi : i + 1 < cs.length) (hlen : cs.length ≤ 65536) :
    ptsTo base .full (gf16ListLeBytes cs) =
      (ptsTo base .full (gf16ListLeBytes (cs.take i)) ∗
       ptsToU16 (base + BitVec.ofNat 64 (2 * i)) .full (cs[i]'(by omega)).value ∗
       ptsToU16 ((base + BitVec.ofNat 64 (2 * i)) + 2#64) .full (cs[i + 1]'hi).value ∗
       ptsTo (base + BitVec.ofNat 64 (2 * (i + 2))) .full (gf16ListLeBytes (cs.drop (i + 2)))) := by
  rw [ptsTo_gf16_focus base cs (i := i) (by omega) hlen]
  have hd : (cs.drop (i + 1)) = [cs[i + 1]'hi] ++ cs.drop (i + 2) := by
    rw [List.drop_eq_getElem_cons hi]; rfl
  have h2 : (base + BitVec.ofNat 64 (2 * i)) + 2#64 = base + BitVec.ofNat 64 (2 * (i + 1)) := by
    rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
        ← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]
  have h4 : (base + BitVec.ofNat 64 (2 * (i + 1))) + 2#64 = base + BitVec.ofNat 64 (2 * (i + 2)) := by
    rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
        ← BitVec.ofNat_add, show 2 * (i + 1) + 2 = 2 * (i + 2) by omega]
  rw [hd, gf16ListLeBytes_append, ptsTo_append (by simp [gf16ListLeBytes_length]; omega),
      gf16ListLeBytes_length, show ([cs[i + 1]'hi] : List GF16).length * 2 = 2 by rfl, h4, ← h2]
  simp [gf16ListLeBytes, ptsToU16]

private theorem ptListLeBytes_append (xs ys : List Pt) :
    ptListLeBytes (xs ++ ys) = ptListLeBytes xs ++ ptListLeBytes ys := by
  simp [ptListLeBytes]

private theorem ptsTo_pt_y_focus (base : BitVec 64) (ys : List GF16) {k : Nat}
    (hk : k < ys.length) (hlen : ys.length ≤ 65536) :
    ptsTo base .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) =
      (ptsTo base .full (ptListLeBytes (PolyEncoder.enumeratePts 0 (ys.take k))) ∗
       ptsToU16 (base + BitVec.ofNat 64 (4 * k)) .full (BitVec.ofNat 16 k) ∗
       ptsToU16 ((base + BitVec.ofNat 64 (4 * k)) + 2#64) .full (ys[k]'hk).value ∗
       ptsTo (base + BitVec.ofNat 64 (4 * (k + 1))) .full
         (ptListLeBytes (PolyEncoder.enumeratePts (k + 1) (ys.drop (k + 1))))) := by
  have hsp : ys = ys.take k ++ [ys[k]'hk] ++ ys.drop (k + 1) := by simp
  have he_app : ∀ (s : Nat) (a b : List GF16),
      PolyEncoder.enumeratePts s (a ++ b) = PolyEncoder.enumeratePts s a ++ PolyEncoder.enumeratePts (s + a.length) b := by
    intro s a; induction a generalizing s with
    | nil => intro b; simp [PolyEncoder.enumeratePts]
    | cons x xs ih => intro b; simp [PolyEncoder.enumeratePts, ih (s + 1), Nat.add_assoc, Nat.add_comm 1]
  conv_lhs => rw [hsp, List.append_assoc, he_app, ptListLeBytes_append,
    ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length]; omega)]
  rw [ptListLeBytes_length, enumeratePts_length, List.length_take_of_le (by omega), Nat.zero_add,
      show k * 4 = 4 * k by omega]
  congr 1
  rw [he_app, ptListLeBytes_append,
      ptsTo_append (by simp [ptListLeBytes_length, enumeratePts_length]; omega),
      ptListLeBytes_length, enumeratePts_length, List.length_singleton,
      show 1 * 4 = 4 by rfl,
      show (base + BitVec.ofNat 64 (4 * k)) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]]
  have h1 : ptsTo (base + BitVec.ofNat 64 (4 * k)) .full
      (ptListLeBytes (PolyEncoder.enumeratePts k [ys[k]'hk])) =
      (ptsToU16 (base + BitVec.ofNat 64 (4 * k)) .full (BitVec.ofNat 16 k) ∗
       ptsToU16 ((base + BitVec.ofNat 64 (4 * k)) + 2#64) .full (ys[k]'hk).value) := by
    simp only [PolyEncoder.enumeratePts, ptListLeBytes, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, GF16.new, ptsToU16]
    rw [ptsTo_append (by simp), length_leBytes16]
  rw [h1, sepConj_assoc]

private theorem vdec_lsr56_shl1 (a b1 b2 : BitVec 16) :
    ((mul2UnreducedOut a b1 b2 >>> 56) <<< 1 : BitVec 64) =
      BitVec.ofNat 64 ((((polyMul b1 a) >>> 24).truncate 8).toNat * 2) := by
  have h56 : mul2UnreducedOut a b1 b2 >>> 56 =
      BitVec.zeroExtend 64 (((polyMul b1 a) >>> 24).truncate 8) := by
    simpa [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide] using lsr56_unred_eq a b1 b2
  rw [h56]; apply BitVec.eq_of_toNat_eq
  have hlt : (((polyMul b1 a) >>> 24).truncate 8).toNat < 256 := BitVec.isLt _
  simp [BitVec.toNat_shiftLeft]; omega

private theorem vdec_lsr32_trunc32 (a b1 b2 : BitVec 16) :
    BitVec.truncate 32 (mul2UnreducedOut a b1 b2 >>> 32) = polyMul b1 a := by
  have h32 : mul2UnreducedOut a b1 b2 >>> 32 = BitVec.zeroExtend 64 (polyMul b1 a) := by
    simpa [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide] using lsr32_unred_eq a b1 b2
  rw [h32]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

private theorem vdec_reduce32_idx1 (p : BitVec 32) :
    (BitVec.zeroExtend 64 (p >>> 24) <<< 1 : BitVec 64) =
      BitVec.ofNat 64 (((p >>> 24).truncate 8).toNat * 2) := by
  have hlt : (p >>> 24).toNat < 256 := by
    rw [BitVec.toNat_ushiftRight]; have := p.isLt; omega
  have htr : ((p >>> 24).truncate 8).toNat = (p >>> 24).toNat := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hlt
  apply BitVec.eq_of_toNat_eq; rw [htr]; simp [BitVec.toNat_shiftLeft]; omega

private theorem vdec_reduce32_idx2 (v1 : BitVec 32) :
    (BitVec.zeroExtend 64 (v1 >>> 16 &&& 0xff#32) <<< 1 : BitVec 64) =
      BitVec.ofNat 64 (((v1 >>> 16).truncate 8).toNat * 2) := by
  have heq : (v1 >>> 16 &&& 0xff#32) = ((v1 >>> 16).truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hm : (0xff#32 : BitVec 32).getLsbD k = decide (k < 8) := by
      have hall : ∀ i : Fin 32, (0xff#32 : BitVec 32).getLsbD i.val = decide (i.val < 8) := by decide
      exact hall ⟨k, hk⟩
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hm, hk,
      decide_true, Bool.true_and]
    cases decide (k < 8) <;> simp
  rw [heq]
  have hlt : ((v1 >>> 16).truncate 8).toNat < 256 := BitVec.isLt _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq]; omega

private theorem vdec_reduce32_val (p : BitVec 32) :
    let i1 := (p >>> 24).truncate 8
    let v1 := p ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1) <<< 8)
    let i2 := (v1 >>> 16).truncate 8
    (BitVec.zeroExtend 32 (reduceByteEntry i2) ^^^ v1).truncate 16 = polyReduce p := by
  dsimp only [polyReduce]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk, show k < 32 by omega, Bool.xor_comm]

private theorem parallelMult_take_pair (a : GF16) (cs : List GF16) {i : Nat}
    (heven : i % 2 = 0) (hi : i + 1 < cs.length) :
    parallelMult a (cs.take i) ++
      [⟨polyReduce (polyMul (cs[i]'(by omega)).value a.value)⟩,
       ⟨polyReduce (polyMul (cs[i + 1]'hi).value a.value)⟩] =
      parallelMult a (cs.take (i + 2)) := by
  induction i using Nat.strong_induction_on generalizing cs with
  | ind k ih =>
    rcases k with _ | _ | k'
    · rcases cs with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
      · simp at hi
      · simp at hi
      · simp only [List.take_zero, parallelMult, List.nil_append, List.take_succ_cons, List.getElem_cons_zero,
          List.getElem_cons_succ, CryptoVerification.LibsignalSpqrV1.mul2U16,
          CryptoVerification.LibsignalSpqrV1.unaccelerated.mul, List.cons.injEq, GF16.mk.injEq, and_true]
        exact ⟨polyReduce_polyMul_comm a.value c0.value, polyReduce_polyMul_comm a.value c1.value⟩
    · omega
    · rcases cs with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
      · simp at hi
      · simp at hi
      · simp only [List.take_succ_cons, parallelMult, List.cons_append, List.getElem_cons_succ]
        congr 2; exact ih k' (by omega) rest (by omega) (by simp at hi; omega)

private theorem parallelMult_take_last (a : GF16) (cs : List GF16)
    (hodd : cs.length % 2 = 1) :
    parallelMult a (cs.take (cs.length - 1)) ++
      [⟨polyReduce (polyMul (cs[cs.length - 1]'(by omega)).value a.value)⟩] =
      parallelMult a cs := by
  suffices h : ∀ (m : Nat) (xs : List GF16) (hlen : xs.length = 2 * m + 1),
      parallelMult a (xs.take (2 * m)) ++
        [⟨polyReduce (polyMul (xs[2 * m]'(by omega)).value a.value)⟩] =
        parallelMult a xs by
    have hm : cs.length = 2 * (cs.length / 2) + 1 := by omega
    have hs : cs.length - 1 = 2 * (cs.length / 2) := by omega
    simpa [hs] using h (cs.length / 2) cs hm
  intro m; induction m with
  | zero =>
    intro xs hlen; rcases xs with _ | ⟨c0, _ | ⟨c1, _⟩⟩ <;> simp at hlen
    simp [parallelMult, CryptoVerification.LibsignalSpqrV1.unaccelerated.mul]
  | succ m' ih =>
    intro xs hlen; rcases xs with _ | ⟨c0, _ | ⟨c1, rest⟩⟩ <;> simp at hlen
    simp only [show 2 * (m' + 1) = (2 * m') + 2 by omega, List.take_succ_cons, parallelMult,
      List.cons_append, List.getElem_cons_succ]
    congr 2; exact ih rest (by omega)

private theorem addAssignCoeffs_take_succ (xs ys : List GF16) {i : Nat}
    (hi : i < xs.length) (hlen : xs.length = ys.length) :
    Poly.addAssignCoeffs (xs.take i) (ys.take i) ++ [GF16.add (xs[i]'hi) (ys[i]'(by omega))] =
      Poly.addAssignCoeffs (xs.take (i + 1)) (ys.take (i + 1)) := by
  induction i generalizing xs ys with
  | zero =>
    rcases xs with _ | ⟨x, xs'⟩; · simp at hi
    rcases ys with _ | ⟨y, ys'⟩; · simp at hlen
    simp [Poly.addAssignCoeffs]
  | succ i' ih =>
    rcases xs with _ | ⟨x, xs'⟩; · simp at hi
    rcases ys with _ | ⟨y, ys'⟩; · simp at hlen
    simp only [List.take_succ_cons, Poly.addAssignCoeffs, List.cons_append, List.getElem_cons_succ]
    congr 1; exact ih xs' ys' (by simp at hi; omega) (by simp at hlen; omega)

private theorem polyOwn_zero_of_raw (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64)
    (hslot : slotPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 slotPtr .full 0#64 ∗
     ptsToU64 (slotPtr + 8#64) .full 2#64 ∗
     ptsToU64 (slotPtr + 16#64) .full 0#64) ⊢
      PolyOwn block slotPtr .full Poly.zero := by
  unfold PolyOwn SpqrFlatVecOwn Poly.zero
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 2#64)
  dsimp only [gf16ListLeBytes, List.flatMap_nil]
  exact pure_sepConj_intro_left
    ⟨hslot, rfl, Nat.le_refl 0, by decide, by decide, by decide, by decide, by decide⟩
    (by simp only [↓reduceIte, sepConj_emp]; sep_perm)

private theorem bjoin {A B A' B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
    A ∗ B ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)

private theorem trunc64_fmov (a u : BitVec 64) :
    (BitVec.zeroExtend 128 a &&& 0xffffffffffffffff#128 |||
      BitVec.zeroExtend 128 u <<< 64).truncate 64 = a := by
  have hm : ∀ j : Fin 64, (0xffffffffffffffff#128 : BitVec 128).getLsbD j.val = true := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, show k < 128 by omega,
    Bool.not_true, Bool.false_and, Bool.or_false, hm ⟨k, hk⟩, Bool.and_true]

private theorem wpOps_loadAtomic32_at
    {callees : VDec.IR.CalleeEnv} {ab : VDec.IR.AllocaId → BitVec 64}
    {env : List Val} {P R : SepProp} {addrIdx : Nat} {ops : List VDec.IR.Op}
    {k : List Val → SepProp → Prop}
    (addr : BitVec 64) (dq : Dfrac) (val : BitVec 32)
    (haddr : (VDec.IR.envGet env addrIdx).as64 = addr)
    (hal : addr.toNat % 4 = 0)
    (hp : P ⊢ ptsToU32 addr dq val ∗ R)
    (hk : VDec.IR.wpOps callees ab ops (Val.i32 val :: env) (ptsToU32 addr dq val ∗ R) k) :
    VDec.IR.wpOps callees ab (.loadAtomic .W32 false addrIdx :: ops) env P k := by
  refine VDec.IR.wpOps.step
    (K := fun e p => e = Val.i32 val :: env ∧ p = (ptsToU32 addr dq val ∗ R)) ?_
    (fun _ _ ⟨he, hp'⟩ => he ▸ hp' ▸ hk)
  dsimp only [VDec.IR.wpOpStep]
  rw [haddr]
  refine ⟨by simp only [MemWidth.isAligned, beq_iff_eq]; apply BitVec.eq_of_toNat_eq
             rw [BitVec.toNat_and, show (0b11#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
                 Nat.and_two_pow_sub_one_eq_mod]; exact hal,
          dq, leBytes32 val, R, length_leBytes32 val, hp, ?_⟩
  exact ⟨by simp [VDec.IR.decodeLoadVal, AtomSep.Pure.word32OfBytesLE_leBytes32], rfl⟩

private theorem reduceBytes_dup_pair (pl : LinkPlacement) (i1 i2 : BitVec 8) :
    RODataAtomLoaded reduceBytesAtom pl ⊢
      RODataAtomLoaded reduceBytesAtom pl ∗
      ptsToU16 (pl.atomAddr reduceBytesAtom.id + BitVec.ofNat 64 (i1.toNat * 2)) .discarded (reduceByteEntry i1) ∗
      ptsToU16 (pl.atomAddr reduceBytesAtom.id + BitVec.ofNat 64 (i2.toNat * 2)) .discarded (reduceByteEntry i2) := by
  have h1 : RODataAtomLoaded reduceBytesAtom pl ⊢
      RODataAtomLoaded reduceBytesAtom pl ∗
      ptsToU16 (pl.atomAddr reduceBytesAtom.id + BitVec.ofNat 64 (i1.toNat * 2)) .discarded (reduceByteEntry i1) :=
    Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (roData_reduceBytes_entry pl i1))
  have h2 : RODataAtomLoaded reduceBytesAtom pl ⊢
      RODataAtomLoaded reduceBytesAtom pl ∗
      ptsToU16 (pl.atomAddr reduceBytesAtom.id + BitVec.ofNat 64 (i2.toNat * 2)) .discarded (reduceByteEntry i2) :=
    Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (roData_reduceBytes_entry pl i2))
  exact Entails.trans h1 (Entails.trans (sepConj_mono_left _ h2) (by sep_perm))

/-! ## 2. Slot Writeback (`B139..B144 → B35 / B145`) & Empty Path (`B98..B99`) -/

/-- Continuation after writing `fromCompletePointsVal ys` into staging slot `j` (`0 ≤ j < 16`)
and freeing `ptPtr` (when `n > 0`): enters `B35` for `j + 1 < 16`, or `B145` for `j + 1 = 16`. -/
@[expose] def SlotWritebackCont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapStackNeed : Nat) (hwcapInv : SepProp)
    (ab : Nat → BitVec 64) (post : SepProp)
    (j : Nat) (selfPtr : BitVec 64) (ys : List GF16) (pEnd sEnd : Nat) (R : SepProp) : Prop :=
  ∀ (v8' v9' v10' : BitVec 128), SimdRegsOk v8' v9' v10' →
    if j + 1 < 16 then
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 35
        [.i64 (BitVec.ofNat 64 (j + 1)), .i64 24#64, .i64 (selfPtr + 8#64),
         .i64 0x7ffffffffffffffe#64, .v128 0x80008000800080008000800080008#128,
         .v128 v9', .v128 v10', .v128 v8']
        (ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
         ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
         ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 ys.length) ∗
         ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
         ptsToUninit (ab 0 + 852#64) 16 ∗
         PolyOwn m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) .full (fromCompletePointsVal ys) ∗
         m.Heap pEnd sEnd ∗ R)
        (pnTailPost post)
    else
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 145
        [.i64 (selfPtr + 8#64), .i64 24#64, .v128 v9', .v128 v10', .v128 v8']
        (ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
         ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
         ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 ys.length) ∗
         ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
         ptsToUninit (ab 0 + 852#64) 16 ∗
         PolyOwn m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) .full (fromCompletePointsVal ys) ∗
         m.Heap pEnd sEnd ∗ R)
        (pnTailPost post)

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (allocSN deallocSN reallocSN : Nat)
  (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
  (hwcapStackNeed : Nat) (hwcapInv : SepProp)
  (ab : Nat → BitVec 64) (post : SepProp)

theorem ir_slot_writeback_139 (j : Nat) (selfPtr ptPtr sumPtr : BitVec 64) (ys : List GF16)
    (v8 v9 v10 : BitVec 128) (pEnd sEnd : Nat) (R : SepProp)
    (hj : j < 16) (hn65536 : ys.length ≤ 65536) (hsimd : SimdRegsOk v8 v9 v10)
    (hsum_ok : if ys.length = 0 then sumPtr = 2#64
      else sumPtr ≠ 0#64 ∧ sumPtr.toNat % 2 = 0 ∧ sumPtr.toNat + 2 * ys.length ≤ 2 ^ 64)
    (hcont : SlotWritebackCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j selfPtr ys pEnd sEnd R) :
    let n := ys.length
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 139
      [.i64 (BitVec.ofNat 64 n), .i64 24#64, .i64 ptPtr, .i64 0x7ffffffffffffffe#64,
       .v128 0x80008000800080008000800080008#128, .v128 v9, .v128 v10, .v128 v8]
      (ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
       ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
       ptsTo (ab 0 + 852#64) .full (leBytes128 (BitVec.ofNat 64 n ++ sumPtr)) ∗
       DummyPoly1Own m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) ∗
       (if n = 0 then emp else ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys))) ∗
       OptPtVecBlock m.Block ptPtr n ∗
       (if n = 0 then emp else
         ptsTo sumPtr .full (gf16ListLeBytes (fromCompletePointsVal ys).coefficients) ∗ m.Block sumPtr (2 * n)) ∗
       m.Heap pEnd sEnd ∗ R)
      (pnTailPost post) := by
  intro n
  unfold DummyPoly1Own
  ir_exists dummyPtr
  ir_pure_left ⟨hslot_bnd, hdum_ne, _hdum_al, _hdum_bnd⟩
  ir_enter; ir_steps
  ir_branch_bv hbr139
  · exfalso; simp only [beq_iff_eq] at hbr139
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add] at hbr139
    have := congrArg BitVec.toNat hbr139; simp at this; omega
  ir_enter; ir_steps
  have hslot_eq : BitVec.ofNat 64 j * 24#64 = BitVec.ofNat 64 (24 * j) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
  rw [hslot_eq]
  ir_branch_bv hbr140
  · exfalso; simp at hbr140
  ir_enter; ir_steps
  ir_call (pnCallees_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
    dummyPtr 2 pEnd sEnd)
  · ir_sep_rw [m.Heap_mono (phys' := pEnd) (phys := pEnd + freePhysRefund 2) (slots' := sEnd) (slots := sEnd)
      (Nat.le_add_right _ _) (Nat.le_refl _)]
    ir_steps; ir_enter
    let sl := ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)
    have hsl8_un : (ptsToU64 (sl + 8#64) .full dummyPtr ∗ ptsToU64 (sl + 16#64) .full 0#64) ⊢
        |==> ptsToUninit (sl + 8#64) 16 := by
      rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide),
          show sl + 8#64 + BitVec.ofNat 64 8 = sl + 16#64 by rw [BitVec.add_assoc]; rfl]
      exact bjoin (ptsToU64_weaken_uninit _ _) (ptsToU64_weaken_uninit _ _)
    ir_sep_rw [hsl8_un]
    ir_steps
    rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
    have h852_back : ptsTo (ab 0 + 852#64) .full (leBytes128 (BitVec.ofNat 64 n ++ sumPtr)) ⊢
        |==> ptsToUninit (ab 0 + 852#64) 16 :=
      (length_leBytes128 _).symm ▸ ptsTo_uninit_of_full _ _
    have hpoly_own :
        (ptsToU64 sl .full (BitVec.ofNat 64 n) ∗
         ptsTo (sl + 8#64) .full (leBytes128 (BitVec.ofNat 64 n ++ sumPtr)) ∗
         (if n = 0 then emp else
           ptsTo sumPtr .full (gf16ListLeBytes (fromCompletePointsVal ys).coefficients) ∗ m.Block sumPtr (2 * n))) ⊢
        PolyOwn m.Block sl .full (fromCompletePointsVal ys) := by
      have hp128 : ptsTo (sl + 8#64) .full (leBytes128 (BitVec.ofNat 64 n ++ sumPtr)) =
          (ptsToU64 (sl + 8#64) .full sumPtr ∗ ptsToU64 (sl + 16#64) .full (BitVec.ofNat 64 n)) := by
        have h := ptsTo_u128_pair64 (sl + 8#64) sumPtr (BitVec.ofNat 64 n)
        rw [show sl + 8#64 + 8#64 = sl + 16#64 by rw [BitVec.add_assoc]; rfl] at h
        exact h
      rw [hp128]
      by_cases hn0 : n = 0
      · have hys0 : ys = [] := List.eq_nil_of_length_eq_zero hn0
        have hsum0 : sumPtr = 2#64 := by simpa [hys0] using hsum_ok
        subst hys0; subst hsum0
        have hz : fromCompletePointsVal [] = Poly.zero := by
          simp [fromCompletePointsVal, PolyEncoder.enumeratePts, Poly.lagrangeSum]
        dsimp only [n]
        simp only [List.length_nil, ↓reduceIte]
        rw [hz]
        exact Entails.trans (by sep_perm) (polyOwn_zero_of_raw m.Block sl hslot_bnd)
      · have hsum_pos : sumPtr ≠ 0#64 ∧ sumPtr.toNat % 2 = 0 ∧ sumPtr.toNat + 2 * ys.length ≤ 2 ^ 64 := by
          simpa [show ys.length ≠ 0 by omega] using hsum_ok
        rcases hsum_pos with ⟨hs_ne, hs_al, hs_bnd⟩
        simp only [hn0, ↓reduceIte]
        refine Entails.trans (by sep_perm) (polyOwn_of_exact m.Block sl sumPtr (fromCompletePointsVal ys) n
          (fromCompletePointsVal_length ys) (by omega) hn65536 hslot_bnd hs_ne hs_al hs_bnd)
    have hfin144 : ∀ (v8c v9c v10c : BitVec 128), SimdRegsOk v8c v9c v10c →
        IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
          (pnRetPost post ab) 144
          [.i64 24#64, .i64 0x7ffffffffffffffe#64, .v128 0x80008000800080008000800080008#128,
           .v128 v9c, .v128 v10c, .v128 v8c]
          (ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
           ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
           ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
           ptsToUninit (ab 0 + 852#64) 16 ∗
           PolyOwn m.Block sl .full (fromCompletePointsVal ys) ∗
           m.Heap pEnd sEnd ∗ R)
          (pnTailPost post) := by
      intro v8c v9c v10c hsc
      ir_enter; ir_steps
      by_cases hlt16 : j + 1 < 16
      · ir_branch_bv hbr144; swap
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr144
          have := congrArg BitVec.toNat hbr144; simp at this; omega
        have hc := hcont v8c v9c v10c hsc
        simp only [hlt16, ↓reduceIte] at hc
        exact VDec.IR.IRReaches.conseq (by sep_perm) hc
      · ir_branch_bv hbr144
        · exfalso; simp only [bne_iff_ne] at hbr144
          exact hbr144 (by rw [show j + 1 = 16 by omega])
        have hc := hcont v8c v9c v10c hsc
        simp only [hlt16, ↓reduceIte] at hc
        exact VDec.IR.IRReaches.conseq (by sep_perm) hc
    by_cases hn0 : n = 0
    · ir_branch_bv hbr142; swap
      · exfalso; simp [hn0] at hbr142
      simp only [OptPtVecBlock, hn0, ↓reduceIte] at hpoly_own h852_back hfin144 ⊢
      ir_sep_rw [h852_back, hpoly_own]
      refine VDec.IR.IRReaches.conseq (by sep_perm) (hfin144 _ _ _ ?_)
      exact simdRegsOk_fmov hsimd _ _ _
    · ir_branch_bv hbr142
      · exfalso; simp only [beq_iff_eq] at hbr142
        have := congrArg BitVec.toNat hbr142; simp at this; omega
      simp only [OptPtVecBlock, hn0, ↓reduceIte]
      ir_pure_left ⟨hpt_ne, _hpt_al⟩
      ir_enter
      have hpt_un : ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ⊢
          |==> ptsToUninit ptPtr (4 * n) :=
        ptsTo_weaken_uninit ptPtr _ (4 * n) (by rw [ptListLeBytes_length, enumeratePts_length]; omega)
      ir_sep_rw [hpt_un]
      ir_call (pnCallees_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        ptPtr (4 * n) pEnd sEnd)
      · ir_sep_rw [m.Heap_mono (phys' := pEnd) (phys := pEnd + freePhysRefund (4 * n)) (slots' := sEnd) (slots := sEnd)
          (Nat.le_add_right _ _) (Nat.le_refl _)]
        ir_steps
        simp only [hn0, ↓reduceIte] at hpoly_own
        ir_sep_rw [h852_back, hpoly_own]
        refine VDec.IR.IRReaches.conseq (by sep_perm) (hfin144 _ _ _ ?_)
        rcases hsimd with ⟨h8, h9, h10⟩
        exact ⟨by simp only [trunc64_fmov, h8], by simp only [trunc64_fmov, h9], by simp only [trunc64_fmov, h10]⟩

theorem ir_empty_sum_98 (j : Nat) (selfPtr basisPtr ptPtr : BitVec 64)
    (v8 v9 v10 : BitVec 128) (pEnd sEnd : Nat) (R : SepProp)
    (hj : j < 16) (hsimd : SimdRegsOk v8 v9 v10)
    (hcont : SlotWritebackCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j selfPtr [] pEnd sEnd (ptsToUninit (ab 0 + 868#64) 24 ∗ R)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 98
      [.i64 0#64, .i64 basisPtr, .i64 24#64, .i64 ptPtr, .i64 0x7ffffffffffffffe#64,
       .v128 0x80008000800080008000800080008#128, .v128 v9, .v128 v10, .v128 v8]
      (ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
       ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
       ptsToU64 (ab 0 + 76#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
       ptsToUninit (ab 0 + 852#64) 16 ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗
       DummyPoly1Own m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) ∗
       m.Heap pEnd sEnd ∗ R)
      (pnTailPost post) := by
  have h868_sp : ptsToUninit (ab 0 + 868#64) 24 =
      (ptsToUninit (ab 0 + 868#64) 8 ∗ ptsToUninit (ab 0 + 876#64) 8 ∗ ptsToUninit (ab 0 + 884#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        BitVec.add_assoc, BitVec.add_assoc]; rfl
  ir_enter
  ir_sep_rw [h868_sp]
  ir_steps
  ir_branch_bv hbr98
  · exfalso; simp at hbr98
  ir_enter
  have h868_back : (ptsToUninit (ab 0 + 868#64) 8 ∗
      ptsToU64 (ab 0 + 876#64) .full (BitVec.zeroExtend 64 2#32) ∗
      ptsToU64 (ab 0 + 884#64) .full 0#64) ⊢
      |==> ptsToUninit (ab 0 + 868#64) 24 := by
    rw [h868_sp]
    exact bjoin (bupd_intro _) (bjoin (ptsToU64_weaken_uninit _ _) (ptsToU64_weaken_uninit _ _))
  refine VDec.IR.IRReaches.bupd ?_ (ir_slot_writeback_139 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
    hwcapStackNeed hwcapInv ab post j selfPtr ptPtr 2#64 [] v8 v9 v10 pEnd sEnd
    (ptsToUninit (ab 0 + 868#64) 24 ∗ R) hj (by decide) hsimd rfl hcont)
  simp only [List.length_nil, ↓reduceIte, OptPtVecBlock, show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ h868_back) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

/-! ## 3. Parallel `GF(2^16)` Row Multiplication (`B109..B124 → B126`) -/

private theorem ir_pmult_tail_121 (idx k n : Nat) (y : GF16) (cs : List GF16)
    (tmpPtr _basisPtr ptPtr : BitVec 64) (v8 v9 v10 : BitVec 128) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hcs_len : cs.length = n) (hidx : idx < n) (hn65536 : n ≤ 65536)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk126 : ∀ (v8' v9' v10' : BitVec 128), SimdRegsOk v8' v9' v10' →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 126
        [.i64 (BitVec.ofNat 64 (2 * n)), .i64 tmpPtr, .i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 n),
         .i64 24#64, .i64 ptPtr, .v128 v8', .v128 v9', .v128 v10']
        (ptsTo tmpPtr .full (gf16ListLeBytes (cs.take idx)) ∗
         ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * idx)) .full
           (polyReduce (polyMul (cs[idx]'(by omega)).value y.value)) ∗
         ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (idx + 1))) .full (gf16ListLeBytes (cs.drop (idx + 1))) ∗
         ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
        (pnTailPost post)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 121
      [.i64 (BitVec.zeroExtend 64 y.value), .i64 tmpPtr, .i64 (BitVec.ofNat 64 idx),
       .i64 (BitVec.ofNat 64 (2 * n)), .i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 n),
       .i64 24#64, .i64 ptPtr, .v128 v8, .v128 v9, .v128 v10]
      (ptsTo tmpPtr .full (gf16ListLeBytes cs) ∗
       ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
      (pnTailPost post) := by
  have h2idx : (BitVec.ofNat 64 idx <<< 1) = BitVec.ofNat 64 (2 * idx) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have h123 : ∀ (v8c v9c v10c : BitVec 128), SimdRegsOk v8c v9c v10c →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 123
        [.i64 (BitVec.zeroExtend 64 (cs[idx]'(by omega)).value), .i64 (BitVec.zeroExtend 64 y.value),
         .i64 tmpPtr, .i64 (BitVec.ofNat 64 idx), .i64 (BitVec.ofNat 64 (2 * n)),
         .i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 n), .i64 24#64, .i64 ptPtr,
         .v128 v8c, .v128 v9c, .v128 v10c]
        (ptsTo tmpPtr .full (gf16ListLeBytes (cs.take idx)) ∗
         ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * idx)) .full (cs[idx]'(by omega)).value ∗
         ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (idx + 1))) .full (gf16ListLeBytes (cs.drop (idx + 1))) ∗
         ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapInv ∗ R)
        (pnTailPost post) := by
    intro v8c v9c v10c hsc
    ir_enter; ir_steps
    ir_call (pnCallees_mul2 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) with mulLo mulHi
    ir_pure_left ⟨hmulLo, _hmulHi⟩
    have htr_c : (BitVec.zeroExtend 64 (cs[idx]'(by omega)).value).truncate 16 = (cs[idx]'(by omega)).value := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
    have htr_y : (BitVec.zeroExtend 64 y.value).truncate 16 = y.value := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
    have htr_0 : (BitVec.zeroExtend 64 0#32).truncate 16 = 0#16 := by decide
    rw [htr_c, htr_y, htr_0] at hmulLo
    subst hmulLo
    let p := polyMul y.value (cs[idx]'(by omega)).value
    let i1 := (p >>> 24).truncate 8
    let v1 := p ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1) <<< 8)
    let i2 := (v1 >>> 16).truncate 8
    ir_sep_rw [reduceBytes_dup_pair pl i1 i2]
    ir_steps
    rw [pnCallees_symAddr_28, vdec_lsr56_shl1]
    ir_steps
    rw [vdec_lsr32_trunc32, vdec_reduce32_idx2]
    ir_steps
    have hred_eq : (BitVec.zeroExtend 32 (reduceByteEntry i2) ^^^ v1).truncate 16 =
        polyReduce (polyMul (cs[idx]'(by omega)).value y.value) := by
      rw [vdec_reduce32_val p, polyReduce_polyMul_comm]; rfl
    rw [hred_eq]
    refine VDec.IR.IRReaches.conseq ?_ (hk126 _ _ _ (simdRegsOk_fmov hsc _ _ _))
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (spqrOnceStorageInv_of_ready pl)) |>.trans (by sep_perm)
  have hfc := ptsTo_gf16_focus tmpPtr cs (i := idx) (by omega) (by omega)
  unfold SpqrOnceStorageInv
  ir_exists init
  cases init with
  | false =>
    dsimp only [SpqrOnceStorageAt]
    ir_sep_rw [spqrWritableInit_unpack pl halign_stor, hfc]
    dsimp only
    ir_pure_left ⟨hstor_al, hstor_bnd⟩
    have hal16 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 := by
      rw [BitVec.toNat_add]; simp at hstor_al hstor_bnd ⊢; omega
    ir_enter
    rw [pnCallees_symAddr_29]
    refine wpOps_loadAtomic32_at (pl.atomAddr storageAtom.id + 16#64) .full
      VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE rfl hal16 (by sep_perm) ?_
    ir_steps
    ir_branch_bv hbr121; swap
    · exfalso; simp [VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE] at hbr121
    ir_enter; ir_steps
    rw [pnCallees_symAddr_29, pnCallees_symAddr_30, pnCallees_symAddr_31]
    have ha16 : pl.atomAddr storageAtom.id + 8#64 + 8#64 = pl.atomAddr storageAtom.id + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha16]
    ir_call (pnCallees_once m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      (ab 0 + 1252#64) (ab 0 + 1284#64))
    · rw [spqrCpuStorageReadyAt_hw]
      unfold SpqrCpuStorageHwReady SpqrCpuStorageReadyAt
      dsimp only
      ir_pure_left ⟨hstor_al', hstor_bnd'⟩
      ir_steps
      rw [pnCallees_symAddr_29]; ir_steps
      ir_branch_bv hbr124; swap
      · exfalso; simp at hbr124
      have h1252_un := ptsToU64_weaken_uninit (ab 0 + 1252#64) (ab 0 + 1284#64)
      have h1284_un := ptsToU64_weaken_uninit (ab 0 + 1284#64) 0#64
      have hpack : (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
          ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
          ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
          ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8)) ⊢
          SpqrCpuStorageHwReady pl :=
        pure_sepConj_intro_left ⟨hstor_al', hstor_bnd'⟩ Entails.rfl
      have hy_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 y.value)) =
          BitVec.zeroExtend 64 y.value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
      have hc_eq : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (cs[idx]'(by omega)).value) =
          BitVec.zeroExtend 64 (cs[idx]'(by omega)).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb]
      rw [hy_eq, hc_eq]
      ir_sep_rw [h1252_un, h1284_un, hpack]
      refine VDec.IR.IRReaches.conseq (by sep_perm) (h123 _ _ _ ?_)
      exact simdRegsOk_fmov hsimd _ _ _
    · exact ⟨rfl, rfl, rfl, hstor_al, hstor_bnd⟩
  | true =>
    dsimp only [SpqrOnceStorageAt, SpqrCpuStorageHwReady, SpqrCpuStorageReadyAt]
    ir_pure_left ⟨hstor_al, hstor_bnd⟩
    have hal16 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 := by
      rw [BitVec.toNat_add]; simp at hstor_al hstor_bnd ⊢; omega
    ir_sep_rw [hfc]
    ir_enter
    rw [pnCallees_symAddr_29]
    refine wpOps_loadAtomic32_at (pl.atomAddr storageAtom.id + 16#64) .full
      VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE rfl hal16 (by sep_perm) ?_
    ir_steps
    ir_branch_bv hbr121
    · exfalso; simp [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE] at hbr121
    ir_enter
    rw [pnCallees_symAddr_29]; ir_steps
    ir_branch_bv hbr122
    · exfalso; simp at hbr122
    have hpack : (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
        ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
        ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
        ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8)) ⊢
        SpqrCpuStorageHwReady pl :=
      pure_sepConj_intro_left ⟨hstor_al, hstor_bnd⟩ Entails.rfl
    have hy_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 y.value)) =
        BitVec.zeroExtend 64 y.value := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
    have hc_eq : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (cs[idx]'(by omega)).value) =
        BitVec.zeroExtend 64 (cs[idx]'(by omega)).value := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [hb]
    rw [hy_eq, hc_eq]
    ir_sep_rw [hpack]
    exact VDec.IR.IRReaches.conseq (by sep_perm) (h123 v8 v9 v10 hsimd)

private theorem ir_pmult_loop2_114 (k n : Nat) (y : GF16) (cs : List GF16)
    (tmpPtr ptPtr : BitVec 64) (p4_114 p5_114 p8_114 : BitVec 64)
    (v8 v9 v10 : BitVec 128) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hcs_len : cs.length = n) (hn2 : 2 ≤ n) (hn65536 : n ≤ 65536)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk126 : ∀ (v8' v9' v10' : BitVec 128), SimdRegsOk v8' v9' v10' →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 126
        [.i64 (BitVec.ofNat 64 (2 * n)), .i64 tmpPtr, .i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 n),
         .i64 24#64, .i64 ptPtr, .v128 v8', .v128 v9', .v128 v10']
        (ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y cs)) ∗
         ptsToU64 (ab 0 + 116#64) .full ptPtr ∗
         ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
         ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
        (pnTailPost post)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 114
      [.i64 2#64, .i64 (BitVec.ofNat 64 n), .i64 tmpPtr, .i64 (BitVec.zeroExtend 64 y.value),
       .i64 p4_114, .i64 p5_114, .v128 v8, .i64 (pl.atomAddr reduceBytesAtom.id), .i64 p8_114,
       .i64 (BitVec.ofNat 64 (2 * n)), .i64 tmpPtr, .i64 (BitVec.ofNat 64 k), .v128 v9, .v128 v10]
      (ptsTo tmpPtr .full (gf16ListLeBytes cs) ∗
       ptsToU64 (ab 0 + 116#64) .full ptPtr ∗
       ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
       ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
      (pnTailPost post) := by
  suffices hloop : ∀ (iters i : Nat) (v8c v9c v10c : BitVec 128),
      1 ≤ iters → i % 2 = 0 → i + 2 * iters = 2 * (n / 2) → SimdRegsOk v8c v9c v10c →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 114
        [.i64 (BitVec.ofNat 64 (i + 2)), .i64 (BitVec.ofNat 64 n),
         .i64 (tmpPtr + BitVec.ofNat 64 (2 * i)), .i64 (BitVec.zeroExtend 64 y.value),
         .i64 p4_114, .i64 p5_114, .v128 v8c, .i64 (pl.atomAddr reduceBytesAtom.id), .i64 p8_114,
         .i64 (BitVec.ofNat 64 (2 * n)), .i64 tmpPtr, .i64 (BitVec.ofNat 64 k), .v128 v9c, .v128 v10c]
        (ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y (cs.take i) ++ cs.drop i)) ∗
         ptsToU64 (ab 0 + 116#64) .full ptPtr ∗
         ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
         ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
        (pnTailPost post) by
    simpa [parallelMult] using hloop (n / 2) 0 v8 v9 v10 (by omega) (by omega) (by omega) hsimd
  intro iters; induction iters with
  | zero => intro _ _ _ _ h1; omega
  | succ it' ih =>
    intro i v8c v9c v10c _ heven hsum hsc
    have hi1 : i + 1 < cs.length := by omega
    let curCs := parallelMult y (cs.take i) ++ cs.drop i
    have hcur_len : curCs.length = n := by
      simp [curCs, parallelMult_length]; omega
    have hcur_i : curCs[i]'(by omega) = cs[i]'(by omega) := by
      have hlen_l : (parallelMult y (cs.take i)).length = i := by
        rw [parallelMult_length, List.length_take_of_le (by omega)]
      simp [curCs, List.getElem_append_right (by omega : hlen_l ▸ Nat.le_refl i), hlen_l]
    have hcur_i1 : curCs[i + 1]'(by omega) = cs[i + 1]'hi1 := by
      have hlen_l : (parallelMult y (cs.take i)).length = i := by
        rw [parallelMult_length, List.length_take_of_le (by omega)]
      simp [curCs, List.getElem_append_right (by omega : hlen_l ▸ Nat.le_succ i), hlen_l,
        show i + 1 - i = 1 by omega]
    have hcur_take : curCs.take i = parallelMult y (cs.take i) := by
      have hlen_l : (parallelMult y (cs.take i)).length = i := by
        rw [parallelMult_length, List.length_take_of_le (by omega)]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hcur_drop : curCs.drop (i + 2) = cs.drop (i + 2) := by
      have hlen_l : (parallelMult y (cs.take i)).length = i := by
        rw [parallelMult_length, List.length_take_of_le (by omega)]
      dsimp only [curCs]
      rw [List.drop_append, hlen_l, show i + 2 - i = 2 by omega,
          List.drop_of_length_le (by omega), List.nil_append, List.drop_drop, show i + 2 = 2 + i by omega]
    have hfc : ptsTo tmpPtr .full (gf16ListLeBytes curCs) =
        (ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y (cs.take i))) ∗
         ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * i)) .full (cs[i]'(by omega)).value ∗
         ptsToU16 ((tmpPtr + BitVec.ofNat 64 (2 * i)) + 2#64) .full (cs[i + 1]'hi1).value ∗
         ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (i + 2))) .full (gf16ListLeBytes (cs.drop (i + 2)))) := by
      have h := ptsTo_gf16_pair_focus tmpPtr curCs (i := i) (by omega) (by omega)
      rw [hcur_i, hcur_i1, hcur_take, hcur_drop] at h; exact h
    have hsub2 : BitVec.ofNat 64 (i + 2) - 2#64 = BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
    ir_enter
    rw [hsub2]
    ir_branch_bv hbr114
    · exfalso; simp only [decide_eq_true_eq] at hbr114
      simp at hbr114; omega
    have h117 : ∀ (v8d v9d v10d : BitVec 128), SimdRegsOk v8d v9d v10d →
        IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
          (pnRetPost post ab) 117
          [.i64 (BitVec.zeroExtend 64 y.value),
           .i64 (BitVec.zeroExtend 64 (BitVec.signExtend 32 (cs[i + 1]'hi1).value)),
           .i64 (BitVec.zeroExtend 64 (cs[i]'(by omega)).value),
           .i64 (BitVec.ofNat 64 (i + 2)), .i64 (tmpPtr + BitVec.ofNat 64 (2 * i)),
           .i64 (BitVec.ofNat 64 n), .i64 (BitVec.ofNat 64 (2 * n)), .i64 tmpPtr,
           .i64 p4_114, .i64 p5_114, .v128 v8d, .i64 p8_114, .i64 (BitVec.ofNat 64 k),
           .v128 v9d, .v128 v10d]
          (ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y (cs.take i))) ∗
           ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * i)) .full (cs[i]'(by omega)).value ∗
           ptsToU16 ((tmpPtr + BitVec.ofNat 64 (2 * i)) + 2#64) .full (cs[i + 1]'hi1).value ∗
           ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (i + 2))) .full (gf16ListLeBytes (cs.drop (i + 2))) ∗
           ptsToU64 (ab 0 + 116#64) .full ptPtr ∗
           ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
           ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
           RODataAtomLoaded reduceBytesAtom pl ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrCpuStorageHwReady pl ∗ hwcapInv ∗ R)
          (pnTailPost post) := by
      intro v8d v9d v10d hsd
      ir_enter; ir_steps
      ir_call (pnCallees_mul2 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) with mulLo mulHi
      ir_pure_left ⟨hmulLo, _hmulHi⟩
      have htr_y : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 y.value))).truncate 16 = y.value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.truncate_eq_setWidth, hb]
      have htr_c0 : (BitVec.zeroExtend 64 (cs[i]'(by omega)).value).truncate 16 = (cs[i]'(by omega)).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
      have htr_c1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.signExtend 32 (cs[i + 1]'hi1).value)))).truncate 16 =
          (cs[i + 1]'hi1).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.truncate_eq_setWidth, BitVec.getElem_signExtend, hb, show b < 32 by omega]
      rw [htr_y, htr_c0, htr_c1] at hmulLo
      subst hmulLo
      let p0 := polyMul (cs[i]'(by omega)).value y.value
      let p1 := polyMul (cs[i + 1]'hi1).value y.value
      let i1_0 := (p0 >>> 24).truncate 8
      let v1_0 := p0 ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1_0) <<< 8)
      let i2_0 := (v1_0 >>> 16).truncate 8
      let i1_1 := (p1 >>> 24).truncate 8
      let v1_1 := p1 ^^^ (BitVec.zeroExtend 32 (reduceByteEntry i1_1) <<< 8)
      let i2_1 := (v1_1 >>> 16).truncate 8
      ir_sep_rw [reduceBytes_dup_pair pl i1_0 i2_0]
      ir_steps
      rw [pnCallees_symAddr_28, vdec_lsr56_shl1]
      ir_steps
      rw [vdec_lsr32_trunc32, vdec_reduce32_idx2]
      ir_steps
      -- Enter B113
      ir_enter
      ir_sep_rw [reduceBytes_dup_pair pl i1_1 i2_1]
      ir_steps
      rw [trunc32_unred_eq, vdec_reduce32_idx1]
      ir_steps
      rw [trunc32_unred_eq, vdec_reduce32_idx2]
      ir_steps
      have hr0 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (reduceByteEntry i2_0) ^^^ v1_0))).truncate 16 =
          polyReduce p0 := by
        have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (reduceByteEntry i2_0) ^^^ v1_0)) =
            BitVec.zeroExtend 32 (reduceByteEntry i2_0) ^^^ v1_0 := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.truncate_eq_setWidth, hb]
        rw [h1, vdec_reduce32_val p0]
      have hr1 : (BitVec.zeroExtend 32 (reduceByteEntry i2_1) ^^^ v1_1).truncate 16 = polyReduce p1 :=
        vdec_reduce32_val p1
      rw [hr0, hr1]
      have hjoin_next :
          (ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y (cs.take i))) ∗
           ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * i)) .full (polyReduce p0) ∗
           ptsToU16 ((tmpPtr + BitVec.ofNat 64 (2 * i)) + 2#64) .full (polyReduce p1) ∗
           ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (i + 2))) .full (gf16ListLeBytes (cs.drop (i + 2)))) =
          ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y (cs.take (i + 2)) ++ cs.drop (i + 2))) := by
        rw [← parallelMult_take_pair y cs heven hi1, List.append_assoc, gf16ListLeBytes_append,
            ptsTo_append (by simp [gf16ListLeBytes_length, parallelMult_length]; omega),
            gf16ListLeBytes_length, parallelMult_length, List.length_take_of_le (by omega),
            show i * 2 = 2 * i by omega]
        congr 1
        rw [gf16ListLeBytes_append, ptsTo_append (by simp [gf16ListLeBytes_length]; omega),
            gf16ListLeBytes_length, show ([_, _] : List GF16).length * 2 = 4 by rfl,
            show (tmpPtr + BitVec.ofNat 64 (2 * i)) + 4#64 = tmpPtr + BitVec.ofNat 64 (2 * (i + 2)) by
              rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
                  ← BitVec.ofNat_add, show 2 * i + 4 = 2 * (i + 2) by omega]]
        simp only [gf16ListLeBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, ptsToU16]
        rw [ptsTo_append (by simp), length_leBytes16, sepConj_assoc]
      have hadd2 : BitVec.ofNat 64 (i + 2) + 2#64 = BitVec.ofNat 64 (i + 2 + 2) := by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
      have hadd4 : (tmpPtr + BitVec.ofNat 64 (2 * i)) + 4#64 = tmpPtr + BitVec.ofNat 64 (2 * (i + 2)) := by
        rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            ← BitVec.ofNat_add, show 2 * i + 4 = 2 * (i + 2) by omega]
      cases it' with
      | zero =>
        -- Loop exits B113 → B120 (i + 2 + 2 > n)
        ir_branch_bv hbr113; swap
        · exfalso; rw [hadd2] at hbr113
          simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at hbr113
          omega
        ir_enter; ir_steps
        have hsub_end : BitVec.ofNat 64 (i + 2) + 2#64 - 2#64 = BitVec.ofNat 64 (i + 2) := by
          rw [hadd2]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
        rw [hsub_end]
        by_cases heven_n : n % 2 = 0
        · -- Even n: i + 2 = n -> B120 jumps to B126
          ir_branch_bv hbr120; swap
          · exfalso; simp only [decide_eq_false_iff_not] at hbr120
            exact hbr120 (by simp; omega)
          have hfin_eq : parallelMult y (cs.take (i + 2)) ++ cs.drop (i + 2) = parallelMult y cs := by
            rw [show i + 2 = n by omega, List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil]
          rw [hfin_eq] at hjoin_next
          refine VDec.IR.IRReaches.conseq ?_ (hk126 _ _ _ (simdRegsOk_fmov hsd _ _ _))
          rw [← hjoin_next]
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (spqrOnceStorageInv_of_ready pl)) |>.trans (by sep_perm)
        · -- Odd n: i + 2 = n - 1 < n -> B120 jumps to B121 (tail)
          ir_branch_bv hbr120
          · exfalso; simp only [decide_eq_true_eq] at hbr120; simp at hbr120; omega
          have hlast_idx : i + 2 = n - 1 := by omega
          let csTail := parallelMult y (cs.take (n - 1)) ++ cs.drop (n - 1)
          have hcsTail_len : csTail.length = n := by
            simp [csTail, parallelMult_length]; omega
          have hcsTail_last : csTail[n - 1]'(by omega) = cs[n - 1]'(by omega) := by
            have hl : (parallelMult y (cs.take (n - 1))).length = n - 1 := by
              rw [parallelMult_length, List.length_take_of_le (by omega)]
            simp [csTail, List.getElem_append_right (by omega : hl ▸ Nat.le_refl _), hl]
          have hcsTail_take : csTail.take (n - 1) = parallelMult y (cs.take (n - 1)) := by
            have hl : (parallelMult y (cs.take (n - 1))).length = n - 1 := by
              rw [parallelMult_length, List.length_take_of_le (by omega)]
            dsimp only [csTail]
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hcsTail_drop : csTail.drop ((n - 1) + 1) = [] :=
            List.drop_of_length_le (by rw [hcsTail_len]; omega)
          rw [hlast_idx] at hjoin_next ⊢
          refine VDec.IR.IRReaches.conseq ?_ (ir_pmult_tail_121 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
            hwcapStackNeed hwcapInv ab post (n - 1) k n y csTail tmpPtr ptPtr ptPtr _ _ _
            (ptsToU64 (ab 0 + 116#64) .full ptPtr ∗ ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
             ptsToUninit (ab 0) 4 ∗ R)
            halign_stor hcsTail_len (by omega) hn65536 (simdRegsOk_fmov hsd _ _ _)
            (fun v8e v9e v10e hse => by
              refine VDec.IR.IRReaches.conseq ?_ (hk126 v8e v9e v10e hse)
              have hfin : (ptsTo tmpPtr .full (gf16ListLeBytes (csTail.take (n - 1))) ∗
                  ptsToU16 (tmpPtr + BitVec.ofNat 64 (2 * (n - 1))) .full
                    (polyReduce (polyMul (csTail[n - 1]'(by omega)).value y.value)) ∗
                  ptsTo (tmpPtr + BitVec.ofNat 64 (2 * (n - 1 + 1))) .full (gf16ListLeBytes (csTail.drop (n - 1 + 1)))) =
                  ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult y cs)) := by
                rw [hcsTail_take, hcsTail_last, hcsTail_drop, show gf16ListLeBytes [] = [] from rfl, ptsTo_nil, sepConj_emp]
                have hpl := parallelMult_take_last y cs (by omega)
                simp only [hcs_len] at hpl
                rw [← hpl, gf16ListLeBytes_append, ptsTo_append (by simp [gf16ListLeBytes_length, parallelMult_length]; omega),
                    gf16ListLeBytes_length, parallelMult_length, List.length_take_of_le (by omega),
                    show (n - 1) * 2 = 2 * (n - 1) by omega]
                simp [gf16ListLeBytes, ptsToU16]
              rw [← hfin]; sep_perm))
          rw [← hjoin_next]
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (spqrOnceStorageInv_of_ready pl)) |>.trans (by sep_perm)
      | succ it'' =>
        -- Continue loop B113 → B114
        ir_branch_bv hbr113
        · exfalso; rw [hadd2] at hbr113
          simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at hbr113; omega
        rw [hadd2, hadd4]
        refine VDec.IR.IRReaches.conseq ?_ (ih (i + 2) _ _ _ (by omega) (by omega) (by omega)
          (simdRegsOk_fmov hsd _ _ _))
        rw [← hjoin_next]
        exact Entails.trans (by sep_perm) (sepConj_mono_left _ (spqrOnceStorageInv_of_ready pl)) |>.trans (by sep_perm)
    -- Dispatch B115 on SpqrOnceStorageInv pl
    unfold SpqrOnceStorageInv
    ir_exists init
    cases init with
    | false =>
      dsimp only [SpqrOnceStorageAt]
      ir_sep_rw [spqrWritableInit_unpack pl halign_stor, hfc]
      dsimp only
      ir_pure_left ⟨hstor_al, hstor_bnd⟩
      have hal16 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 := by
        rw [BitVec.toNat_add]; simp at hstor_al hstor_bnd ⊢; omega
      ir_enter; ir_steps
      rw [pnCallees_symAddr_29]
      refine wpOps_loadAtomic32_at (pl.atomAddr storageAtom.id + 16#64) .full
        VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE rfl hal16 (by sep_perm) ?_
      ir_steps
      ir_branch_bv hbr115; swap
      · exfalso; simp [VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE] at hbr115
      -- B118: store c0 at ab 0 + 0, call Once::call, reload c0, check flag == 1 → B117
      ir_enter; ir_steps
      rw [pnCallees_symAddr_29, pnCallees_symAddr_30, pnCallees_symAddr_31]
      have ha16 : pl.atomAddr storageAtom.id + 8#64 + 8#64 = pl.atomAddr storageAtom.id + 16#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [ha16]
      ir_call (pnCallees_once m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        (ab 0 + 1252#64) (ab 0 + 1284#64))
      · rw [spqrCpuStorageReadyAt_hw]
        unfold SpqrCpuStorageHwReady SpqrCpuStorageReadyAt
        dsimp only
        ir_pure_left ⟨hstor_al', hstor_bnd'⟩
        ir_steps
        rw [pnCallees_symAddr_28, pnCallees_symAddr_29]
        ir_steps
        ir_branch_bv hbr118; swap
        · exfalso; simp at hbr118
        have h0_un : ptsToU32 (ab 0) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (cs[i]'(by omega)).value))) ⊢
            |==> ptsToUninit (ab 0) 4 := by
          unfold ptsToU32; exact (length_leBytes32 _).symm ▸ ptsTo_uninit_of_full _ _
        have h1252_un := ptsToU64_weaken_uninit (ab 0 + 1252#64) (ab 0 + 1284#64)
        have h1284_un := ptsToU64_weaken_uninit (ab 0 + 1284#64) 0#64
        have hpack : (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
            ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
            ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
            ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
            ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8)) ⊢
            SpqrCpuStorageHwReady pl :=
          pure_sepConj_intro_left ⟨hstor_al', hstor_bnd'⟩ Entails.rfl
        have hc0_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (cs[i]'(by omega)).value))) =
            BitVec.zeroExtend 64 (cs[i]'(by omega)).value := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          simp [BitVec.truncate_eq_setWidth, hb]
        rw [hc0_eq]
        refine VDec.IR.IRReaches.bupd ?_ (h117 _ _ _ (simdRegsOk_fmov hsc _ _ _))
        have hall := bjoin h0_un (bjoin h1252_un (bjoin h1284_un (Entails.trans hpack (bupd_intro _))))
        exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
      · exact ⟨rfl, rfl, rfl, hstor_al, hstor_bnd⟩
    | true =>
      dsimp only [SpqrOnceStorageAt, SpqrCpuStorageHwReady, SpqrCpuStorageReadyAt]
      ir_pure_left ⟨hstor_al, hstor_bnd⟩
      have hal16 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 := by
        rw [BitVec.toNat_add]; simp at hstor_al hstor_bnd ⊢; omega
      ir_sep_rw [hfc]
      ir_enter; ir_steps
      rw [pnCallees_symAddr_29]
      refine wpOps_loadAtomic32_at (pl.atomAddr storageAtom.id + 16#64) .full
        VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE rfl hal16 (by sep_perm) ?_
      ir_steps
      ir_branch_bv hbr115
      · exfalso; simp [VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE] at hbr115
      ir_enter
      rw [pnCallees_symAddr_29]
      ir_steps
      ir_branch_bv hbr116
      · exfalso; simp at hbr116
      have hpack : (ptsToU8 (pl.atomAddr storageAtom.id) .full 1#8 ∗
          ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
          ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
          ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
          ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8)) ⊢
          SpqrCpuStorageHwReady pl :=
        pure_sepConj_intro_left ⟨hstor_al, hstor_bnd⟩ Entails.rfl
      have hc0_eq : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (cs[i]'(by omega)).value) =
          BitVec.zeroExtend 64 (cs[i]'(by omega)).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [hb]
      rw [hc0_eq]
      refine VDec.IR.IRReaches.conseq ?_ (h117 v8c v9c v10c hsc)
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack) |>.trans (by sep_perm)

private theorem ir_parallel_mult_109 (k n : Nat) (ys : List GF16) (cs : List GF16)
    (rowPtr tmpPtr ptPtr : BitVec 64) (v8 v9 v10 : BitVec 128) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hys_len : ys.length = n) (hcs_len : cs.length = n) (hk : k < n) (hn65536 : n ≤ 65536)
    (hrow_bnd : rowPtr.toNat + 2 * n ≤ 2 ^ 64) (htmp_bnd : tmpPtr.toNat + 2 * n ≤ 2 ^ 64)
    (hsimd : SimdRegsOk v8 v9 v10)
    (hk126 : ∀ (v8' v9' v10' : BitVec 128), SimdRegsOk v8' v9' v10' →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 126
        [.i64 (BitVec.ofNat 64 (2 * n)), .i64 tmpPtr, .i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 n),
         .i64 24#64, .i64 ptPtr, .v128 v8', .v128 v9', .v128 v10']
        (ptsTo rowPtr .full (gf16ListLeBytes cs) ∗
         ptsTo tmpPtr .full (gf16ListLeBytes (parallelMult (ys[k]'(by omega)) cs)) ∗
         ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
         ptsToU64 (ab 0 + 116#64) .full ptPtr ∗
         ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
         ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
         ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
        (pnTailPost post)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 109
      [.i64 rowPtr, .i64 (BitVec.ofNat 64 (2 * n)), .i64 tmpPtr, .i64 ptPtr, .i64 (BitVec.ofNat 64 k),
       .i64 (BitVec.ofNat 64 n), .v128 v8, .i64 (BitVec.ofNat 64 n), .i64 24#64, .v128 v9, .v128 v10]
      (ptsTo rowPtr .full (gf16ListLeBytes cs) ∗
       ptsToUninit tmpPtr (2 * n) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       ptsToU64 (ab 0 + 116#64) .full ptPtr ∗
       ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
       ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
       ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)
      (pnTailPost post) := by
  have h2n_un : ptsToUninit tmpPtr (2 * n) = ptsToUninit tmpPtr (BitVec.ofNat 64 (2 * n)).toNat := by
    congr 1; simp; omega
  have h4k : (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  ir_enter
  ir_sep_rw [h2n_un]
  ir_call (pnCallees_memcpy m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
    .full (gf16ListLeBytes cs)) with _mcRet
  · have hpt_f := ptsTo_pt_y_focus ptPtr ys (k := k) (by omega) (by omega)
    ir_sep_rw [hpt_f]
    rw [h4k]
    ir_steps
    have hy_zext : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (ys[k]'(by omega)).value) =
        BitVec.zeroExtend 64 (ys[k]'(by omega)).value := by
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [hb]
    by_cases hn1 : n = 1
    · ir_branch_bv hbr109
      · exfalso; simp [hn1] at hbr109
      ir_sep_rw [← hpt_f]
      rw [hy_zext]
      ir_enter
      refine VDec.IR.IRReaches.conseq ?_ (ir_pmult_tail_121 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post 0 k n (ys[k]'(by omega)) cs tmpPtr ptPtr ptPtr _ _ _
        (ptsTo rowPtr .full (gf16ListLeBytes cs) ∗
         ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
         ptsToU64 (ab 0 + 116#64) .full ptPtr ∗ ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
         ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗ R)
        halign_stor hcs_len (by omega) hn65536 (simdRegsOk_fmov hsimd _ _ _)
        (fun v8e v9e v10e hse => by
          refine VDec.IR.IRReaches.conseq ?_ (hk126 v8e v9e v10e hse)
          rcases cs with _ | ⟨c0, _ | ⟨c1, _⟩⟩ <;> simp [hn1] at hcs_len
          simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, gf16ListLeBytes,
            List.flatMap_nil, List.flatMap_cons, List.append_nil, ptsTo_nil, emp_sepConj,
            parallelMult, CryptoVerification.LibsignalSpqrV1.unaccelerated.mul,
            List.getElem_cons_zero]
          rw [show (2 * 0 : Nat) = 0 from rfl, BitVec.add_zero]
          unfold ptsToU16; sep_perm))
      sep_perm
    · ir_branch_bv hbr109; swap
      · exfalso; simp only [bne_eq_false_iff_eq] at hbr109
        have := congrArg BitVec.toNat hbr109; simp at this; omega
      ir_sep_rw [← hpt_f]
      rw [hy_zext]
      -- B111: reads ab 0 + 132/148/164, writes ab 0 + 324..436 (112 B), immediately weakens back to uninit
      have h112_sp : ptsToUninit (ab 0 + 324#64) 112 =
          (ptsToUninit (ab 0 + 324#64) 16 ∗ ptsToUninit (ab 0 + 340#64) 32 ∗
           ptsToUninit (ab 0 + 372#64) 32 ∗ ptsToUninit (ab 0 + 404#64) 32) := by
        rw [show (112 : Nat) = 16 + (32 + (32 + 32)) from rfl,
            ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
            BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have h132_pair : (ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
          ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0)) =
          ptsTo (ab 0 + 132#64) .full (leBytes128 (word128OfBytesLE cst16_off270Atom.bytes 0) ++
            leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0)) := by
        unfold ptsToU128; rw [ptsTo_append (by simp), length_leBytes128, BitVec.add_assoc]; rfl
      ir_enter
      ir_sep_rw [h112_sp, h132_pair]
      ir_steps
      rw [pnCallees_symAddr_28]
      ir_sep_rw [← h132_pair]
      have h16w (a : BitVec 64) : ∀ (v : BitVec 128), ptsTo a .full (leBytes128 v) ⊢ |==> ptsToUninit a 16 :=
        fun v => (length_leBytes128 v).symm ▸ ptsTo_uninit_of_full a _
      ir_sep_rw [h16w (ab 0 + 324), h16w (ab 0 + 340), h16w (ab 0 + 340 + 16),
        h16w (ab 0 + 372), h16w (ab 0 + 372 + 16), h16w (ab 0 + 404), h16w (ab 0 + 404 + 16)]
      have h32_re (off : BitVec 64) :
          (ptsToUninit (ab 0 + off) 16 ∗ ptsToUninit (ab 0 + off + 16) 16) = ptsToUninit (ab 0 + off) 32 := by
        rw [show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide)]; rfl
      ir_sep_rw [h32_re 340, h32_re 372, h32_re 404, ← h112_sp]
      refine VDec.IR.IRReaches.conseq (by sep_perm) (ir_pmult_loop2_114 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag
        hwcapStackNeed hwcapInv ab post k n (ys[k]'(by omega)) cs tmpPtr ptPtr _ _ _ _ _ _
        (ptsTo rowPtr .full (gf16ListLeBytes cs) ∗
         ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
         ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
         ptsToUninit (ab 0 + 324#64) 112 ∗ R)
        halign_stor hcs_len (by omega) hn65536 (simdRegsOk_fmov hsimd _ _ _)
        (fun v8e v9e v10e hse => VDec.IR.IRReaches.conseq (by sep_perm) (hk126 v8e v9e v10e hse)))
  · exact ⟨by rw [gf16ListLeBytes_length, hcs_len]; simp; omega,
      by simp; omega, by simp; omega⟩

/-! ## 4. Polynomial `add_assign` (`B126..B131 → B105`) & Master Lagrange Sum (`B104..B138`) -/

private theorem ir_add_assign_126 (k n : Nat) (accCs tmpCs : List GF16)
    (sumPtr tmpPtr ptPtr : BitVec 64) (v8 v9 v10 : BitVec 128) (R : SepProp)
    (hn1 : 1 ≤ n) (hn65536 : n ≤ 65536) (htmp_len : tmpCs.length = n)
    (hacc_len : accCs.length = 0 ∨ accCs.length = n)
    (hk105 :
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 105
        [.i64 tmpPtr, .i64 (BitVec.ofNat 64 (2 * n)), .i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 n),
         .i64 24#64, .i64 ptPtr, .v128 v8, .v128 v9, .v128 v10]
        (ptsToU64 (ab 0 + 868#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 876#64) .full sumPtr ∗
         ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 n) ∗
         ptsTo sumPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs accCs tmpCs)) ∗
         ptsTo tmpPtr .full (gf16ListLeBytes tmpCs) ∗ R)
        (pnTailPost post)) :
    IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
      (pnRetPost post ab) 126
      [.i64 (BitVec.ofNat 64 (2 * n)), .i64 tmpPtr, .i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 n),
       .i64 24#64, .i64 ptPtr, .v128 v8, .v128 v9, .v128 v10]
      (ptsToU64 (ab 0 + 868#64) .full (BitVec.ofNat 64 n) ∗
       ptsToU64 (ab 0 + 876#64) .full sumPtr ∗
       ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 accCs.length) ∗
       (if accCs.length = 0 then ptsToUninit sumPtr (2 * n) else ptsTo sumPtr .full (gf16ListLeBytes accCs)) ∗
       ptsTo tmpPtr .full (gf16ListLeBytes tmpCs) ∗ R)
      (pnTailPost post) := by
  ir_enter; ir_steps
  rcases hacc_len with h0 | hn
  · -- First row (`accCs = []`): copy `tmpCs` into `sumPtr` via B128 → B129 → B130
    have hacc_nil : accCs = [] := List.eq_nil_of_length_eq_zero h0
    subst hacc_nil
    simp only [List.length_nil, ↓reduceIte]
    suffices hcopy : ∀ (rem i : Nat), 1 ≤ rem → i + rem = n →
        IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
          (pnRetPost post ab) 128
          [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 i), .i64 tmpPtr,
           .i64 (BitVec.ofNat 64 (2 * rem)), .i64 (BitVec.ofNat 64 (2 * n)),
           .i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 n), .i64 24#64, .i64 ptPtr,
           .v128 v8, .v128 v9, .v128 v10]
          (ptsToU64 (ab 0 + 868#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (ab 0 + 876#64) .full sumPtr ∗
           ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 i) ∗
           ptsTo sumPtr .full (gf16ListLeBytes (tmpCs.take i)) ∗
           ptsToUninit (sumPtr + BitVec.ofNat 64 (2 * i)) (2 * rem) ∗
           ptsTo tmpPtr .full (gf16ListLeBytes tmpCs) ∗ R)
          (pnTailPost post) by
      refine VDec.IR.IRReaches.conseq ?_ (hcopy n 0 hn1 (by omega))
      simp [gf16ListLeBytes, ptsTo_nil]; sep_perm
    intro rem; induction rem with
    | zero => intro _ h1; omega
    | succ rem' ih =>
      intro i _ hsum
      have h2i : (BitVec.ofNat 64 i <<< 1) = BitVec.ofNat 64 (2 * i) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
      have htf := ptsTo_gf16_focus tmpPtr tmpCs (i := i) (by omega) (by omega)
      have hun_sp : ptsToUninit (sumPtr + BitVec.ofNat 64 (2 * i)) (2 * (rem' + 1)) =
          (ptsToUninit (sumPtr + BitVec.ofNat 64 (2 * i)) 2 ∗
           ptsToUninit (sumPtr + BitVec.ofNat 64 (2 * (i + 1))) (2 * rem')) := by
        rw [show 2 * (rem' + 1) = 2 + 2 * rem' by omega, ptsToUninit_add (by omega),
            BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
            ← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]
      ir_enter
      ir_branch_bv hbr128
      · exfalso; simp only [decide_eq_true_eq] at hbr128; exact Nat.lt_irrefl _ hbr128
      ir_enter
      ir_sep_rw [htf]
      ir_steps
      ir_branch_bv hbr129
      · exfalso; simp only [beq_iff_eq] at hbr129
        have := congrArg BitVec.toNat hbr129; simp at this; omega
      ir_enter
      ir_sep_rw [hun_sp]
      ir_steps
      have htr : (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (tmpCs[i]'(by omega)).value)).truncate 16 =
          (tmpCs[i]'(by omega)).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [BitVec.truncate_eq_setWidth, hb]
      rw [htr]
      have hjoin_s :
          (ptsTo sumPtr .full (gf16ListLeBytes (tmpCs.take i)) ∗
           ptsToU16 (sumPtr + BitVec.ofNat 64 (2 * i)) .full (tmpCs[i]'(by omega)).value) =
          ptsTo sumPtr .full (gf16ListLeBytes (tmpCs.take (i + 1))) := by
        rw [List.take_succ_eq_append_getElem (by omega), gf16ListLeBytes_append,
            ptsTo_append (by simp [gf16ListLeBytes_length]; omega),
            gf16ListLeBytes_length, List.length_take_of_le (by omega), show i * 2 = 2 * i by omega]
        simp [gf16ListLeBytes, ptsToU16]
      have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      rw [hi1]
      cases rem' with
      | zero =>
        ir_branch_bv hbr130
        · exfalso; simp at hbr130
        ir_enter
        have hadd_nil : Poly.addAssignCoeffs [] tmpCs = tmpCs := by cases tmpCs <;> rfl
        rw [show i + 1 = n by omega] at hjoin_s htf ⊢
        rw [show tmpCs.take n = tmpCs from List.take_of_length_le (by omega)] at hjoin_s
        refine VDec.IR.IRReaches.conseq ?_ hk105
        rw [hadd_nil, htf, ← hjoin_s, show 2 * 0 = 0 from rfl, ptsToUninit_zero]; sep_perm
      | succ rem'' =>
        have hsub2 : BitVec.ofNat 64 (2 * (rem'' + 1 + 1)) - 2#64 = BitVec.ofNat 64 (2 * (rem'' + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
        ir_branch_bv hbr130; swap
        · exfalso; simp only [bne_eq_false_iff_eq] at hbr130
          have := congrArg BitVec.toNat hbr130; simp at this; omega
        rw [hsub2]
        refine VDec.IR.IRReaches.conseq ?_ (ih (i + 1) (by omega) (by omega))
        rw [htf, ← hjoin_s]; sep_perm
  · -- Subsequent rows (`accCs.length = n`): XOR in-place via B128 → B127
    rw [hn]; simp only [show n ≠ 0 by omega, ↓reduceIte]
    suffices hxor : ∀ (rem i : Nat), 1 ≤ rem → i + rem = n →
        IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
          (pnRetPost post ab) 128
          [.i64 (BitVec.ofNat 64 i), .i64 (BitVec.ofNat 64 n), .i64 tmpPtr,
           .i64 (BitVec.ofNat 64 (2 * rem)), .i64 (BitVec.ofNat 64 (2 * n)),
           .i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 n), .i64 24#64, .i64 ptPtr,
           .v128 v8, .v128 v9, .v128 v10]
          (ptsToU64 (ab 0 + 868#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (ab 0 + 876#64) .full sumPtr ∗
           ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 n) ∗
           ptsTo sumPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i) ++ accCs.drop i)) ∗
           ptsTo tmpPtr .full (gf16ListLeBytes tmpCs) ∗ R)
          (pnTailPost post) by
      refine VDec.IR.IRReaches.conseq ?_ (hxor n 0 hn1 (by omega))
      simp [Poly.addAssignCoeffs]; sep_perm
    intro rem; induction rem with
    | zero => intro _ h1; omega
    | succ rem' ih =>
      intro i _ hsum
      let curS := Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i) ++ accCs.drop i
      have hpre_len : (Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i)).length = i := by
        rw [addAssignCoeffs_length_eq _ _ (.inr (by simp [hn, htmp_len])), List.length_take_of_le (by omega)]
      have hcur_len : curS.length = n := by simp [curS, hpre_len, hn]; omega
      have hcur_i : curS[i]'(by omega) = accCs[i]'(by omega) := by
        simp [curS, List.getElem_append_right (by omega : hpre_len ▸ Nat.le_refl _), hpre_len]
      have hcur_take : curS.take i = Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i) := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hcur_drop : curS.drop (i + 1) = accCs.drop (i + 1) := by
        dsimp only [curS]
        rw [List.drop_append, hpre_len, show i + 1 - i = 1 by omega,
            List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
            show i + 1 = 1 + i by omega]
      have hsf : ptsTo sumPtr .full (gf16ListLeBytes curS) =
          (ptsTo sumPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i))) ∗
           ptsToU16 (sumPtr + BitVec.ofNat 64 (2 * i)) .full (accCs[i]'(by omega)).value ∗
           ptsTo (sumPtr + BitVec.ofNat 64 (2 * (i + 1))) .full (gf16ListLeBytes (accCs.drop (i + 1)))) := by
        have h := ptsTo_gf16_focus sumPtr curS (i := i) (by omega) (by omega)
        rw [hcur_i, hcur_take, hcur_drop] at h; exact h
      have htf := ptsTo_gf16_focus tmpPtr tmpCs (i := i) (by omega) (by omega)
      ir_enter
      ir_branch_bv hbr128; swap
      · exfalso; simp only [decide_eq_false_iff_not] at hbr128
        exact hbr128 (by simp; omega)
      ir_enter
      ir_sep_rw [hsf, htf]
      ir_steps
      have hxor_val : (BitVec.zeroExtend 32 (accCs[i]'(by omega)).value ^^^
          BitVec.zeroExtend 32 (tmpCs[i]'(by omega)).value).truncate 16 =
          (GF16.add (accCs[i]'(by omega)) (tmpCs[i]'(by omega))).value := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp [GF16.add, BitVec.truncate_eq_setWidth, hb]
      rw [hxor_val]
      have hjoin_s :
          (ptsTo sumPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs (accCs.take i) (tmpCs.take i))) ∗
           ptsToU16 (sumPtr + BitVec.ofNat 64 (2 * i)) .full (GF16.add (accCs[i]'(by omega)) (tmpCs[i]'(by omega))).value ∗
           ptsTo (sumPtr + BitVec.ofNat 64 (2 * (i + 1))) .full (gf16ListLeBytes (accCs.drop (i + 1)))) =
          ptsTo sumPtr .full (gf16ListLeBytes (Poly.addAssignCoeffs (accCs.take (i + 1)) (tmpCs.take (i + 1)) ++ accCs.drop (i + 1))) := by
        rw [← addAssignCoeffs_take_succ accCs tmpCs (by omega) (by omega), List.append_assoc, gf16ListLeBytes_append,
            ptsTo_append (by simp [gf16ListLeBytes_length, hpre_len]; omega),
            gf16ListLeBytes_length, hpre_len, show i * 2 = 2 * i by omega]
        congr 1
        rw [gf16ListLeBytes_append, ptsTo_append (by simp [gf16ListLeBytes_length]; omega),
            gf16ListLeBytes_length, show ([GF16.add _ _] : List GF16).length * 2 = 2 by rfl,
            show (sumPtr + BitVec.ofNat 64 (2 * i)) + 2#64 = sumPtr + BitVec.ofNat 64 (2 * (i + 1)) by
              rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
                  ← BitVec.ofNat_add, show 2 * i + 2 = 2 * (i + 1) by omega]]
        simp [gf16ListLeBytes, ptsToU16]
      cases rem' with
      | zero =>
        ir_branch_bv hbr127; swap
        · exfalso; simp at hbr127
        have hfin : Poly.addAssignCoeffs (accCs.take (i + 1)) (tmpCs.take (i + 1)) ++ accCs.drop (i + 1) =
            Poly.addAssignCoeffs accCs tmpCs := by
          rw [show i + 1 = n by omega, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
              List.drop_of_length_le (by omega), List.append_nil]
        rw [hfin] at hjoin_s
        refine VDec.IR.IRReaches.conseq ?_ hk105
        rw [htf, ← hjoin_s]; sep_perm
      | succ rem'' =>
        have hsub2 : BitVec.ofNat 64 (2 * (rem'' + 1 + 1)) - 2#64 = BitVec.ofNat 64 (2 * (rem'' + 1)) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
        have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        ir_branch_bv hbr127
        · exfalso; simp only [beq_iff_eq] at hbr127
          have := congrArg BitVec.toNat hbr127; simp at this; omega
        rw [hsub2, hi1]
        refine VDec.IR.IRReaches.conseq ?_ (ih (i + 1) (by omega) (by omega))
        rw [htf, ← hjoin_s]; sep_perm

set_option maxHeartbeats 600000 in
/-- Master Lagrange-sum theorem (`B104..B138 → B139`), directly discharging `BasisDoneCont`. -/
theorem ir_lagrange_sum_104 (j : Nat) (selfPtr ptPtr : BitVec 64) (ys : List GF16)
    (pa sa : Nat) (R : SepProp)
    (halign_stor : (pl.atomAddr storageAtom.id).toNat % 8 = 0)
    (hj : j < 16) (hn1 : 1 ≤ ys.length) (hn65536 : ys.length ≤ 65536)
    (hpa_sum : lagrangeSumPhysCost ys.length ≤ pa - LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables.basisMaxPhysCost ys.length)
    (hsa_sum : lagrangeSumSlotsCost ys.length ≤ sa - LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables.basisMaxSlotsCost ys.length)
    (hcont : SlotWritebackCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j selfPtr ys
      (pa - LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables.basisMaxPhysCost ys.length - lagrangeSumPhysCost ys.length)
      (sa - LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables.basisMaxSlotsCost ys.length - lagrangeSumSlotsCost ys.length)
      (ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
       ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 116#64) 8 ∗
       ptsToUninit (ab 0 + 268#64) 8 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
       ptsToUninit (ab 0 + 868#64) 24 ∗ ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R)) :
    BasisDoneCont m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      ab post j ys ptPtr pa sa
      (ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
       ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 ys.length) ∗
       ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
       ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
       ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
       ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 116#64) 8 ∗
       ptsToUninit (ab 0 + 268#64) 8 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
       ptsToUninit (ab 0 + 852#64) 16 ∗ ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
       DummyPoly1Own m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) ∗
       ptsTo ptPtr .full (ptListLeBytes (PolyEncoder.enumeratePts 0 ys)) ∗
       OptPtVecBlock m.Block ptPtr ys.length ∗
       RODataAtomLoaded reduceBytesAtom pl ∗
       ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗ R) := by
  intro basisPtr sumPtr v8 v9 v10 hsimd hb_ne _hb_al _hb_bnd hs_ne hs_al hs_bnd
  let n := ys.length
  let pts := PolyEncoder.enumeratePts 0 ys
  let basis := completeBasisPolys pts
  have hpts_len : pts.length = n := enumeratePts_length 0 ys
  have hbasis_len : basis.length = n := by
    dsimp only [basis]; rw [(completeBasisPolys_lengths pts).1, hpts_len]
  have hbasis_each : ∀ p ∈ basis, p.coefficients.length = n := by
    intro p hp; have h := (completeBasisPolys_lengths pts).2 p hp; rw [hpts_len] at h; exact h
  let pBase := pa - LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables.basisMaxPhysCost n
  let sBase := sa - LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecTables.basisMaxSlotsCost n
  let pEnd := pBase - lagrangeSumPhysCost n
  let sEnd := sBase - lagrangeSumSlotsCost n
  -- Step 1: B133..B138 basis cleanup → B139
  have h133 : ∀ (v8f v9f v10f : BitVec 128), SimdRegsOk v8f v9f v10f →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 133
        [.i64 basisPtr, .i64 (BitVec.ofNat 64 n), .i64 24#64, .i64 ptPtr,
         .v128 0x80008000800080008000800080008#128, .v128 v9f, .v128 v10f, .v128 v8f]
        (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
         ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
         ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 116#64) .full ptPtr ∗
         ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
         ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 268#64) .full basisPtr ∗
         ptsToU64 (ab 0 + 868#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 876#64) .full sumPtr ∗
         ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 n) ∗
         ptsToUninit (ab 0 + 852#64) 16 ∗
         PolySliceOwn m.Block basisPtr .full basis ∗ m.Block basisPtr (24 * n) ∗
         ptsTo sumPtr .full (gf16ListLeBytes (fromCompletePointsVal ys).coefficients) ∗ m.Block sumPtr (2 * n) ∗
         DummyPoly1Own m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) ∗
         ptsTo ptPtr .full (ptListLeBytes pts) ∗ OptPtVecBlock m.Block ptPtr n ∗
         ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
         ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
         ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap pEnd sEnd ∗ R)
        (pnTailPost post) := by
    intro v8f v9f v10f hsf
    ir_enter; ir_steps
    -- Loop B135..B136..B134 freeing each basis[i] buffer
    suffices hfree_basis : ∀ (rem i : Nat) (v8b v9b v10b : BitVec 128),
        1 ≤ rem → i + rem = n → SimdRegsOk v8b v9b v10b →
        IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
          (pnRetPost post ab) 135
          [.i64 (basisPtr + BitVec.ofNat 64 (24 * i) + 8#64), .i64 (BitVec.ofNat 64 rem),
           .i64 (BitVec.ofNat 64 n), .i64 basisPtr, .i64 24#64, .i64 ptPtr,
           .i64 0x7ffffffffffffffe#64, .v128 0x80008000800080008000800080008#128,
           .v128 v9b, .v128 v10b, .v128 v8b]
          (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
           ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
           ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (ab 0 + 116#64) .full ptPtr ∗
           ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
           ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (ab 0 + 268#64) .full basisPtr ∗
           ptsToU64 (ab 0 + 868#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (ab 0 + 876#64) .full sumPtr ∗
           ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 n) ∗
           ptsTo (ab 0 + 852#64) .full (leBytes128 (BitVec.ofNat 64 n ++ sumPtr)) ∗
           ptsToUninit basisPtr (24 * i) ∗
           PolySliceOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * i)) .full (basis.drop i) ∗
           m.Block basisPtr (24 * n) ∗
           ptsTo sumPtr .full (gf16ListLeBytes (fromCompletePointsVal ys).coefficients) ∗ m.Block sumPtr (2 * n) ∗
           DummyPoly1Own m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) ∗
           ptsTo ptPtr .full (ptListLeBytes pts) ∗ OptPtVecBlock m.Block ptPtr n ∗
           ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
           ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
           ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
           ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
           RODataAtomLoaded reduceBytesAtom pl ∗
           ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
           m.Heap pEnd sEnd ∗ R)
          (pnTailPost post) by
      have h0 := hfree_basis n 0 v8f v9f v10f hn1 (by omega) hsf
      simp only [Nat.mul_zero, BitVec.add_zero, ptsToUninit_zero, List.drop_zero] at h0
      exact VDec.IR.IRReaches.conseq (by sep_perm) h0
    intro rem; induction rem with
    | zero => intro _ _ _ _ h1; omega
    | succ rem' ih =>
      intro i v8b v9b v10b _ hsum hsb
      have hdrop_eq : basis.drop i = basis[i]'(by omega) :: basis.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop_eq, PolySliceOwn, PolyOwn, SpqrFlatVecOwn]
      ir_exists rCap; ir_exists rPtr; dsimp only
      ir_pure_left ⟨_hsl_b, _hlen_d, hle_c, hcap_max, _hcap_m, hr_ne, _hr_al, _hr_bnd⟩
      have hm8 : (basisPtr + BitVec.ofNat 64 (24 * i) + 8#64) + 0xfffffffffffffff8#64 =
          basisPtr + BitVec.ofNat 64 (24 * i) := by
        rw [BitVec.add_assoc, show (8#64 + 0xfffffffffffffff8#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      have hblen : (basis[i]'(by omega)).coefficients.length = n := hbasis_each _ (List.getElem_mem _)
      have hcap_pos : 1 ≤ rCap := by rw [gf16ListLeBytes_length, hblen] at hle_c; omega
      simp only [show rCap ≠ 0 by omega, ↓reduceIte]
      have hnext_slot : (basisPtr + BitVec.ofNat 64 (24 * i)) + 24#64 = basisPtr + BitVec.ofNat 64 (24 * (i + 1)) := by
        rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
            ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]
      rw [hnext_slot]
      ir_enter; ir_steps
      ir_branch_bv hbr135
      · exfalso; simp only [beq_iff_eq] at hbr135
        have := congrArg BitVec.toNat hbr135; simp at hcap_max this; omega
      ir_enter; ir_steps
      have hrow_un : (ptsTo rPtr .full (gf16ListLeBytes (basis[i]'(by omega)).coefficients) ∗
          ptsToUninit (rPtr + BitVec.ofNat 64 ((gf16ListLeBytes (basis[i]'(by omega)).coefficients).length / 2 * 2))
            ((rCap - (gf16ListLeBytes (basis[i]'(by omega)).coefficients).length / 2) * 2)) ⊢
          |==> ptsToUninit rPtr (rCap * 2) := by
        have hl : (gf16ListLeBytes (basis[i]'(by omega)).coefficients).length = 2 * n := by
          rw [gf16ListLeBytes_length, hblen]; omega
        rw [hl, show 2 * n / 2 = n by omega, show n * 2 = 2 * n by omega,
            show (rCap - n) * 2 = rCap * 2 - 2 * n by omega]
        have hsp : ptsToUninit rPtr (rCap * 2) =
            (ptsToUninit rPtr (2 * n) ∗ ptsToUninit (rPtr + BitVec.ofNat 64 (2 * n)) (rCap * 2 - 2 * n)) := by
          conv_lhs => rw [show rCap * 2 = 2 * n + (rCap * 2 - 2 * n) by omega, ptsToUninit_add (by omega)]
        rw [hsp]; exact bjoin (ptsTo_weaken_uninit rPtr _ (2 * n) hl) (bupd_intro _)
      have h2rcap : (BitVec.ofNat 64 rCap <<< 1).toNat = rCap * 2 := by
        simp [BitVec.toNat_shiftLeft] at hcap_max ⊢; omega
      ir_sep_rw [hrow_un]
      ir_call (pnCallees_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
        rPtr (rCap * 2) pEnd sEnd)
      · ir_sep_rw [m.Heap_mono (phys' := pEnd) (phys := pEnd + freePhysRefund (rCap * 2))
          (slots' := sEnd) (slots := sEnd) (Nat.le_add_right _ _) (Nat.le_refl _)]
        ir_steps; ir_enter
        have hslot_un : (ptsToUninit basisPtr (24 * i) ∗
            ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * i) + 8#64) .full rPtr ∗
            ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * i) + 16#64) .full
              (BitVec.ofNat 64 ((gf16ListLeBytes (basis[i]'(by omega)).coefficients).length / 2))) ⊢
            |==> ptsToUninit basisPtr (24 * (i + 1)) := by
          rw [show 24 * (i + 1) = 24 * i + 24 by omega, ptsToUninit_add (by omega)]
          exact bjoin (bupd_intro _) (ptsToU64_3_weaken_uninit _ _ _ _)
        cases rem' with
        | zero =>
          ir_branch_bv hbr134; swap
          · exfalso; simp at hbr134
          -- B137 → B138: dealloc basisPtr (24 * n), jump B139
          ir_enter; ir_steps
          ir_branch_bv hbr137
          · exfalso; simp only [beq_iff_eq] at hbr137
            have := congrArg BitVec.toNat hbr137; simp at this; omega
          ir_enter
          have h24n : ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3 : BitVec 64) = BitVec.ofNat 64 (24 * n) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_shiftLeft, BitVec.toNat_add]; omega
          rw [h24n]
          ir_sep_rw [hslot_un]
          rw [show i + 1 = n by omega, List.drop_of_length_le (by omega), PolySliceOwn]
          ir_call (pnCallees_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
            basisPtr (24 * n) pEnd sEnd)
          · ir_sep_rw [m.Heap_mono (phys' := pEnd) (phys := pEnd + freePhysRefund (24 * n))
              (slots' := sEnd) (slots := sEnd) (Nat.le_add_right _ _) (Nat.le_refl _)]
            ir_steps
            have h868_back : (ptsToU64 (ab 0 + 868#64) .full (BitVec.ofNat 64 n) ∗
                ptsToU64 (ab 0 + 876#64) .full sumPtr ∗
                ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 n)) ⊢
                |==> ptsToUninit (ab 0 + 868#64) 24 := by
              have h := ptsToU64_3_weaken_uninit (ab 0 + 868#64) (BitVec.ofNat 64 n) sumPtr (BitVec.ofNat 64 n)
              rw [BitVec.add_assoc, BitVec.add_assoc] at h; exact h
            have h28_un := ptsToU64_weaken_uninit (ab 0 + 28#64) (BitVec.ofNat 64 n)
            have h116_un := ptsToU64_weaken_uninit (ab 0 + 116#64) ptPtr
            have h268_un := ptsToU64_weaken_uninit (ab 0 + 268#64) basisPtr
            ir_sep_rw [h868_back, h28_un, h116_un, h268_un]
            refine VDec.IR.IRReaches.conseq ?_ (ir_slot_writeback_139 m allocSN deallocSN reallocSN
              lseAddr dqLse lseFlag hwcapStackNeed hwcapInv ab post j selfPtr ptPtr sumPtr ys
              _ _ _ pEnd sEnd _ hj hn65536 ?_
              (by simp only [show ys.length ≠ 0 by omega, ↓reduceIte]; exact ⟨hs_ne, hs_al, hs_bnd⟩) hcont)
            · simp only [show ys.length ≠ 0 by omega, ↓reduceIte]; sep_perm
            · rcases hsb with ⟨h8, h9, h10⟩
              exact ⟨by simp only [trunc64_fmov, h8], by simp only [trunc64_fmov, h9], by simp only [trunc64_fmov, h10]⟩
        | succ rem'' =>
          have hsub1 : BitVec.ofNat 64 (rem'' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem'' + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp; omega
          have hp_next : (basisPtr + BitVec.ofNat 64 (24 * i) + 8#64) + 24#64 =
              basisPtr + BitVec.ofNat 64 (24 * (i + 1)) + 8#64 := by
            rw [BitVec.add_assoc (basisPtr + BitVec.ofNat 64 (24 * i)), show (8#64 + 24#64 : BitVec 64) = 24#64 + 8#64 from rfl,
                ← BitVec.add_assoc (basisPtr + BitVec.ofNat 64 (24 * i)), hnext_slot]
          ir_branch_bv hbr134
          · exfalso; simp only [beq_iff_eq] at hbr134
            have := congrArg BitVec.toNat hbr134; simp at this; omega
          rw [hsub1, hp_next]
          refine VDec.IR.IRReaches.bupd ?_ (ih (i + 1) _ _ _ (by omega) (by omega) (simdRegsOk_fmov hsb _ _ _))
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono_left _ hslot_un) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))
  -- Step 2: B104 setup + outer loop B107..B108..B109..B126..B105..B106
  have h868_sp : ptsToUninit (ab 0 + 868#64) 24 =
      (ptsToUninit (ab 0 + 868#64) 8 ∗ ptsToUninit (ab 0 + 876#64) 8 ∗ ptsToUninit (ab 0 + 884#64) 8) := by
    rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        BitVec.add_assoc, BitVec.add_assoc]; rfl
  ir_enter
  ir_sep_rw [h868_sp]
  ir_steps
  -- Loop invariant for B107 (k = 0..n-1)
  let accAt : Nat → Poly := fun k =>
    ((pts.zip basis).take k).foldl (fun out (pt, poly) => out.addAssign (poly.multAssign pt.y)) (Poly.zero n)
  have hacc_len : ∀ k ≤ n, (accAt k).coefficients.length = 0 ∨ (accAt k).coefficients.length = n := by
    intro k hk; induction k with
    | zero => left; rfl
    | succ k' ih =>
      right
      have hzip_len : (pts.zip basis).length = n := by simp [hpts_len, hbasis_len]
      have htk : (pts.zip basis).take (k' + 1) = (pts.zip basis).take k' ++ [(pts[k']'(by omega), basis[k']'(by omega))] := by
        rw [List.take_succ_eq_append_getElem (by omega)]; simp
      change (Poly.coefficients (((pts.zip basis).take (k' + 1)).foldl _ _)).length = n
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [Poly.addAssign, Poly.multAssign]
      have hp : (parallelMult (pts[k']'(by omega)).y (basis[k']'(by omega)).coefficients).length = n := by
        rw [parallelMult_length]; exact hbasis_each _ (List.getElem_mem _)
      rw [addAssignCoeffs_length_eq _ _ (hp ▸ ih (by omega)), hp]
  have hacc_fin : accAt n = fromCompletePointsVal ys := by
    have hzip_len : (pts.zip basis).length = n := by simp [hpts_len, hbasis_len]
    dsimp only [accAt, fromCompletePointsVal, Poly.lagrangeSum]
    rw [List.take_of_length_le (by omega), hpts_len]
  suffices houter : ∀ (rem k : Nat) (v8c v9c v10c : BitVec 128),
      1 ≤ rem → k + rem = n → SimdRegsOk v8c v9c v10c →
      IRReaches pnIR (pnCallees m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv) ab
        (pnRetPost post ab) 107
        [.i64 (BitVec.ofNat 64 k), .i64 24#64, .i64 basisPtr, .i64 (BitVec.ofNat 64 n),
         .i64 ptPtr, .v128 v8c, .v128 0x80008000800080008000800080008#128, .v128 v9c, .v128 v10c]
        (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
         ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
         ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 116#64) .full ptPtr ∗
         ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
         ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 268#64) .full basisPtr ∗
         ptsToU64 (ab 0 + 868#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (ab 0 + 876#64) .full sumPtr ∗
         ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 (accAt k).coefficients.length) ∗
         ptsToUninit (ab 0 + 852#64) 16 ∗
         PolySliceOwn m.Block basisPtr .full basis ∗ m.Block basisPtr (24 * n) ∗
         (if (accAt k).coefficients.length = 0 then ptsToUninit sumPtr (2 * n)
          else ptsTo sumPtr .full (gf16ListLeBytes (accAt k).coefficients)) ∗
         m.Block sumPtr (2 * n) ∗
         DummyPoly1Own m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) ∗
         ptsTo ptPtr .full (ptListLeBytes pts) ∗ OptPtVecBlock m.Block ptPtr n ∗
         ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
         ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
         ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
         ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
         RODataAtomLoaded reduceBytesAtom pl ∗
         ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
         m.Heap (pEnd + rem * mallocPhysCost (2 * n)) (sEnd + rem * mallocSlotsCost (2 * n)) ∗ R)
        (pnTailPost post) by
    refine VDec.IR.IRReaches.conseq ?_ (houter n 0 v8 v9 v10 hn1 (by omega) hsimd)
    have hpe : pEnd + n * mallocPhysCost (2 * n) ≤ pBase := by
      dsimp only [pEnd, pBase, n, lagrangeSumPhysCost] at hpa_sum ⊢; omega
    have hse : sEnd + n * mallocSlotsCost (2 * n) ≤ sBase := by
      dsimp only [sEnd, sBase, n, lagrangeSumSlotsCost] at hsa_sum ⊢; omega
    have hm := m.Heap_mono hpe hse
    simp only [accAt, List.take_zero, List.foldl_nil, Poly.zero, List.length_nil, ↓reduceIte]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ hm) |>.trans (by sep_perm)
  intro rem; induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro k v8c v9c v10c _ hsum hsc
    have hk_lt : k < n := by omega
    have hbf : PolySliceOwn m.Block basisPtr .full basis =
        (PolySliceOwn m.Block basisPtr .full (basis.take k) ∗
         PolyOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * k)) .full (basis[k]'(by omega)) ∗
         PolySliceOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * (k + 1))) .full (basis.drop (k + 1))) :=
      polySliceOwn_focus m.Block basisPtr .full basis (by omega)
    have hbk_len : (basis[k]'(by omega)).coefficients.length = n := hbasis_each _ (List.getElem_mem _)
    have hpt_y : (pts[k]'(by omega)).y = ys[k]'(by omega) := by
      have hgen : ∀ (s : Nat) (xs : List GF16) (i : Nat) (hi : i < xs.length),
          ((PolyEncoder.enumeratePts s xs)[i]'(by rw [enumeratePts_length]; exact hi)).y = xs[i]'hi := by
        intro s xs; induction xs generalizing s with
        | nil => intro i hi; simp at hi
        | cons x xs ih => intro i hi; cases i with
          | zero => rfl
          | succ i' => exact ih (s + 1) i' (by simp at hi; omega)
      exact hgen 0 ys k hk_lt
    have hacc_step : accAt (k + 1) = (accAt k).addAssign ((basis[k]'(by omega)).multAssign (ys[k]'(by omega))) := by
      have hzip_len : (pts.zip basis).length = n := by simp [hpts_len, hbasis_len]
      have htk : (pts.zip basis).take (k + 1) = (pts.zip basis).take k ++ [(pts[k]'(by omega), basis[k]'(by omega))] := by
        rw [List.take_succ_eq_append_getElem (by omega)]; simp
      dsimp only [accAt]
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, hpt_y]
    ir_sep_rw [hbf]
    unfold PolyOwn SpqrFlatVecOwn
    ir_exists rCap; ir_exists rowPtr; dsimp only
    ir_pure_left ⟨hsl_b, hlen_d, hle_c, hcap_max, hcap_m, hrow_ne, hrow_al, hrow_bnd⟩
    have hbytes_len : (gf16ListLeBytes (basis[k]'(by omega)).coefficients).length = 2 * n := by
      rw [gf16ListLeBytes_length, hbk_len]; omega
    have hdiv2 : (gf16ListLeBytes (basis[k]'(by omega)).coefficients).length / 2 = n := by rw [hbytes_len]; omega
    rw [hdiv2]
    ir_enter; ir_steps
    ir_branch_bv hbr107
    · exfalso; simp only [beq_iff_eq] at hbr107
      have := congrArg BitVec.toNat hbr107; simp at this; omega
    ir_enter; ir_steps
    ir_call (pnCallees_noAlloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv)
    ir_steps
    have h2n_shl : (BitVec.ofNat 64 n <<< 1 : BitVec 64) = BitVec.ofNat 64 (2 * n) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    rw [h2n_shl]
    have h2n_nat : (BitVec.ofNat 64 (2 * n)).toNat = 2 * n := by simp; omega
    ir_call (pnCallees_alloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
      (pEnd + (rem' + 1) * mallocPhysCost (2 * n)) (sEnd + (rem' + 1) * mallocSlotsCost (2 * n))) with tmpPtr
    · ir_pure_left ⟨htmp_ne, _htmp_al, htmp_bnd⟩
      rw [h2n_nat] at htmp_bnd ⊢
      ir_steps
      ir_branch_bv hbr108
      · exfalso; simp only [beq_iff_eq] at hbr108; exact htmp_ne hbr108
      have hk_b : k < basis.length := by omega
      have hr_pos : rCap ≠ 0 := by rw [hbytes_len] at hle_c; omega
      simp only [hr_pos, ↓reduceIte]
      have hpoly_i :
          (ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k)) .full (BitVec.ofNat 64 rCap) ∗
           ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 8#64) .full rowPtr ∗
           ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 16#64) .full (BitVec.ofNat 64 n) ∗
           ptsTo rowPtr .full (gf16ListLeBytes (basis[k]'hk_b).coefficients) ∗
           ptsToUninit (rowPtr + BitVec.ofNat 64 (n * 2)) ((rCap - n) * 2) ∗
           m.Block rowPtr (rCap * 2)) ⊢
          PolyOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * k)) .full (basis[k]'hk_b) := by
        unfold PolyOwn SpqrFlatVecOwn
        refine Entails.trans ?_ (sepExists_intro _ rCap)
        refine Entails.trans ?_ (sepExists_intro _ rowPtr)
        dsimp only; rw [hdiv2]; simp only [hr_pos, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hsl_b, by rw [← hdiv2]; exact hlen_d, by rw [← hdiv2]; exact hle_c,
          hcap_max, hcap_m, hrow_ne, hrow_al, hrow_bnd⟩ (by sep_perm)
      have hrepack_basis :
          (PolySliceOwn m.Block basisPtr .full (basis.take k) ∗
           ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k)) .full (BitVec.ofNat 64 rCap) ∗
           ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 8#64) .full rowPtr ∗
           ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 16#64) .full (BitVec.ofNat 64 n) ∗
           ptsTo rowPtr .full (gf16ListLeBytes (basis[k]'hk_b).coefficients) ∗
           ptsToUninit (rowPtr + BitVec.ofNat 64 (n * 2)) ((rCap - n) * 2) ∗
           m.Block rowPtr (rCap * 2) ∗
           PolySliceOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * (k + 1))) .full (basis.drop (k + 1))) ⊢
          PolySliceOwn m.Block basisPtr .full basis := by
        rw [hbf]
        exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hpoly_i))
      have hp_dec : pEnd + (rem' + 1) * mallocPhysCost (2 * n) - mallocPhysCost (2 * n) =
          pEnd + rem' * mallocPhysCost (2 * n) := by simp [Nat.add_mul]; omega
      have hs_dec : sEnd + (rem' + 1) * mallocSlotsCost (2 * n) - mallocSlotsCost (2 * n) =
          sEnd + rem' * mallocSlotsCost (2 * n) := by simp [Nat.add_mul]; omega
      rw [hp_dec, hs_dec]
      refine VDec.IR.IRReaches.conseq ?_
        (ir_parallel_mult_109 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
          ab post k n ys (basis[k]'hk_b).coefficients rowPtr tmpPtr ptPtr _ _ _
          (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
           ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
           ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
           ptsToU64 (ab 0 + 268#64) .full basisPtr ∗
           ptsToU64 (ab 0 + 868#64) .full (BitVec.ofNat 64 n) ∗
           ptsToU64 (ab 0 + 876#64) .full sumPtr ∗
           ptsToU64 (ab 0 + 884#64) .full (BitVec.ofNat 64 (accAt k).coefficients.length) ∗
           ptsToUninit (ab 0 + 852#64) 16 ∗
           PolySliceOwn m.Block basisPtr .full (basis.take k) ∗
           ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k)) .full (BitVec.ofNat 64 rCap) ∗
           ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 8#64) .full rowPtr ∗
           ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 16#64) .full (BitVec.ofNat 64 n) ∗
           ptsToUninit (rowPtr + BitVec.ofNat 64 (n * 2)) ((rCap - n) * 2) ∗
           m.Block rowPtr (rCap * 2) ∗
           PolySliceOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * (k + 1))) .full (basis.drop (k + 1)) ∗
           m.Block basisPtr (24 * n) ∗
           (if (accAt k).coefficients.length = 0 then ptsToUninit sumPtr (2 * n)
            else ptsTo sumPtr .full (gf16ListLeBytes (accAt k).coefficients)) ∗
           m.Block sumPtr (2 * n) ∗ m.Block tmpPtr (2 * n) ∗
           DummyPoly1Own m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) ∗
           OptPtVecBlock m.Block ptPtr n ∗
           m.Heap (pEnd + rem' * mallocPhysCost (2 * n)) (sEnd + rem' * mallocSlotsCost (2 * n)) ∗ R)
          halign_stor rfl hbk_len hk_lt hn65536
          (by rw [hbytes_len] at hle_c; omega) htmp_bnd.2 (simdRegsOk_fmov hsc _ _ _)
          (fun v8p v9p v10p hsp => by
            refine VDec.IR.IRReaches.conseq (by dsimp only [pts]; sep_perm)
              (ir_add_assign_126 m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
                ab post k n (accAt k).coefficients (parallelMult (ys[k]'hk_lt) (basis[k]'hk_b).coefficients)
                sumPtr tmpPtr ptPtr v8p v9p v10p
                (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 n) ∗
                 ptsToU64 (ab 0 + 60#64) .full (BitVec.ofNat 64 j) ∗
                 ptsToU64 (ab 0 + 68#64) .full (BitVec.ofNat 64 (j + 1)) ∗
                 ptsToU64 (ab 0 + 76#64) .full (BitVec.ofNat 64 n) ∗
                 ptsToU64 (ab 0 + 116#64) .full ptPtr ∗
                 ptsToU64 (ab 0 + 124#64) .full (selfPtr + 8#64) ∗
                 ptsToU64 (ab 0 + 180#64) .full (BitVec.ofNat 64 n) ∗
                 ptsToU64 (ab 0 + 268#64) .full basisPtr ∗
                 ptsToUninit (ab 0 + 852#64) 16 ∗
                 PolySliceOwn m.Block basisPtr .full (basis.take k) ∗
                 ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k)) .full (BitVec.ofNat 64 rCap) ∗
                 ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 8#64) .full rowPtr ∗
                 ptsToU64 (basisPtr + BitVec.ofNat 64 (24 * k) + 16#64) .full (BitVec.ofNat 64 n) ∗
                 ptsTo rowPtr .full (gf16ListLeBytes (basis[k]'hk_b).coefficients) ∗
                 ptsToUninit (rowPtr + BitVec.ofNat 64 (n * 2)) ((rCap - n) * 2) ∗
                 m.Block rowPtr (rCap * 2) ∗
                 PolySliceOwn m.Block (basisPtr + BitVec.ofNat 64 (24 * (k + 1))) .full (basis.drop (k + 1)) ∗
                 m.Block basisPtr (24 * n) ∗ m.Block sumPtr (2 * n) ∗ m.Block tmpPtr (2 * n) ∗
                 DummyPoly1Own m.Block (ab 0 + 468#64 + BitVec.ofNat 64 (24 * j)) ∗
                 ptsTo ptPtr .full (ptListLeBytes pts) ∗ OptPtVecBlock m.Block ptPtr n ∗
                 ptsToU128 (ab 0 + 132#64) .full (word128OfBytesLE cst16_off270Atom.bytes 0) ∗
                 ptsToU128 (ab 0 + 148#64) .full (word128OfBytesLE cst16_off260Atom.bytes 0) ∗
                 ptsToU128 (ab 0 + 164#64) .full (word128OfBytesLE cst16_off250Atom.bytes 0) ∗
                 ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 324#64) 112 ∗
                 ptsToUninit (ab 0 + 1252#64) 8 ∗ ptsToUninit (ab 0 + 1284#64) 8 ∗
                 RODataAtomLoaded reduceBytesAtom pl ∗
                 ptsToU8 lseAddr dqLse lseFlag ∗ SpqrOnceStorageInv pl ∗ hwcapInv ∗
                 m.Heap (pEnd + rem' * mallocPhysCost (2 * n)) (sEnd + rem' * mallocSlotsCost (2 * n)) ∗ R)
                hn1 hn65536 (by rw [parallelMult_length, hbk_len]) (hacc_len k (by omega))
                (by
                  -- B105: dealloc tmpPtr, jump B106
                  have htmp_un : ptsTo tmpPtr .full
                      (gf16ListLeBytes (parallelMult (ys[k]'hk_lt) (basis[k]'hk_b).coefficients)) ⊢
                      |==> ptsToUninit tmpPtr (2 * n) :=
                    ptsTo_weaken_uninit tmpPtr _ (2 * n)
                      (by rw [gf16ListLeBytes_length, parallelMult_length, hbk_len]; omega)
                  ir_enter
                  ir_sep_rw [htmp_un]
                  ir_call (pnCallees_dealloc m allocSN deallocSN reallocSN lseAddr dqLse lseFlag hwcapStackNeed hwcapInv
                    tmpPtr (2 * n) (pEnd + rem' * mallocPhysCost (2 * n)) (sEnd + rem' * mallocSlotsCost (2 * n)))
                  · ir_sep_rw [m.Heap_mono
                      (phys' := pEnd + rem' * mallocPhysCost (2 * n))
                      (phys := pEnd + rem' * mallocPhysCost (2 * n) + freePhysRefund (2 * n))
                      (slots' := sEnd + rem' * mallocSlotsCost (2 * n))
                      (slots := sEnd + rem' * mallocSlotsCost (2 * n))
                      (Nat.le_add_right _ _) (Nat.le_refl _)]
                    ir_steps; ir_enter
                    have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
                      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
                    rw [hk1]
                    have hsum_eq : Poly.addAssignCoeffs (accAt k).coefficients
                        (parallelMult (ys[k]'hk_lt) (basis[k]'hk_b).coefficients) =
                        (accAt (k + 1)).coefficients := by
                      rw [hacc_step]; rfl
                    rw [hsum_eq]
                    cases rem' with
                    | zero =>
                      ir_branch_bv hbr106; swap
                      · exfalso; simp only [beq_eq_false_iff_ne] at hbr106
                        exact hbr106 (by rw [show k + 1 = n by omega])
                      ir_sep_rw [hrepack_basis]
                      rw [show k + 1 = n by omega, hacc_fin]
                      refine VDec.IR.IRReaches.conseq ?_ (h133 _ _ _ (simdRegsOk_fmov hsp _ _ _))
                      simp only [Nat.zero_mul, Nat.add_zero]; sep_perm
                    | succ rem'' =>
                      ir_branch_bv hbr106
                      · exfalso; simp only [beq_iff_eq] at hbr106
                        have := congrArg BitVec.toNat hbr106; simp at this; omega
                      ir_sep_rw [hrepack_basis]
                      have hlen_next : (accAt (k + 1)).coefficients.length = n := by
                        rw [hacc_step]; dsimp only [Poly.addAssign, Poly.multAssign]
                        have hp : (parallelMult (ys[k]'hk_lt) (basis[k]'hk_b).coefficients).length = n := by
                          rw [parallelMult_length, hbk_len]
                        rw [addAssignCoeffs_length_eq _ _ (hp ▸ hacc_len k (by omega)), hp]
                      refine VDec.IR.IRReaches.conseq ?_ (ih (k + 1) _ _ _ (by omega) (by omega) (simdRegsOk_fmov hsp _ _ _))
                      simp only [hlen_next, show n ≠ 0 by omega, ↓reduceIte]; sep_perm))))
      dsimp only [pts]; sep_cancel
    · exact ⟨by rw [h2n_nat]; omega, by rw [h2n_nat]; simp [MAX_MALLOC_REQ]; omega,
        by simp, by rw [h2n_nat]; simp; omega,
        by rw [h2n_nat]; simp [Nat.add_mul]; omega,
        by rw [h2n_nat]; simp [Nat.add_mul]; omega⟩

end Blocks

end LibsignalBinary.Proofs.Spqr.PolyNextChunkVDecSum
