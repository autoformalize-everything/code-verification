/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.VDec.MlkemValidatePkDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.MemcmpStrlen
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs

/-!
# Top-Level VDec V2 Proof of `mlkem768::incremental::validate_pk_bytes` (`ValidatePk`)

Proves unconditional `+0x0` `AbiCallOk` contracts (`validate_pk_bytes_atom_ok`,
`validate_pk_bytes_sym_ok`) for `libcrux_ml_kem::mlkem768::incremental::validate_pk_bytes`
via ProofLib V2 (`GeneratedLean.VDec.MlkemValidatePkDecomp`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.ValidatePk

open Arm64 (
  leBytes16 leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE
)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails MachineRegs AbiCallOk emp
  ptsTo ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_mono sepConj_elim_left bupd_sepConj step_atom_tail_jump26
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt)
open VerifiedLibraries.MuslRust (
  memcpyAtom memsetAtom memcpy_uninit_sym_ok memset_uninit_sym_ok
)
open LibsignalBinary.Generated.Crypto (cst16_off3bc0Atom)
open LibsignalBinary.Generated.Runtime (bcmpAtom memcmpAtom)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec)
open LibsignalBinary.Proofs.Runtime.MemcmpStrlen (memcmp_atom_ok)
open CryptoGames.MLKEM (byteEncode mlkem768Incremental)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane16 dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdUshl8h simdCmhs8h simdCmltZero8h simdTbl16b simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSli4s simdSli2d
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_06Atom KeccakNeonLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_136_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon (keccak_neon_holds)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim (uninitChunks ptsToUninit_eq_chunks)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (evalPure_simdAnd16b evalPure_simdAdd8h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts (
  evalPure_simdCmhs8h evalPure_simdSli4s evalPure_simdSli2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves (evalPure_dupScalar_h2)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd (
  evalPure_simdUshl8h evalPure_bic8h_0xf0_lsl8 evalPure_simdCmltZero8h
  evalPure_simdExt16b_8 evalPure_simdTbl16b evalPure_simdTrn1_8h evalPure_simdTrn2_8h
  evalPure_simdTrn1_4s evalPure_simdTrn2_4s evalPure_dup8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkPure (
  cst3bc0Vec reducePolyModQ reducePoly16ModQ word64OfBytesLE_congr
  deserModQHalfVec deserModQ_chunk_eq_polyVec128 ser12VecPipe ser12StoreBytes_eq_slice
  ofNat64_eq_iff validPkBytes_false_of_hdr_ne validPkBytes_false_of_ek_ne
  eq32_iff_four_word64 validPkBytes_false_of_hash_ne validPkBytes_eq_reencoded_decide
)
open LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps (
  validatePkBytesSym validatePkAtom ValidatePkPlacement ValidatePkLoadedCtx validatePkBytesSpec
)
open GeneratedLean.VDec.MlkemValidatePkDecomp (
  mlkemValidatePkMachCFG mlkemValidatePkHints mlkemValidatePkIR mlkemValidatePk_decompiled
)
open AtomSep.Pure (
  readSlice leBytes16_length leBytes32_length leBytes64_length leBytes128_length
  word128OfBytesLE_leBytes128
)
open VDec.IR (AllocaId Op Val envGet evalPureOp)
open VDec.Lift (FrameLayout)
open VDec.V2 (
  CallCfg checkFnCallSpecShape wpBlock wpBlock_step wpOps wpOps_pure
  wpOps_loadQ wpOps_loadPairQ wpOps_loadPair64 wpOps_storePairQ_split_uninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  abiToCallSpec3 fnSpecAt_of_abiCallOk_3 memcpyCallSpec fnSpecAt_memcpy
  memsetCallSpec fnSpecAt_memset liftFn_abiCallOk_liveVen noLiveVen_of_offsets
  ptsTo_to_uninit_exact ptsToU64_to_uninit ptsToU128_to_uninit ptsTo_carve_chunk
  wpOps_discard_storeQ wpOps_discard_storeQ4_step
  wpOps_discard_storePairQ wpOps_discard_storePairQ4_step
)

export LibsignalBinary.Proofs.Crypto.MlKem.ValidatePkSteps (
  validatePkBytesSym validatePkAtom ValidatePkPlacement ValidatePkLoadedCtx validatePkBytesSpec
)

/-! ## 1. AdvSIMD Bridges & Pure Spatial/Memory Combinators -/

private def vpkSimdRegs (v0 v1 v2 : BitVec 128) (x0 : BitVec 64 := 0#64) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := x0,
    simd := { (default : MachineRegs).simd with v0 := v0, v1 := v1, v2 := v2 } }

private theorem vpk_extract_v2 {instr : Arm64.Instr} (rb : MachineRegs) {a b : BitVec 128}
    (h1 : AtomSep.evalPureInstr? 0#64 instr rb = some (4#64, rb.writeVReg128 2#5 a))
    (h2 : AtomSep.evalPureInstr? 0#64 instr rb = some (4#64, rb.writeVReg128 2#5 b)) :
    a = b := by
  have heq := congrArg (fun o => o.map fun p => p.2.readVReg128 2#5) (h1.symm.trans h2)
  dsimp only [Option.map, MachineRegs.readVReg128, MachineRegs.writeVReg128] at heq
  exact Option.some.inj heq

private theorem vdec_simdExt16b_8 (vn vm : BitVec 128) :
    VDec.IR.evalSimdExtVal true 8#4 vn vm = simdExt16b vn vm 8 :=
  vpk_extract_v2 (vpkSimdRegs vn vm 0#128) rfl (evalPure_simdExt16b_8 0#64 1#5 0#5 2#5 _)

private theorem vdec_simdTbl16b (vn vm vd : BitVec 128) :
    VDec.IR.evalSimdTblVal true 0#2 false vn 0#128 0#128 0#128 vm vd = simdTbl16b vn vm :=
  vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdTbl16b 0#64 1#5 0#5 2#5 _)

private theorem vdec_dupScalar_h2 (vn : BitVec 128) :
    Arm64.evalSimdDupScalar 10#5 vn = (lane16 vn 2).zeroExtend 128 :=
  vpk_extract_v2 (vpkSimdRegs vn 0#128 0#128) rfl (evalPure_dupScalar_h2 0#64 0#5 2#5 _)

private abbrev vpkMask : BitVec 128 := 0xfffc0000fffc0000fffc0000fffc0000#128
private abbrev vpkQVec : BitVec 128 := dup8x16 0x0d01#16

private theorem vdec_dup8h_0d01 :
    VDec.IR.evalSimdInsDupVecVal true false 2#5 1#4 3329#128 0#128 = vpkQVec :=
  vpk_extract_v2 (vpkSimdRegs 0#128 0#128 0#128 3329#64) rfl (evalPure_dup8h 0#64 0#5 2#5 _)

local macro "simp_dup8h" : tactic => `(tactic|
  simp only [Bool.not_false, beq_self_eq_true, show (1#4 == 7#4) = false from rfl,
    show (1#4 == 5#4) = false from rfl, Bool.or_false, Bool.true_or, Bool.and_false,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte, Option.getD_some, List.getElem?_nil,
    Option.getD_none, show BitVec.zeroExtend 128 (BitVec.zeroExtend 64 3329#32) = 3329#128 from rfl,
    show BitVec.zeroExtend 128 3329#64 = 3329#128 from rfl, vdec_dup8h_0d01])

private def ptsToChunks (base : BitVec 64) (dq : Dfrac) (off : Nat) :
    List (List (BitVec 8)) → SepProp
  | [] => emp
  | [xs] => ptsTo (base + BitVec.ofNat 64 off) dq xs
  | xs :: rest =>
    ptsTo (base + BitVec.ofNat 64 off) dq xs ∗ ptsToChunks base dq (off + xs.length) rest

private theorem ptsTo_eq_chunks (base : BitVec 64) (dq : Dfrac) :
    ∀ (off : Nat) (xss : List (List (BitVec 8))),
      xss ≠ [] → xss.flatten.length ≤ 2 ^ 64 →
      ptsTo (base + BitVec.ofNat 64 off) dq xss.flatten = ptsToChunks base dq off xss
  | _, [], hne, _ => (hne rfl).elim
  | _, [_], _, _ => by simp [ptsToChunks]
  | off, xs :: y :: rest, _, hle => by
    rw [List.flatten_cons] at hle ⊢
    rw [List.length_append] at hle
    rw [ptsTo_append (by omega), AtomSep.atomAddr_add_off_add,
        ptsTo_eq_chunks base dq (off + xs.length) (y :: rest) (by simp) (by omega)]
    rfl

private theorem ptsToUninit_chunks_eq (base : BitVec 64) (off total : Nat) (sizes : List Nat)
    (hne : sizes ≠ []) (hsum : sizes.sum = total) (hle : total ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 off) total = uninitChunks base off sizes := by
  rw [← hsum]; exact ptsToUninit_eq_chunks base off sizes hne (by omega)

private theorem bv64_shift_sub_off (a x c1 c2 c3 d : BitVec 64) :
    a + c1 + (x - c2) + (c3 + d) = a + (c1 - c2 + c3) + x + d := by
  simp only [BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
  rw [BitVec.add_assoc (a + c1) x (-c2), BitVec.add_comm x (-c2), ← BitVec.add_assoc (a + c1),
      BitVec.add_assoc (a + c1 + -c2) x c3, BitVec.add_comm x c3, ← BitVec.add_assoc]

private theorem bv64_ofNat_step (base : BitVec 64) (s c : Nat) :
    base + BitVec.ofNat 64 (s * c) + BitVec.ofNat 64 s = base + BitVec.ofNat 64 (s * (c + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show s * c + s = s * (c + 1) by rw [Nat.mul_succ]]

private theorem bv64_ofNat_add (s c : Nat) :
    BitVec.ofNat 64 (s * c) + BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (c + 1)) := by
  rw [← BitVec.ofNat_add, show s * c + s = s * (c + 1) by rw [Nat.mul_succ]]

private theorem bv64_neg_step (s c : Nat) (k : BitVec 64) :
    BitVec.ofNat 64 (s * c) - k + BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (c + 1)) - k := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-k),
      ← BitVec.add_assoc, bv64_ofNat_add]

private theorem roData_cst3bc0 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off3bc0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off3bc0Atom.id) .discarded (leBytes128 cst3bc0Vec) := by
  have h16 : cst16_off3bc0Atom.bytes = leBytes128 cst3bc0Vec := by decide
  rw [← h16]
  exact roDataAtomLoaded_noRelocs (atom := cst16_off3bc0Atom) (pl := pl)

private def polyChunk32 (ekSlice : List (BitVec 8)) (c : Nat) : List (BitVec 8) :=
  if hc : c < 16 then
    leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩) ++
    leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)
  else []

private theorem polyChunk32_length (ekSlice : List (BitVec 8)) {c : Nat} (hc : c < 16) :
    (polyChunk32 ekSlice c).length = 32 := by
  simp [polyChunk32, hc, leBytes128_length]

private def polyModQBytes (ekSlice : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range 16).map (polyChunk32 ekSlice)).flatten

private theorem polyModQBytes_length (ekSlice : List (BitVec 8)) :
    (polyModQBytes ekSlice).length = 512 := by
  have hr16 : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := rfl
  unfold polyModQBytes; rw [hr16]; simp [polyChunk32_length]

private theorem take_drop_flatten_fixed {α : Type} (w : Nat) :
    ∀ (xs : List (List α)) (i : Nat), (∀ l ∈ xs, l.length = w) → (hi : i < xs.length) →
      (xs.flatten.drop (w * i)).take w = xs[i]
  | [], _, _, hi => by simp at hi
  | x :: _, 0, hw, _ => by
    have hx := hw x (by simp)
    simp [List.take_append_of_le_length (le_of_eq hx.symm), List.take_of_length_le (le_of_eq hx)]
  | x :: rest, i + 1, hw, hi => by
    have hx := hw x (by simp)
    rw [List.flatten_cons, show w * (i + 1) = w + w * i by rw [Nat.mul_succ, Nat.add_comm],
        List.drop_append, hx, Nat.add_sub_cancel_left,
        List.drop_of_length_le (by omega), List.nil_append]
    exact take_drop_flatten_fixed w rest i (fun l hl => hw l (by simp [hl])) (by simpa using hi)

private theorem polyModQBytes_take_chunk (ekSlice : List (BitVec 8)) {c : Nat} (hc : c < 16) :
    ((polyModQBytes ekSlice).drop (32 * c)).take 32 = polyChunk32 ekSlice c := by
  unfold polyModQBytes
  have h := take_drop_flatten_fixed 32 ((List.range 16).map (polyChunk32 ekSlice)) c
    (by intro l hl; simp only [List.mem_map, List.mem_range] at hl
        rcases hl with ⟨k, hk, rfl⟩; exact polyChunk32_length ekSlice hk)
    (by simp [hc])
  simpa [hc] using h

private theorem polyModQ_merge_chunk (base : BitVec 64) (ekSlice : List (BitVec 8))
    {c : Nat} (hc16 : c < 16) :
    (ptsTo base .full ((polyModQBytes ekSlice).take (32 * c)) ∗
     ptsTo (base + BitVec.ofNat 64 (32 * c)) .full
       (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)) ∗
     ptsTo (base + BitVec.ofNat 64 (32 * c) + 16#64) .full
       (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩))) ⊢
    ptsTo base .full ((polyModQBytes ekSlice).take (32 * (c + 1))) := by
  have hstep : (polyModQBytes ekSlice).take (32 * (c + 1)) =
      (polyModQBytes ekSlice).take (32 * c) ++ polyChunk32 ekSlice c := by
    rw [← polyModQBytes_take_chunk ekSlice hc16, show 32 * (c + 1) = 32 * c + 32 by omega,
        List.take_add]
  rw [hstep,
      ptsTo_append (by rw [List.length_take_of_le (by rw [polyModQBytes_length]; omega),
        polyChunk32_length ekSlice hc16]; omega),
      List.length_take_of_le (by rw [polyModQBytes_length]; omega)]
  dsimp only [polyChunk32]; simp only [hc16, ↓reduceDIte]
  rw [ptsTo_append (by simp [leBytes128_length]), leBytes128_length]
  iStart; iFrame

private def listSlices {α : Type} (xs : List α) (off : Nat) : List Nat → List (List α)
  | [] => []
  | n :: rest => (xs.drop off).take n :: listSlices xs (off + n) rest

private theorem listSlices_flatten {α : Type} (xs : List α) :
    ∀ (off : Nat) (ns : List Nat), off + ns.sum = xs.length →
      (listSlices xs off ns).flatten = xs.drop off
  | off, [], hsum => by
    simp only [List.sum_nil, Nat.add_zero] at hsum
    simp [listSlices, List.drop_of_length_le (Nat.le_of_eq hsum.symm)]
  | off, n :: rest, hsum => by
    simp only [List.sum_cons] at hsum
    rw [listSlices, List.flatten_cons, listSlices_flatten xs (off + n) rest (by omega),
        show xs.drop (off + n) = (xs.drop off).drop n by rw [List.drop_drop, Nat.add_comm],
        List.take_append_drop]

private theorem ptsTo_split_slices (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (ns : List Nat) (hne : ns ≠ []) (hsum : ns.sum = xs.length) (hle : xs.length ≤ 2 ^ 64) :
    ptsTo base dq xs = ptsToChunks base dq 0 (listSlices xs 0 ns) := by
  have hfl := listSlices_flatten xs 0 ns (by simpa using hsum)
  rw [List.drop_zero] at hfl
  have hne' : listSlices xs 0 ns ≠ [] := by
    cases ns with | nil => exact (hne rfl).elim | cons _ _ => simp [listSlices]
  have h := ptsTo_eq_chunks base dq 0 (listSlices xs 0 ns) hne' (by rw [hfl]; exact hle)
  rw [hfl, BitVec.add_zero] at h; exact h

private theorem ptsTo_hdr32_of_pair16 (p : BitVec 64) {hdr : List (BitVec 8)}
    (hhdr : hdr.length = 64) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (hdr.take 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE ((hdr.drop 16).take 16) 0))) =
    ptsTo p .full (hdr.take 32) := by
  have h16a : (hdr.take 16).length = 16 := by simp [hhdr]
  have h16b : ((hdr.drop 16).take 16).length = 16 := by simp [hhdr]
  have h32 : hdr.take 32 = hdr.take 16 ++ (hdr.drop 16).take 16 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [h16a]),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [h16b]),
      List.drop_zero, List.drop_zero, List.take_take, List.take_take,
      Nat.min_self, h32, ptsTo_append (by rw [h16a, h16b]; decide), h16a]

private theorem vpk_ek_msg_split (p : BitVec 64) {ek hdr : List (BitVec 8)}
    (hek1152 : ek.length = 1152) (hhdr64 : hdr.length = 64) :
    ptsTo (p + 16#64) .full (ek ++ hdr.take 32) =
      (ptsTo (p + 16#64) .full ((ek.drop 0).take 384) ∗
       ptsTo (p + 400#64) .full ((ek.drop 384).take 384) ∗
       ptsTo (p + 784#64) .full ((ek.drop 768).take 384) ∗
       ptsTo (p + 1168#64) .full (hdr.take 32)) := by
  rw [ptsTo_append (by simp [hek1152, hhdr64]), hek1152, BitVec.add_assoc,
      show (16#64 : BitVec 64) + 1152#64 = 1168#64 from rfl,
      ptsTo_split_slices (p + 16#64) .full ek [384, 384, 384] (by decide) (by simp [hek1152]) (by omega)]
  dsimp only [listSlices, ptsToChunks]
  simp only [List.length_take, List.length_drop, hek1152, BitVec.add_zero, BitVec.add_assoc,
    AtomSep.sepConj_assoc]
  rfl

private theorem ptsTo_carve_chunk24 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbs : bs.length = 384) {c : Nat} (hc : c < 16) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take (24 * c)) ∗
       ptsTo (base + BitVec.ofNat 64 (24 * c)) dq (readSlice bs (24 * c) 8) ∗
       ptsTo (base + BitVec.ofNat 64 (24 * c) + 8#64) dq (readSlice bs (24 * c + 8) 4) ∗
       ptsTo (base + BitVec.ofNat 64 (24 * c) + 12#64) dq (readSlice bs (24 * c + 12) 8) ∗
       ptsTo (base + BitVec.ofNat 64 (24 * c) + 20#64) dq (readSlice bs (24 * c + 20) 4) ∗
       ptsTo (base + BitVec.ofNat 64 (24 * (c + 1))) dq (bs.drop (24 * (c + 1)))) := by
  have h24len : ((bs.drop (24 * c)).take 24).length = 24 := by simp [hbs]; omega
  rw [ptsTo_carve_chunk (24 * c) 24 (by omega) (by omega),
      ptsTo_split_slices _ dq ((bs.drop (24 * c)).take 24) [8, 4, 8, 4] (by decide) (by simp [h24len]) (by omega)]
  dsimp only [listSlices, ptsToChunks]
  have hsub : ∀ o n, o + n ≤ 24 → (((bs.drop (24 * c)).take 24).drop o).take n =
      readSlice bs (24 * c + o) n := fun o n h => by
    simp [List.drop_take, List.drop_drop, List.take_take, readSlice,
      show min n (24 - o) = n by omega]
  rw [hsub 0 8 (by decide), hsub 8 4 (by decide), hsub 12 8 (by decide), hsub 20 4 (by decide)]
  simp only [readSlice, Nat.add_zero, List.length_take, List.length_drop, hbs, BitVec.add_zero,
    show min 8 (384 - 24 * c) = 8 by omega, show min 4 (384 - (24 * c + 8)) = 4 by omega,
    show min 8 (384 - (24 * c + 12)) = 8 by omega, show 24 * c + 24 = 24 * (c + 1) by omega,
    AtomSep.sepConj_assoc]

/-! ## 2. V2 `FnSpecAt` Lifts, Config, & Shared Macros -/

private abbrev vpkCfg (pl : LinkPlacement) : CallCfg :=
  CallCfg.ofFn pl mlkemValidatePkMachCFG mlkemValidatePkHints 1040 .sysv

private abbrev vpkWp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bid : Nat) (args : List Val) (tailPost : List Val → SepProp) : SepProp :=
  wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab post bid args tailPost

private abbrev serPoly (ek : List (BitVec 8)) : List (BitVec 8) :=
  CryptoGames.MLKEM.byteEncode 12 (reducePolyModQ ek)

private theorem vpk_symAddr_3 (pl : LinkPlacement) :
    (vpkCfg pl).symAddr 3 = pl.atomAddr keccak2_136_06Atom.id := by
  dsimp [vpkCfg, CallCfg.ofFn, VDec.V2.symAddrOfSigs, mlkemValidatePkMachCFG, LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem vpk_symAddr_4 (pl : LinkPlacement) :
    (vpkCfg pl).symAddr 4 = pl.atomAddr cst16_off3bc0Atom.id := by
  dsimp [vpkCfg, CallCfg.ofFn, VDec.V2.symAddrOfSigs, mlkemValidatePkMachCFG, LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem vpk_bcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") (ValidatePkLoadedCtx pl)
      (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) := by
  rw [hpl.sym_bcmp]; apply AbiCallOk.of_exact_stack; intro rb hsp
  have hbcmp : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded bcmpAtom pl := by
    unfold ValidatePkLoadedCtx; iStart as [_ _ _ h _ _]; iExact h
  have hmemcmp : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded memcmpAtom pl := by
    unfold ValidatePkLoadedCtx; iStart as [_ _ _ _ h _]; iExact h
  have htgt : pl.callTarget bcmpAtom.id 0 (.sym "memcmp" false) = pl.atomAddr memcmpAtom.id := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_bcmp]; exact hpl.sym_memcmp
  rw [show pl.atomAddr bcmpAtom.id = pl.atomAddr bcmpAtom.id + BitVec.ofNat 64 0 by simp]
  refine step_atom_tail_jump26 hbcmp rfl rfl rfl rfl (by decide) (by decide) hsp (Nat.le_refl _) ?_
  rw [htgt]; exact memcmp_atom_ok hmemcmp p1 p2 dq1 dq2 bs1 bs2

private theorem vpk_memcpy_fnSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (dq : Dfrac) (srcBs : List (BitVec 8)) (n : Nat)
    (hn : n < 2 ^ 64 := by decide) :
    ValidatePkLoadedCtx pl ⊢
      FnSpecAt onExit ((vpkCfg pl).symAddr 1) (memcpyCallSpec dq srcBs n 1040) :=
  fnSpecAt_memcpy (AbiCallOk.mono_ctx
    (by unfold ValidatePkLoadedCtx KeccakNeonLoadedCtx; iStart as [_ [_ _ _ _ _ h _] _ _ _ _]; iExact h)
    (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy))
    hn (by dsimp [VerifiedLibraries.MuslRust.memcpyUninitSpec]; decide)

private theorem vpk_memset_fnSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (n : Nat) (hn : n < 2 ^ 64 := by decide) :
    ValidatePkLoadedCtx pl ⊢
      FnSpecAt onExit ((vpkCfg pl).symAddr 2) (memsetCallSpec n 1040) :=
  fnSpecAt_memset (AbiCallOk.mono_ctx
    (by unfold ValidatePkLoadedCtx; iStart as [_ _ h _ _ _]; iExact h)
    (memset_uninit_sym_ok hpl.sym_memset))
    hn (by dsimp [VerifiedLibraries.MuslRust.memsetUninitSpec]; decide)

private theorem vpk_bcmp_fnSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) :
    ValidatePkLoadedCtx pl ⊢
      FnSpecAt onExit ((vpkCfg pl).symAddr 0)
        (abiToCallSpec3 (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) 1040) :=
  fnSpecAt_of_abiCallOk_3 (vpk_bcmp_sym_ok hpl p1 p2 dq1 dq2 bs1 bs2)
    (hsn := by dsimp [bcmpSpec]; decide)

private theorem vpk_keccak_fnSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    ValidatePkLoadedCtx pl ⊢
      FnSpecAt onExit ((vpkCfg pl).symAddr 3)
        (abiToCallSpec3 (keccak2_136_06SingleSpec dqDesc dq p msg) 1040) := by
  rw [vpk_symAddr_3]
  exact fnSpecAt_of_abiCallOk_3
    (AbiCallOk.mono_ctx (by unfold ValidatePkLoadedCtx; iStart as [_ h _ _ _ _]; iExact h)
      ((keccak_neon_holds hpl.toKeccakNeonPlacement).keccak2_136_06_single_ok onExit dqDesc dq p msg))
    (hsn := by dsimp [keccak2_136_06SingleSpec]; decide)

private theorem vpk_ab_add_bnd {ab0 : BitVec 64} (hab0 : ab0.toNat + 4720 ≤ 2 ^ 64)
    {off len : Nat} (h : off + len ≤ 4720) (hlen : 0 < len := by omega) :
    (ab0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem wpOps_discard_storeQ4_wand {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {off : BitVec 64} {vIdx : Nat} {ops : List Op}
    {env : List Val} {K : List Val → SepProp} {baseOff len : Nat}
    (hlo : baseOff ≤ off.toNat) (hhi : off.toNat + 16 ≤ baseOff + len) (hlen : len ≤ 2 ^ 64) :
    (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗
     (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len -∗
       wpOps onExit cfg ab ops
         (.i64 (ab 0 + off) :: .i64 off :: .i64 (ab 0) :: env) K)) ⊢
    wpOps onExit cfg ab
      (.pure (.allocaAddr 0 0) [] :: .pure (.const64 off) [] :: .pure .add64 [1, 0] ::
        .storeQ 0 vIdx :: ops) env K :=
  wpOps_discard_storeQ4_step hlo hhi hlen (by iStart as [h hc]; iApply hc; iExact h)

private theorem wpOps_discard_storePairQ4_wand {onExit : ProcessOutcome → Prop}
    {cfg : VDec.V2.CallCfg} {ab : AllocaId → BitVec 64} {baseOff : Nat} {off : BitVec 64}
    {v1Idx v2Idx : Nat} {ops : List Op} {env : List Val} {K : List Val → SepProp}
    {len : Nat} (hhi : off.toNat + 32 ≤ len) (hlen : len ≤ 2 ^ 64) :
    (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗
     (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len -∗
       wpOps onExit cfg ab ops
         (.i64 ((ab 0 + BitVec.ofNat 64 baseOff) + off) :: .i64 off ::
          .i64 (ab 0 + BitVec.ofNat 64 baseOff) :: env) K)) ⊢
    wpOps onExit cfg ab
      (.pure (.allocaAddr 0 baseOff) [] :: .pure (.const64 off) [] :: .pure .add64 [1, 0] ::
        .storePairQ 0 v1Idx v2Idx :: ops) env K := by
  rw [← BitVec.ofInt_natCast 64 baseOff]
  exact wpOps_discard_storePairQ4_step (baseOff := (baseOff : Int)) hhi hlen
    (by iStart as [h hc]; iApply hc; iExact h)

private def dropOps4N : Nat → List VDec.IR.Op → List VDec.IR.Op
  | 0, ops => ops
  | n + 1, _ :: _ :: _ :: _ :: rest => dropOps4N n rest
  | _ + 1, ops => ops

private def splitStoreQ4Head : List VDec.IR.Op → Option (BitVec 64 × Nat × List VDec.IR.Op)
  | .pure (.allocaAddr 0 0) [] :: .pure (.const64 off) [] :: .pure .add64 [1, 0] :: .storeQ 0 vIdx :: rest =>
      some (off, vIdx, rest)
  | _ => none

private theorem splitStoreQ4Head_some {ops : List VDec.IR.Op} {off : BitVec 64} {vIdx : Nat}
    {rest : List VDec.IR.Op} (h : splitStoreQ4Head ops = some (off, vIdx, rest)) :
    ops = .pure (.allocaAddr 0 0) [] :: .pure (.const64 off) [] :: .pure .add64 [1, 0] :: .storeQ 0 vIdx :: rest := by
  unfold splitStoreQ4Head at h
  split at h <;> cases h
  rfl

private def checkStoreQ4N (baseOff len : Nat) : Nat → List VDec.IR.Op → Bool
  | 0, _ => true
  | n + 1, ops =>
      match splitStoreQ4Head ops with
      | some (off, _, rest) =>
          decide (baseOff ≤ off.toNat) && decide (off.toNat + 16 ≤ baseOff + len) &&
            checkStoreQ4N baseOff len n rest
      | none => false

private def envStoreQ4N (ab : AllocaId → BitVec 64) : Nat → List VDec.IR.Op → List Val → List Val
  | 0, _, env => env
  | n + 1, _ :: .pure (.const64 off) [] :: _ :: _ :: rest, env =>
      envStoreQ4N ab n rest (.i64 (ab 0 + off) :: .i64 off :: .i64 (ab 0) :: env)
  | _ + 1, _, env => env

private theorem wpOps_discard_storeQ4_n {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {baseOff len : Nat} (hlen : len ≤ 2 ^ 64) :
    ∀ (n : Nat) {ops : List VDec.IR.Op} {env : List Val} {K : List Val → SepProp},
      checkStoreQ4N baseOff len n ops = true →
      (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗
       (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len -∗
         VDec.V2.wpOps onExit cfg ab (dropOps4N n ops) (envStoreQ4N ab n ops env) K)) ⊢
      VDec.V2.wpOps onExit cfg ab ops env K
  | 0, _, _, _, _ => by
    dsimp only [dropOps4N, envStoreQ4N]
    iStart as [hu hk]; iApply hk; iExact hu
  | n + 1, ops, env, K, hchk => by
    dsimp only [checkStoreQ4N] at hchk
    cases h : splitStoreQ4Head ops with
    | none => rw [h] at hchk; cases hchk
    | some p =>
      rcases p with ⟨off, vIdx, rest⟩
      rw [h] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hlo, hhi⟩, hrest⟩ := hchk
      have hops := splitStoreQ4Head_some h
      subst hops
      dsimp only [dropOps4N, envStoreQ4N]
      refine Entails.trans ?_ (wpOps_discard_storeQ4_wand hlo hhi hlen)
      iStart as [hu hk]
      iSplitL [hu]; · iExact hu
      iIntros hu
      iApply (wpOps_discard_storeQ4_n hlen n hrest)
      iSplitL [hu]; · iExact hu
      iExact hk

private def splitStorePairQ4Head : List VDec.IR.Op → Option (Int × BitVec 64 × Nat × Nat × List VDec.IR.Op)
  | .pure (.allocaAddr 0 b) [] :: .pure (.const64 off) [] :: .pure .add64 [1, 0] :: .storePairQ 0 v1 v2 :: rest =>
      some (b, off, v1, v2, rest)
  | _ => none

private theorem splitStorePairQ4Head_some {ops : List VDec.IR.Op} {b : Int} {off : BitVec 64}
    {v1 v2 : Nat} {rest : List VDec.IR.Op} (h : splitStorePairQ4Head ops = some (b, off, v1, v2, rest)) :
    ops = .pure (.allocaAddr 0 b) [] :: .pure (.const64 off) [] :: .pure .add64 [1, 0] ::
      .storePairQ 0 v1 v2 :: rest := by
  unfold splitStorePairQ4Head at h
  split at h <;> cases h
  rfl

private def checkStorePairQ4N (baseOff len : Nat) : Nat → List VDec.IR.Op → Bool
  | 0, _ => true
  | n + 1, ops =>
      match splitStorePairQ4Head ops with
      | some (b, off, _, _, rest) =>
          decide (b = (baseOff : Int)) && decide (off.toNat + 32 ≤ len) &&
            checkStorePairQ4N baseOff len n rest
      | none => false

private def envStorePairQ4N (ab : AllocaId → BitVec 64) (baseOff : Nat) :
    Nat → List VDec.IR.Op → List Val → List Val
  | 0, _, env => env
  | n + 1, _ :: .pure (.const64 off) [] :: _ :: _ :: rest, env =>
      envStorePairQ4N ab baseOff n rest
        (.i64 ((ab 0 + BitVec.ofNat 64 baseOff) + off) :: .i64 off :: .i64 (ab 0 + BitVec.ofNat 64 baseOff) :: env)
  | _ + 1, _, env => env

private theorem wpOps_discard_storePairQ4_n {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {baseOff len : Nat} (hlen : len ≤ 2 ^ 64) :
    ∀ (n : Nat) {ops : List VDec.IR.Op} {env : List Val} {K : List Val → SepProp},
      checkStorePairQ4N baseOff len n ops = true →
      (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len ∗
       (ptsToUninit (ab 0 + BitVec.ofNat 64 baseOff) len -∗
         VDec.V2.wpOps onExit cfg ab (dropOps4N n ops) (envStorePairQ4N ab baseOff n ops env) K)) ⊢
      VDec.V2.wpOps onExit cfg ab ops env K
  | 0, _, _, _, _ => by
    dsimp only [dropOps4N, envStorePairQ4N]
    iStart as [hu hk]; iApply hk; iExact hu
  | n + 1, ops, env, K, hchk => by
    dsimp only [checkStorePairQ4N] at hchk
    cases h : splitStorePairQ4Head ops with
    | none => rw [h] at hchk; cases hchk
    | some p =>
      rcases p with ⟨b, off, v1, v2, rest⟩
      rw [h] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hb, hhi⟩, hrest⟩ := hchk
      subst hb
      have hops := splitStorePairQ4Head_some h
      subst hops
      dsimp only [dropOps4N, envStorePairQ4N]
      refine Entails.trans ?_ (wpOps_discard_storePairQ4_wand hhi hlen)
      iStart as [hu hk]
      iSplitL [hu]; · iExact hu
      iIntros hu
      iApply (wpOps_discard_storePairQ4_n hlen n hrest)
      iSplitL [hu]; · iExact hu
      iExact hk

local macro "dsimp_call" : tactic =>
  `(tactic| conv => arg 3; dsimp only [memcpyCallSpec, memsetCallSpec, bcmpSpec,
    keccak2_136_06SingleSpec, abiToCallSpec3, CallSpec.fn3, CallSpec.a64,
    CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64])

local macro "vpk_memcpy_stack" dq:term:max src:term:max n:term:max hlen:term:max hab0:term:max
    hSrc:ident hDst:ident hOutDst:ident : tactic => `(tactic| (
  wp_call (memcpyCallSpec $dq $src $n 1040)
  iSplitL [$hSrc:ident $hDst:ident]
  · dsimp_call
    iSplitL []
    · iPureIntro
      exact ⟨$hlen, rfl, vpk_ab_add_bnd $hab0 (by omega), vpk_ab_add_bnd $hab0 (by omega)⟩
    · iFrame
  dsimp_call
  iIntros %_mc [%_hr $hOutDst:ident $hSrc:ident]))

local macro "vpk_zero_q" ab0:term:max h:ident baseOff:term:max len:term:max firstOff:term:max n:term:max : tactic => `(tactic| (
  iApply (wpOps_discard_storeQ (base := $ab0 + BitVec.ofNat 64 $baseOff) (len := $len)
    (off := $firstOff)
    (by simp [envGet, evalPureOp, Val.as64, BitVec.add_assoc])
    (by decide) (by decide))
  iSplitL [$h:ident]; · iExact $h:ident
  iIntros $h:ident
  iApply (wpOps_discard_storeQ4_n (baseOff := $baseOff) (len := $len) (by decide) $n rfl)
  iSplitL [$h:ident]; · iExact $h:ident
  iIntros $h:ident
  dsimp only [dropOps4N, envStoreQ4N]))

local macro "vpk_zero_pq" ab0:term:max h:ident baseOff:term:max len:term:max firstOff:term:max n:term:max : tactic => `(tactic| (
  iApply (wpOps_discard_storePairQ (base := $ab0 + BitVec.ofNat 64 $baseOff) (len := $len)
    (off := $firstOff)
    (by simp [envGet, BitVec.add_assoc]) (by decide) (by decide))
  iSplitL [$h:ident]; · iExact $h:ident
  iIntros $h:ident
  iApply (wpOps_discard_storePairQ4_n (baseOff := $baseOff) (len := $len) (by decide) $n rfl)
  iSplitL [$h:ident]; · iExact $h:ident
  iIntros $h:ident
  dsimp only [dropOps4N, envStorePairQ4N]))

local macro "vpk_load_pair64" dq:term:max hlen1:term:max hlen2:term:max
    h1:ident h2:ident off:term:max : tactic => `(tactic| (
  iApply (wpOps_loadPair64 (dq := $dq) $hlen1 $hlen2)
  dsimp only [envGet, Val.as64]
  iSplitL [$h1:ident]; · iExact $h1:ident
  iSplitL [$h2:ident]; · rw [BitVec.add_assoc, show (BitVec.ofNat 64 $off) + 8#64 = BitVec.ofNat 64 ($off + 8) from rfl]; iExact $h2:ident
  iIntros [$h1:ident $h2:ident]; wp_steps))

/-! ## 3. Shared NEON Deserialize (`B4`, `B6`, `B9`) & Serialize (`B11`, `B13`, `B15`) Loops -/

private theorem deser_step_eq (w64 : BitVec 64) (w32 : BitVec 32) :
    let v0 : BitVec 128 := vpkMask
    let v1 : BitVec 128 := vpkQVec
    let loaded := Arm64.setSimdLane (BitVec.zeroExtend 128 w64) (4 * 8) 2
      (BitVec.zeroExtend 128 (BitVec.zeroExtend 64 w32))
    let t := simdTbl16b loaded cst3bc0Vec
    let sh := VDec.IR.evalSimdThreeSameVal true true 1#2 8#5 t v0 0#128
    let m := VDec.IR.evalSimdModImmRmwVal true true 7#3 22#5 16#5 sh
    let cm := VDec.IR.evalSimdThreeSameVal true true 1#2 7#5 m v1 0#128
    let adj := VDec.IR.evalSimdModImmRmwVal true true 0#3 22#5 13#5 cm
    VDec.IR.evalSimdThreeSameVal true false 1#2 16#5 adj m 0#128 = deserModQHalfVec w64 w32 := by
  dsimp only
  rw [show ∀ vn vm vd, VDec.IR.evalSimdThreeSameVal true true 1#2 8#5 vn vm vd = simdUshl8h vn vm from
        fun vn vm vd => vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdUshl8h 0#64 1#5 0#5 2#5 _),
      show ∀ vd, VDec.IR.evalSimdModImmRmwVal true true 7#3 22#5 16#5 vd = vd &&& dup8x16 0x0fff#16 from
        fun vd => vpk_extract_v2 (vpkSimdRegs 0#128 0#128 vd) rfl (evalPure_bic8h_0xf0_lsl8 0#64 2#5 _),
      show ∀ vn vm vd, VDec.IR.evalSimdThreeSameVal true true 1#2 7#5 vn vm vd = simdCmhs8h vn vm from
        fun vn vm vd => vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdCmhs8h 0#64 1#5 0#5 2#5 _),
      show ∀ vd, VDec.IR.evalSimdModImmRmwVal true true 0#3 22#5 13#5 vd = vd &&& dup8x16 0xf2ff#16 from fun _ => rfl,
      show ∀ vn vm vd, VDec.IR.evalSimdThreeSameVal true false 1#2 16#5 vn vm vd = simdAdd8h vn vm from
        fun vn vm vd => vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdAdd8h 0#64 1#5 0#5 2#5 _),
      show BitVec.zeroExtend 128 (BitVec.zeroExtend 64 w32) = BitVec.zeroExtend 128 w32 by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]]
  rfl

private theorem ser_step_eq (v : BitVec 128) :
    let v0 : BitVec 128 := vpkQVec
    let c0 := VDec.IR.evalSimdTwoRegMiscVal true false 1#2 10#5 v 0#128
    let c1 := VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 c0 v0 0#128
    let c2 := VDec.IR.evalSimdThreeSameVal true false 1#2 16#5 c1 v 0#128
    let t1 := VDec.IR.evalSimdPermuteVal true 1#2 2#3 c2 c2
    let t2 := VDec.IR.evalSimdPermuteVal true 1#2 6#3 c2 c2
    let s1 := VDec.IR.evalSimdImmShiftVal true true 5#4 4#3 10#5 t2 t1
    let u1 := VDec.IR.evalSimdPermuteVal true 2#2 2#3 s1 s1
    let u2 := VDec.IR.evalSimdPermuteVal true 2#2 6#3 s1 s1
    VDec.IR.evalSimdImmShiftVal true true 11#4 0#3 10#5 u2 u1 = ser12VecPipe v := by
  dsimp only
  rw [show ∀ vn vd, VDec.IR.evalSimdTwoRegMiscVal true false 1#2 10#5 vn vd = simdCmltZero8h vn from
        fun vn vd => vpk_extract_v2 (vpkSimdRegs vn 0#128 vd) rfl (evalPure_simdCmltZero8h 0#64 0#5 2#5 _),
      show ∀ vn vm vd, VDec.IR.evalSimdThreeSameVal true false 0#2 3#5 vn vm vd = (vn &&& vm) from
        fun vn vm vd => vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdAnd16b 0#64 1#5 0#5 2#5 _),
      show ∀ vn vm vd, VDec.IR.evalSimdThreeSameVal true false 1#2 16#5 vn vm vd = simdAdd8h vn vm from
        fun vn vm vd => vpk_extract_v2 (vpkSimdRegs vn vm vd) rfl (evalPure_simdAdd8h 0#64 1#5 0#5 2#5 _),
      show ∀ vn vm, VDec.IR.evalSimdPermuteVal true 1#2 2#3 vn vm = simdTrn1_8h vn vm from
        fun vn vm => vpk_extract_v2 (vpkSimdRegs vn vm 0#128) rfl (evalPure_simdTrn1_8h 0#64 1#5 0#5 2#5 _),
      show ∀ vn vm, VDec.IR.evalSimdPermuteVal true 1#2 6#3 vn vm = simdTrn2_8h vn vm from
        fun vn vm => vpk_extract_v2 (vpkSimdRegs vn vm 0#128) rfl (evalPure_simdTrn2_8h 0#64 1#5 0#5 2#5 _),
      show ∀ vn vd, VDec.IR.evalSimdImmShiftVal true true 5#4 4#3 10#5 vn vd = simdSli4s vd vn 12 from
        fun vn vd => vpk_extract_v2 (vpkSimdRegs vn 0#128 vd) rfl (evalPure_simdSli4s 0#64 5#4 4#3 0#5 2#5 _ 12 (by decide) rfl),
      show ∀ vn vm, VDec.IR.evalSimdPermuteVal true 2#2 2#3 vn vm = simdTrn1_4s vn vm from
        fun vn vm => vpk_extract_v2 (vpkSimdRegs vn vm 0#128) rfl (evalPure_simdTrn1_4s 0#64 1#5 0#5 2#5 _),
      show ∀ vn vm, VDec.IR.evalSimdPermuteVal true 2#2 6#3 vn vm = simdTrn2_4s vn vm from
        fun vn vm => vpk_extract_v2 (vpkSimdRegs vn vm 0#128) rfl (evalPure_simdTrn2_4s 0#64 1#5 0#5 2#5 _),
      show ∀ vn vd, VDec.IR.evalSimdImmShiftVal true true 11#4 0#3 10#5 vn vd = simdSli2d vd vn 24 from
        fun vn vd => vpk_extract_v2 (vpkSimdRegs vn 0#128 vd) rfl (evalPure_simdSli2d 0#64 11#4 0#3 0#5 2#5 _ 24 (by decide) rfl)]
  rfl

private theorem deser_uninit_split (p : BitVec 64) {c : Nat} (hc : c < 16) :
    ptsToUninit (p + BitVec.ofNat 64 (32 * c)) (512 - 32 * c) =
      (ptsToUninit (p + BitVec.ofNat 64 (32 * c)) 16 ∗
       ptsToUninit (p + BitVec.ofNat 64 (32 * c) + 16#64) 16 ∗
       ptsToUninit (p + BitVec.ofNat 64 (32 * (c + 1))) (512 - 32 * (c + 1))) := by
  rw [show 512 - 32 * c = 32 + (512 - 32 * (c + 1)) by omega, ptsToUninit_add (by omega),
      show (32 : Nat) = 16 + 16 from rfl, ptsToUninit_add (by decide),
      bv64_ofNat_step p 32 c, AtomSep.sepConj_assoc]

local macro "vpk_deser_store_merge" ab:term:max ekSlice:term:max c:term:max hc16:term:max
    hch:term:max hpoly:ident hu16a:ident hu16b:ident : tactic => `(tactic| (
  iApply (wpOps_storePairQ_split_uninit)
  dsimp only [envGet, Val.as64, Val.as128]
  rw [BitVec.add_assoc ($ab 0) (BitVec.ofNat 64 (2736 + 32 * $c)) 16#64, ← BitVec.ofNat_add]
  iSplitL [$hu16a:ident]; · iExact $hu16a:ident
  iSplitL [$hu16b:ident]; · iExact $hu16b:ident
  iIntros [$hu16a:ident $hu16b:ident]
  wp_steps
  simp only [Option.getD_some, BitVec.toNat_ofNat, Nat.zero_mod, List.getElem?_cons_zero,
    beq_self_eq_true, show (0#2 == 2#2) = false from rfl, show (0#2 == 3#2) = false from rfl,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, vdec_simdTbl16b, deser_step_eq, ($hch).1, ($hch).2]
  have hdst_m := polyModQ_merge_chunk ($ab 0 + 2736#64) $ekSlice $hc16
  rw [BitVec.add_assoc ($ab 0) 2736#64 _, ← BitVec.ofNat_add,
      BitVec.add_assoc ($ab 0) (BitVec.ofNat 64 (2736 + 32 * $c)) 16#64, ← BitVec.ofNat_add] at hdst_m
  iDestruct (hdst_m) with [$hpoly:ident $hu16a:ident $hu16b:ident] as hpoly'))

private theorem vpk_deser_b4_loop0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (ek0 : List (BitVec 8)) (hek0 : ek0.length = 384) :
    ((ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsToUninit (ab 0 + 2736#64) 512) ∗
     ((ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek0)) -∗
       vpkWp onExit pl ab post 5 [.v128 cst3bc0Vec] tailPost)) ⊢
    vpkWp onExit pl ab post 4
      [.i64 (ab 0 + 16#64), .i64 0#64, .v128 cst3bc0Vec,
       .v128 vpkMask, .v128 (vpkQVec)] tailPost := by
  have hloop : ∀ n c, c + n = 16 → c < 16 →
      (ptsTo (ab 0 + 16#64) .full ek0 ∗
       ptsTo (ab 0 + 2736#64) .full ((polyModQBytes ek0).take (32 * c)) ∗
       ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c)) (512 - 32 * c) ∗
       ((ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek0)) -∗
         vpkWp onExit pl ab post 5 [.v128 cst3bc0Vec] tailPost)) ⊢
      vpkWp onExit pl ab post 4
        [.i64 (ab 0 + 16#64 + BitVec.ofNat 64 (24 * c)), .i64 (BitVec.ofNat 64 (32 * c)),
         .v128 cst3bc0Vec, .v128 vpkMask, .v128 (vpkQVec)]
        tailPost := by
    intro n; induction n with
    | zero => intro c hc hc16; omega
    | succ k ih =>
      intro c hc hc16
      have hch := deserModQ_chunk_eq_polyVec128 ek0 c hc16 hek0
      have hcarve := ptsTo_carve_chunk24 (base := ab 0 + 16#64) (dq := .full) hek0 hc16
      have hl : ∀ o m, o + m ≤ 384 → (readSlice ek0 o m).length = m :=
        fun o m h => by simp [readSlice, hek0]; omega
      have hl0 := hl (24 * c) 8 (by omega); have hl1 := hl (24 * c + 8) 4 (by omega)
      have hl2 := hl (24 * c + 12) 8 (by omega); have hl3 := hl (24 * c + 20) 4 (by omega)
      iStart as [hek hpoly hun hcont]
      iDestruct (Entails.of_eq (deser_uninit_split (ab 0 + 2736#64) hc16)) with [hun] as [hu16a hu16b hunRest]
      iDestruct (Entails.of_eq hcarve) with [hek] as [hekPre h0 h1 h2 h3 hekSuf]
      wp_steps; vpk_deser_store_merge ab ek0 c hc16 hch hpoly hu16a hu16b
      have hcarve_norm := hcarve; simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at hcarve_norm
      iDestruct (Entails.of_eq hcarve_norm.symm) with [hekPre h0 h1 h2 h3 hekSuf] as hek'
      wp_branch hne
      · rcases k with _ | k'
        · rw [show c = 15 by omega] at hne; simp at hne
        · rw [show ab 0 + BitVec.ofNat 64 (16 + 24 * c + 24) =
                ab 0 + 16#64 + BitVec.ofNat 64 (24 * (c + 1)) by
              rw [show 16 + 24 * c + 24 = 16 + 24 * (c + 1) by omega, BitVec.ofNat_add, ← BitVec.add_assoc],
              bv64_ofNat_add 32 c,
              show ab 0 + BitVec.ofNat 64 (2736 + 32 * (c + 1)) =
                ab 0 + 2736#64 + BitVec.ofNat 64 (32 * (c + 1)) by rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
          iApply (ih (c + 1) (by omega) (by omega)); iFrame
      · have hc15 : c = 15 := by
          rw [bv64_ofNat_add 32 c] at hne
          have h512 : BitVec.ofNat 64 (32 * (c + 1)) = 512#64 := by
            simpa [Arm64.ConditionHolds, AtomSep.subPState_z] using hne
          have := congrArg BitVec.toNat h512; simp [BitVec.toNat_ofNat] at this; omega
        rw [show 32 * (c + 1) = 512 by omega, List.take_of_length_le (by rw [polyModQBytes_length]),
            show 512 - 512 = 0 by rfl, AtomSep.ptsToUninit_zero]
        iApply hcont; iFrame
  iStart as [[hek hu] hcont]
  conv => arg 3; rw [show ab 0 + 16#64 = ab 0 + 16#64 + BitVec.ofNat 64 (24 * 0) by simp]
  iApply (hloop 16 0 rfl (by decide))
  iSplitL [hek]; · iExact hek
  iSplitL []; · rw [List.take_zero, AtomSep.ptsTo_nil]; iFrame
  iSplitL [hu]; · rw [show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero]; iExact hu
  iExact hcont

private theorem vpk_deser_neg_loop0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (bid nextBid : Nat) (ekOff srcAdd : BitVec 64)
    (hbid : (bid = 6 ∧ nextBid = 7 ∧ ekOff = 400#64 ∧ srcAdd = 0x300#64) ∨
            (bid = 9 ∧ nextBid = 10 ∧ ekOff = 784#64 ∧ srcAdd = 0x480#64))
    (ekSlice : List (BitVec 8)) (hek : ekSlice.length = 384) :
    ((ptsTo (ab 0 + ekOff) .full ekSlice ∗ ptsToUninit (ab 0 + 2736#64) 512) ∗
     ((ptsTo (ab 0 + ekOff) .full ekSlice ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ekSlice)) -∗
       vpkWp onExit pl ab post nextBid [] tailPost)) ⊢
    vpkWp onExit pl ab post bid
      [.i64 18446744073709551232#64, .v128 cst3bc0Vec,
       .v128 vpkMask, .v128 (vpkQVec),
       .i64 (ab 0 + 2752#64)] tailPost := by
  have hloop : ∀ n c, c + n = 16 → c < 16 →
      (ptsTo (ab 0 + ekOff) .full ekSlice ∗
       ptsTo (ab 0 + 2736#64) .full ((polyModQBytes ekSlice).take (32 * c)) ∗
       ptsToUninit (ab 0 + 2736#64 + BitVec.ofNat 64 (32 * c)) (512 - 32 * c) ∗
       ((ptsTo (ab 0 + ekOff) .full ekSlice ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ekSlice)) -∗
         vpkWp onExit pl ab post nextBid [] tailPost)) ⊢
      vpkWp onExit pl ab post bid
        [.i64 (BitVec.ofNat 64 (24 * c) - 384#64), .v128 cst3bc0Vec,
         .v128 vpkMask, .v128 (vpkQVec),
         .i64 (ab 0 + 2752#64 + BitVec.ofNat 64 (32 * c))]
        tailPost := by
    intro n; induction n with
    | zero => intro c hc hc16; omega
    | succ k ih =>
      intro c hc hc16
      have hdst_addr : ab 0 + BitVec.ofNat 64 (2752 + 32 * c + 18446744073709551600) =
          ab 0 + BitVec.ofNat 64 (2736 + 32 * c) := by
        rw [BitVec.ofNat_add, show BitVec.ofNat 64 18446744073709551600 = (-16#64 : BitVec 64) from rfl,
            BitVec.ofNat_add, BitVec.add_comm 2752#64, BitVec.add_assoc,
            show (2752#64 : BitVec 64) + (-16#64) = 2736#64 from rfl,
            BitVec.add_comm _ 2736#64, ← BitVec.ofNat_add]
      have hch := deserModQ_chunk_eq_polyVec128 ekSlice c hc16 hek
      have hl : ∀ o m, o + m ≤ 384 → (readSlice ekSlice o m).length = m :=
        fun o m h => by simp [readSlice, hek]; omega
      have hl0 := hl (24 * c) 8 (by omega); have hl1 := hl (24 * c + 8) 4 (by omega)
      have hl2 := hl (24 * c + 12) 8 (by omega); have hl3 := hl (24 * c + 20) 4 (by omega)
      have hcarve : ptsTo (ab 0 + ekOff) .full ekSlice =
          (ptsTo (ab 0 + ekOff) .full (ekSlice.take (24 * c)) ∗
           ptsTo (ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + srcAdd) .full
             (readSlice ekSlice (24 * c) 8) ∗
           ptsTo (ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + (srcAdd + 8#64)) .full
             (readSlice ekSlice (24 * c + 8) 4) ∗
           ptsTo (ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + (srcAdd + 12#64)) .full
             (readSlice ekSlice (24 * c + 12) 8) ∗
           ptsTo (ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + (srcAdd + 20#64)) .full
             (readSlice ekSlice (24 * c + 20) 4) ∗
           ptsTo (ab 0 + ekOff + BitVec.ofNat 64 (24 * (c + 1))) .full (ekSlice.drop (24 * (c + 1)))) := by
        have hsh : ∀ d : BitVec 64,
            ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + (srcAdd + d) =
            ab 0 + ekOff + BitVec.ofNat 64 (24 * c) + d := fun d => by
          rcases hbid with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
          · rw [bv64_shift_sub_off]; rfl
          · rw [bv64_shift_sub_off]; rfl
        rw [ptsTo_carve_chunk24 (base := ab 0 + ekOff) (dq := .full) hek hc16,
            show ab 0 + 16#64 + (BitVec.ofNat 64 (24 * c) - 384#64) + srcAdd =
              ab 0 + ekOff + BitVec.ofNat 64 (24 * c) by simpa using hsh 0#64,
            hsh 8#64, hsh 12#64, hsh 20#64]
      rcases hbid with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> (
        simp only [BitVec.reduceAdd] at hcarve
        iStart as [hek hpoly hun hcont]
        iDestruct (Entails.of_eq (deser_uninit_split (ab 0 + 2736#64) hc16)) with [hun] as [hu16a hu16b hunRest]
        iDestruct (Entails.of_eq hcarve) with [hek] as [hekPre h0 h1 h2 h3 hekSuf]
        wp_steps; rw [hdst_addr]
        vpk_deser_store_merge ab ekSlice c hc16 hch hpoly hu16a hu16b
        have hcarve_norm := hcarve
        rw [BitVec.add_assoc (ab 0) _ (BitVec.ofNat 64 (24 * (c + 1))), ← BitVec.ofNat_add] at hcarve_norm
        iDestruct (Entails.of_eq hcarve_norm.symm) with [hekPre h0 h1 h2 h3 hekSuf] as hek'
        wp_branch hne
        · rcases k with _ | k'
          · rw [show c = 15 by omega] at hne; exact absurd hne (by decide)
          · rw [bv64_neg_step 24 c 384#64,
                show ab 0 + BitVec.ofNat 64 (2752 + 32 * c + 32) =
                  ab 0 + 2752#64 + BitVec.ofNat 64 (32 * (c + 1)) by
                rw [show 2752 + 32 * c + 32 = 2752 + 32 * (c + 1) by omega, BitVec.ofNat_add, ← BitVec.add_assoc],
                show ab 0 + BitVec.ofNat 64 (2736 + 32 * (c + 1)) =
                  ab 0 + 2736#64 + BitVec.ofNat 64 (32 * (c + 1)) by rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
            iApply (ih (c + 1) (by omega) (by omega)); iFrame
        · have hc15 : c = 15 := by
            have h0 : BitVec.ofNat 64 (24 * c) - 384#64 + 24#64 = 0#64 := by
              simpa [Arm64.ConditionHolds, AtomSep.addPState_z] using hne
            rw [bv64_neg_step 24 c 384#64] at h0
            have h384 : BitVec.ofNat 64 (24 * (c + 1)) = 384#64 := by
              rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 (24 * (c + 1))) 384#64, h0, BitVec.zero_add]
            have := congrArg BitVec.toNat h384; simp [BitVec.toNat_ofNat] at this; omega
          rw [show 32 * (c + 1) = 512 by omega, List.take_of_length_le (by rw [polyModQBytes_length]),
              show 512 - 512 = 0 by rfl, AtomSep.ptsToUninit_zero]
          iApply hcont; iFrame)
  iStart as [[hek hu] hcont]
  rw [show (18446744073709551232#64 : BitVec 64) = BitVec.ofNat 64 (24 * 0) - 384#64 from rfl,
      show ab 0 + 2752#64 = ab 0 + 2752#64 + BitVec.ofNat 64 (32 * 0) by simp]
  iApply (hloop 16 0 rfl (by decide))
  iSplitL [hek]; · iExact hek
  iSplitL []; · rw [List.take_zero, AtomSep.ptsTo_nil]; iFrame
  iSplitL [hu]; · rw [show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero]; iExact hu
  iExact hcont

private theorem vpk_ser_ops_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {K : List Val → SepProp}
    (polyOff : BitVec 64) (ekSlice : List (BitVec 8)) (hek : ekSlice.length = 384)
    {c : Nat} (hc16 : c < 16) :
    (ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) ∗
     ptsTo (ab 0 + 4304#64) .full ((serPoly ekSlice).take (24 * c)) ∗
     ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) (384 - 24 * c) ∗
     ((ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) ∗
       ptsTo (ab 0 + 4304#64) .full ((serPoly ekSlice).take (24 * (c + 1))) ∗
       ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * (c + 1))) (384 - 24 * (c + 1))) -∗
       K [.flags (AtomSep.subPState (BitVec.ofNat 64 (24 * (c + 1))) 384#64),
          .i64 (ab 0 + polyOff + 16#64 + BitVec.ofNat 64 (32 * (c + 1))),
          .i64 (BitVec.ofNat 64 (24 * (c + 1))),
          .v128 (vpkQVec)])) ⊢
    wpOps onExit (vpkCfg pl) ab GeneratedLean.VDec.MlkemValidatePkDecomp.mlkemValidatePk_ir_11.ops
      [.v128 (vpkQVec), .i64 (BitVec.ofNat 64 (24 * c)),
       .i64 (ab 0 + polyOff + 16#64 + BitVec.ofNat 64 (32 * c))]
      (fun env' => K [envGet env' 46, envGet env' 49,
        envGet env' 51, envGet env' 59]) := by
  have h24_split : ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) (384 - 24 * c) =
      (ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) 24 ∗
       ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * (c + 1))) (384 - 24 * (c + 1))) := by
    rw [show 384 - 24 * c = 24 + (384 - 24 * (c + 1)) by omega, ptsToUninit_add (by omega),
        bv64_ofNat_step (ab 0 + 4304#64) 24 c]
  have hser24_sp := ptsToUninit_chunks_eq (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) 0 24
    [4, 2, 4, 2, 4, 2, 4, 2] (by decide) rfl (by decide)
  dsimp only [uninitChunks] at hser24_sp; rw [BitVec.add_zero] at hser24_sp
  have hser24_sp' : ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) 24 =
      (ptsToUninit (ab 0 + BitVec.ofNat 64 (4304 + 24 * c)) 4 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (4304 + 24 * c + (0 + 4))) 2 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (4304 + 24 * c + (0 + 4 + 2))) 4 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (4304 + 24 * c + (0 + 4 + 2 + 4))) 2 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (4304 + 24 * c + (0 + 4 + 2 + 4 + 2))) 4 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (4304 + 24 * c + (0 + 4 + 2 + 4 + 2 + 4))) 2 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (4304 + 24 * c + (0 + 4 + 2 + 4 + 2 + 4 + 2))) 4 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (4304 + 24 * c + (0 + 4 + 2 + 4 + 2 + 4 + 2 + 4))) 2) := by
    rw [hser24_sp]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpoly_addr : ab 0 + polyOff + BitVec.ofNat 64 (16 + 32 * c + 18446744073709551600) =
      ab 0 + polyOff + BitVec.ofNat 64 (32 * c) := by
    rw [show BitVec.ofNat 64 (16 + 32 * c + 18446744073709551600) = BitVec.ofNat 64 (32 * c) by
      rw [BitVec.ofNat_add, BitVec.ofNat_add,
          show BitVec.ofNat 64 18446744073709551600 = (-16#64 : BitVec 64) from rfl,
          BitVec.add_comm 16#64, BitVec.add_assoc,
          show (16#64 : BitVec 64) + (-16#64) = 0#64 from rfl, BitVec.add_zero]]
  have hp0_len : (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)).length = 16 :=
    leBytes128_length _
  have hp1_len : (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)).length = 16 :=
    leBytes128_length _
  have hpoly_carve : ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) =
      (ptsTo (ab 0 + polyOff) .full ((polyModQBytes ekSlice).take (32 * c)) ∗
       ptsTo (ab 0 + polyOff + BitVec.ofNat 64 (32 * c)) .full
         (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)) ∗
       ptsTo (ab 0 + polyOff + BitVec.ofNat 64 (32 * c + 16)) .full
         (leBytes128 (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)) ∗
       ptsTo (ab 0 + polyOff + BitVec.ofNat 64 (32 * (c + 1))) .full
         ((polyModQBytes ekSlice).drop (32 * (c + 1)))) := by
    rw [ptsTo_carve_chunk (32 * c) 32 (by rw [polyModQBytes_length]; omega)
          (by rw [polyModQBytes_length]; decide), polyModQBytes_take_chunk ekSlice hc16]
    dsimp only [polyChunk32]; simp only [hc16, ↓reduceDIte]
    rw [ptsTo_append (by simp [leBytes128_length]), leBytes128_length,
        BitVec.add_assoc (ab 0 + polyOff) (BitVec.ofNat 64 (32 * c)) 16#64, ← BitVec.ofNat_add,
        show 32 * c + 32 = 32 * (c + 1) by omega, AtomSep.sepConj_assoc]
  have htrunc_zext : ∀ x : BitVec 16,
      BitVec.truncate 16 (BitVec.truncate 32 (BitVec.zeroExtend 128 x)) = x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have htrunc32_64 : ∀ x : BitVec 128,
      BitVec.truncate 32 (BitVec.truncate 64 x) = BitVec.truncate 32 x := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have h24_eq : (ptsTo (ab 0 + 4304#64) .full ((serPoly ekSlice).take (24 * c)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4304 + 24 * c)) .full
        (readSlice (serPoly ekSlice) (24 * c) 24)) ⊢
      ptsTo (ab 0 + 4304#64) .full ((serPoly ekSlice).take (24 * (c + 1))) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show 24 * (c + 1) = 24 * c + 24 by omega, List.take_add,
        ptsTo_append (by rw [List.length_take_of_le (by rw [byteEncode_length]; omega)]; simp; omega),
        List.length_take_of_le (by rw [byteEncode_length]; omega)]
    exact Entails.rfl
  iStart as [hpoly hser hun hcont]
  iDestruct (Entails.of_eq h24_split) with [hun] as [hun24 hunRest]
  iDestruct (Entails.of_eq hser24_sp') with [hun24] as [hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7]
  iDestruct (Entails.of_eq hpoly_carve) with [hpoly] as [hpPre hp0 hp1 hpSuf]
  wp_steps; rw [hpoly_addr]
  iApply (wpOps_loadPairQ (dq := .full) hp0_len hp1_len)
  dsimp only [envGet, Val.as64]
  rw [BitVec.add_assoc (ab 0 + polyOff) (BitVec.ofNat 64 (32 * c)) 16#64, ← BitVec.ofNat_add]
  iSplitL [hp0]; · iExact hp0
  iSplitL [hp1]; · iExact hp1
  iIntros [hp0 hp1]
  wp_steps
  rw [word128OfBytesLE_leBytes128, word128OfBytesLE_leBytes128]
  simp only [ser_step_eq, vdec_simdExt16b_8, vdec_dupScalar_h2, htrunc_zext, htrunc32_64]
  set m0 := ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c, by omega⟩)
  set m0Hi := simdExt16b m0 m0 8
  set m1 := ser12VecPipe (PolyVec128 (reducePoly16ModQ ekSlice) ⟨2 * c + 1, by omega⟩)
  set m1Hi := simdExt16b m1 m1 8
  have hser24_m := ptsTo_eq_chunks (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) .full 0
    [leBytes32 (m0.truncate 32), leBytes16 (lane16 m0 2),
     leBytes32 (m0Hi.truncate 32), leBytes16 (lane16 m0Hi 2),
     leBytes32 (m1.truncate 32), leBytes16 (lane16 m1 2),
     leBytes32 (m1Hi.truncate 32), leBytes16 (lane16 m1Hi 2)]
    (by simp) (by simp [leBytes32_length, leBytes16_length])
  dsimp only [ptsToChunks, List.flatten_cons, List.flatten_nil] at hser24_m
  simp only [List.append_nil, ← List.append_assoc, leBytes32_length,
    leBytes16_length, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add] at hser24_m
  iDestruct (Entails.of_eq hser24_m.symm) with [hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7] as hchunk24
  rw [ser12StoreBytes_eq_slice ekSlice c hc16 hek]
  iDestruct (h24_eq) with [hser hchunk24] as hser'
  iDestruct (Entails.of_eq hpoly_carve.symm) with [hpPre hp0 hp1 hpSuf] as hpoly'
  rw [show ab 0 + BitVec.ofNat 64 (4304 + 24 * (c + 1)) =
        ab 0 + 4304#64 + BitVec.ofNat 64 (24 * (c + 1)) by rw [BitVec.ofNat_add, ← BitVec.add_assoc],
      show 16 + 32 * c + 32 = 16 + 32 * (c + 1) by omega, bv64_ofNat_add 24 c]
  iApply hcont; iFrame

private theorem vpk_ser_loop0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (bid nextBid : Nat)
    (hbid : (bid = 11 ∧ nextBid = 12) ∨ (bid = 13 ∧ nextBid = 14) ∨ (bid = 15 ∧ nextBid = 16))
    (polyOff : BitVec 64) (ekSlice : List (BitVec 8)) (hek : ekSlice.length = 384) :
    ((ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) ∗ ptsToUninit (ab 0 + 4304#64) 384) ∗
     ((ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) ∗
       ptsTo (ab 0 + 4304#64) .full (serPoly ekSlice)) -∗
       vpkWp onExit pl ab post nextBid [] tailPost)) ⊢
    vpkWp onExit pl ab post bid
      [.i64 (ab 0 + (polyOff + 16#64)), .i64 0#64, .v128 (vpkQVec)] tailPost := by
  have hloop : ∀ n c, c + n = 16 → c < 16 →
      (ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) ∗
       ptsTo (ab 0 + 4304#64) .full ((serPoly ekSlice).take (24 * c)) ∗
       ptsToUninit (ab 0 + 4304#64 + BitVec.ofNat 64 (24 * c)) (384 - 24 * c) ∗
       ((ptsTo (ab 0 + polyOff) .full (polyModQBytes ekSlice) ∗
         ptsTo (ab 0 + 4304#64) .full (serPoly ekSlice)) -∗
         vpkWp onExit pl ab post nextBid [] tailPost)) ⊢
      vpkWp onExit pl ab post bid
        [.i64 (ab 0 + polyOff + 16#64 + BitVec.ofNat 64 (32 * c)), .i64 (BitVec.ofNat 64 (24 * c)),
         .v128 (vpkQVec)] tailPost := by
    intro n; induction n with
    | zero => intro c hc hc16; omega
    | succ k ih =>
      intro c hc hc16
      rcases hbid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
        iStart as [hpoly hser hun hcont]
        iApply (wpBlock_step rfl)
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        iApply (vpk_ser_ops_step (K := fun xs =>
          VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit (vpkCfg pl)
            (fun nb na => vpkWp onExit pl ab post nb na tailPost) post
            (.condBr (.flags .NE 0) _ [1, 2, 3] _ []) xs mlkemValidatePkIR.allocas ab tailPost)
          polyOff ekSlice hek hc16)
        iSplitL [hpoly]; · iExact hpoly
        iSplitL [hser]; · iExact hser
        iSplitL [hun]; · iExact hun
        iIntros [hpoly' hser' hunRest]
        wp_branch hne
        · rcases k with _ | k'
          · rw [show c = 15 by omega] at hne; simp at hne
          · rw [show ab 0 + polyOff + BitVec.ofNat 64 (16 + 32 * (c + 1)) =
                  ab 0 + polyOff + 16#64 + BitVec.ofNat 64 (32 * (c + 1)) by
                  rw [BitVec.ofNat_add, ← BitVec.add_assoc],
                show ab 0 + BitVec.ofNat 64 (4304 + 24 * (c + 1)) =
                  ab 0 + 4304#64 + BitVec.ofNat 64 (24 * (c + 1)) by
                  rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
            iApply (ih (c + 1) (by omega) (by omega)); iFrame
        · have hc15 : c = 15 := by
            have h384 : BitVec.ofNat 64 (24 * (c + 1)) = 384#64 := by
              simpa [Arm64.ConditionHolds, AtomSep.subPState_z] using hne
            have := congrArg BitVec.toNat h384; simp [BitVec.toNat_ofNat] at this; omega
          rw [show 24 * (c + 1) = 384 by omega,
              List.take_of_length_le (by rw [byteEncode_length]),
              show 384 - 384 = 0 by rfl, AtomSep.ptsToUninit_zero]
          iApply hcont; iFrame)
  iStart as [[hp hu] hcont]
  rw [show ab 0 + (polyOff + 16#64) = ab 0 + polyOff + 16#64 + BitVec.ofNat 64 (32 * 0) by
    rw [show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]]
  iApply (hloop 16 0 rfl (by decide))
  iSplitL [hp]; · iExact hp
  iSplitL []; · rw [List.take_zero, AtomSep.ptsTo_nil]; iFrame
  iSplitL [hu]; · rw [show BitVec.ofNat 64 (24 * 0) = 0#64 from rfl, BitVec.add_zero]; iExact hu
  iExact hcont

/-! ## 4. CPS Phase Proofs (`B3→B5`, `B5→B7`, `B7→B10`, `B10→B12`, `B12/B14→B16`, `B16→End`) -/

private abbrev vpkPost (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac)
    (hdr ek : List (BitVec 8)) (ret : BitVec 64) : SepProp :=
  ⌜(if mlkem768Incremental.validPkBytes hdr ek then ret = 0xff#64
    else (ret = 0#64 ∨ ret = 2#64)) ∧
    (ret.truncate 8 == 0xff#8) = mlkem768Incremental.validPkBytes hdr ek⌝ ∗
  ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek

private abbrev validatePkBytesCallSpec (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac)
    (hdr ek : List (BitVec 8)) : CallSpec :=
  .fn4 (stackNeed := 5824)
    (pre := fun a0 a1 a2 a3 =>
      ⌜a0 = hdrPtr ∧ a1 = BitVec.ofNat 64 hdr.length ∧
        a2 = ekPtr ∧ a3 = BitVec.ofNat 64 ek.length ∧
        hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧ ekPtr.toNat + ek.length ≤ 2 ^ 64⌝ ∗
      ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek)
    (post := fun _ _ _ _ r0 => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek r0)

private theorem vpk_chkShape :
    checkFnCallSpecShape mlkemValidatePkMachCFG mlkemValidatePkHints mlkemValidatePkIR
      (CallSig.c 4 1 5824).argLocs (CallSig.c 4 1 5824).retLocs = true := by
  decide

private theorem vpk_noLiveVen {pl : LinkPlacement} (hpl : ValidatePkPlacement pl) :
    ∀ r ∈ validatePkAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ mlkemValidatePkMachCFG.liveCallOffsets →
      pl.veneerAt validatePkAtom.id r.offset = none :=
  noLiveVen_of_offsets
    [0x048, 0x088, 0x24c, 0x360, 0x434, 0x448, 0x578, 0x588, 0x6b4, 0x6c4, 0x7e8, 0x7fc, 0x818]
    (by
      intro off h; simp at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact hpl.ven_048 | exact hpl.ven_088 | exact hpl.ven_24c | exact hpl.ven_360
        | exact hpl.ven_434 | exact hpl.ven_448 | exact hpl.ven_578 | exact hpl.ven_588
        | exact hpl.ven_6b4 | exact hpl.ven_6c4 | exact hpl.ven_7e8 | exact hpl.ven_7fc
        | exact hpl.ven_818)
    (by decide)

private theorem ptsToUninit_4720_b0 (p : BitVec 64) :
    ptsToUninit p 4720 =
      (ptsToUninit p 624 ∗ ptsToUninit (p + 624#64) 8 ∗ ptsToUninit (p + 632#64) 4088) := by
  simpa [uninitChunks] using ptsToUninit_eq_chunks p 0 [624, 8, 4088] (by decide) (by decide)

private theorem ptsToUninit_4720_main (p : BitVec 64) :
    ptsToUninit p 4720 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 1152 ∗ ptsToUninit (p + 1168#64) 16 ∗
       ptsToUninit (p + 1184#64) 16 ∗ ptsToUninit (p + 1200#64) 32 ∗ ptsToUninit (p + 1232#64) 480 ∗
       ptsToUninit (p + 1712#64) 512 ∗ ptsToUninit (p + 2224#64) 512 ∗ ptsToUninit (p + 2736#64) 32 ∗
       ptsToUninit (p + 2768#64) 480 ∗ ptsToUninit (p + 3248#64) 672 ∗ ptsToUninit (p + 3920#64) 384 ∗
       ptsToUninit (p + 4304#64) 384 ∗ ptsToUninit (p + 4688#64) 32) := by
  simpa [uninitChunks] using ptsToUninit_eq_chunks p 0
    [16, 1152, 16, 16, 32, 480, 512, 512, 32, 480, 672, 384, 384, 32] (by decide) (by decide)

private theorem vpk_b3_to_b5_cps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (ek0 : List (BitVec 8)) (hek0 : ek0.length = 384) :
    ((ValidatePkLoadedCtx pl ∗ ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsToUninit (ab 0 + 2224#64) 1024) ∗
     ((ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek0) ∗
       ptsToUninit (ab 0 + 2224#64) 512) -∗
       vpkWp onExit pl ab post 5 [.v128 cst3bc0Vec] tailPost)) ⊢
    vpkWp onExit pl ab post 3 [] tailPost := by
  have hro : ValidatePkLoadedCtx pl ⊢
      ptsTo (pl.atomAddr cst16_off3bc0Atom.id) .discarded (leBytes128 cst3bc0Vec) := by
    refine Entails.trans ?_ (roData_cst3bc0 pl)
    unfold ValidatePkLoadedCtx; iStart as [_ _ _ _ _ h]; iExact h
  iStart as [[#hctx hek0 hu2224_all] hcont]
  iDestruct (hro) with [#hctx] as #hroCell
  iApply (wpBlock_step rfl)
  iterate 6 iApply (wpOps_pure)
  iApply (wpOps_loadQ (dq := .discarded) (leBytes128_length cst3bc0Vec))
  iSplitL []
  · dsimp only [envGet, evalPureOp, Val.as64]
    rw [vpk_symAddr_4, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; iExact hroCell
  iIntros _
  iterate 6 iApply (wpOps_pure)
  vpk_zero_q (ab 0) hu2224_all 2224 1024 496 63
  wp_steps; wp_jump
  have hsp := ptsToUninit_chunks_eq (ab 0) 2224 1024 [512, 512] (by decide) rfl (by decide)
  dsimp only [uninitChunks] at hsp
  iDestruct (Entails.of_eq hsp) with [hu2224_all] as [hu2224 hu2736]
  rw [word128OfBytesLE_leBytes128]; simp_dup8h
  iApply (vpk_deser_b4_loop0 ek0 hek0)
  iSplitL [hek0 hu2736]; · iFrame
  iIntros [hek0 hpoly0]; iApply hcont; iFrame

private theorem vpk_b5_to_b7_cps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64) {post tailPost : List Val → SepProp}
    (ek0 ek1 : List (BitVec 8)) (hek1 : ek1.length = 384) :
    ((ValidatePkLoadedCtx pl ∗
      ptsTo (ab 0 + 400#64) .full ek1 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek0) ∗
      ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 1200#64) 512) ∗
     ((ptsTo (ab 0 + 400#64) .full ek1 ∗ ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗
       ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek1) ∗
       ptsTo (ab 0) .full (leBytes128 cst3bc0Vec)) -∗
       vpkWp onExit pl ab post 7 [] tailPost)) ⊢
    vpkWp onExit pl ab post 5 [.v128 cst3bc0Vec] tailPost := by
  iStart as [[#hctx hek1 hpoly0 hu0 hu1200] hcont]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl .full (polyModQBytes ek0) 512) with [#hctx] as #hmc
  wp_steps
  vpk_memcpy_stack .full (polyModQBytes ek0) 512 (polyModQBytes_length ek0) hab0 hpoly0 hu1200 hp0
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek0)) with [hpoly0] as hu2736
  wp_steps; vpk_zero_q (ab 0) hu2736 2736 512 496 31; wp_steps; wp_jump
  rw [word128OfBytesLE_leBytes128]; simp_dup8h
  iApply (vpk_deser_neg_loop0 6 7 400#64 0x300#64 (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ek1 hek1)
  iSplitL [hek1 hu2736]; · iFrame
  iIntros [hek1 hpoly1]; iApply hcont; iFrame

private theorem vpk_b7_to_b10_cps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64) {post tailPost : List Val → SepProp}
    (ek1 ek2 : List (BitVec 8)) (hek2 : ek2.length = 384) :
    ((ValidatePkLoadedCtx pl ∗
      ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek1) ∗
      ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗ ptsToUninit (ab 0 + 1712#64) 512) ∗
     ((ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
       ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek2) ∗
       ptsTo (ab 0) .full (leBytes128 cst3bc0Vec)) -∗
       vpkWp onExit pl ab post 10 [] tailPost)) ⊢
    vpkWp onExit pl ab post 7 [] tailPost := by
  iStart as [[#hctx hek2 hpoly1 hcst hu1712] hcont]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl .full (polyModQBytes ek1) 512) with [#hctx] as #hmc
  wp_steps
  vpk_memcpy_stack .full (polyModQBytes ek1) 512 (polyModQBytes_length ek1) hab0 hpoly1 hu1712 hp1
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek1)) with [hpoly1] as hu2736
  wp_steps; vpk_zero_pq (ab 0) hu2736 2736 512 0 11; wp_steps; wp_jump
  wp_steps; vpk_zero_pq (ab 0) hu2736 2736 512 384 3; wp_steps; wp_jump
  rw [word128OfBytesLE_leBytes128]; simp_dup8h
  iApply (vpk_deser_neg_loop0 9 10 784#64 0x480#64 (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ek2 hek2)
  iSplitL [hek2 hu2736]; · iFrame
  iIntros [hek2 hpoly2]; iApply hcont; iFrame

private theorem vpk_b10_to_b12_cps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64) {post tailPost : List Val → SepProp}
    (ek0 ek2 : List (BitVec 8)) (hek0 : ek0.length = 384) :
    ((ValidatePkLoadedCtx pl ∗
      ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗
      ptsTo (ab 0 + 2736#64) .full (polyModQBytes ek2) ∗
      ptsToUninit (ab 0 + 2224#64) 512 ∗ ptsToUninit (ab 0 + 3248#64) 672 ∗
      ptsToUninit (ab 0 + 4304#64) 384) ∗
     ((ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗
       ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗
       ptsTo (ab 0 + 4304#64) .full (serPoly ek0) ∗
       ptsToUninit (ab 0 + 2736#64) 384 ∗ ptsToUninit (ab 0 + 3120#64) 800) -∗
       vpkWp onExit pl ab post 12 [] tailPost)) ⊢
    vpkWp onExit pl ab post 10 [] tailPost := by
  iStart as [[#hctx hp0 hpoly2 hu2224 hu3248 hu4304] hcont]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl .full (polyModQBytes ek2) 512) with [#hctx] as #hmc
  iDestruct (vpk_memset_fnSpec (onExit := onExit) hpl 800) with [#hctx] as #hms
  wp_steps
  vpk_memcpy_stack .full (polyModQBytes ek2) 512 (polyModQBytes_length ek2) hab0 hpoly2 hu2224 hp2
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek2)) with [hpoly2] as hu2736
  have hsp1 := ptsToUninit_chunks_eq (ab 0) 2736 1184 [512, 672] (by decide) rfl (by decide)
  have hsp2 := ptsToUninit_chunks_eq (ab 0) 2736 1184 [384, 800] (by decide) rfl (by decide)
  dsimp only [uninitChunks] at hsp1 hsp2
  iDestruct (Entails.of_eq (hsp1.symm.trans hsp2)) with [hu2736 hu3248] as [hu2736a hu3120]
  wp_steps; wp_call (memsetCallSpec 800 1040)
  iSplitL [hu3120]
  · dsimp_call; iSplitL []
    · iPureIntro; exact ⟨rfl, vpk_ab_add_bnd hab0 (off := 3120) (len := 800) (by omega)⟩
    · iExact hu3120
  dsimp_call; iIntros %_ms0 [%_hrs0 h3120]
  iMod (ptsTo_to_uninit_exact (by rw [List.length_replicate]; rfl :
      (List.replicate (BitVec.zeroExtend 64 800#32).toNat
        (BitVec.truncate 8 (BitVec.zeroExtend 64 0#32))).length = 800)) with [h3120] as hu3120
  wp_steps; vpk_zero_q (ab 0) hu4304 4304 384 368 23; wp_steps; wp_jump; simp_dup8h
  iApply (vpk_ser_loop0 11 12 (Or.inl ⟨rfl, rfl⟩) 1200#64 ek0 hek0)
  iSplitL [hp0 hu4304]; · iFrame
  iIntros [hp0 hser0]; iApply hcont; iFrame

private abbrev SerCopySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (bid nextBid : Nat) (dstOff polyOff : BitVec 64) (ekPrev ekNext : List (BitVec 8)) : Prop :=
  ((ValidatePkLoadedCtx pl ∗ ptsTo (ab 0 + 4304#64) .full (serPoly ekPrev) ∗
    ptsToUninit (ab 0 + dstOff) 384 ∗ ptsToUninit (ab 0 + 3920#64) 384 ∗
    ptsTo (ab 0 + polyOff) .full (polyModQBytes ekNext)) ∗
   ((ptsTo (ab 0 + dstOff) .full (serPoly ekPrev) ∗ ptsToUninit (ab 0 + 3920#64) 384 ∗
     ptsTo (ab 0 + polyOff) .full (polyModQBytes ekNext) ∗
     ptsTo (ab 0 + 4304#64) .full (serPoly ekNext)) -∗
     vpkWp onExit pl ab post nextBid [] tailPost)) ⊢
  vpkWp onExit pl ab post bid [] tailPost

local macro "prove_ser_copy" onExit:term:max hpl:term:max ab:term:max hab0:term:max
    ekPrev:term:max ekNext:term:max hekNext:term:max
    serBid:term:max nextBid:term:max hbidPrf:term:max polyOff:term:max : tactic => `(tactic| (
  have hserLen : (serPoly $ekPrev).length = 384 := byteEncode_length 12 _
  dsimp only [SerCopySpec]
  iStart as [[#hctx hser huDst hu3920 hp] hcont]
  iDestruct (vpk_memcpy_fnSpec (onExit := $onExit) $hpl .full (serPoly $ekPrev) 384) with [#hctx] as #hmc
  wp_steps; vpk_memcpy_stack .full (serPoly $ekPrev) 384 hserLen $hab0 hser hu3920 h3920
  wp_steps; vpk_memcpy_stack .full (serPoly $ekPrev) 384 hserLen $hab0 h3920 huDst hDst
  iMod (ptsTo_to_uninit_exact hserLen) with [h3920] as hu3920
  iMod (ptsTo_to_uninit_exact hserLen) with [hser] as hu4304
  wp_steps; vpk_zero_q ($ab 0) hu4304 4304 384 368 23; wp_steps; wp_jump; simp_dup8h
  iApply (vpk_ser_loop0 $serBid $nextBid $hbidPrf $polyOff $ekNext $hekNext)
  iSplitL [hp hu4304]; · iFrame
  iIntros [hp hserNext]; iApply hcont; iFrame))

private theorem vpk_b12_to_b14_cps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64) {post tailPost : List Val → SepProp}
    (ekPrev ekNext : List (BitVec 8)) (hekNext : ekNext.length = 384) :
    SerCopySpec (onExit := onExit) (pl := pl) ab post tailPost 12 14 2736#64 1712#64 ekPrev ekNext := by
  prove_ser_copy onExit hpl ab hab0 ekPrev ekNext hekNext 13 14 (Or.inr (Or.inl ⟨rfl, rfl⟩)) 1712#64

private theorem vpk_b14_to_b16_cps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64) {post tailPost : List Val → SepProp}
    (ekPrev ekNext : List (BitVec 8)) (hekNext : ekNext.length = 384) :
    SerCopySpec (onExit := onExit) (pl := pl) ab post tailPost 14 16 3120#64 2224#64 ekPrev ekNext := by
  prove_ser_copy onExit hpl ab hab0 ekPrev ekNext hekNext 15 16 (Or.inr (Or.inr ⟨rfl, rfl⟩)) 2224#64

private theorem vpk_b16_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {ab : AllocaId → BitVec 64}
    (hab0 : (ab 0).toNat + 4720 ≤ 2 ^ 64)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr64 : hdr.length = 64) (hek1152 : ek.length = 1152)
    (hhash_eq : sha3_256List (ek ++ hdr.take 32) = (hdr.drop 32).take 32) :
    let ek0 := (ek.drop 0).take 384
    let ek1 := (ek.drop 384).take 384
    let ek2 := (ek.drop 768).take 384
    (ValidatePkLoadedCtx pl ∗
     ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗
     ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 32) ∗
     ptsTo (ab 0 + 1200#64) .full (polyModQBytes ek0) ∗
     ptsTo (ab 0 + 1712#64) .full (polyModQBytes ek1) ∗
     ptsTo (ab 0 + 2224#64) .full (polyModQBytes ek2) ∗
     ptsTo (ab 0 + 2736#64) .full (serPoly ek0) ∗
     ptsTo (ab 0 + 3120#64) .full (serPoly ek1) ∗
     ptsTo (ab 0 + 4304#64) .full (serPoly ek2) ∗
     ptsTo (ab 0) .full (leBytes128 cst3bc0Vec) ∗
     ptsToUninit (ab 0 + 3504#64) 384 ∗ ptsToUninit (ab 0 + 3888#64) 16 ∗
     ptsToUninit (ab 0 + 3904#64) 16 ∗ ptsToUninit (ab 0 + 3920#64) 384 ∗
     ptsToUninit (ab 0 + 4688#64) 32 ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek) ⊢
    wpBlock onExit (vpkCfg pl) mlkemValidatePkIR ab
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
        ptsToUninit (ab 0) 4720 ∗ emp) 16 []
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0)) := by
  intro ek0 ek1 ek2
  let ser0 := serPoly ek0
  let ser1 := serPoly ek1
  let ser2 := serPoly ek2
  have hserLen : ∀ xs, (serPoly xs).length = 384 := fun _ => byteEncode_length 12 _
  iStart as [#hctx hek0 hek1 hek2 hhdr32 hp0 hp1 hp2 h2736 h3120 hser2 hcst hu3504 hu3888 hu3904 hu3920 hu4688 hhdr hek]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl .full ser2 384) with [#hctx] as #hmcSer2
  wp_steps; vpk_memcpy_stack .full ser2 384 (hserLen ek2) hab0 hser2 hu3920 h3920
  wp_steps; vpk_memcpy_stack .full ser2 384 (hserLen ek2) hab0 h3920 hu3504 h3504
  have hhdr32_sp : ptsTo (ab 0 + 1168#64) .full (hdr.take 32) =
      (ptsTo (ab 0 + 1168#64) .full (hdr.take 16) ∗
       ptsTo (ab 0 + 1168#64 + 16#64) .full ((hdr.drop 16).take 16)) := by
    rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add,
        ptsTo_append (by simp [hhdr64]), List.length_take_of_le (by omega)]
  iDestruct (Entails.of_eq hhdr32_sp) with [hhdr32] as [hhdr16a hhdr16b]
  wp_steps
  set reenc := ser0 ++ ser1 ++ ser2 ++ hdr.take 32
  have hreenc_len : reenc.length = 1184 := by simp [reenc, ser0, ser1, ser2, hserLen, hhdr64]
  have hreencBack :
      (ptsTo (ab 0 + 2736#64) .full ser0 ∗ ptsTo (ab 0 + 3120#64) .full ser1 ∗
       ptsTo (ab 0 + 3504#64) .full ser2 ∗
       ptsTo (ab 0 + 3888#64) .full (leBytes128 (word128OfBytesLE (hdr.take 16) 0)) ∗
       ptsTo (ab 0 + 3904#64) .full (leBytes128 (word128OfBytesLE ((hdr.drop 16).take 16) 0))) ⊢
      ptsTo (ab 0 + 2736#64) .full reenc := by
    have hch := ptsTo_eq_chunks (ab 0) .full 2736 [ser0, ser1, ser2, hdr.take 32] (by simp)
      (by simp [ser0, ser1, ser2, hserLen, hhdr64])
    dsimp only [ptsToChunks, List.flatten_cons, List.flatten_nil] at hch
    simp only [ser0, ser1, ser2, hserLen, List.append_nil, ← List.append_assoc] at hch
    rw [show ab 0 + 3904#64 = (ab 0 + 3888#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo_hdr32_of_pair16 (ab 0 + 3888#64) hhdr64, ← hch]; exact Entails.rfl
  iDestruct (Entails.of_eq (by
    rw [vpk_ek_msg_split (ab 0) hek1152 hhdr64, hhdr32_sp, BitVec.add_assoc]; rfl :
    (ptsTo (ab 0 + 16#64) .full ek0 ∗ ptsTo (ab 0 + 400#64) .full ek1 ∗
     ptsTo (ab 0 + 784#64) .full ek2 ∗ ptsTo (ab 0 + 1168#64) .full (hdr.take 16) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (1168 + 16)) .full ((hdr.drop 16).take 16)) =
    ptsTo (ab 0 + 16#64) .full (ek ++ hdr.take 32))) with [hek0 hek1 hek2 hhdr16a hhdr16b] as hmsg
  iDestruct (hreencBack) with [h2736 h3120 h3504 hu3888 hu3904] as hreenc
  iDestruct (vpk_bcmp_fnSpec (onExit := onExit) hpl (ab 0 + 16#64) (ab 0 + 2736#64) .full .full
    (ek ++ hdr.take 32) reenc) with [#hctx] as #hbcmpFn
  wp_call (abiToCallSpec3 (bcmpSpec (ab 0 + 16#64) (ab 0 + 2736#64) .full .full
    (ek ++ hdr.take 32) reenc) 1040)
  iSplitL [hmsg hreenc]
  · dsimp_call; iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, by simp [hek1152, hhdr64], by simp [hek1152, hhdr64, hreenc_len],
        by simpa [hek1152, hhdr64] using vpk_ab_add_bnd hab0 (off := 16) (len := 1184) (by omega),
        by simpa [hreenc_len] using vpk_ab_add_bnd hab0 (off := 2736) (len := 1184) (by omega)⟩
    · iFrame
  dsimp_call; iIntros %bcmpRet [%hbcmp hmsg hreenc]
  iMod (ptsTo_to_uninit_exact (leBytes128_length cst3bc0Vec)) with [hcst] as hu0
  iMod (ptsTo_to_uninit_exact (by simp [hek1152, hhdr64] : (ek ++ hdr.take 32).length = 1184)) with [hmsg] as hu16
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek0)) with [hp0] as hu1200
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek1)) with [hp1] as hu1712
  iMod (ptsTo_to_uninit_exact (polyModQBytes_length ek2)) with [hp2] as hu2224
  iMod (ptsTo_to_uninit_exact hreenc_len) with [hreenc] as hu2736
  iMod (ptsTo_to_uninit_exact (hserLen ek2)) with [h3920] as hu3920
  iMod (ptsTo_to_uninit_exact (hserLen ek2)) with [hser2] as hu4304
  have hre4720 := ptsToUninit_chunks_eq (ab 0) 0 4720
    [16, 1184, 512, 512, 512, 1184, 384, 384, 32] (by decide) rfl (by decide)
  dsimp only [uninitChunks] at hre4720; simp only [BitVec.add_zero] at hre4720
  iDestruct (Entails.of_eq hre4720.symm) with
    [hu0 hu16 hu1200 hu1712 hu2224 hu2736 hu3920 hu4304 hu4688] as huAll
  wp_steps
  have hvalid := validPkBytes_eq_reencoded_decide hhdr64 hek1152 hhash_eq
  wp_branch hbcmp0 <;> (
    wp_steps; wp_jump; wp_steps; wp_ret; dsimp only [vpkPost]; iSplitL []
    · iPureIntro; rw [hvalid]
      first
      | (have heq : ek ++ hdr.take 32 = reenc := hbcmp.mp (by simpa using hbcmp0)
         simp [reenc, ser0, ser1, ser2, ek0, ek1, ek2] at heq; simp [heq])
      | (have hne : ek ++ hdr.take 32 ≠ reenc := fun h => by have hz := hbcmp.mpr h; simp [hz] at hbcmp0
         simp [reenc, ser0, ser1, ser2, ek0, ek1, ek2] at hne; simp [hne])
    · iFrame)

private theorem vpk_hash_ccmp_iff {hdr h32 : List (BitVec 8)}
    (hhdr64 : hdr.length = 64) (hhash_len : h32.length = 32) :
    (Arm64.ConditionHolds .NE
      (if Arm64.ConditionHolds .EQ
        (if Arm64.ConditionHolds .EQ
          (if Arm64.ConditionHolds .EQ
            (AtomSep.subPState (word64OfBytesLE (h32.take 8) 0) (word64OfBytesLE ((hdr.drop 32).take 8) 0))
            then AtomSep.subPState (word64OfBytesLE ((h32.drop 8).take 8) 0) (word64OfBytesLE ((hdr.drop 40).take 8) 0)
            else Arm64.PState.ofBits4 0#4)
          then AtomSep.subPState (word64OfBytesLE ((h32.drop 16).take 8) 0) (word64OfBytesLE ((hdr.drop 48).take 8) 0)
          else Arm64.PState.ofBits4 0#4)
        then AtomSep.subPState (word64OfBytesLE (h32.drop 24) 0) (word64OfBytesLE (hdr.drop 56) 0)
        else Arm64.PState.ofBits4 0#4) = false) ↔
    h32 = (hdr.drop 32).take 32 := by
  have hw8 : ∀ (xs : List (BitVec 8)) (off : Nat),
      word64OfBytesLE ((xs.drop off).take 8) 0 = word64OfBytesLE xs off := fun xs off =>
    word64OfBytesLE_congr fun j hj => by simp [List.getD_eq_getElem?_getD, hj]
  have hht : ∀ off, off + 8 ≤ 32 →
      word64OfBytesLE hdr (32 + off) = word64OfBytesLE ((hdr.drop 32).take 32) off := fun off ho =>
    word64OfBytesLE_congr fun j hj => by
      simp [List.getD_eq_getElem?_getD, show off + j < 32 by omega, Nat.add_assoc]
  rw [show h32.take 8 = (h32.drop 0).take 8 by simp,
      show h32.drop 24 = (h32.drop 24).take 8 from (List.take_of_length_le (by simp [hhash_len])).symm,
      show hdr.drop 56 = (hdr.drop 56).take 8 from (List.take_of_length_le (by simp [hhdr64])).symm,
      hw8 h32 0, hw8 h32 8, hw8 h32 16, hw8 h32 24,
      hw8 hdr 32, hw8 hdr 40, hw8 hdr 48, hw8 hdr 56,
      show word64OfBytesLE hdr 32 = word64OfBytesLE hdr (32 + 0) from rfl,
      show (40 : Nat) = 32 + 8 from rfl, show (48 : Nat) = 32 + 16 from rfl, show (56 : Nat) = 32 + 24 from rfl,
      hht 0 (by decide), hht 8 (by decide), hht 16 (by decide), hht 24 (by decide),
      eq32_iff_four_word64 hhash_len (by simp [hhdr64])]
  by_cases h0 : word64OfBytesLE h32 0 = word64OfBytesLE ((hdr.drop 32).take 32) 0 <;>
  by_cases h8 : word64OfBytesLE h32 8 = word64OfBytesLE ((hdr.drop 32).take 32) 8 <;>
  by_cases h16 : word64OfBytesLE h32 16 = word64OfBytesLE ((hdr.drop 32).take 32) 16 <;>
  by_cases h24 : word64OfBytesLE h32 24 = word64OfBytesLE ((hdr.drop 32).take 32) 24 <;>
  simp [Arm64.ConditionHolds, AtomSep.subPState_z, h0, h8, h16, h24,
    show (Arm64.PState.ofBits4 0#4).z = false from rfl]

/-- Phase 1–3 (`B2 → End`): hash check + deserialize/re-serialize 3 polynomials + `bcmp`. -/
private theorem vpk_b2_to_end {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl) {allocaBase : AllocaId → BitVec 64}
    (hab0 : (allocaBase 0).toNat + 4720 ≤ 2 ^ 64)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8))
    (hhdr64 : hdr.length = 64) (hek1152 : ek.length = 1152)
    (hek_bnd : ekPtr.toNat + ek.length ≤ 2 ^ 64) :
    (ValidatePkLoadedCtx pl ∗
     ptsTo hdrPtr dqHdr hdr ∗ ptsTo ekPtr dqEk ek ∗
     ptsToUninit (allocaBase 0) 4720) ⊢
    wpBlock onExit (vpkCfg pl) mlkemValidatePkIR allocaBase
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
        ptsToUninit (allocaBase 0) 4720 ∗ emp)
      2 [.i64 ekPtr, .i64 hdrPtr]
      (fun rv => vpkPost hdrPtr ekPtr dqHdr dqEk hdr ek (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0)) := by
  iStart as [#hctx hhdr hek halloca]
  iDestruct (Entails.of_eq (ptsToUninit_4720_main (allocaBase 0))) with [halloca] as
    [hu0 hu16 hu1168 hu1184 hu1200 hu1232 hu1712 hu2224 hu2736 hu2768 hu3248 hu3920 hu4304 hu4688]
  iDestruct (vpk_memcpy_fnSpec (onExit := onExit) hpl dqEk ek 1152) with [#hctx] as #hmcEk
  iDestruct (vpk_keccak_fnSpec (onExit := onExit) hpl .full .full
    (allocaBase 0 + 16#64) (ek ++ hdr.take 32)) with [#hctx] as #hkFn
  wp_steps
  wp_call (memcpyCallSpec dqEk ek 1152 1040)
  iSplitL [hek hu16]
  · dsimp_call; iSplitL []
    · iPureIntro; exact ⟨hek1152, rfl, vpk_ab_add_bnd hab0 (off := 16) (len := 1152) (by omega),
        by simpa [hek1152] using hek_bnd⟩
    · iFrame
  dsimp_call; iIntros %_mc0 [%_hr0 hekCopy hek]
  have hhdr_split4 : ptsTo hdrPtr dqHdr hdr =
      (ptsTo hdrPtr dqHdr (hdr.take 16) ∗ ptsTo (hdrPtr + 16#64) dqHdr ((hdr.drop 16).take 16) ∗
       ptsTo (hdrPtr + 32#64) dqHdr ((hdr.drop 32).take 8) ∗
       ptsTo (hdrPtr + 40#64) dqHdr ((hdr.drop 40).take 8) ∗
       ptsTo (hdrPtr + 48#64) dqHdr ((hdr.drop 48).take 8) ∗
       ptsTo (hdrPtr + 56#64) dqHdr (hdr.drop 56)) := by
    have h := ptsTo_split_slices hdrPtr dqHdr hdr [16, 16, 8, 8, 8, 8] (by decide) (by simp [hhdr64]) (by omega)
    dsimp only [listSlices, ptsToChunks] at h
    simp only [List.drop_zero, List.length_take, List.length_drop, hhdr64, BitVec.add_zero,
      List.take_of_length_le (show (hdr.drop 56).length ≤ 8 by simp [hhdr64])] at h
    simpa using h
  have h1200_4x8 := ptsToUninit_chunks_eq (allocaBase 0) 1200 32 [8, 8, 8, 8] (by decide) rfl (by decide)
  have h4688_2x16 := ptsToUninit_chunks_eq (allocaBase 0) 4688 32 [16, 16] (by decide) rfl (by decide)
  dsimp only [uninitChunks] at h1200_4x8 h4688_2x16
  simp only [Nat.reduceAdd] at h1200_4x8 h4688_2x16
  iDestruct (Entails.of_eq hhdr_split4) with [hhdr] as [hh0 hh1 hh2 hh3 hh4 hh5]
  iDestruct (Entails.of_eq h1200_4x8) with [hu1200] as [hd0 hd1 hd2 hd3]
  iDestruct (Entails.of_eq h4688_2x16) with [hu4688] as [hz0 hz1]
  have h16a : (hdr.take 16).length = 16 := by simp [hhdr64]
  have h16b : ((hdr.drop 16).take 16).length = 16 := by simp [hhdr64]
  wp_steps
  iApply (wpOps_storePairQ_split_uninit)
  dsimp only [envGet, Val.as64, Val.as128]
  rw [show BitVec.ofNat 64 (4720 + 18446744073709551584) = 4688#64 from rfl,
      BitVec.add_assoc (allocaBase 0) 4688#64 16#64, show (4688#64 : BitVec 64) + 16#64 = 4704#64 from rfl]
  iSplitL [hz0]; · iExact hz0
  iSplitL [hz1]; · iExact hz1
  iIntros [hz0 hz1]; wp_steps
  iMod (ptsToU128_to_uninit _ _) with [hz0] as hz0
  iMod (ptsToU128_to_uninit _ _) with [hz1] as hz1
  iDestruct (Entails.of_eq h4688_2x16.symm) with [hz0 hz1] as hu4688
  iDestruct (Entails.of_eq (by
    rw [show allocaBase 0 + 1184#64 = (allocaBase 0 + 1168#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo_hdr32_of_pair16 (allocaBase 0 + 1168#64) hhdr64,
        ptsTo_append (by simp [hek1152, hhdr64]), hek1152, BitVec.add_assoc]; rfl :
    (ptsTo (allocaBase 0 + 16#64) .full ek ∗
     ptsTo (allocaBase 0 + 1168#64) .full (leBytes128 (word128OfBytesLE (hdr.take 16) 0)) ∗
     ptsTo (allocaBase 0 + 1184#64) .full (leBytes128 (word128OfBytesLE ((hdr.drop 16).take 16) 0))) =
    ptsTo (allocaBase 0 + 16#64) .full (ek ++ hdr.take 32))) with [hekCopy hu1168 hu1184] as hmsg
  iDestruct (Entails.of_eq (by
    have hch := ptsTo_eq_chunks (allocaBase 0) .full 1200
      [leBytes64 (allocaBase 0 + 16#64), leBytes64 1184#64,
       leBytes64 (allocaBase 0 + 16#64), leBytes64 1184#64]
      (by simp) (by simp [leBytes64_length])
    dsimp only [ptsToChunks, List.flatten_cons, List.flatten_nil] at hch
    simp only [leBytes64_length, List.append_nil, ← List.append_assoc] at hch
    rw [show (ek ++ hdr.take 32).length = 1184 by simp [hek1152, hhdr64]]
    unfold keccakSlicePairBytes; exact hch.symm :
    (ptsTo (allocaBase 0 + 1200#64) .full (leBytes64 (allocaBase 0 + 16#64)) ∗
     ptsTo (allocaBase 0 + 1208#64) .full (leBytes64 1184#64) ∗
     ptsTo (allocaBase 0 + 1216#64) .full (leBytes64 (allocaBase 0 + 16#64)) ∗
     ptsTo (allocaBase 0 + 1224#64) .full (leBytes64 1184#64)) =
    ptsTo (allocaBase 0 + 1200#64) .full
      (keccakSlicePairBytes (allocaBase 0 + 16#64) (ek ++ hdr.take 32).length
        (allocaBase 0 + 16#64) (ek ++ hdr.take 32).length))) with [hd0 hd1 hd2 hd3] as hdesc
  wp_call (abiToCallSpec3 (keccak2_136_06SingleSpec .full .full
    (allocaBase 0 + 16#64) (ek ++ hdr.take 32)) 1040)
  iSplitL [hdesc hmsg hu4688 hu2736]
  · dsimp_call; iSplitL []
    · iPureIntro
      exact ⟨by simp [hek1152, hhdr64],
        by simpa [hek1152, hhdr64] using vpk_ab_add_bnd hab0 (off := 16) (len := 1184) (by omega)⟩
    · iFrame
  dsimp_call; iIntros %_k0 [hdesc hmsg hhash hhash2]
  have hhash_len : (sha3_256List (ek ++ hdr.take 32)).length = 32 := sha3_256List_length _
  iMod (ptsTo_to_uninit_exact (by unfold keccakSlicePairBytes; simp [leBytes64_length] :
    (keccakSlicePairBytes (allocaBase 0 + 16#64) (ek ++ hdr.take 32).length
      (allocaBase 0 + 16#64) (ek ++ hdr.take 32).length).length = 32)) with [hdesc] as hu1200
  iMod (ptsTo_to_uninit_exact hhash_len) with [hhash2] as hu2736
  set h32 := sha3_256List (ek ++ hdr.take 32)
  have hh32_split : ptsTo (allocaBase 0 + 4688#64) .full h32 =
      (ptsTo (allocaBase 0 + 4688#64) .full (h32.take 8) ∗
       ptsTo (allocaBase 0 + 4696#64) .full ((h32.drop 8).take 8) ∗
       ptsTo (allocaBase 0 + 4704#64) .full ((h32.drop 16).take 8) ∗
       ptsTo (allocaBase 0 + 4712#64) .full (h32.drop 24)) := by
    have h := ptsTo_split_slices (allocaBase 0 + 4688#64) .full h32 [8, 8, 8, 8] (by decide) (by simp [hhash_len]) (by omega)
    dsimp only [listSlices, ptsToChunks] at h
    simp only [List.drop_zero, List.length_take, List.length_drop, hhash_len, BitVec.add_zero,
      BitVec.add_assoc,
      List.take_of_length_le (show (h32.drop 24).length ≤ 8 by simp [hhash_len])] at h
    simpa using h
  iDestruct (Entails.of_eq hh32_split) with [hhash] as [hk0 hk1 hk2 hk3]
  have hh2_8 : ((hdr.drop 32).take 8).length = 8 := by simp [hhdr64]
  have hh3_8 : ((hdr.drop 40).take 8).length = 8 := by simp [hhdr64]
  have hh4_8 : ((hdr.drop 48).take 8).length = 8 := by simp [hhdr64]
  have hh5_8 : (hdr.drop 56).length = 8 := by simp [hhdr64]
  have hk0_8 : (h32.take 8).length = 8 := by simp [hhash_len]
  have hk1_8 : ((h32.drop 8).take 8).length = 8 := by simp [hhash_len]
  have hk2_8 : ((h32.drop 16).take 8).length = 8 := by simp [hhash_len]
  have hk3_8 : (h32.drop 24).length = 8 := by simp [hhash_len]
  wp_steps
  vpk_load_pair64 dqHdr hh2_8 hh3_8 hh2 hh3 32
  rw [show BitVec.ofNat 64 (4720 + 18446744073709551584) = 4688#64 from rfl]
  vpk_load_pair64 .full hk0_8 hk1_8 hk0 hk1 4688
  vpk_load_pair64 dqHdr hh4_8 hh5_8 hh4 hh5 48
  rw [show BitVec.ofNat 64 (4720 + 18446744073709551600) = 4704#64 from rfl]
  vpk_load_pair64 .full hk2_8 hk3_8 hk2 hk3 4704
  rw [BitVec.add_assoc hdrPtr 32#64 8#64, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl,
      BitVec.add_assoc hdrPtr 48#64 8#64, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl,
      BitVec.add_assoc (allocaBase 0) 4688#64 8#64, show (4688#64 : BitVec 64) + 8#64 = 4696#64 from rfl,
      BitVec.add_assoc (allocaBase 0) 4704#64 8#64, show (4704#64 : BitVec 64) + 8#64 = 4712#64 from rfl]
  iDestruct (Entails.of_eq hhdr_split4.symm) with [hh0 hh1 hh2 hh3 hh4 hh5] as hhdr
  iDestruct (Entails.of_eq hh32_split.symm) with [hk0 hk1 hk2 hk3] as hhash
  iMod (ptsTo_to_uninit_exact hhash_len) with [hhash] as hu4688
  have hccmp_iff := vpk_hash_ccmp_iff hhdr64 hhash_len
  wp_branch hhash_ne
  · have hne : h32 ≠ (hdr.drop 32).take 32 := fun heq => by
      have hf := hccmp_iff.mpr heq; rw [hf] at hhash_ne; exact Bool.false_ne_true hhash_ne
    iMod (ptsTo_to_uninit_exact (by simp [hek1152, hhdr64] : (ek ++ hdr.take 32).length = 1184))
      with [hmsg] as hu16all
    have hreMain := ptsToUninit_chunks_eq (allocaBase 0) 0 4720
      [16, 1184, 32, 480, 512, 512, 32, 480, 672, 384, 384, 32] (by decide) rfl (by decide)
    dsimp only [uninitChunks] at hreMain; rw [BitVec.add_zero] at hreMain
    iDestruct (Entails.of_eq hreMain.symm) with
      [hu0 hu16all hu1200 hu1232 hu1712 hu2224 hu2736 hu2768 hu3248 hu3920 hu4304 hu4688] as halloca
    wp_steps; wp_jump; wp_steps; wp_ret
    dsimp only [vpkPost]; iSplitL []
    · iPureIntro; simp [validPkBytes_false_of_hash_ne hne]
    · iFrame
  have hhash_eq : h32 = (hdr.drop 32).take 32 := hccmp_iff.mp hhash_ne
  have h2224_1024 := ptsToUninit_chunks_eq (allocaBase 0) 2224 1024 [512, 32, 480] (by decide) rfl (by decide)
  have h1200_512 := ptsToUninit_chunks_eq (allocaBase 0) 1200 512 [32, 480] (by decide) rfl (by decide)
  dsimp only [uninitChunks] at h2224_1024 h1200_512
  iDestruct (Entails.of_eq (vpk_ek_msg_split (allocaBase 0) hek1152 hhdr64)) with [hmsg] as
    [hek0 hek1 hek2 hhdr32]
  iDestruct (Entails.of_eq h2224_1024.symm) with [hu2224 hu2736 hu2768] as hu2224_all
  iDestruct (Entails.of_eq h1200_512.symm) with [hu1200 hu1232] as hu1200_all
  set ek0 := (ek.drop 0).take 384; set ek1 := (ek.drop 384).take 384; set ek2 := (ek.drop 768).take 384
  have hek0_len : ek0.length = 384 := by simp [ek0, hek1152]
  have hek1_len : ek1.length = 384 := by simp [ek1, hek1152]
  have hek2_len : ek2.length = 384 := by simp [ek2, hek1152]
  iApply (vpk_b3_to_b5_cps ek0 hek0_len)
  iSplitL [hek0 hu2224_all]; · iFrame
  iIntros [hek0 hpoly0 hu2224]
  iApply (vpk_b5_to_b7_cps hpl hab0 ek0 ek1 hek1_len)
  iSplitL [hek1 hpoly0 hu0 hu1200_all]; · iFrame
  iIntros [hek1 hp0 hpoly1 hcst]
  iApply (vpk_b7_to_b10_cps hpl hab0 ek1 ek2 hek2_len)
  iSplitL [hek2 hpoly1 hcst hu1712]; · iFrame
  iIntros [hek2 hp1 hpoly2 hcst]
  iApply (vpk_b10_to_b12_cps hpl hab0 ek0 ek2 hek0_len)
  iSplitL [hp0 hpoly2 hu2224 hu3248 hu4304]; · iFrame
  iIntros [hp0 hp2 hser0 hu2736 hu3120]
  iApply (vpk_b12_to_b14_cps hpl hab0 ek0 ek1 hek1_len)
  iSplitL [hser0 hu2736 hu3920 hp1]; · iFrame
  iIntros [h2736 hu3920 hp1 hser1]
  have h3120_sp := ptsToUninit_chunks_eq (allocaBase 0) 3120 800 [384, 384, 16, 16] (by decide) rfl (by decide)
  dsimp only [uninitChunks] at h3120_sp
  iDestruct (Entails.of_eq h3120_sp) with [hu3120] as [hu3120a hu3504 hu3888 hu3904]
  iApply (vpk_b14_to_b16_cps hpl hab0 ek1 ek2 hek2_len)
  iSplitL [hser1 hu3120a hu3920 hp2]; · iFrame
  iIntros [h3120 hu3920 hp2 hser2]
  iApply (vpk_b16_to_end hpl hab0 hdrPtr ekPtr dqHdr dqEk hdr ek hhdr64 hek1152 hhash_eq)
  iFrame

/-! ## 5. Exported AAPCS64 `AbiCallOk` Contracts -/

/-- Unconditional atom-level `+0x0` `AbiCallOk` contract for `validate_pk_bytes`. -/
theorem validate_pk_bytes_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr validatePkAtom.id) (ValidatePkLoadedCtx pl)
      (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  have hcode : ValidatePkLoadedCtx pl ⊢ CodeAtomLoaded validatePkAtom pl := by
    unfold ValidatePkLoadedCtx; exact sepConj_elim_left _ _
  refine liftFn_abiCallOk_liveVen
    validatePkAtom mlkemValidatePkMachCFG mlkemValidatePkHints mlkemValidatePkIR
    (validatePkBytesCallSpec hdrPtr ekPtr dqHdr dqEk hdr ek) 1040
    hcode (vpk_noLiveVen hpl) mlkemValidatePk_decompiled ?_
    (hstack := by dsimp [validatePkBytesCallSpec, CallSpec.fn4, CallSig.c]; rfl)
    (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by decide))
    (hchkShape := vpk_chkShape)
  v2_start as [#hctx [[%hpre hhdr hek] halloca]]
  rcases hpre with ⟨ha0, ha1, ha2, ha3, hhdr_bnd, hek_bnd⟩
  rw [ha0, ha1, ha2, ha3]
  have hab0 : (allocaBase 0).toNat + 4720 ≤ 2 ^ 64 := le_trans (hab 0 4720 rfl).2 (by decide)
  iDestruct (Entails.of_eq (ptsToUninit_4720_b0 (allocaBase 0))) with [halloca] as
    [hu624 huProbe hu4088]
  wp_steps
  iMod (ptsToU64_to_uninit (allocaBase 0 + 624#64) 0#64) with [huProbe] as huProbe'
  iDestruct (Entails.of_eq (ptsToUninit_4720_b0 (allocaBase 0)).symm) with
    [hu624 huProbe' hu4088] as halloca
  wp_branch hhdr_ne
  · have hne : hdr.length ≠ 64 := by intro heq; rw [heq] at hhdr_ne; simp at hhdr_ne
    wp_steps; wp_ret
    dsimp only [vpkPost]; iSplitL []
    · iPureIntro; simp [validPkBytes_false_of_hdr_ne hne]
    · iFrame
  have hhdr64 : hdr.length = 64 :=
    (ofNat64_eq_iff (k := 64) (by decide) (by decide) (by omega)).mp
      (by simpa [Arm64.ConditionHolds, AtomSep.subPState_z] using hhdr_ne)
  wp_steps
  wp_branch hek_ne
  · have hne : ek.length ≠ 1152 := by intro heq; rw [heq] at hek_ne; simp at hek_ne
    wp_steps; wp_ret
    dsimp only [vpkPost]; iSplitL []
    · iPureIntro; simp [validPkBytes_false_of_ek_ne hne]
    · iFrame
  have hek1152 : ek.length = 1152 :=
    (ofNat64_eq_iff (k := 1152) (by decide) (by decide) (by omega)).mp
      (by simpa [Arm64.ConditionHolds, AtomSep.subPState_z] using hek_ne)
  iApply (vpk_b2_to_end hpl hab0 hdrPtr ekPtr dqHdr dqEk hdr ek hhdr64 hek1152 hek_bnd)
  iFrame

/-- Unconditional symbol-level `+0x0` `AbiCallOk` contract for `validate_pk_bytes`. -/
theorem validate_pk_bytes_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : ValidatePkPlacement pl)
    (hdrPtr ekPtr : BitVec 64) (dqHdr dqEk : Dfrac) (hdr ek : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr validatePkBytesSym) (ValidatePkLoadedCtx pl)
      (validatePkBytesSpec hdrPtr ekPtr dqHdr dqEk hdr ek) := by
  rw [hpl.sym_validate_pk_bytes]
  exact validate_pk_bytes_atom_ok hpl hdrPtr ekPtr dqHdr dqEk hdr ek

end LibsignalBinary.Proofs.Crypto.MlKem.ValidatePk
