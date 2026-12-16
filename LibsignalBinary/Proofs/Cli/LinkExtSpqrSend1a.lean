/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.SpqrV1Sync.ErasureDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolyEval
import LibsignalBinary.Proofs.Spqr.PolyEncodeBytes
import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure
import LibsignalBinary.Proofs.Spqr.PolyNextChunk
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ChunkedSend
import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Spqr.PoolAlloc
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3

/-!
# `.gib2` `PolyEncoder` & Chunked `send_*_chunk` Contracts (`Cli.LinkExtSpqrSend1a`)

Part of [LibsignalBinary](../../../README.md).

Discharges `KeyPairCompressedBytes::{pk1, pk2}`, `Spqr.*` ↔ `Cli.SpqrSend*` `Poly` ownership
bridges, `PolyEncoder::{encode_bytes, next_chunk}` (`PolyEncoderOwn` & `Tag64`), chunked
`send_*_chunk` contracts, and `cliSpqrSendArmsExtraDeps_of_nonProtocolNoMlKem`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac GName Entails Reaches emp ptsToU8
  sepConj_assoc sepConj_elim_left sepConj_mono_right sepExists_intro sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (Poly Point SortedSetPt PolyEncoder PolyDecoder
  EncodingError Chunk)
open CryptoVerification.SpqrV1Sync.Erasure (needed msgPoints)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF)
open CryptoVerification.SignalSession (Inputs)
open LibsignalBinary.Generated.Crypto (
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom
  rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice (mlkemPk1Sym mlkemPk2Sym mlkemPk1Spec
  mlkemPk2Spec mlkem_pk1_sym_ok mlkem_pk2_sym_ok)
open LibsignalBinary.Proofs.Spqr.Defs (spqrPolyEncoderEncodeBytesSym spqrPolyEncoderNextChunkSym
  spqrHeaderSentSendEkChunkSym spqrCt1SampledSendCt1ChunkSym spqrKeysSampledSendHdrChunkSym)
open LibsignalBinary.Proofs.Spqr.BundleSpec (ChunkedSendSingleContract)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.PolyEncodeBytes (polyEncodeBytesVal encodeBytes_eq_ok
  SpqrPolyEncodeBytesCodeCtx encodeBytesPhysCost encodeBytesSlotsCost
  polyEncoderEncodeBytesTag64Spec spqr_poly_encoder_encode_bytes_tag64_sym_ok)
open LibsignalBinary.Proofs.Spqr.PolyEval (polyComputeAtPhysNeed polyComputeAtSlotsCost)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (PolyEncoderNextChunkMaxOk
  polyEncoderNextChunkMaxOk_of_le_65536 polyNextChunkVal nextChunk_eq_ok
  pointInterpPhysNeed pointInterpSlotsNeed nextChunkPhysCost nextChunkSlotsCost nextChunkStackNeed)
open LibsignalBinary.Proofs.Spqr.PolyNextChunk (PolyEncoderNextChunkBound
  polyEncoderNextChunkBound_of_pts polyEncoderNextChunkTag64Spec)
open LibsignalBinary.Proofs.Spqr.ChunkedSend (polyEncoderNextChunkPtrSpecOf
  sendChunkBraidSpecOf ct1Sampled_send_ct1_chunk_sym_gen_ok)
open LibsignalBinary.Proofs.Spqr.Top (spqr_full_satisfies)
open LibsignalBinary.Proofs.Spqr.PoolAlloc (abiCallOk_drop_ctx_inv)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (PointSliceOwn PolySliceOwn SortedSetSliceOwn
  PolyEncoderOwn PolyDecoderOwn PolyEncoderEncodeResOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (polyEncoderEncodeBytesCallSpec
  polyEncoderNextChunkPtrSpec sendChunkSingleSpec sendChunkBraidSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (NextChunkExtraPre NextChunkExtraPost)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (PolyEncoderEncodeResTag64Own
  relocatable_polyEncoderTag64Own polyEncoderEncodeBytesTag64CallSpec
  polyEncoderNextChunkTag64PtrSpec sendChunkBraidTag64Spec CliSpqrSendArmsExtraDeps)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolNoMlKemLoaded
  cliStartupPlacement_of_full noMlKem_to_sckaInfo noMlKem_to_spqrFull
  cli_memcpy_uninit_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes (cli_spqrCpuInitDeps_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem)

/-! ## 1. `KeyPairCompressedBytes::{pk1, pk2}` Placement & Context Seam -/

/-- Symbol-binding placement for `KeyPairCompressedBytes::{pk1, pk2}` (`Step 1B` `LinkBase` seam). -/
structure CliMlkemPkSlicePlacement (pl : LinkPlacement) : Prop where
  sym_pk1 : pl.symAddr mlkemPk1Sym =
    pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom.id := by decide
  sym_pk2 : pl.symAddr mlkemPk2Sym =
    pl.atomAddr rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom.id := by decide

/-- Persistent code-atom context for `KeyPairCompressedBytes::{pk1, pk2}`. -/
@[expose] def CliMlkemPkSliceCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk1Atom pl ∗
  CodeAtomLoaded rNvMs0_NtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incrementalNtB5_22KeyPairCompressedBytes3pk2Atom pl

instance instSepPersistentCliMlkemPkSliceCtx (pl : LinkPlacement) :
    SepPersistent (CliMlkemPkSliceCtx pl) := by
  unfold CliMlkemPkSliceCtx; infer_instance

/-! ## 2. `Spqr.*` ↔ `Cli.SpqrSend*` `Poly` Ownership Bridges -/

private theorem pointSliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (pts : List Point) (p : BitVec 64),
      LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn block p dq pts = PointSliceOwn block p dq pts
  | [], _ => rfl
  | _ :: rest, p => by
    dsimp only [LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn, PointSliceOwn]
    rw [pointSliceOwn_eq block dq rest (p + 24#64)]; rfl

private theorem polySliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (ps : List Poly) (p : BitVec 64),
      LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn block p dq ps = PolySliceOwn block p dq ps
  | [], _ => rfl
  | _ :: rest, p => by
    dsimp only [LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn, PolySliceOwn]
    rw [polySliceOwn_eq block dq rest (p + 24#64)]; rfl

private theorem sortedSetSliceOwn_eq (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (ss : List SortedSetPt) (p : BitVec 64),
      LibsignalBinary.Proofs.Spqr.Defs.SortedSetSliceOwn block p dq ss =
        SortedSetSliceOwn block p dq ss
  | [], _ => rfl
  | _ :: rest, p => by
    dsimp only [LibsignalBinary.Proofs.Spqr.Defs.SortedSetSliceOwn, SortedSetSliceOwn]
    rw [sortedSetSliceOwn_eq block dq rest (p + 24#64)]; rfl

theorem polyEncoderOwn_eq (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (enc : PolyEncoder) :
    LibsignalBinary.Proofs.Spqr.Defs.PolyEncoderOwn block ptr dq enc =
      PolyEncoderOwn block ptr dq enc := by
  unfold LibsignalBinary.Proofs.Spqr.Defs.PolyEncoderOwn PolyEncoderOwn
  cases enc.s <;> simp only [pointSliceOwn_eq, polySliceOwn_eq]

theorem polyEncoderTag64Own_eq (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (enc : PolyEncoder) :
    LibsignalBinary.Proofs.Spqr.StatesDefs.PolyEncoderTag64Own block ptr dq enc =
      PolyEncoderTag64Own block ptr dq enc := by
  unfold LibsignalBinary.Proofs.Spqr.StatesDefs.PolyEncoderTag64Own PolyEncoderTag64Own
  cases enc.s <;> simp only [pointSliceOwn_eq, polySliceOwn_eq]

theorem polyDecoderOwn_eq (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (dq : Dfrac) (dec : PolyDecoder) :
    LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block ptr dq dec =
      PolyDecoderOwn block ptr dq dec := by
  unfold LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn PolyDecoderOwn
  simp only [sortedSetSliceOwn_eq]

private theorem polyEncoderEncodeResOwn_eq (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (res : Except EncodingError PolyEncoder) :
    LibsignalBinary.Proofs.Spqr.PolyBase.PolyEncoderEncodeResOwn block ptr res =
      PolyEncoderEncodeResOwn block ptr res := by
  unfold LibsignalBinary.Proofs.Spqr.PolyBase.PolyEncoderEncodeResOwn PolyEncoderEncodeResOwn
  cases res with | ok enc => exact polyEncoderOwn_eq .. | error e => cases e <;> rfl

private theorem polyEncoderEncodeResTag64Own_eq (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (res : Except EncodingError PolyEncoder) :
    LibsignalBinary.Proofs.Spqr.PolyEncodeBytes.PolyEncoderEncodeResTag64Own block ptr res =
      PolyEncoderEncodeResTag64Own block ptr res := by
  unfold LibsignalBinary.Proofs.Spqr.PolyEncodeBytes.PolyEncoderEncodeResTag64Own
    PolyEncoderEncodeResTag64Own
  cases res with | ok enc => exact polyEncoderTag64Own_eq .. | error e => cases e <;> rfl

private theorem relocatable_spqr_eq_send (sz : Nat) (P : BitVec 64 → SepProp) :
    LibsignalBinary.Proofs.Spqr.RelocOwn.Relocatable sz P = Relocatable sz P := rfl

/-! ## 3. Pure `EncWF` (`len ≤ 1152`) Bounds for `<PolyEncoder as Encoder>::next_chunk` -/

private theorem mallocPhys_tiny {req : Nat} (h : req ≤ 19797) :
    mallocPhysCost req = 131072 + 48 * req := by
  unfold mallocPhysCost MMAP_THRESHOLD; split
  · rw [show Nat.min = min from rfl]; omega
  · omega

private theorem mallocSlots_small {req : Nat} (h : req < 131052) :
    mallocSlotsCost req = 32 := by
  unfold mallocSlotsCost MMAP_THRESHOLD; split <;> omega

private theorem polyComputeAt_bounds_le_36 {n : Nat} (hn : n ≤ 36) :
    polyComputeAtPhysNeed n ≤ 262624 ∧ polyComputeAtSlotsCost n ≤ 68 ∧
      (n ≠ 1 → polyComputeAtSlotsCost n ≤ 32) := by
  rcases n with _ | _ | k
  · simp only [polyComputeAtPhysNeed, polyComputeAtSlotsCost,
      mallocPhys_tiny (by decide : 8 ≤ 19797), mallocSlots_small (by decide : 8 < 131052)]
    omega
  · simp only [polyComputeAtPhysNeed, polyComputeAtSlotsCost, reallocPhysCost, reallocSlotsCost,
      mallocPhys_tiny (by decide : 2 ≤ 19797), mallocPhys_tiny (by decide : 8 ≤ 19797),
      mallocSlots_small (by decide : 2 < 131052), mallocSlots_small (by decide : 8 < 131052)]
    omega
  · change mallocPhysCost (2 * (k + 2)) ≤ 262624 ∧ mallocSlotsCost (2 * (k + 2)) ≤ 68 ∧
      (k + 2 ≠ 1 → mallocSlotsCost (2 * (k + 2)) ≤ 32)
    rw [mallocPhys_tiny (by omega), mallocSlots_small (by omega)]; omega

private theorem pointStep_bounds_le_36 {n : Nat} (hn : n ≤ 36) :
    pointInterpPhysNeed n + polyComputeAtPhysNeed 0 + polyComputeAtPhysNeed n ≤ 15509600 ∧
      pointInterpSlotsNeed n + polyComputeAtSlotsCost 0 + polyComputeAtSlotsCost n ≤ 3648 := by
  have hp0 : polyComputeAtPhysNeed 0 = 131456 := by
    simp [polyComputeAtPhysNeed, mallocPhys_tiny (by decide : 8 ≤ 19797)]
  have hs0 : polyComputeAtSlotsCost 0 = 32 := by
    simp [polyComputeAtSlotsCost, mallocSlots_small (by decide : 8 < 131052)]
  have hpi : pointInterpPhysNeed n =
      2 * (131072 + 48 * (4 * n)) + (131072 + 48 * (24 * n)) + (131072 + 48 * (2 * n)) +
        n * ((131072 + 48 * (2 * (n + 1))) + 2 * (131072 + 48 * (2 * n))) := by
    unfold pointInterpPhysNeed
    rw [mallocPhys_tiny (by omega), mallocPhys_tiny (by omega),
      mallocPhys_tiny (by omega), mallocPhys_tiny (by omega)]
  have hsi : pointInterpSlotsNeed n = 128 + 96 * n := by
    unfold pointInterpSlotsNeed
    rw [mallocSlots_small (by omega), mallocSlots_small (by omega),
      mallocSlots_small (by omega), mallocSlots_small (by omega)]
    omega
  rcases polyComputeAt_bounds_le_36 hn with ⟨_, _, hc3⟩
  have hmul : n * ((131072 + 48 * (2 * (n + 1))) + 2 * (131072 + 48 * (2 * n))) ≤
      36 * ((131072 + 48 * (2 * 37)) + 2 * (131072 + 48 * (2 * 36))) :=
    Nat.mul_le_mul hn (by omega)
  refine ⟨by rw [hpi, hp0]; omega, ?_⟩
  rw [hsi, hs0]
  by_cases hn1 : n = 1
  · subst hn1; omega
  · have := hc3 hn1; omega

private theorem list_map_sum_le {α : Type} {xs : List α} {f : α → Nat} {c : Nat}
    (hall : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  simpa using List.sum_le_length_nsmul (xs.map f) c (fun y hy => by
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hall x hx)

private theorem encWf_nextChunk_props {enc : PolyEncoder} (pa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) :
    PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc pa ∧
      nextChunkPhysCost enc ≤ cliSpqrSendBudgets.nextChunkPhys ∧
      nextChunkSlotsCost enc ≤ cliSpqrSendBudgets.nextChunkSlots := by
  have hneeded {len : Nat} (hlen : len ≤ 1152) (j : Nat) : needed len j ≤ 36 := by
    unfold needed; split <;> omega
  have h36 : match enc.s with
      | .points pts => pts.length = 16 ∧ ∀ pt ∈ pts, pt.value.length ≤ 36
      | .polys polys => polys.length = 16 ∧ ∀ p ∈ polys, p.coefficients.length ≤ 36 := by
    rcases hwf with ⟨len, hlen, msg, hinv, rfl⟩
    rcases hinv with hs | ⟨polys, hs, hplen, hpj⟩
    · rw [hs]
      refine ⟨by simp [msgPoints], fun pt hpt => ?_⟩
      rcases List.mem_map.mp (by unfold msgPoints at hpt; exact hpt) with ⟨j, _, rfl⟩
      simp only [List.length_map, List.length_range]; exact hneeded hlen j
    · rw [hs]
      refine ⟨hplen, fun p hp => ?_⟩
      rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      rw [(hpj j hj).1]; exact hneeded hlen j
  have hm32 : mallocPhysCost 32 = 132608 := mallocPhys_tiny (by decide)
  have hm2 : mallocPhysCost 2 = 131168 := mallocPhys_tiny (by decide)
  have hs32 : mallocSlotsCost 32 = 32 := mallocSlots_small (by decide)
  have hs2 : mallocSlotsCost 2 = 32 := mallocSlots_small (by decide)
  unfold nextChunkPhysCost nextChunkSlotsCost; dsimp only [cliSpqrSendBudgets]
  cases hs : enc.s with
  | polys polys =>
    rw [hs] at h36; dsimp only at h36 ⊢
    have hp := list_map_sum_le (xs := polys) (f := fun p => polyComputeAtPhysNeed p.coefficients.length)
      (c := 262624) (fun p hp => (polyComputeAt_bounds_le_36 (h36.2 p hp)).1)
    have hsc := list_map_sum_le (xs := polys) (f := fun p => polyComputeAtSlotsCost p.coefficients.length)
      (c := 68) (fun p hp => (polyComputeAt_bounds_le_36 (h36.2 p hp)).2.1)
    rw [h36.1] at hp hsc; rw [hm32, hs32]
    refine ⟨polyEncoderNextChunkMaxOk_of_le_65536 ?_, polyEncoderNextChunkBound_of_pts pa ?_,
      by omega, by omega⟩
    · rw [hs]; exact ⟨h36.1, fun p hp => Nat.le_trans (h36.2 p hp) (by decide)⟩
    · rw [hs]; trivial
  | points pts =>
    rw [hs] at h36; dsimp only at h36 ⊢
    have hp := list_map_sum_le (xs := pts)
      (f := fun pt => pointInterpPhysNeed pt.value.length + polyComputeAtPhysNeed 0 +
        polyComputeAtPhysNeed pt.value.length) (c := 15509600)
      (fun pt hpt => (pointStep_bounds_le_36 (h36.2 pt hpt)).1)
    have hsc := list_map_sum_le (xs := pts)
      (f := fun pt => pointInterpSlotsNeed pt.value.length + polyComputeAtSlotsCost 0 +
        polyComputeAtSlotsCost pt.value.length) (c := 3648)
      (fun pt hpt => (pointStep_bounds_le_36 (h36.2 pt hpt)).2)
    rw [h36.1] at hp hsc; rw [hm32, hm2, hs32, hs2]
    refine ⟨polyEncoderNextChunkMaxOk_of_le_65536 ?_, polyEncoderNextChunkBound_of_pts pa ?_,
      by omega, by omega⟩
    · rw [hs]; exact ⟨h36.1, fun pt hpt => Nat.le_trans (h36.2 pt hpt) (by decide)⟩
    · rw [hs]; exact fun pt hpt => Nat.le_trans (h36.2 pt hpt) (by decide)

/-! ## 4. `.gib2` `PolyEncoder` & Chunked `send_*_chunk` Contracts -/

section WithCliEnvNoMlKem
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull)
    sp0 i phdrAddr phnum γ).Ctx)

include hrt hstat hm in
private theorem cli_spqr_poly_encode_bytes_tag64_of_nonProtocolNoMlKem
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
        (cliSpqrSendBudgets.encodeBytesPhys msg.length)
        (cliSpqrSendBudgets.encodeBytesSlots msg.length)
        cliSpqrSendBudgets.encodeBytesStack) := by
  intro m rb cap hsp hcap
  dsimp only [polyEncoderEncodeBytesTag64CallSpec]
  refine Reaches.assert_pure
    (φ := rb.x8 = sretPtr ∧ rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msg.length ∧
      PolyEncoder.encodeBytes msg = .ok res ∧ sretPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ msg.length < 2 ^ 64 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64 ∧
      cliSpqrSendBudgets.encodeBytesPhys msg.length ≤ pa ∧
      cliSpqrSendBudgets.encodeBytesSlots msg.length ≤ sa)
    (by sep_cancel) fun ⟨_, _, _, henc, _, _, _, _, _, _⟩ => ?_
  have hres : res = polyEncodeBytesVal msg := by
    rw [encodeBytes_eq_ok msg] at henc; exact (Except.ok.inj henc).symm
  subst hres
  have hcode : ctx ⊢ SpqrPolyEncodeBytesCodeCtx pl :=
    Entails.trans (noMlKem_to_spqrFull hstat) (by extract_loaded_ctx)
  have hms : m.mallocStackNeed = 4880 := rfl
  exact (AbiCallOk.conseq
    (spec := polyEncoderEncodeBytesTag64Spec m.Heap m.Block sretPtr msgPtr dqMsg msg pa sa m.mallocStackNeed)
    (by dsimp only [polyEncoderEncodeBytesTag64Spec, polyEncoderEncodeBytesTag64CallSpec,
          cliSpqrSendBudgets]; rw [hms]; decide)
    (fun _ => by
      dsimp only [polyEncoderEncodeBytesTag64CallSpec, polyEncoderEncodeBytesTag64Spec, cliSpqrSendBudgets]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, _, _, h5, h6, h7, h8, h9⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h5, h6, h7, h8, h9⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [polyEncoderEncodeBytesTag64CallSpec, polyEncoderEncodeBytesTag64Spec, cliSpqrSendBudgets]
      rw [polyEncoderEncodeResTag64Own_eq]
      refine Entails.trans ?_ (sepExists_intro _ (pa - encodeBytesPhysCost msg.length))
      refine Entails.trans ?_ (sepExists_intro _ (sa - encodeBytesSlotsCost msg.length))
      exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl)
    (spqr_poly_encoder_encode_bytes_tag64_sym_ok m sretPtr msgPtr dqMsg msg pa sa
      m.mallocStackNeed m.freeStackNeed m.reallocStackNeed hfull.spqrFull.poly.encode_bytes hcode
      (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm))) rb cap hsp hcap

include hrt hstat hm in
/-- `onExit`-polymorphic `PolyEncoder::encode_bytes` contract over `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_spqr_poly_encode_bytes_of_nonProtocolNoMlKem
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
        (cliSpqrSendBudgets.encodeBytesPhys msg.length)
        (cliSpqrSendBudgets.encodeBytesSlots msg.length)
        cliSpqrSendBudgets.encodeBytesStack) := by
  intro m; have hms : m.mallocStackNeed = 4880 := rfl
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps.polyEncoderEncodeBytesCallSpec
      m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
      (cliSpqrSendBudgets.encodeBytesPhys msg.length)
      (cliSpqrSendBudgets.encodeBytesSlots msg.length) cliSpqrSendBudgets.encodeBytesStack)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps.polyEncoderEncodeBytesCallSpec,
        polyEncoderEncodeBytesCallSpec]
      refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
      rw [polyEncoderEncodeResOwn_eq]; exact Entails.rfl)
    ((spqr_full_satisfies hfull.spqrFull).poly_encode_bytes_call_ok m sretPtr msgPtr dqMsg msg
      res pa sa (cliSpqrSendBudgets.encodeBytesPhys msg.length)
      (cliSpqrSendBudgets.encodeBytesSlots msg.length) cliSpqrSendBudgets.encodeBytesStack
      m.mallocStackNeed m.freeStackNeed m.reallocStackNeed (noMlKem_to_spqrFull hstat)
      (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)
      (Nat.le_refl _) (Nat.le_refl _) (by dsimp only [cliSpqrSendBudgets]; rw [hms]; decide))

variable (lseFlag : BitVec 8)
  (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)

private theorem nextChunk_pre_bridge (heap : Nat → Nat → SepProp) (enc : PolyEncoder) (pa sa : Nat)
    (hmax : PolyEncoderNextChunkMaxOk enc) (hbnd : PolyEncoderNextChunkBound enc pa)
    (hcP : nextChunkPhysCost enc ≤ cliSpqrSendBudgets.nextChunkPhys)
    (hcS : nextChunkSlotsCost enc ≤ cliSpqrSendBudgets.nextChunkSlots) :
    (NextChunkExtraPre pl heap cliSpqrSendBudgets pa sa ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) ⊢
      ⌜PolyEncoderNextChunkMaxOk enc ∧ PolyEncoderNextChunkBound enc pa ∧
        nextChunkPhysCost enc ≤ pa ∧ nextChunkSlotsCost enc ≤ sa⌝ ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
      SpqrOnceStorageInv pl ∗ emp ∗ heap pa sa := by
  dsimp only [NextChunkExtraPre]; rw [sepConj_assoc]
  exact pure_sepConj_elim_left fun ⟨hpa, hsa⟩ =>
    pure_sepConj_intro_left ⟨hmax, hbnd, Nat.le_trans hcP hpa, Nat.le_trans hcS hsa⟩ (by sep_perm)

private theorem nextChunk_post_bridge (heap : Nat → Nat → SepProp) (enc : PolyEncoder) (pa sa : Nat)
    (hcP : nextChunkPhysCost enc ≤ cliSpqrSendBudgets.nextChunkPhys)
    (hcS : nextChunkSlotsCost enc ≤ cliSpqrSendBudgets.nextChunkSlots) :
    (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
      SpqrOnceStorageInv pl ∗ emp ∗ heap (pa - nextChunkPhysCost enc) (sa - nextChunkSlotsCost enc)) ⊢
      NextChunkExtraPost pl heap cliSpqrSendBudgets pa sa := by
  dsimp only [NextChunkExtraPost]
  refine Entails.trans ?_ (sepExists_intro _ (pa - nextChunkPhysCost enc))
  refine Entails.trans ?_ (sepExists_intro _ (sa - nextChunkSlotsCost enc))
  refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
  exact Entails.trans (by sep_perm :
    (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
      SpqrOnceStorageInv pl ∗ emp ∗
      heap (pa - nextChunkPhysCost enc) (sa - nextChunkSlotsCost enc)) ⊢
    (SpqrOnceStorageInv pl ∗ heap (pa - nextChunkPhysCost enc) (sa - nextChunkSlotsCost enc)) ∗
      (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗ emp))
    (sepConj_elim_left _ _)

include hrt hstat hlse hm in
private theorem cli_spqr_poly_next_chunk_tight_of_nonProtocolNoMlKem
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec
        m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) 13472) := by
  intro m
  obtain ⟨hmax, hbnd, hcP, hcS⟩ := encWf_nextChunk_props pa hwf
  have heq : (enc', chunk) = polyNextChunkVal enc := by
    rw [nextChunk_eq_ok hmax] at hnc; exact (Except.ok.inj hnc).symm
  have henc' : enc' = (polyNextChunkVal enc).1 := congrArg Prod.fst heq
  have hchk : chunk = (polyNextChunkVal enc).2 := congrArg Prod.snd heq
  subst henc' hchk
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl; have hrs : m.reallocStackNeed = 4960 := rfl
  refine abiCallOk_drop_ctx_inv hlse
    ((spqr_full_satisfies hfull.spqrFull).poly_next_chunk_chunked_ok m
      encPtr chunkPtr enc pa sa m.mallocStackNeed m.freeStackNeed m.reallocStackNeed
      (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag 32 emp
      (noMlKem_to_spqrFull hstat) (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)
      (cli_spqrCpuInitDeps_of_nonProtocolNoMlKem hfull i sp0 γ .discarded lseFlag hstat hm))
    (by dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec,
          nextChunkStackNeed]; rw [hms, hfs, hrs])
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec]
      rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (nextChunk_pre_bridge lseFlag m.Heap enc pa sa hmax hbnd hcP hcS))))
    (fun _ _ => sepConj_mono_right _ (sepConj_mono_right _
      (nextChunk_post_bridge lseFlag m.Heap enc pa sa hcP hcS)))

include hrt hstat hlse hm in
/-- `onExit`-polymorphic `.gib2` contract matching `CliSpqrSendExtDeps.poly_next_chunk_ok`. -/
theorem cli_spqr_poly_next_chunk_of_nonProtocolNoMlKem
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkPtrSpec m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec _ encPtr chunkPtr
      enc enc' chunk _ _ 13472)
    (by dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec,
          polyEncoderNextChunkPtrSpec, cliSpqrSendBudgets]; decide)
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec,
        polyEncoderNextChunkPtrSpec]
      rw [polyEncoderOwn_eq]
      exact pure_sepConj_elim_left fun ⟨h1, h2, _, _, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.polyEncoderNextChunkPtrSpec,
        polyEncoderNextChunkPtrSpec]
      rw [polyEncoderOwn_eq]; exact Entails.rfl)
    (cli_spqr_poly_next_chunk_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm lseFlag hlse
      encPtr chunkPtr enc enc' chunk pa sa hwf hnc)

include hrt hstat hlse hm in
private theorem cli_spqr_poly_next_chunk_tag64_tight_of_nonProtocolNoMlKem
    (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkTag64PtrSpec m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa) 13472) := by
  intro m
  obtain ⟨hmax, hbnd, hcP, hcS⟩ := encWf_nextChunk_props pa hwf
  have heq : (enc', chunk) = polyNextChunkVal enc := by
    rw [nextChunk_eq_ok hmax] at hnc; exact (Except.ok.inj hnc).symm
  have henc' : enc' = (polyNextChunkVal enc).1 := congrArg Prod.fst heq
  have hchk : chunk = (polyNextChunkVal enc).2 := congrArg Prod.snd heq
  subst henc' hchk
  have hms : m.mallocStackNeed = 4880 := rfl
  have hfs : m.freeStackNeed = 1680 := rfl; have hrs : m.reallocStackNeed = 4960 := rfl
  refine abiCallOk_drop_ctx_inv hlse
    ((spqr_full_satisfies hfull.spqrFull).poly_next_chunk_tag64_ok m
      encPtr chunkPtr enc pa sa m.mallocStackNeed m.freeStackNeed m.reallocStackNeed
      (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag 32 emp
      (noMlKem_to_spqrFull hstat) (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)
      (cli_spqrCpuInitDeps_of_nonProtocolNoMlKem hfull i sp0 γ .discarded lseFlag hstat hm))
    (by dsimp only [polyEncoderNextChunkTag64Spec, polyEncoderNextChunkTag64PtrSpec,
          nextChunkStackNeed]; rw [hms, hfs, hrs])
    (fun _ => by
      dsimp only [polyEncoderNextChunkTag64Spec, polyEncoderNextChunkTag64PtrSpec]
      rw [polyEncoderTag64Own_eq, sepConj_assoc, sepConj_assoc, sepConj_assoc]
      exact pure_sepConj_elim_left fun ⟨h1, h2, _, _, _⟩ =>
        pure_sepConj_intro_left ⟨h1, h2⟩ (sepConj_mono_right _ (sepConj_mono_right _
          (nextChunk_pre_bridge lseFlag m.Heap enc pa sa hmax hbnd hcP hcS))))
    (fun _ _ => by
      dsimp only [polyEncoderNextChunkTag64Spec, polyEncoderNextChunkTag64PtrSpec]
      rw [polyEncoderTag64Own_eq]
      exact sepConj_mono_right _ (sepConj_mono_right _
        (nextChunk_post_bridge lseFlag m.Heap enc pa sa hcP hcS)))

include hrt hstat hlse hm in
/-- `onExit`-polymorphic `HeaderSent::send_ek_chunk` (`0x50` B `UcOwn`). -/
theorem cli_spqr_header_sent_send_ek_chunk_reloc_of_nonProtocolNoMlKem
    (UcOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk) (pa sa : Nat)
    (hUc : Relocatable 0x50 UcOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrHeaderSentSendEkChunkSym) ctx
      (sendChunkBraidSpec m.Block 0x50 64 UcOwn selfPtr sretPtr enc enc' dec chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkBraidSpec _ 0x50 0x530 UcOwn
      selfPtr sretPtr enc enc' dec chunk _ _ 13472)
    (by dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkBraidSpec,
          sendChunkBraidSpec, cliSpqrSendBudgets]; decide)
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkBraidSpec, sendChunkBraidSpec]
      rw [polyEncoderOwn_eq, polyDecoderOwn_eq]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkBraidSpec, sendChunkBraidSpec]
      rw [polyEncoderOwn_eq, polyDecoderOwn_eq]; exact Entails.rfl)
    ((spqr_full_satisfies hfull.spqrFull).header_sent_send_ek_chunk_ok _ UcOwn selfPtr sretPtr
      enc enc' dec chunk _ _ 13472 (noMlKem_to_spqrFull hstat)
      (relocatable_spqr_eq_send 0x50 UcOwn ▸ hUc)
      (cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat .full)
      (fun eP cP _ _ _ _ _ =>
        cli_spqr_poly_next_chunk_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
          lseFlag hlse eP cP enc enc' chunk pa sa hwf hnc))

include hrt hstat hlse hm in
/-- Generic `onExit`-polymorphic single-encoder `send_*_chunk` contract lifter. -/
theorem cli_spqr_single_chunk_of_nonProtocolNoMlKem {sym : String} {tSz fSz : Nat}
    (hbase : ChunkedSendSingleContract pl sym tSz fSz)
    (hfSz : fSz + 13472 ≤ 64 + cliSpqrSendBudgets.nextChunkStack)
    (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat)
    (hTail : Relocatable tSz TailOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr sym) ctx
      (sendChunkSingleSpec m.Block tSz 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkSingleSpec _ tSz fSz TailOwn
      selfPtr sretPtr enc enc' chunk _ _ 13472) hfSz
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkSingleSpec, sendChunkSingleSpec]
      rw [polyEncoderOwn_eq]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedSend.sendChunkSingleSpec, sendChunkSingleSpec]
      rw [polyEncoderOwn_eq]; exact Entails.rfl)
    (hbase _ TailOwn selfPtr sretPtr enc enc' chunk _ _ 13472
      (noMlKem_to_spqrFull hstat) (relocatable_spqr_eq_send tSz TailOwn ▸ hTail)
      (cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat .full)
      (fun eP cP _ _ _ _ _ =>
        cli_spqr_poly_next_chunk_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
          lseFlag hlse eP cP enc enc' chunk pa sa hwf hnc))

include hrt hstat hlse hm in
/-- `onExit`-polymorphic `CliSpqrSendArmsExtraDeps` constructor over `CliNonProtocolNoMlKemLoaded`
(with `allowMlKem`-guarded `pk1`/`pk2`). -/
theorem cliSpqrSendArmsExtraDeps_of_nonProtocolNoMlKem
    (hplPk : CliMlkemPkSlicePlacement pl) {allowMlKem : Prop}
    (hctxPk : allowMlKem → ctx ⊢ CliMlkemPkSliceCtx pl) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    CliSpqrSendArmsExtraDeps onExit pl ctx m cliSpqrSendBudgets allowMlKem where
  ctx_scka_info := noMlKem_to_sckaInfo hstat
  mlkem_pk1_ok := fun hmk =>
    mlkem_pk1_sym_ok hplPk.sym_pk1 (Entails.trans (hctxPk hmk) (by unfold CliMlkemPkSliceCtx; sep_cancel))
  mlkem_pk2_ok := fun hmk =>
    mlkem_pk2_sym_ok hplPk.sym_pk2 (Entails.trans (hctxPk hmk) (by unfold CliMlkemPkSliceCtx; sep_cancel))
  keys_sampled_send_hdr_chunk_68_ok :=
    cli_spqr_single_chunk_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm lseFlag hlse
      (spqr_full_satisfies hfull.spqrFull).keys_sampled_send_hdr_chunk_ok
      (by dsimp [cliSpqrSendBudgets]; decide)
  ct1_sampled_send_ct1_chunk_tag64_ok :=
    fun UcOwn selfPtr sretPtr enc enc' dec chunk pa sa hUc hwf hnc =>
      AbiCallOk.conseq
        (spec := sendChunkBraidSpecOf _ (fun p e => PolyEncoderTag64Own _ p .full e)
          0x80 0x560 UcOwn selfPtr sretPtr enc enc' dec chunk _ _ 13472)
        (by dsimp only [sendChunkBraidSpecOf, sendChunkBraidTag64Spec, cliSpqrSendBudgets]; decide)
        (fun _ => by
          dsimp only [sendChunkBraidSpecOf, sendChunkBraidTag64Spec]; rw [polyDecoderOwn_eq]; exact Entails.rfl)
        (fun _ _ => by
          dsimp only [sendChunkBraidSpecOf, sendChunkBraidTag64Spec]; rw [polyDecoderOwn_eq]; exact Entails.rfl)
        (ct1Sampled_send_ct1_chunk_sym_gen_ok _ (fun p e => PolyEncoderTag64Own _ p .full e)
          UcOwn selfPtr sretPtr enc enc' dec chunk _ _ 13472 hfull.spqrFull.chunkedSend
          (Entails.trans (noMlKem_to_spqrFull hstat) (by extract_loaded_ctx))
          (fun e => relocatable_polyEncoderTag64Own _ e) hUc
          (cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat .full)
          (fun eP cP h1 h2 _ h4 _ =>
            AbiCallOk.conseq
              (spec := polyEncoderNextChunkTag64PtrSpec _ eP cP enc enc' chunk _ _ 13472)
              (Nat.le_refl _)
              (fun _ => by
                dsimp only [polyEncoderNextChunkPtrSpecOf, polyEncoderNextChunkTag64PtrSpec]
                exact pure_sepConj_elim_left fun ⟨hx0, hx8⟩ =>
                  pure_sepConj_intro_left ⟨hx0, hx8, h2, h1, h4⟩ Entails.rfl)
              (fun _ _ => Entails.rfl)
              (cli_spqr_poly_next_chunk_tag64_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ
                hstat hm lseFlag hlse eP cP enc enc' chunk pa sa hwf hnc)))
  poly_encode_bytes_tag64_ok :=
    cli_spqr_poly_encode_bytes_tag64_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
  poly_next_chunk_tag64_ok := fun encPtr chunkPtr enc enc' chunk pa sa hwf hnc =>
    AbiCallOk.conseq
      (spec := polyEncoderNextChunkTag64PtrSpec _ encPtr chunkPtr enc enc' chunk _ _ 13472)
      (by dsimp only [polyEncoderNextChunkTag64PtrSpec, cliSpqrSendBudgets]; decide)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (cli_spqr_poly_next_chunk_tag64_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ
        hstat hm lseFlag hlse encPtr chunkPtr enc enc' chunk pa sa hwf hnc)

end WithCliEnvNoMlKem

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a
