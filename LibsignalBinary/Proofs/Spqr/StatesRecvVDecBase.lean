/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.IR.Ergonomics
public import ProofLib.VDec.Lift.AbiBridge
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PolyBase

/-!
# SPQR v1.6.0 `States::recv` Shared VDec Infrastructure (`StatesRecvVDecBase`)

Callee environment (`statesRecvCalleeEnv` / `statesRecvCalleeEnv_ok`), custom 5-parameter
`[x0, x1, x2, v2, v3]` ABI bridge (`statesRecv_lift_abi`), jump-table/log-filter helpers,
and shared spatial/byte-packing lemmas for all 11 VDec `States::recv` arm proofs in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded TargetRef RelocSite)
open VDec.IR (IRFn CalleeEnv IRCallSpec IRReaches AllocaId AllocaBaseOk Val Ty allocasUninit)
open VDec.Lift (
  FnMachCFG FnHints FnBlockInHint FrameLayout FnAbiBridge Loc
  CalleeAbiEnvTail CalleeEntryOk CalleeEntryOkTail
  calleeEnvOfList calleeAbiEnvTail_ofList calleeEntryOkTail_data
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret
  abiCallSpec abiCallSpecSret
  checkFnDecompiled checkFnDecompiled_withMaxCalleeStack allBlockIn64_withMaxCalleeStack
  liftFnAtom_sound_tail_sp allocaBaseOf_nonNull_and_align8 allocaBaseOf_mod16
  valsMatchEntryLocs valsMatchRetRegs
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch EpochSecret Error Chunk Point Poly SortedSetPt PolyDecoder PolyEncoder MlKem
  States StatesResult Message V1Recv spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMemcpySym extMaxLogLevelFilterSym
  spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym
  SpqrByteVecOwn AuthenticatorOwn ChunkOwn PointSliceOwn PolySliceOwn
  SortedSetSliceOwn PolyDecoderOwn PolyEncoderOwn SpqrErrorOwn SpqrErrorBytesMatch MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound
  relocatable_polyEncoderOwn relocatable_authenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff
  ct2SampledRecvNextEpochAtom ekRecvCt1SampledRecvCt1AckAtom
  ct1SentRecvEkAtom ct1SentEkRecvSendCt2Atom sendCt2EncoderAtom
  noHdrRecvHdrChunkAtom ct1AckRecvEkChunkAtom
  keysSampledRecvCt1ChunkAtom headerSentRecvCt1ChunkAtom
  ct1RecvRecvCt2ChunkAtom ekSentCt1RecvRecvCt2ChunkAtom
  statesRecvJtAtom
  dropGluePoly16Atom dropGlueSortedSet16Atom
  dropGlueChunkedCt2SampledAtom dropGlueChunkedEkRecvCt1SampledAtom
  dropGlueChunkedHeaderSentAtom dropGlueChunkedCt1RecvAtom dropGlueChunkedEkSentCt1RecvAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec polyDecoderAddChunkCallSpec polyDecoderDecodedMsgCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts
  ct2SampledRecvNextEpochSpec ct1SentRecvEkSpec ct1SentEkRecvSendCt2Spec sendCt2EncoderSpec
  ekRecvCt1SampledRecvCt1AckSpec ct1AckRecvEkChunkSpec noHdrRecvHdrChunkSpec
  keysSampledRecvCt1ChunkSpec headerSentRecvCt1ChunkSpec
  ct1RecvRecvCt2ChunkSpec ekSentCt1RecvRecvCt2ChunkSpec
)

/-! ## 1. Callee Environment & Soundness (`sym 0..22`) -/

/-- Positional callee-spec predicates for `States::recv` (`sym 0..22`).
`sym 11` (`log_impl`) is dead under `LogFilterOff` (`fun _ => False`). -/
@[expose] def statesRecvCalleeSpecs {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m) :
    List (IRCallSpec → Prop) :=
  [ -- 0: __rust_dealloc (3->0)
    fun s => ∃ ptr req pa sa,
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa deps.deallocSN),
    -- 1: PolyDecoder::decoded_message (sret x8 + 1->0)
    fun s => ∃ selfPtr sretPtr dqDec dec optMsg pa sa,
      s = abiCallSpecSret 1 0 (polyDecoderDecodedMsgCallSpec m.Heap m.Block selfPtr sretPtr dqDec
        dec optMsg pa sa (deps.decodedMsgPhysNeed dec.ptsNeeded)
        (deps.decodedMsgSlotsNeed dec.ptsNeeded) deps.decodedMsgSN),
    -- 2: PolyDecoder::add_chunk (2->0)
    fun s => ∃ selfPtr chunkPtr dqChunk dec dec' chunk pa sa,
      s = abiCallSpec 2 0 (polyDecoderAddChunkCallSpec m.Heap m.Block selfPtr chunkPtr dqChunk
        dec dec' chunk pa sa deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN),
    -- 3: memcpy (3->1)
    fun s => ∃ dq srcBs,
      s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    -- 4: dropGlueSortedSet16Atom (1->0)
    fun s => ∃ ptr sets pa sa, sets.length = 16 ∧
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x180 (SortedSetSliceOwn m.Block ptr .full sets) pa sa
          deps.dropSortedSet16SN),
    -- 5: dropGluePoly16Atom (1->0) (PointSliceOwn or PolySliceOwn)
    fun s =>
      (∃ (ptr : BitVec 64) (pts : List Point) (pa sa : Nat), pts.length = 16 ∧
        s = abiCallSpec 1 0
          (dropGlueSpec m.Heap ptr 0x180 (PointSliceOwn m.Block ptr .full pts) pa sa
            deps.dropPoly16SN)) ∨
      (∃ (ptr : BitVec 64) (polys : List Poly) (pa sa : Nat), polys.length = 16 ∧
        s = abiCallSpec 1 0
          (dropGlueSpec m.Heap ptr 0x180 (PolySliceOwn m.Block ptr .full polys) pa sa
            deps.dropPoly16SN)),
    -- 6: dropGlueChunkedCt2SampledAtom (1->0)
    fun s => ∃ ptr st pa sa,
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x1c8 (ChunkedCt2SampledOwn (F := F) m.Block ptr .full st) pa sa
          deps.dropCt2SampledSN),
    -- 7: dropGlueChunkedEkRecvCt1SampledAtom (1->0)
    fun s => ∃ ptr st pa sa,
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x210 (ChunkedEkReceivedCt1SampledOwn (F := F) m.Block ptr .full st) pa sa
          deps.dropEkRecvCt1SampledSN),
    -- 8: dropGlueChunkedHeaderSentAtom (1->0)
    fun s => ∃ ptr st pa sa,
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x370 (ChunkedHeaderSentOwn (F := F) m.Block ptr .full st) pa sa
          deps.dropHeaderSentSN),
    -- 9: dropGlueChunkedCt1RecvAtom (1->0)
    fun s => ∃ ptr st pa sa,
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x1f8 (ChunkedCt1ReceivedOwn (F := F) m.Block ptr .full st) pa sa
          deps.dropCt1RecvSN),
    -- 10: dropGlueChunkedEkSentCt1RecvAtom (1->0)
    fun s => ∃ ptr st pa sa,
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x1f8 (ChunkedEkSentCt1ReceivedOwn (F := F) m.Block ptr .full st) pa sa
          deps.dropEkSentCt1RecvSN),
    -- 11: log_impl (dead under LogFilterOff)
    fun _ => False,
    -- 12: headerSentRecvCt1ChunkAtom (4->0)
    fun s => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa,
      s = abiCallSpec 4 0 (headerSentRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr
        dqChunk self ep chunk res pa sa (contracts.hdrSentPN self) (contracts.hdrSentSlN self)
        contracts.hdrSentSN),
    -- 13: ct1SentRecvEkAtom (4->0)
    fun s => ∃ outPtr selfPtr ekVecPtr self ep ek pa sa,
      s = abiCallSpec 4 0 (ct1SentRecvEkSpec F K m.Heap m.Block outPtr selfPtr ekVecPtr self ep ek
        pa sa contracts.ct1RecvEkSN),
    -- 14: ekRecvCt1SampledRecvCt1AckAtom (3->0)
    fun s => ∃ outPtr selfPtr self ep res dqLog logVal pa sa,
      s = abiCallSpec 3 0 (ekRecvCt1SampledRecvCt1AckSpec F K m.Heap m.Block outPtr selfPtr self ep
        res (LogFilterOff pl dqLog logVal) pa sa (contracts.ekRecvAckPN self.uc.ct1.length)
        contracts.ekRecvAckSlN contracts.ekRecvAckSN),
    -- 15: ct1RecvRecvCt2ChunkAtom (4->0)
    fun s => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa,
      s = abiCallSpec 4 0 (ct1RecvRecvCt2ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk res pa sa contracts.ct1RecvPN contracts.ct1RecvSlN contracts.ct1RecvSN),
    -- 16: ct1SentEkRecvSendCt2Atom (2->0)
    fun s => ∃ outPtr selfPtr self res dqLog logVal pa sa,
      s = abiCallSpec 2 0 (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outPtr selfPtr self res
        (LogFilterOff pl dqLog logVal) pa sa (contracts.sendCt2PN self.ct1.length)
        contracts.sendCt2SlN contracts.sendCt2SN),
    -- 17: ct1AckRecvEkChunkAtom (4->0)
    fun s => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk dqLog logVal pa sa,
      s = abiCallSpec 4 0 (ct1AckRecvEkChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk (LogFilterOff pl dqLog logVal) pa sa (contracts.ct1AckPN self)
        (contracts.ct1AckSlN self) contracts.ct1AckSN),
    -- 18: ekSentCt1RecvRecvCt2ChunkAtom (4->0)
    fun s => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa,
      s = abiCallSpec 4 0 (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr
        dqChunk self ep chunk pa sa (contracts.ekSentCt1PN self) (contracts.ekSentCt1SlN self)
        contracts.ekSentCt1SN),
    -- 19: ct2SampledRecvNextEpochAtom (3->0)
    fun s => ∃ outPtr selfPtr self ep res pa sa,
      s = abiCallSpec 3 0 (ct2SampledRecvNextEpochSpec F m.Heap m.Block outPtr selfPtr self ep res
        pa sa contracts.ct2NextSN),
    -- 20: noHdrRecvHdrChunkAtom (4->0)
    fun s => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa,
      s = abiCallSpec 4 0 (noHdrRecvHdrChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk pa sa (contracts.noHdrPN self) (contracts.noHdrSlN self) contracts.noHdrSN),
    -- 21: keysSampledRecvCt1ChunkAtom (4->0)
    fun s => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa,
      s = abiCallSpec 4 0 (keysSampledRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr
        dqChunk self ep chunk res pa sa (contracts.keysSampledPN self)
        (contracts.keysSampledSlN self) contracts.keysSampledSN),
    -- 22: sendCt2EncoderAtom (5->1)
    fun s => ∃ outPtr ct2Ptr macPtr dqCt2 dqMac ct2 mac enc pa sa,
      ct2.length = 128 ∧ mac.length = 32 ∧
      s = abiCallSpec 5 1 (sendCt2EncoderSpec m.Heap m.Block outPtr ct2Ptr macPtr dqCt2 dqMac
        ct2 mac enc pa sa contracts.sendCt2EncPN contracts.sendCt2EncSlN contracts.sendCt2EncSN)
  ]

/-- `CalleeEnv` for `States::recv` built from `statesRecvCalleeSpecs`. -/
@[expose] def statesRecvCalleeEnv {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (symSigs : List (TargetRef × Nat × Nat)) : CalleeEnv :=
  calleeEnvOfList pl symSigs (statesRecvCalleeSpecs deps contracts)

/-- Exact prefix of `spqrStatesRecvMachCFG.symSigs` for indices `0..22`. -/
@[expose] def statesRecvSymSigsPrefix : List (TargetRef × Nat × Nat) :=
  [ (.sym rustDeallocSym false, 3, 0),
    (.sym spqrPolyDecoderDecodedMsgSym false, 1, 0),
    (.sym spqrPolyDecoderAddChunkSym false, 2, 0),
    (.sym extMemcpySym false, 3, 1),
    (.atom dropGlueSortedSet16Atom.id 0, 1, 0),
    (.atom dropGluePoly16Atom.id 0, 1, 0),
    (.atom dropGlueChunkedCt2SampledAtom.id 0, 1, 0),
    (.atom dropGlueChunkedEkRecvCt1SampledAtom.id 0, 1, 0),
    (.atom dropGlueChunkedHeaderSentAtom.id 0, 1, 0),
    (.atom dropGlueChunkedCt1RecvAtom.id 0, 1, 0),
    (.atom dropGlueChunkedEkSentCt1RecvAtom.id 0, 1, 0),
    (.atom { unit := "spqr", idx := 28 } 0, 4, 1),
    (.atom headerSentRecvCt1ChunkAtom.id 0, 4, 0),
    (.atom ct1SentRecvEkAtom.id 0, 4, 0),
    (.atom ekRecvCt1SampledRecvCt1AckAtom.id 0, 3, 0),
    (.atom ct1RecvRecvCt2ChunkAtom.id 0, 4, 0),
    (.atom ct1SentEkRecvSendCt2Atom.id 0, 2, 0),
    (.atom ct1AckRecvEkChunkAtom.id 0, 4, 0),
    (.atom ekSentCt1RecvRecvCt2ChunkAtom.id 0, 4, 0),
    (.atom ct2SampledRecvNextEpochAtom.id 0, 3, 0),
    (.atom noHdrRecvHdrChunkAtom.id 0, 4, 0),
    (.atom keysSampledRecvCt1ChunkAtom.id 0, 4, 0),
    (.atom sendCt2EncoderAtom.id 0, 5, 1) ]

local macro "solve_max_sn" : tactic =>
  `(tactic| (repeat first
    | exact Nat.le_refl _
    | exact Nat.le_max_left _ _
    | exact Nat.le_max_right _ _
    | exact Nat.le_trans (by decide : 0 ≤ 16) (Nat.le_max_left _ _)
    | refine Nat.le_trans ?_ (Nat.le_max_right _ _)))

local macro "callee_sym " fn:ident "," id:num "," nm:term "," ac:num "," rc:num ","
    hP:term "," hsig_at:term "," hnoVen:term "," hle_tail:term "," hok:term : tactic =>
  `(tactic| (
    cases $hP:term
    exact ($fn (symSigs := _) (symId := $id) (symName := $nm)
      (argCount := $ac) (retCount := $rc) (sretSyms := [1])
      (hsig := $hsig_at $id (by decide)) (hnoVen := $hnoVen _)
      (hok := $hok)).toTail $hle_tail))

local macro "callee_atom " id:num "," atm:ident "," ac:num "," rc:num ","
    hP:term "," hsig_at:term "," hnoVen:term "," hle_tail:term "," hok:term : tactic =>
  `(tactic| (
    cases $hP:term
    exact (calleeEntryOk_abi_atom (symSigs := _) (symId := $id)
      (calleeId := ($atm).id) (argCount := $ac) (retCount := $rc) (sretSyms := [1])
      (hsig := $hsig_at $id (by decide)) (hnoVen := $hnoVen _)
      (hok := $hok)).toTail $hle_tail))

theorem statesRecvCalleeEnv_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (symSigs : List (TargetRef × Nat × Nat))
    (hsigs : symSigs.take 23 = statesRecvSymSigsPrefix)
    (hnoVen : ∀ (sym : TargetRef) (r : RelocSite),
      r ∈ statesRecvAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt statesRecvAtom.id r.offset = none) :
    CalleeAbiEnvTail onExit statesRecvAtom pl ctx
      (statesRecvMaxCalleeSN deps contracts)
      (0x10a0 + statesRecvMaxCalleeSN deps contracts)
      symSigs (statesRecvCalleeEnv deps contracts symSigs) [1] := by
  have hsig_at : ∀ i (hi : i < 23), symSigs[i]? = statesRecvSymSigsPrefix[i]? := fun i hi => by
    simpa [List.getElem?_take_of_lt hi] using congrArg (fun l => l[i]?) hsigs
  have hle_tail : statesRecvMaxCalleeSN deps contracts ≤ 0x10a0 + statesRecvMaxCalleeSN deps contracts :=
    Nat.le_add_left _ _
  refine calleeAbiEnvTail_ofList fun i P hP => ?_
  dsimp only [statesRecvCalleeSpecs] at hP
  match i with
  | 0 => callee_sym calleeEntryOk_abi, 0, rustDeallocSym, 3, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨ptr, req, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [freeBlockNoRefundSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        deps.dealloc_no_refund_ok ptr req pa sa⟩)
  | 1 => callee_sym calleeEntryOk_abi_sret, 1, spqrPolyDecoderDecodedMsgSym, 1, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨sp, srp, dqD, dec, optM, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [polyDecoderDecodedMsgCallSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        deps.poly_decoded_msg_ok sp srp dqD dec optM pa sa⟩)
  | 2 => callee_sym calleeEntryOk_abi, 2, spqrPolyDecoderAddChunkSym, 2, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨sp, cp, dqC, dec, dec', ch, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [polyDecoderAddChunkCallSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        deps.poly_add_chunk_ok sp cp dqC dec dec' ch pa sa⟩)
  | 3 => callee_sym calleeEntryOk_abi, 3, extMemcpySym, 3, 1, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨dq, bs, heq⟩ => ⟨_, heq, {},
        by dsimp only [memcpyUninitSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        deps.memcpy_ok dq bs⟩)
  | 4 => callee_atom 4, dropGlueSortedSet16Atom, 1, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨ptr, sets, pa, sa, h16, heq⟩ => ⟨_, heq, {},
        by dsimp only [dropGlueSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        deps.drop_sorted_set16_ok ptr sets pa sa h16⟩)
  | 5 => callee_atom 5, dropGluePoly16Atom, 1, 0, hP, hsig_at, hnoVen, hle_tail, (fun _ h => by
      rcases h with ⟨ptr, pts, pa, sa, h16, heq⟩ | ⟨ptr, polys, pa, sa, h16, heq⟩
      · exact ⟨_, heq, {}, by dsimp only [dropGlueSpec, statesRecvMaxCalleeSN]; solve_max_sn,
          deps.drop_poly16_pts_ok ptr pts pa sa h16⟩
      · exact ⟨_, heq, {}, by dsimp only [dropGlueSpec, statesRecvMaxCalleeSN]; solve_max_sn,
          deps.drop_poly16_polys_ok ptr polys pa sa h16⟩)
  | 6 => callee_atom 6, dropGlueChunkedCt2SampledAtom, 1, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨ptr, st, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [dropGlueSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        deps.drop_chunked_ct2_sampled_ok ptr st pa sa⟩)
  | 7 => callee_atom 7, dropGlueChunkedEkRecvCt1SampledAtom, 1, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨ptr, st, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [dropGlueSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        deps.drop_chunked_ek_recv_ct1_sampled_ok ptr st pa sa⟩)
  | 8 => callee_atom 8, dropGlueChunkedHeaderSentAtom, 1, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨ptr, st, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [dropGlueSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        deps.drop_chunked_header_sent_ok ptr st pa sa⟩)
  | 9 => callee_atom 9, dropGlueChunkedCt1RecvAtom, 1, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨ptr, st, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [dropGlueSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        deps.drop_chunked_ct1_recv_ok ptr st pa sa⟩)
  | 10 => callee_atom 10, dropGlueChunkedEkSentCt1RecvAtom, 1, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨ptr, st, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [dropGlueSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        deps.drop_chunked_ek_sent_ct1_recv_ok ptr st pa sa⟩)
  | 11 => cases hP; exact calleeEntryOkTail_data
  | 12 => callee_atom 12, headerSentRecvCt1ChunkAtom, 4, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, sp, cp, dqC, self, ep, ch, res, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [headerSentRecvCt1ChunkSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.hdr_sent_ok op sp cp dqC self ep ch res pa sa⟩)
  | 13 => callee_atom 13, ct1SentRecvEkAtom, 4, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, sp, evp, self, ep, ek, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [ct1SentRecvEkSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.ct1_recv_ek_ok op sp evp self ep ek pa sa⟩)
  | 14 => callee_atom 14, ekRecvCt1SampledRecvCt1AckAtom, 3, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, sp, self, ep, res, dqL, lv, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [ekRecvCt1SampledRecvCt1AckSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.ek_recv_ack_ok op sp self ep res dqL lv pa sa⟩)
  | 15 => callee_atom 15, ct1RecvRecvCt2ChunkAtom, 4, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, sp, cp, dqC, self, ep, ch, res, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [ct1RecvRecvCt2ChunkSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.ct1_recv_ok op sp cp dqC self ep ch res pa sa⟩)
  | 16 => callee_atom 16, ct1SentEkRecvSendCt2Atom, 2, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, sp, self, res, dqL, lv, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [ct1SentEkRecvSendCt2Spec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.send_ct2_ok op sp self res dqL lv pa sa⟩)
  | 17 => callee_atom 17, ct1AckRecvEkChunkAtom, 4, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, sp, cp, dqC, self, ep, ch, dqL, lv, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [ct1AckRecvEkChunkSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.ct1_ack_ok op sp cp dqC self ep ch dqL lv pa sa⟩)
  | 18 => callee_atom 18, ekSentCt1RecvRecvCt2ChunkAtom, 4, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, sp, cp, dqC, self, ep, ch, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [ekSentCt1RecvRecvCt2ChunkSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.ek_sent_ct1_ok op sp cp dqC self ep ch pa sa⟩)
  | 19 => callee_atom 19, ct2SampledRecvNextEpochAtom, 3, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, sp, self, ep, res, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [ct2SampledRecvNextEpochSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.ct2_next_ok op sp self ep res pa sa⟩)
  | 20 => callee_atom 20, noHdrRecvHdrChunkAtom, 4, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, sp, cp, dqC, self, ep, ch, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [noHdrRecvHdrChunkSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.no_hdr_ok op sp cp dqC self ep ch pa sa⟩)
  | 21 => callee_atom 21, keysSampledRecvCt1ChunkAtom, 4, 0, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, sp, cp, dqC, self, ep, ch, res, pa, sa, heq⟩ => ⟨_, heq, {},
        by dsimp only [keysSampledRecvCt1ChunkSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.keys_sampled_ok op sp cp dqC self ep ch res pa sa⟩)
  | 22 => callee_atom 22, sendCt2EncoderAtom, 5, 1, hP, hsig_at, hnoVen, hle_tail,
      (fun _ ⟨op, c2p, mp, dq2, dqM, ct2, mac, enc, pa, sa, hc2, hmc, heq⟩ => ⟨_, heq, {},
        by dsimp only [sendCt2EncoderSpec, statesRecvMaxCalleeSN]; solve_max_sn,
        contracts.send_ct2_enc_ok op c2p mp dq2 dqM ct2 mac enc pa sa hc2 hmc⟩)
  | _ + 23 => cases hP

/-! ## 2. Custom `[x0, x1, x2, v2, v3]` ABI Bridge & Lift Wrapper -/

/-- Entry SSA locations of `spqrStatesRecvHints`: `(x0, x1, x2, v2, v3)`. -/
@[expose] def statesRecvEntryLocs : List (Loc × Ty) :=
  [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64),
   (.vreg 2#5, .v128), (.vreg 3#5, .v128)]

/-- Generic VDec lift for `statesRecvAtom` with `[x0, x1, x2, v2, v3]` entry locations,
`4064`-byte 16-byte-aligned alloca, tail calls, and `statesRecvJtAtom` framed into `pre`. -/
theorem statesRecv_lift_abi {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (cfg : FnMachCFG) (hints : FnHints) (fn : IRFn) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hdec : checkFnDecompiled statesRecvAtom cfg hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[cfg.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = statesRecvEntryLocs)
    (hframe : hints.layout.frameSize = 0x10a0)
    (hallocas : fn.allocas = [4064])
    (hsret : cfg.sretSyms = [1])
    (hsigs : cfg.symSigs.take 23 = statesRecvSymSigsPrefix)
    (hnoVen : ∀ (sym : TargetRef) (r : RelocSite),
      r ∈ statesRecvAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt statesRecvAtom.id r.offset = none)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := statesRecvMaxCalleeSN deps contracts } :
        FrameLayout).allAllocasNonNull = true)
    (abiSpec : AbiSpec)
    (hstack : abiSpec.stackNeed = 0x10a0 + statesRecvMaxCalleeSN deps contracts)
    (hpre_args : ∀ rb, abiSpec.pre rb = abiSpec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 })
    (hpost_indep : ∀ rb rb', abiSpec.post rb rb' = abiSpec.post {} {})
    (hok : ∀ (ab : AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64) (v2 v3 : BitVec 128),
      AllocaBaseOk [4064] ab → (ab 0).toNat % 16 = 0 →
      IRReaches fn (statesRecvCalleeEnv deps contracts cfg.symSigs) ab
        (fun _ => abiSpec.post {} {} ∗ ptsToUninit (ab 0) 4064 ∗ emp)
        fn.entry [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3]
        (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗
          ptsToUninit (ab 0) 4064 ∗ emp)
        (tailPost := fun _ => abiSpec.post {} {}))
    (hallocasSizes : hints.layout.allocaSizes = [4064] := by decide)
    (hallocaOffs : hints.layout.allocaOffs = [32] := by decide)
    (hsimd : cfg.symSimdSigs = [] := by decide) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt_pts : ctx ⊢ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes :=
    Entails.trans hjt (Entails.trans
      (LibsignalBinary.Proofs.Spqr.ChainDefs.roDataAtomLoaded_ptsTo_bounds (atom := statesRecvJtAtom))
      (AtomSep.sepConj_elim_right _ _))
  let mcs := statesRecvMaxCalleeSN deps contracts
  let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := mcs } }
  let abiSpecJt : AbiSpec :=
    { stackNeed := abiSpec.stackNeed
      pre := fun rb =>
        ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗ abiSpec.pre rb
      post := abiSpec.post }
  let irSpec : IRCallSpec :=
    { pre := fun args =>
        match args with
        | [.i64 x0, .i64 x1, .i64 x2, .v128 _, .v128 _] =>
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 }
        | _ => ⌜False⌝
      post := fun _ _ => abiSpec.post {} {} }
  have hcallees : CalleeAbiEnvTail onExit statesRecvAtom pl ctx mcs
      (hints'.layout.frameSize + mcs) cfg.symSigs
      (statesRecvCalleeEnv deps contracts cfg.symSigs) cfg.sretSyms
      (symSimdSigs := cfg.symSimdSigs) := by
    rw [hsret, hsimd]
    change CalleeAbiEnvTail onExit statesRecvAtom pl ctx mcs (hints.layout.frameSize + mcs)
      cfg.symSigs (statesRecvCalleeEnv deps contracts cfg.symSigs) [1]
    rw [hframe]
    exact statesRecvCalleeEnv_ok deps contracts cfg.symSigs hsigs hnoVen
  have hbridge : FnAbiBridge hints' entryBin irSpec abiSpecJt :=
    { stackEq := by dsimp only [abiSpecJt, hints']; rw [hframe]; exact hstack
      pre_ok := fun rb0 => by
        let args : List Val :=
          [.i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .v128 rb0.simd.v2, .v128 rb0.simd.v3]
        refine Entails.trans ?_ (sepExists_intro _ args)
        have hmatch : valsMatchEntryLocs rb0 entryBin.ssaLocs args := by
          rw [hlocs]
          simp only [statesRecvEntryLocs, args, valsMatchEntryLocs]
          exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
        refine pure_sepConj_intro_left hmatch ?_
        dsimp only [abiSpecJt, irSpec, args]
        rw [hpre_args rb0]
        exact Entails.rfl
      post_ok := fun rb0 rb' _ _ _ _ _ => by
        dsimp only [abiSpecJt, irSpec]
        rw [hpost_indep rb0 rb']
        exact Entails.rfl }
  let inv : BitVec 64 → (AllocaId → BitVec 64) → Prop :=
    fun _ ab => AllocaBaseOk [4064] ab ∧ (ab 0).toNat % 16 = 0
  have hir : ∀ sp0,
      VDec.IR.IRFnOkWith (inv sp0) fn (statesRecvCalleeEnv deps contracts cfg.symSigs) irSpec := by
    intro _ ab args ⟨hab, h16⟩
    rw [hallocas]
    dsimp only [allocasUninit]
    have hfalse : ∀ {vs : List Val}, irSpec.pre vs = ⌜False⌝ →
        IRReaches fn (statesRecvCalleeEnv deps contracts cfg.symSigs) ab
          (fun retVals => irSpec.post vs retVals ∗ ptsToUninit (ab 0) 4064 ∗ emp) fn.entry vs
          (irSpec.pre vs ∗ ptsToUninit (ab 0) 4064 ∗ emp) (tailPost := irSpec.post vs) := by
      intro vs hEq
      rw [hEq]
      exact VDec.IR.IRReaches.pure_left False.elim
    match args with
    | [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3] =>
      exact VDec.IR.IRReaches.conseq (by dsimp only [irSpec]; sep_perm)
        (hok ab x0 x1 x2 v2 v3 hab h16)
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      exact hfalse (by simp [irSpec])
    | [.i32 _, _, _, _, _] | [.v128 _, _, _, _, _] | [.flags _, _, _, _, _]
    | [.i64 _, .i32 _, _, _, _] | [.i64 _, .v128 _, _, _, _] | [.i64 _, .flags _, _, _, _]
    | [.i64 _, .i64 _, .i32 _, _, _] | [.i64 _, .i64 _, .v128 _, _, _]
    | [.i64 _, .i64 _, .flags _, _, _]
    | [.i64 _, .i64 _, .i64 _, .i32 _, _] | [.i64 _, .i64 _, .i64 _, .i64 _, _]
    | [.i64 _, .i64 _, .i64 _, .flags _, _]
    | [.i64 _, .i64 _, .i64 _, .v128 _, .i32 _] | [.i64 _, .i64 _, .i64 _, .v128 _, .i64 _]
    | [.i64 _, .i64 _, .i64 _, .v128 _, .flags _] =>
      exact hfalse (by simp [irSpec])
  have habiJt : AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpecJt :=
    liftFnAtom_sound_tail_sp inv statesRecvAtom cfg hints' fn
      (fun _ => statesRecvCalleeEnv deps contracts cfg.symSigs) (fun _ => irSpec) abiSpecJt entryBin
      hcode (checkFnDecompiled_withMaxCalleeStack mcs hdec)
      (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin
      (fun sp0 => hcallees.toSp (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0)
      hbridge.toSp
      (fun sp0 hvalid hcap hsp_align hva_all => by
        refine ⟨?_, ?_⟩
        · have hs' : hints'.layout.allocaSizes = [4064] := hallocasSizes
          rw [← hs']
          intro i sz hi
          let ⟨_, hnn, hal8⟩ :=
            allocaBaseOf_nonNull_and_align8 hvalid halign hnonnull hcap hsp_align hi
          exact ⟨hnn, hal8, hva_all i sz hi⟩
        · have hmod :=
            allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) hsp_align
          have hoff0 : hints'.layout.allocaOffs[0]? = some 32 := by
            change hints.layout.allocaOffs[0]? = some 32; rw [hallocaOffs]; rfl
          have hm0 := hmod 0 32 hoff0
          omega)
      hir
  intro rb cap hsp hneed
  have hdup : (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ abiSpec.pre rb) ⊢
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ abiSpecJt.pre rb) := by
    dsimp only [abiSpecJt]
    have h1 : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes := by
      conv_lhs => rw [AtomSep.pers_dup ctx]
      exact sepConj_mono_right _ hjt_pts
    refine Entails.trans (sepConj_mono_left _ h1) ?_
    sep_perm
  exact AtomSep.Reaches.mono_pre hdup (habiJt rb cap hsp hneed)

/-! ## 3. Shared Pure, Jump-Table, & Separation-Logic Helpers -/

/-- Split `MessageOwn` for `.ct1Ack b` exposing the explicit `u8` payload byte `0`/`1` and `38` B tail. -/
@[expose] def SplitCt1AckMsgOwn (msgPtr : BitVec 64) (dqMsg : Dfrac)
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8)) : SepProp :=
  ⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail38.length = 38⌝ ∗
  ptsToU64 msgPtr dqMsg ep ∗
  ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
  ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗
  ptsTo (msgPtr + 0x0a#64) dqMsg tail38

/-- Owned tail of a `SpqrByteVecOwn` (heap allocation + capacity slack when `cap ≠ 0`). -/
@[expose] def ByteVecTail (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (len : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsToUninit (bufPtr + BitVec.ofNat 64 len) (cap - len) ∗ block bufPtr cap

theorem spqrByteVecOwn_unpack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ByteVecTail block cap bufPtr bs.length := by
  unfold SpqrByteVecOwn ByteVecTail
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

theorem spqrByteVecOwn_pack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbuf : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ ByteVecTail block cap bufPtr bs.length) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn ByteVecTail
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hbnd, hle, hcap, hne, hbuf⟩ Entails.rfl)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

theorem byteVecTail_zero {block : BitVec 64 → Nat → SepProp}
    {bufPtr : BitVec 64} {bs : List (BitVec 8)} (hle : bs.length ≤ 0) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail block 0 bufPtr bs.length) ⊢ emp := by
  have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil]; unfold ByteVecTail
  simp only [↓reduceIte, ptsTo_nil, emp_sepConj]; exact Entails.rfl

theorem byteVecTail_reclaim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hc : cap ≠ 0) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail m.Block cap bufPtr bs.length) ⊢
      |==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
  unfold ByteVecTail; simp only [hc, ↓reduceIte]; exact reclaim_byteVec_buf m hle hcap

theorem cap_eq_zero_of_bv {cap : Nat} (hcap : cap < 2 ^ 63) (h : BitVec.ofNat 64 cap = 0#64) :
    cap = 0 := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
  exact ht

theorem statesRecvJtAtom_bytes_len : statesRecvJtAtom.bytes.length = 22 := by decide

theorem statesRecvJtAtom_entry_eq :
    ∀ idx : Nat, idx < 11 →
    word16OfBytesLE statesRecvJtAtom.bytes (2 * idx) =
      match idx with
      | 0 => 0x0000#16 | 1 => 0x012d#16 | 2 => 0x0089#16 | 3 => 0x00c0#16
      | 4 => 0x0024#16 | 5 => 0x015a#16 | 6 => 0x017b#16 | 7 => 0x00e7#16
      | 8 => 0x0237#16 | 9 => 0x0058#16 | _ => 0x019c#16
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => by decide
  | _ + 11, h => by omega

/-- Pack `StatesRecvResultOwn (.error (.err (.epochOutOfRange ep)))` from `outPtr` writes. -/
theorem statesRecvResultOwn_err_epochOutOfRange {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (ep : Epoch)
    (pad7 : List (BitVec 8)) (pad8 : List (BitVec 8)) (tail928 : List (BitVec 8))
    (hbnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (h7 : pad7.length = 7) (h8 : pad8.length = 8) (h928 : tail928.length = 928) :
    (ptsToU64 outPtr .full vecNoneNicheWord ∗
      ptsToU8 (outPtr + 8#64) .full 4#8 ∗
      ptsTo (outPtr + 9#64) .full pad7 ∗
      ptsToU64 (outPtr + 16#64) .full ep ∗
      ptsTo (outPtr + 24#64) .full pad8 ∗
      ptsTo (outPtr + 32#64) .full tail928) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full (.error (.err (.epochOutOfRange ep))) := by
  unfold StatesRecvResultOwn SpqrErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ tail928)
  refine pure_sepConj_intro_left ⟨hbnd, h928⟩ ?_
  let bs : List (BitVec 8) := [4#8] ++ pad7 ++ leBytes64 ep ++ pad8
  have herr :
      (ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
        ptsToU64 (outPtr + 16#64) .full ep ∗ ptsTo (outPtr + 24#64) .full pad8) ⊢
        ∃ₛ bs : List (BitVec 8),
          ⌜(outPtr + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ SpqrErrorBytesMatch bs (.epochOutOfRange ep)⌝ ∗
          ptsTo (outPtr + 8#64) .full bs ∗ emp := by
    refine Entails.trans ?_ (sepExists_intro _ bs)
    have hmatch : SpqrErrorBytesMatch bs (.epochOutOfRange ep) := by
      dsimp only [SpqrErrorBytesMatch, bs]
      refine ⟨by simp [h7, h8], rfl, ?_⟩
      rw [List.extract_eq_take_drop]
      have hdrop : (([4#8] ++ pad7) ++ leBytes64 ep ++ pad8).drop 8 = leBytes64 ep ++ pad8 := by
        rw [List.append_assoc, List.drop_append_of_le_length (by simp [h7])]
        simp [h7]
      rw [hdrop, List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    have hbnd8 : (outPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
      add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega)
    refine pure_sepConj_intro_left ⟨hbnd8, hmatch⟩ ?_
    have hjoin :
        (ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
          ptsToU64 (outPtr + 16#64) .full ep ∗ ptsTo (outPtr + 24#64) .full pad8) =
          ptsTo (outPtr + 8#64) .full bs := by
      change (ptsTo (outPtr + 8#64) .full [4#8] ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
        ptsTo (outPtr + 16#64) .full (leBytes64 ep) ∗ ptsTo (outPtr + 24#64) .full pad8) =
        ptsTo (outPtr + 8#64) .full ([4#8] ++ pad7 ++ leBytes64 ep ++ pad8)
      rw [ptsTo_append (by simp [h7, h8]), List.length_append, List.length_append,
          List.length_singleton, h7, AtomSep.Pure.leBytes64_length,
          ptsTo_append (by simp [h7]), List.length_append, List.length_singleton, h7,
          ptsTo_append (by simp [h7]), List.length_singleton]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm
    rw [hjoin, sepConj_emp]; exact Entails.rfl
  dsimp only
  sep_rw [herr]; sep_perm

/-! ## 4. Shared Epilogue Output & Byte-Joining Helpers -/

/-- Exact 42-cell post-epilogue memory state written by `blk 163 → 164 → 165` on `outPtr + 0x00..0x3c0`. -/
@[expose] def EpilogueOut (outPtr : BitVec 64)
    (p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8)) : SepProp :=
  (ptsToU64 outPtr .full p3 ∗ ptsToU64 (outPtr + 8#64) .full p4 ∗
  ptsToU64 (outPtr + 0x10#64) .full w424 ∗ ptsToU64 (outPtr + 0x18#64) .full p2 ∗
  ptsToU64 (outPtr + 0x20#64) .full p5 ∗ ptsTo (outPtr + 0x28#64) .full (leBytes128 p6) ∗
  ptsToU64 (outPtr + 0x38#64) .full p7 ∗ ptsTo (outPtr + 0x40#64) .full (leBytes128 p8) ∗
  ptsToU64 (outPtr + 0x50#64) .full w408 ∗ ptsTo (outPtr + 0x58#64) .full (leBytes128 p9) ∗
  ptsToU64 (outPtr + 0x68#64) .full p10 ∗ ptsTo (outPtr + 0x70#64) .full (leBytes128 p11) ∗
  ptsToU64 (outPtr + 0x80#64) .full p12 ∗ ptsTo (outPtr + 0x88#64) .full (leBytes128 p13) ∗
  ptsTo (outPtr + 0x98#64) .full (leBytes128 p14) ∗ ptsTo (outPtr + 0xa8#64) .full (leBytes128 p15) ∗
  ptsTo (outPtr + 0xb8#64) .full (leBytes128 p16) ∗ ptsTo (outPtr + 0xc8#64) .full (leBytes128 p17) ∗
  ptsTo (outPtr + 0xd8#64) .full (leBytes128 p18) ∗ ptsTo (outPtr + 0xe8#64) .full (leBytes128 p19) ∗
  ptsTo (outPtr + 0xf8#64) .full (leBytes128 p20) ∗
  ptsTo (outPtr + 0x108#64) .full (leBytes128 p22) ∗ ptsTo (outPtr + 0x118#64) .full (leBytes128 p23) ∗
  ptsTo (outPtr + 0x128#64) .full (leBytes128 p24) ∗ ptsTo (outPtr + 0x138#64) .full (leBytes128 p25) ∗
  ptsTo (outPtr + 0x148#64) .full (leBytes128 p26) ∗ ptsTo (outPtr + 0x158#64) .full (leBytes128 p27) ∗
  ptsTo (outPtr + 0x168#64) .full (leBytes128 p28) ∗ ptsTo (outPtr + 0x178#64) .full (leBytes128 p29) ∗
  ptsTo (outPtr + 0x188#64) .full (leBytes128 p30) ∗ ptsTo (outPtr + 0x198#64) .full (leBytes128 p31) ∗
  ptsTo (outPtr + 0x1a8#64) .full (leBytes128 p32) ∗ ptsTo (outPtr + 0x1b8#64) .full (leBytes128 p33) ∗
  ptsToU64 (outPtr + 0x1c8#64) .full w416 ∗ ptsToU64 (outPtr + 0x1d0#64) .full w400 ∗
  ptsToU64 (outPtr + 0x1d8#64) .full p34 ∗ ptsToU64 (outPtr + 0x1e0#64) .full p35 ∗
  ptsTo (outPtr + 0x1e8#64) .full b880 ∗ ptsToU64 (outPtr + 0x1f8#64) .full p1 ∗
  ptsTo (outPtr + 0x200#64) .full b496 ∗ ptsTo (outPtr + 0x378#64) .full b448 ∗
  ptsToU64 (outPtr + 0x398#64) .full w480) ∗
  (ptsToU64 (outPtr + 0x3a0#64) .full p36 ∗
  ptsToU64 (outPtr + 0x3a8#64) .full p35 ∗ ptsTo (outPtr + 0x3b0#64) .full b432)

theorem ptsTo_join_off (base : BitVec 64) {o1 o2 : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (ho : o1 + BitVec.ofNat 64 bs1.length = o2) (hlen : bs1.length + bs2.length < 2 ^ 64) :
    (ptsTo (base + o1) .full bs1 ∗ ptsTo (base + o2) .full bs2) =
      ptsTo (base + o1) .full (bs1 ++ bs2) := by
  rw [← ho, ← BitVec.add_assoc, ptsTo_append (by omega)]

theorem ptsTo_join_u64 (base : BitVec 64) {o1 o2 : BitVec 64} (w : BitVec 64) {bs : List (BitVec 8)}
    (ho : o1 + 8#64 = o2) (hlen : 8 + bs.length < 2 ^ 64) :
    (ptsToU64 (base + o1) .full w ∗ ptsTo (base + o2) .full bs) =
      ptsTo (base + o1) .full (leBytes64 w ++ bs) :=
  ptsTo_join_off base (bs1 := leBytes64 w) (bs2 := bs) (by simpa using ho) (by simpa using hlen)

theorem ptsTo_join_u128 (base : BitVec 64) {o1 o2 : BitVec 64} (w : BitVec 128) {bs : List (BitVec 8)}
    (ho : o1 + 16#64 = o2) (hlen : 16 + bs.length < 2 ^ 64) :
    (ptsTo (base + o1) .full (leBytes128 w) ∗ ptsTo (base + o2) .full bs) =
      ptsTo (base + o1) .full (leBytes128 w ++ bs) :=
  ptsTo_join_off base (bs1 := leBytes128 w) (bs2 := bs) (by simpa using ho) (by simpa using hlen)

theorem ptsTo_discarded_elim (p : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo p .discarded bs ⊢ emp := by
  rw [← emp_sepConj (ptsTo p .discarded bs)]
  exact AtomSep.sepConj_elim_left _ _

theorem ptsTo_bytes8_eq_u64 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  change _ = ptsTo _ _ (leBytes64 _)
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem ptsTo_take_drop_eq (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat)
    (hle : n ≤ bs.length) (h64 : bs.length < 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega)]
  have hlen : (bs.take n).length = n := List.length_take_of_le hle
  rw [hlen]

theorem slice_append_contig {α : Type} (bs : List α) {off1 n1 off2 n2 : Nat}
    (ho : off1 + n1 = off2) (hbnd : off2 + n2 ≤ bs.length) :
    (bs.drop off1).take n1 ++ (bs.drop off2).take n2 = (bs.drop off1).take (n1 + n2) := by
  subst ho
  rw [List.take_add, List.drop_drop]

theorem hab_4064_bnd {ab : AllocaId → BitVec 64} (hab : AllocaBaseOk [4064] ab) :
    (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
  have := (hab 0 4064 rfl).2.2
  have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  omega

theorem hab_ab_bnd {ab : AllocaId → BitVec 64} (hab : AllocaBaseOk [4064] ab)
    (off n : Nat) (h : off + n ≤ 4064) :
    (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 :=
  add_ofNat_bound (ptr := ab 0) (n1 := off) (n2 := n) (by have := hab_4064_bnd hab; omega)

theorem hab_ab_al8 {ab : AllocaId → BitVec 64} (hab : AllocaBaseOk [4064] ab)
    (off : Nat) (h8 : off % 8 = 0) (hle : off < 4064) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hal := (hab 0 4064 rfl).2.1
  have hbnd := hab_4064_bnd hab
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)]
  omega

/-- `MessageOwn` payload sub-predicate (`[ptr + 8 .. ptr + 0x30)`), keeping `MessageOwn`
folded in postconditions while letting arms read `msg.epoch` at `ptr + 0`. -/
@[expose] def MessagePayloadOwn (ptr : BitVec 64) (dq : Dfrac)
    (pay : CryptoVerification.LibsignalSpqrV1.MessagePayload spqrPolyApi) : SepProp :=
  match pay with
  | .none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜tail.length = 39⌝ ∗ ptsToU8 (ptr + 8#64) dq 0#8 ∗ ptsTo (ptr + 9#64) dq tail
  | .hdr c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 1#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ek c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 2#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ekCt1Ack c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 3#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ct1Ack _ =>
    ∃ₛ tail : List (BitVec 8),
      ⌜tail.length = 39⌝ ∗ ptsToU8 (ptr + 8#64) dq 4#8 ∗ ptsTo (ptr + 9#64) dq tail
  | .ct1 c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 5#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ct2 c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 6#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1

theorem messageOwn_eq_split (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi) :
    MessageOwn ptr dq msg =
      (⌜ptr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 ptr dq msg.epoch ∗ MessagePayloadOwn ptr dq msg.payload) :=
  rfl

theorem messageOwn_of_split (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi)
    (hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) :
    (ptsToU64 ptr dq msg.epoch ∗ MessagePayloadOwn ptr dq msg.payload) ⊢ MessageOwn ptr dq msg :=
  pure_sepConj_intro_left hbnd Entails.rfl

theorem messageOwn_close_chunk (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi)
    (tag : BitVec 8) (c : Chunk) (p0 p1 : List (BitVec 8))
    (hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) (hp0 : p0.length = 1) (hp1 : p1.length = 4)
    (hpay : (msg.payload = .hdr c ∧ tag = 1#8) ∨ (msg.payload = .ek c ∧ tag = 2#8) ∨
      (msg.payload = .ekCt1Ack c ∧ tag = 3#8) ∨ (msg.payload = .ct1 c ∧ tag = 5#8) ∨
      (msg.payload = .ct2 c ∧ tag = 6#8)) :
    (ptsToU64 ptr dq msg.epoch ∗ ptsToU8 (ptr + 8#64) dq tag ∗
      ptsTo (ptr + 9#64) dq p0 ∗ ChunkOwn (ptr + 0x0a#64) dq c ∗
      ptsTo (ptr + 0x2c#64) dq p1) ⊢ MessageOwn ptr dq msg := by
  dsimp only [MessageOwn]
  rcases hpay with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> (
    rw [h]
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp0, hp1⟩ Entails.rfl))
    sep_perm)

/-- Right-associated 928-byte state payload written by `blk 163..165` (`EpilogueOut`). -/
@[expose] def epilogueStateBytes
    (p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b448 b496 b880 : List (BitVec 8)) : List (BitVec 8) :=
  leBytes64 p3 ++ (leBytes64 p4 ++ (leBytes64 w424 ++ (leBytes64 p2 ++
  (leBytes64 p5 ++ (leBytes128 p6 ++ (leBytes64 p7 ++ (leBytes128 p8 ++
  (leBytes64 w408 ++ (leBytes128 p9 ++ (leBytes64 p10 ++ (leBytes128 p11 ++
  (leBytes64 p12 ++ (leBytes128 p13 ++ (leBytes128 p14 ++ (leBytes128 p15 ++
  (leBytes128 p16 ++ (leBytes128 p17 ++ (leBytes128 p18 ++ (leBytes128 p19 ++
  (leBytes128 p20 ++ (leBytes128 p22 ++ (leBytes128 p23 ++ (leBytes128 p24 ++
  (leBytes128 p25 ++ (leBytes128 p26 ++ (leBytes128 p27 ++ (leBytes128 p28 ++
  (leBytes128 p29 ++ (leBytes128 p30 ++ (leBytes128 p31 ++ (leBytes128 p32 ++
  (leBytes128 p33 ++ (leBytes64 w416 ++ (leBytes64 w400 ++ (leBytes64 p34 ++
  (leBytes64 p35 ++ (b880 ++ (leBytes64 p1 ++ (b496 ++ (b448 ++ leBytes64 w480))))))))))))))))))))))))))))))))))))))))

theorem epilogueStateBytes_length
    {p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 : BitVec 64}
    {p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128}
    {p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128}
    {w400 w408 w416 w424 w480 : BitVec 64}
    {b448 b496 b880 : List (BitVec 8)}
    (h448 : b448.length = 32) (h496 : b496.length = 376) (h880 : b880.length = 16) :
    (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
      p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b448 b496 b880).length = 928 := by
  simp [epilogueStateBytes, h448, h496, h880]

set_option maxRecDepth 2000 in
/-- Merge all 44 spatial cells of `EpilogueOut` into two contiguous slices:
`ptsTo outPtr .full (epilogueStateBytes ...)` (`928` B) and
`ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432))` (`32` B). -/
theorem epilogueOut_to_raw
    (outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8))
    (h432 : b432.length = 16) (h448 : b448.length = 32)
    (h496 : b496.length = 376) (h880 : b880.length = 16) :
    EpilogueOut outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
      p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b432 b448 b496 b880 =
      (ptsTo outPtr .full (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
          p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
          p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
          w400 w408 w416 w424 w480 b448 b496 b880) ∗
        ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432))) := by
  unfold EpilogueOut epilogueStateBytes
  have hopt :
      (ptsToU64 (outPtr + 0x3a0#64) .full p36 ∗ ptsToU64 (outPtr + 0x3a8#64) .full p35 ∗
        ptsTo (outPtr + 0x3b0#64) .full b432) =
        ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432)) := by
    rw [ptsTo_join_u64 outPtr p35 (by decide) (by omega),
        ptsTo_join_u64 outPtr p36 (by decide) (by simp [h432])]
  rw [hopt]; congr 1
  have hlast : ptsToU64 (outPtr + 0x398#64) .full w480 =
      ptsTo (outPtr + 0x398#64) .full (leBytes64 w480) := rfl
  rw [hlast,
      ptsTo_join_off outPtr (o1 := 0x378#64) (o2 := 0x398#64) (bs1 := b448) (bs2 := leBytes64 w480)
        (by rw [h448]; decide) (by simp [h448]),
      ptsTo_join_off outPtr (o1 := 0x200#64) (o2 := 0x378#64) (bs1 := b496)
        (by rw [h496]; decide) (by simp [h496, h448]),
      ptsTo_join_u64 outPtr p1 (by decide) (by simp [h496, h448]),
      ptsTo_join_off outPtr (o1 := 0x1e8#64) (o2 := 0x1f8#64) (bs1 := b880)
        (by rw [h880]; decide) (by simp [h880, h496, h448])]
  repeat first
    | rw [ptsTo_join_u64 outPtr _ (by decide) (by simp [h880, h496, h448])]
    | rw [ptsTo_join_u128 outPtr _ (by decide) (by simp [h880, h496, h448])]
  change (ptsTo outPtr .full (leBytes64 p3) ∗ ptsTo (outPtr + 8#64) .full _) = _
  have hlen8 : BitVec.ofNat 64 (leBytes64 p3).length = 8#64 := by simp
  rw [← hlen8, ← ptsTo_append (by simp [h880, h496, h448])]

theorem relocatable_unchunkedCt2SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent (spqrAuthApi F)) :
    Relocatable 0x38 (fun p =>
      LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt2SentOwn block p .full u) :=
  (relocatable_authenticatorOwn block u.auth).seq (RelocOwn.relocatable_ptsToU64 u.epoch)
    |>.bound_left

theorem relocatable_chunkedCt2SampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1c8 (fun p => ChunkedCt2SampledOwn block p .full s) :=
  (relocatable_polyEncoderOwn block s.sending_ct2).seq (relocatable_unchunkedCt2SentOwn block s.uc)
    |>.bound_left

/-- Open any `Relocatable sz P` predicate inside an `IRReaches` precondition into its flat
`ptsTo ptr .full bs` (`bs.length = sz`) + pointer-independent heap ownership `H`. -/
theorem ir_reloc_open {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : Nat} {args : List Val}
    {sz : Nat} {P : BitVec 64 → SepProp} {ptr : BitVec 64} {rest : SepProp}
    (hrel : Relocatable sz P) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      IRReaches fn callees ab post bid args (ptsTo ptr .full bs ∗ H ∗ rest) (tailPost := tailPost)) :
    IRReaches fn callees ab post bid args (P ptr ∗ rest) (tailPost := tailPost) := by
  refine IRReaches.conseq (sepConj_mono_left rest (hrel ptr hbnd)) ?_
  simp only [AtomSep.sepExists_sepConj_left]
  refine IRReaches.exists_left fun bs => IRReaches.exists_left fun H => ?_
  refine IRReaches.conseq (by sep_perm : _ ⊢ ⌜bs.length = sz ∧ ∀ dst, dst.toNat + sz ≤ 2 ^ 64 →
    (ptsTo dst .full bs ∗ H) ⊢ P dst⌝ ∗ (ptsTo ptr .full bs ∗ H ∗ rest)) ?_
  refine IRReaches.pure_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
