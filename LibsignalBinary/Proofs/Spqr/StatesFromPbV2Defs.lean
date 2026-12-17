/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import ProofLib.IPM.Engine
public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbOk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbPack -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrStatesFromPbDecomp -- proof-setup: allow-public-import
public import ProofLib.IPM
public import ProofLib.VDec.IR.BV
import ProofLib.VDec.IR.SimdLib
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil

/-!
# SPQR v1.6.0 `States::from_pb` ProofLib V2 Bridge, Auto-Stepper, & Shared Epilogues (`StatesFromPbV2Defs`)

Live-veneer `VDec.V2` soundness bridge, O(1) `CallSpec`/`FnSpecAt` callee adapters for all 14
callees, O(1) `v2_auto_steps` engine, stack-alloca & `V2SretWritten` layout helpers, and shared
epilogue/arm combinators for `spqrStatesFromPbIR`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk AbiFlavor SepProp SepPersistent Dfrac Entails MachineRegs SimdRegs
  CalleeSavedPreserved CalleeSavedPreservedFor
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj sepConj_left_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  pers_eq_self pers_dup_box affine_elim
  bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (
  AtomId LinkPlacement CodeAtomLoaded RODataAtomLoaded relocSiteAt_some
  roDataAtomLoaded_extract_slice
)
open AtomSep.ABI.V2 (
  AbiVal RegLoc CallSig CallSpec FnSpecAt
  fnSpecAt_of_abiCallOk fnSpecAt_of_abiCallOk_conseq abiCallOk_of_fnSpecAt abiCallOk_self_fnSpecAt
)
open VDec.IR (Val IRFn IRCallSpec AllocaBaseBoundsOk IRReaches allocasUninit)
open VDec.Lift (
  FnMachCFG FnHints FrameLayout FnAbiBridgeSp CalleeAbiEnvTailSpOn CalleeAddrOk
  GotSlotsOk allocaBaseOf allocaBaseOf_nonNull
  checkFnDecompiled_withMaxCalleeStack liftFnAtom_sound_tail_gotAt_sp_on
  valsMatchEntryLocs valsMatchRetLocs valsMatchCallArgsAll readCallRetValsAll
  effectiveCallTarget resolveTarget_eq_targetBase_effectiveCallTarget
  symSimdSigOf
)
open VDec.V2 (
  CallCfg FnV2Ok wpBlock wpBlock_sound v2CalleeEnv v2CalleeEnv_calleeAddrOk v2IrSpec
  abiValsOfVals symAddrOfSigs symSigOfSigs
  allSigsStrong allSigsStrong_ok checkFnDecompiledGotAt_of_checkFnDecompiled
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym rdlAllocSpec rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error Poly PolyEncoder PolyDecoder PolynomialError
  ProtoAuthenticator ProtoPolynomialEncoder ProtoPolynomialDecoder
  PolynomialEncoder pbToProtoPolyEncoder PolynomialDecoder pbToProtoPolyDecoder
  V1State States spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSent EkSentCt1Received)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Generated.Spqr (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentEBIAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek6EkSentEBIAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtomId
  rNvMs0_NtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct9serializeNtB7_7Ct1Sent7from_pbAtomId
  rNvMs1_NtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek9serializeNtB7_17EkSentCt1Received7from_pbAtomId
  rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7from_pbAtomId
  rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7from_pbAtomId
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtomId
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn PolySliceOwn PolyEncoderOwn ProtoPolyEncoderOwn
  ProtoPolyDecoderOwn SpqrErrorOwn SpqrErrorBytesMatch AuthenticatorOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word V1StatePBOwn OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn UnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedCt1SentEkReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  statesFromPbSpec StatesResultOwn
  UnchunkedCt1SentOwn UnchunkedEkSentOwn
  Ct1SentResultOwn EkSentCt1ReceivedResultOwn
  PolyEncoderFromPbOutOwn PolyDecoderFromPbOutOwn
  dropGlueSpec polyEncoderFromPbCallSpec polyDecoderFromPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom statesFromPbJtAtom statesFromPbCallOffsets
  ct1SentFromPbAtom ekSentCt1RecvFromPbAtom
  polyEncoderFromPbAtom polyDecoderFromPbAtom
  dropGluePoly16Atom dropGluePolyEncoderAtom dropGlueProtoPolyEncoderAtom
  dropGlueCt1SentAtom dropGlueEkSentAtom dropGluePbCt1SentEkRecvAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx SpqrStatesFromPbDeps
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost OptAuthMaxOk V1StateAuthMaxOk
  req_le_max_of_phys_avail
  dealloc_no_refund_ok freeBlockNoRefundSpec add_ofNat_bound ofNat64_ne_nicheMinus1
  leBytes64_length ptsTo_leBytes64_pair
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  optInlineAuthPhys optCallAuthPhys
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed statesFromPbStackNeed
  SpqrErrWitness spqrErrWitness_stateDecode pack_spqrErr_3u64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (
  ekSentCt1RecvFromPbSpec ekSentCt1RecvFromPbPhysNeed ekSentCt1RecvFromPbSlotsNeed
  ekSentCt1RecvFromPbStackNeed ek_sent_ct1_received_from_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt (
  ct1SentFromPbSpec ct1SentFromPbPhysNeed ct1SentFromPbSlotsNeed ct1SentFromPbStackNeed
  ct1_sent_from_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  readSlice_adj_append leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
  truncate8_word32_exact4
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_polyEncoder_at_008 pack_polyEncoderTag64_at_000
  sretBytes010_190 sretBytes040_190 sretBytes048_190 sretBytes060_190 sretBytes090_190
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  polyEncTag64 polyEncTag32 NestedVecHeap ProtoPolyEncHeap ProtoPolyDecHeap PolyEncCoreHeap PolyDecCoreHeap
  repack_polyEncoderOwn unpack_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (
  IteBuf VecProps merge_pts_off OptEncHeap repack_optPolyEnc_some pack_x28_bytes7_slices
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine (
  OptDecHeap repack_optPolyDec_some
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbMachCFG spqrStatesFromPbHints spqrStatesFromPbIR spqrStatesFromPb_decompiled
  spqrStatesFromPb_all64
  spqrStatesFromPb_shard0_irs spqrStatesFromPb_shard1_irs spqrStatesFromPb_shard2_irs
  spqrStatesFromPb_shard3_irs spqrStatesFromPb_shard4_irs spqrStatesFromPb_shard5_irs
  spqrStatesFromPb_shard6_irs spqrStatesFromPb_shard7_irs
  spqrStatesFromPb_ir_301
  spqrStatesFromPb_ir_429 spqrStatesFromPb_ir_430 spqrStatesFromPb_ir_431 spqrStatesFromPb_ir_432
  spqrStatesFromPb_ir_442 spqrStatesFromPb_ir_443 spqrStatesFromPb_ir_444 spqrStatesFromPb_ir_375
)

/-! ## 1. Static `decide +kernel` Side-Condition Certificates for `spqrStatesFromPb` -/

private theorem spqrStatesFromPb_liveCallOffsets_sub :
    spqrStatesFromPbMachCFG.liveCallOffsets.all (fun off => statesFromPbCallOffsets.contains off) = true := by
  decide +kernel

private theorem spqrStatesFromPb_gotTargets_nil : spqrStatesFromPbMachCFG.gotTargets = [] := by decide +kernel
private theorem spqrStatesFromPb_entryOff_zero : spqrStatesFromPbMachCFG.entryOff = 0 := by decide +kernel
private theorem spqrStatesFromPb_allSigsStrong : allSigsStrong spqrStatesFromPbMachCFG.symSigs = true := by decide +kernel
private theorem spqrStatesFromPb_sretSyms_nil : spqrStatesFromPbMachCFG.sretSyms = [] := by decide +kernel
private theorem spqrStatesFromPb_symSimdSigs_nil : spqrStatesFromPbMachCFG.symSimdSigs = [] := by decide +kernel
private theorem spqrStatesFromPb_symSigs_le3 :
    spqrStatesFromPbMachCFG.symSigs.all (fun p => decide (p.2.1 ≤ 3) && decide (p.2.2 ≤ 1)) = true := by decide +kernel
private theorem spqrStatesFromPb_no_self :
    spqrStatesFromPbMachCFG.symSigs.all (fun p => p.1 != .atom statesFromPbAtom.id 0) = true := by decide +kernel

private theorem spqrStatesFromPb_allAllocasNonNull (mcs : Nat) :
    ({ spqrStatesFromPbHints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
  FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)

theorem spqrStatesFromPb_live_veneer {pl : LinkPlacement}
    (hpl : SpqrStatesFromPbPlacement pl) :
    ∀ off ∈ spqrStatesFromPbMachCFG.liveCallOffsets,
      pl.veneerAt statesFromPbAtom.id off = none := fun off hoff =>
  hpl.ven_states_from_pb off (List.contains_iff_mem.mp (List.all_eq_true.mp spqrStatesFromPb_liveCallOffsets_sub off hoff))

/-! ## 2. Live-Veneer `VDec.V2` Soundness Bridge for `States::from_pb` -/

/-- Canonical `CallCfg` for `States::from_pb` with callee stack headroom `statesSubStackNeed deps`. -/
abbrev statesFromPbV2Cfg {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : CallCfg :=
  CallCfg.ofFn pl spqrStatesFromPbMachCFG spqrStatesFromPbHints (statesSubStackNeed deps) .sysv

/-- Exact return postcondition for `wpBlock` on `spqrStatesFromPbIR`. -/
@[expose] def statesFromPbV2Post {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat) : List Val → SepProp :=
  fun _ =>
    (∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - statesFromPbPhysNeed deps pb ≤ physAfter ∧
        slotsAvail - statesFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0xe0 ∗ m.Heap physAfter slotsAfter) ∗
    ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8

/-- Tail-call postcondition parameter for `wpBlock` (unused; `States::from_pb` has no tail calls). -/
@[expose] def statesFromPbV2TailPost {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (physAvail slotsAvail : Nat) : List Val → SepProp :=
  fun _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - statesFromPbPhysNeed deps pb ≤ physAfter ∧
        slotsAvail - statesFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0xe0 ∗ m.Heap physAfter slotsAfter

private theorem fitsCall_gpr_unpack {sig : CallSig} {argCount retCount maxStack : Nat}
    (h : sig.fitsCall false argCount retCount maxStack .sysv 0 0 = true) :
    argCount ≤ 8 ∧ retCount ≤ 2 ∧
    sig.argLocs = RegLoc.gprs argCount ∧ sig.retLocs = RegLoc.gprs retCount ∧
    sig.stackNeed ≤ maxStack ∧ sig.flavor = .sysv := by
  unfold CallSig.fitsCall at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, _⟩, h5⟩, h6⟩, h7⟩, h8⟩
  have hsim0 : RegLoc.simds 0 = [] := rfl
  rw [hsim0, List.append_nil] at h5 h6
  have hflav : sig.flavor = .sysv := by
    cases hf : sig.flavor
    · rfl
    · rw [hf] at h8; cases h8
  exact ⟨h1, h3, h5, h6, h7, hflav⟩

private theorem valsMatchCallArgs_le3_eq {rb : MachineRegs} {argCount : Nat} {vs : List Val}
    (hle : argCount ≤ 3) (h : valsMatchCallArgsAll false rb argCount 0 vs) :
    abiValsOfVals vs = (RegLoc.gprs argCount).map (RegLoc.read rb) := by
  match argCount, hle with
  | 0, _ => rcases vs with _ | _ <;> [rfl; cases h]
  | 1, _ =>
    rcases vs with _ | ⟨v0, _ | _⟩
    · cases h
    · cases v0 <;> simp [valsMatchCallArgsAll, VDec.Lift.valsMatchCallArgsBy, VDec.Lift.valsMatchCallArgs] at h
      subst h; rfl
    · cases v0 <;> simp [valsMatchCallArgsAll, VDec.Lift.valsMatchCallArgsBy, VDec.Lift.valsMatchCallArgs] at h
  | 2, _ =>
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases h
    · cases v0 <;> simp [valsMatchCallArgsAll, VDec.Lift.valsMatchCallArgsBy, VDec.Lift.valsMatchCallArgs] at h
    · cases v0 <;> cases v1 <;> simp [valsMatchCallArgsAll, VDec.Lift.valsMatchCallArgsBy, VDec.Lift.valsMatchCallArgs] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · cases v0 <;> cases v1 <;> simp [valsMatchCallArgsAll, VDec.Lift.valsMatchCallArgsBy, VDec.Lift.valsMatchCallArgs] at h
  | 3, _ =>
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
    · cases h
    · cases v0 <;> simp [valsMatchCallArgsAll, VDec.Lift.valsMatchCallArgsBy, VDec.Lift.valsMatchCallArgs] at h
    · cases v0 <;> cases v1 <;> simp [valsMatchCallArgsAll, VDec.Lift.valsMatchCallArgsBy, VDec.Lift.valsMatchCallArgs] at h
    · cases v0 <;> cases v1 <;> cases v2 <;> simp [valsMatchCallArgsAll, VDec.Lift.valsMatchCallArgsBy, VDec.Lift.valsMatchCallArgs] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · cases v0 <;> cases v1 <;> cases v2 <;> simp [valsMatchCallArgsAll, VDec.Lift.valsMatchCallArgsBy, VDec.Lift.valsMatchCallArgs] at h

private theorem readCallRetVals_le2_eq {rb' : MachineRegs} {retCount : Nat} (hle : retCount ≤ 2) :
    abiValsOfVals (readCallRetValsAll rb' retCount 0) = (RegLoc.gprs retCount).map (RegLoc.read rb') := by
  match retCount, hle with | 0, _ | 1, _ | 2, _ => rfl

private theorem v2CalleeEnv_liveVen_statesFromPb {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    (hpl : SpqrStatesFromPbPlacement pl) :
    ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit statesFromPbAtom pl ctx mcs
        (spqrStatesFromPbHints.layout.frameSize + mcs)
        (sp0 - BitVec.ofNat 64 spqrStatesFromPbHints.layout.frameSize) sp0
        spqrStatesFromPbMachCFG.symSigs
        (v2CalleeEnv onExit (CallCfg.ofFn pl spqrStatesFromPbMachCFG spqrStatesFromPbHints mcs .sysv))
        (· ∈ spqrStatesFromPbMachCFG.liveCallOffsets)
        spqrStatesFromPbMachCFG.sretSyms .sysv spqrStatesFromPbMachCFG.symSimdSigs := by
  intro sp0
  let m := spqrStatesFromPbMachCFG
  let hints := spqrStatesFromPbHints
  let cfg := CallCfg.ofFn pl m hints mcs .sysv
  have hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false :=
    allSigsStrong_ok spqrStatesFromPb_allSigsStrong
  have hvenLive := spqrStatesFromPb_live_veneer hpl
  refine {
    call26_ok := ?_, jump26_ok := ?_
    symAddr_ok := fun _ _ _ _ hsig => by simp [v2CalleeEnv, CallCfg.ofFn, symAddrOfSigs, hsig]
    selfCall_ok := fun _ _ _ _ _ _ hsig _ _ _ _ _ _ => by
      have hne := List.all_eq_true.mp spqrStatesFromPb_no_self _ (List.mem_of_getElem? hsig); simp at hne
    selfTailCall_ok := fun _ _ _ _ _ _ hsig _ _ _ => by
      have hne := List.all_eq_true.mp spqrStatesFromPb_no_self _ (List.mem_of_getElem? hsig); simp at hne
  }
  all_goals (
    intro off symId sigTarget target addend argCount retCount irSpec hLive hhas hsig heff hva hr _ _
    rcases hr with ⟨r, _, _, hradd, hrtgt⟩
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : cfg.symSig? symId = some (argCount, retCount) := by
      dsimp only [cfg, CallCfg.ofFn, symSigOfSigs]; rw [hsig]
    rw [hcfgSome] at hcfgSig; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    have hmemSig := List.mem_of_getElem? hsig
    have hle3 : argCount ≤ 3 ∧ retCount ≤ 1 := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp spqrStatesFromPb_symSigs_le3 _ hmemSig
    have hsretF : spqrStatesFromPbMachCFG.sretSyms.contains symId = false := by simp [spqrStatesFromPb_sretSyms_nil]
    have hsimd0 : symSimdSigOf spqrStatesFromPbMachCFG.symSimdSigs symId = (0, 0) := by simp [spqrStatesFromPb_symSimdSigs_nil]
    dsimp only [cfg, CallCfg.ofFn] at hfits; rw [hsretF, hsimd0] at hfits
    obtain ⟨_, hleR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_gpr_unpack hfits
    have htgtAddr : cfg.symAddr symId = pl.resolveTarget r.target r.addend := by
      dsimp only [cfg, CallCfg.ofFn, symAddrOfSigs]; rw [hsig]; dsimp only
      rw [← heff, hrtgt, hradd, ← resolveTarget_eq_targetBase_effectiveCallTarget pl hva]
    refine ⟨by cases target with | atom _ _ => rfl | sym _ _ => simp only [effectiveCallTarget] at heff; rw [heff]; exact hweak _ hmemSig, ?_⟩
    refine ⟨{ stackNeed := spec.sig.stackNeed
              pre := fun rb => FnSpecAt onExit (cfg.symAddr symId) spec ∗ spec.pre (spec.sig.readArgs rb)
              post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
      ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩,
      by simpa [cfg, CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hstack, ?_, ?_, ?_⟩
    · have hct : pl.callTargetAddend statesFromPbAtom.id off target addend = cfg.symAddr symId := by
        unfold LinkPlacement.callTargetAddend; rw [hvenLive off hLive, ← hrtgt, ← hradd, htgtAddr]; rfl
      rw [hct]; have hok := abiCallOk_self_fnSpecAt onExit (cfg.symAddr symId) ctx spec; rw [hflav] at hok; exact hok
    · intro rb argVals _ hvm
      rw [hirEq, v2IrSpec]; dsimp only; rw [hsimd0] at hvm; dsimp only at hvm
      simp only [CallSig.readArgs, hargLocs, valsMatchCallArgs_le3_eq hle3.1 hvm]; exact Entails.rfl
    · intro rb rb' argVals _ hvm _
      rw [hirEq, v2IrSpec]; dsimp only; rw [hsimd0] at hvm ⊢; dsimp only at hvm ⊢
      simp only [CallSig.readArgs, CallSig.readRets, hargLocs, hretLocs,
        valsMatchCallArgs_le3_eq hle3.1 hvm, readCallRetVals_le2_eq (rb' := rb') hleR]; exact Entails.rfl)

private def spqrStatesFromPbEntryBin : VDec.Lift.FnBlockInHint :=
  { spOff := 0,
    symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
      (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
      (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
      (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
      (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
      (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)],
    ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64),
      (.gpr 3#5, .i64), (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64),
      (.vreg 0#5, .v128), (.vreg 1#5, .v128), (.vreg 2#5, .v128),
      (.vreg 3#5, .v128), (.vreg 4#5, .v128)],
    hasFlags := false }

private theorem spqrStatesFromPb_entryBin_eq :
    spqrStatesFromPbHints.blockIns[0]? = some spqrStatesFromPbEntryBin := by decide +kernel

/-- End-to-end live-veneer `VDec.V2` soundness theorem for `States::from_pb`. -/
theorem spqrStatesFromPb_v2_sound {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hwp : ∀ (allocaBase : Nat → BitVec 64)
        (a1 a2 a3 a4 a5 a6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128),
        AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase →
        pbPtr.toNat + 0xe0 ≤ 2 ^ 64 → pbPtr.toNat % 8 = 0 →
        sretPtr.toNat + 0x3a0 ≤ 2 ^ 64 → sretPtr.toNat % 8 = 0 →
        statesFromPbPhysNeed deps pb ≤ physAvail →
        statesFromPbSlotsNeed deps pb ≤ slotsAvail →
        (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ V1StatePBOwn m.Block pbPtr .full pb ∗
          m.Heap physAvail slotsAvail ∗
          ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
          wpBlock onExit (statesFromPbV2Cfg deps) spqrStatesFromPbIR allocaBase
            (statesFromPbV2Post m deps allocaBase pbPtr sretPtr pb physAvail slotsAvail)
            0
            [.i64 sretPtr, .i64 pbPtr, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6,
             .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4]
            (statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb)
        (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  let mcs := statesSubStackNeed deps
  let hints' : FnHints :=
    { spqrStatesFromPbHints with layout := { spqrStatesFromPbHints.layout with maxCalleeStack := mcs } }
  let cfg := statesFromPbV2Cfg deps
  let callees := v2CalleeEnv onExit cfg
  let retPost : SepProp := statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail []
  let argsProp : List Val → Prop := fun args =>
    args.length = 13 ∧ args[0]? = some (.i64 sretPtr) ∧ args[1]? = some (.i64 pbPtr) ∧
      (∃ a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4,
        args = [.i64 sretPtr, .i64 pbPtr, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6,
                .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4]) ∧
      pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ pbPtr.toNat % 8 = 0 ∧
      sretPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
      statesFromPbPhysNeed deps pb ≤ physAvail ∧ statesFromPbSlotsNeed deps pb ≤ slotsAvail
  let irSpec : BitVec 64 → IRCallSpec := fun _ =>
    { pre := fun args => ctx ∗ ⌜argsProp args⌝ ∗
        ptsToUninit sretPtr 0x3a0 ∗ V1StatePBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail
      post := fun _ rv => if cfg.validRets rv then retPost else ∃ₛ R : SepProp, R }
  let bridgeAbi : AbiSpec :=
    { stackNeed := statesFromPbStackNeed deps
      pre := fun rb => ctx ∗ (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesFromPbStackNeed deps)).pre rb
      post := fun _ _ => retPost }
  have hdec' := checkFnDecompiledGotAt_of_checkFnDecompiled
    (checkFnDecompiled_withMaxCalleeStack mcs spqrStatesFromPb_decompiled) spqrStatesFromPb_entryOff_zero
  have hgotOk : GotSlotsOk spqrStatesFromPbMachCFG pl ctx := fun _ ht => by
    rw [spqrStatesFromPb_gotTargets_nil] at ht; cases ht
  have hbridge : FnAbiBridgeSp hints' spqrStatesFromPbEntryBin irSpec bridgeAbi .sysv := by
    refine { stackEq := rfl, pre_ok := ?_, post_ok := ?_ }
    · intro rb0
      let args : List Val :=
        [.i64 rb0.x8, .i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .i64 rb0.x3, .i64 rb0.x4, .i64 rb0.x5, .i64 rb0.x6,
         .v128 rb0.simd.v0, .v128 rb0.simd.v1, .v128 rb0.simd.v2, .v128 rb0.simd.v3, .v128 rb0.simd.v4]
      refine Entails.trans ?_ (sepExists_intro (fun a => ⌜valsMatchEntryLocs rb0 spqrStatesFromPbEntryBin.ssaLocs a⌝ ∗ (irSpec rb0.sp).pre a) args)
      refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
      dsimp only [bridgeAbi, statesFromPbSpec, irSpec, args]
      exact sepConj_mono_right ctx (pure_sepConj_elim_left fun ⟨hx0, hx8, h1, h2, h3, h4, h5, h6⟩ =>
        pure_sepConj_intro_left
          ⟨rfl, by simp [hx8], by simp [hx0],
            ⟨rb0.x1, rb0.x2, rb0.x3, rb0.x4, rb0.x5, rb0.x6,
             rb0.simd.v0, rb0.simd.v1, rb0.simd.v2, rb0.simd.v3, rb0.simd.v4, by rw [hx8, hx0]⟩,
            h1, h2, h3, h4, h5, h6⟩ Entails.rfl)
    · intro _ _ _ rv _ _ hret
      cases rv with
      | nil =>
        have hv : cfg.validRets [] = true := rfl
        simp only [irSpec, bridgeAbi, hv, ↓reduceIte]; exact Entails.rfl
      | cons _ _ => cases hret
  have hinv : ∀ (sp0 : BitVec 64), hints'.layout.checkValid = true →
      hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat → sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints'.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      AllocaBaseBoundsOk spqrStatesFromPbIR.allocas (allocaBaseOf hints'.layout sp0) :=
    fun sp0 hv hc _ hva i sz hi =>
      ⟨(allocaBaseOf_nonNull hv (spqrStatesFromPb_allAllocasNonNull mcs) hc hi).2, hva i sz hi⟩
  have hirOk : ∀ sp0 : BitVec 64,
      VDec.IR.IRFnOkWith (AllocaBaseBoundsOk spqrStatesFromPbIR.allocas) spqrStatesFromPbIR callees (irSpec sp0) := by
    intro sp0 allocaBase args hab
    dsimp only [irSpec, VDec.IR.IRReaches]
    refine IRReaches.conseq
      (show (ctx ∗ (⌜argsProp args⌝ ∗ ptsToUninit sretPtr 0x3a0 ∗ V1StatePBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail)) ∗
          allocasUninit allocaBase spqrStatesFromPbIR.allocas 0 ⊢
        ⌜argsProp args⌝ ∗ (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ V1StatePBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail ∗
          ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) by
        dsimp only [spqrStatesFromPbIR, allocasUninit]; simp only [Nat.zero_add, sepConj_emp]; sep_perm)
      (IRReaches.pure_left fun ⟨_, _, _, ⟨a1, a2, a3, a4, a5, a6, v0, v1, v2, v3, v4, hargs⟩, h1, h2, h3, h4, h5, h6⟩ => ?_)
    subst hargs
    refine IRReaches.mono_posts (fun rv => ?_) (fun _ => Entails.rfl)
      (wpBlock_sound (hwp allocaBase a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4 hab h1 h2 h3 h4 h5 h6))
    dsimp only [statesFromPbV2Post, statesFromPbV2TailPost, spqrStatesFromPbIR, allocasUninit, retPost, irSpec]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, sepConj_emp]
    cases cfg.validRets rv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
    · simp only [↓reduceIte]; sep_perm
  have habi := liftFnAtom_sound_tail_gotAt_sp_on (fun _ => AllocaBaseBoundsOk spqrStatesFromPbIR.allocas)
    statesFromPbAtom spqrStatesFromPbMachCFG hints' spqrStatesFromPbIR (fun _ => callees) irSpec bridgeAbi
    spqrStatesFromPbEntryBin hcode hgotOk hdec' spqrStatesFromPb_all64 spqrStatesFromPb_entryBin_eq
    (v2CalleeEnv_liveVen_statesFromPb (onExit := onExit) (ctx := ctx) (mcs := mcs) hpl)
    hbridge hinv hirOk (fun _ => v2CalleeEnv_calleeAddrOk)
  rw [show pl.atomAddr statesFromPbAtom.id + BitVec.ofNat 64 spqrStatesFromPbMachCFG.entryOff =
      pl.atomAddr statesFromPbAtom.id by rw [spqrStatesFromPb_entryOff_zero]; simp] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  iStart as [#hctx [hr [hs hpre]]]; dsimp only [bridgeAbi]; iFrame!

/-! ## 3. O(1) V2 `CallSpec`s & `FnSpecAt` Adapters for All 14 Callees -/

/-- SymId 0: `__rust_alloc(size, align) -> ptr`. -/
@[expose] def allocV2Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail sn : Nat) : CallSpec :=
  .fn2 (stackNeed := sn)
    (pre := fun x0 x1 =>
      let req := x0.toNat; let align := x1.toNat
      ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
        mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
      m.Heap physAvail slotsAvail)
    (post := fun x0 _ ret =>
      let req := x0.toNat
      ⌜ret ≠ 0#64 ∧ ret.toNat % 16 = 0 ∧ ret.toNat + req ≤ USER_VA_LIMIT ∧ ret.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ret req ∗ m.Block ret req ∗
      m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req))

/-- SymId 1: `__rust_dealloc(ptr, size, align)` (no-refund form). -/
@[expose] def deallocV2Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail sn : Nat) : CallSpec :=
  .fn3_void (stackNeed := sn)
    (pre := fun x0 _ _ =>
      ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap physAvail slotsAvail)
    (post := fun _ _ _ => m.Heap physAvail slotsAvail)

/-- SymId 2: `__rust_no_alloc_shim_is_unstable_v2()`. -/
@[expose] def shimV2Spec : CallSpec :=
  .fn0_void (stackNeed := 0) (pre := emp) (post := emp)

/-- Generic `drop_glue(ptr)` V2 `CallSpec` (SymIds 3..8). -/
@[expose] def dropGlueV2Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (sz : Nat) (own : SepProp)
    (physAvail slotsAvail sn : Nat) : CallSpec :=
  .fn1_void (stackNeed := sn)
    (pre := fun x0 => ⌜x0 = ptr ∧ ptr.toNat + sz ≤ 2 ^ 64⌝ ∗ own ∗ m.Heap physAvail slotsAvail)
    (post := fun _ =>
      ∃ₛ physAfter : Nat, ⌜physAvail ≤ physAfter⌝ ∗ ptsToUninit ptr sz ∗ m.Heap physAfter slotsAvail)

/-- SymId 9: `unchunked::Ct1Sent::from_pb(outPtr, pbPtr)`. -/
@[expose] def ct1SentFromPbV2Spec {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail physNeed slotsNeed sn : Nat) : CallSpec :=
  .fn2_void (stackNeed := sn)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = pbPtr ∧ outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit outPtr 0x80 ∗ UnchunkedCt1SentPBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail)
    (post := fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0x80 ∗ m.Heap physAfter slotsAfter)

/-- SymId 10: `unchunked::EkSentCt1Received::from_pb(outPtr, pbPtr)`. -/
@[expose] def ekSentCt1RecvFromPbV2Spec {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64)
    (pb : V1State.Unchunked.EkSentCt1Received)
    (physAvail slotsAvail physNeed slotsNeed sn : Nat) : CallSpec :=
  .fn2_void (stackNeed := sn)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = pbPtr ∧ outPtr.toNat + 0x68 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x68 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit outPtr 0x68 ∗ UnchunkedEkSentCt1ReceivedPBOwn m.Block pbPtr .full pb ∗ m.Heap physAvail slotsAvail)
    (post := fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0x68 ∗ m.Heap physAfter slotsAfter)

/-- SymId 11: `PolyEncoder::from_pb(outPtr, pbPtr)`. -/
@[expose] def polyEncFromPbV2Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64) (epb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed sn : Nat) : CallSpec :=
  .fn2_void (stackNeed := sn)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = pbPtr ∧ PolyEncoder.fromPb epb = .ok res ∧
        outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit outPtr 0x190 ∗ ProtoPolyEncoderOwn m.Block pbPtr .full epb ∗ m.Heap physAvail slotsAvail)
    (post := fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        PolyEncoderFromPbOutOwn m.Block outPtr res ∗ ptsToUninit pbPtr 0x38 ∗ m.Heap physAfter slotsAfter)

/-- SymId 12: `PolyDecoder::from_pb(outPtr, pbPtr)`. -/
@[expose] def polyDecFromPbV2Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr pbPtr : BitVec 64) (dpb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail physNeed slotsNeed sn : Nat) : CallSpec :=
  .fn2_void (stackNeed := sn)
    (pre := fun x0 x1 =>
      ⌜x0 = outPtr ∧ x1 = pbPtr ∧ PolyDecoder.fromPb dpb = .ok res ∧
        outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
        physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit outPtr 0x190 ∗ ProtoPolyDecoderOwn m.Block pbPtr .full dpb ∗ m.Heap physAvail slotsAvail)
    (post := fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        PolyDecoderFromPbOutOwn m.Block outPtr res ∗ ptsToUninit pbPtr 0x28 ∗ m.Heap physAfter slotsAfter)

/-- SymId 13: `memcpy(dst, src, n) -> dst`. -/
@[expose] def memcpyV2Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : CallSpec :=
  .fn3 (stackNeed := 0)
    (pre := fun dst src n =>
      ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs)
    (post := fun dst src _ ret => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜ret = dst⌝)

private theorem fnSpecAt_atom0_of_abiCallOk_conseq {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    {abi : AbiSpec} {spec : CallSpec}
    (hstack : abi.stackNeed ≤ spec.sig.stackNeed)
    (hpre : ∀ rb, spec.pre (spec.sig.readArgs rb) ⊢ abi.pre rb)
    (hpost : ∀ rb rb', CalleeSavedPreservedFor spec.sig.flavor rb rb' →
      abi.post rb rb' ⊢ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))
    (hok : AbiCallOk onExit (pl.atomAddr id) ctx abi spec.sig.flavor) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr id + 0#64) spec := by
  rw [BitVec.add_zero]; exact fnSpecAt_of_abiCallOk_conseq hstack hpre hpost hok

section CalleeFnSpecs

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (deps : SpqrStatesFromPbDeps F onExit pl ctx m)

include deps

theorem allocV2_fnSpecAt (physAvail slotsAvail : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      (allocV2Spec m physAvail slotsAvail (statesSubStackNeed deps)) :=
  fnSpecAt_of_abiCallOk_conseq (by change deps.allocSN ≤ statesSubStackNeed deps; unfold statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (deps.alloc_ok physAvail slotsAvail)

theorem deallocV2_fnSpecAt (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
      (deallocV2Spec m ptr req physAvail slotsAvail (statesSubStackNeed deps)) :=
  fnSpecAt_of_abiCallOk_conseq (by change deps.deallocSN ≤ statesSubStackNeed deps; unfold statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (dealloc_no_refund_ok deps ptr req physAvail slotsAvail)

theorem shimV2_fnSpecAt :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") shimV2Spec :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) deps.shim_ok

theorem dropPoly16V2_fnSpecAt (ptr : BitVec 64) (polys : List Poly) (pa sa : Nat) (hlen : polys.length = 16) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueANtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4Polyj10_EBHAtomId + 0#64)
      (dropGlueV2Spec m ptr 0x180 (PolySliceOwn m.Block ptr .full polys) pa sa (statesSubStackNeed deps)) :=
  fnSpecAt_atom0_of_abiCallOk_conseq (by change deps.dropPoly16SN ≤ statesSubStackNeed deps; unfold statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (deps.drop_poly16_polys_ok ptr polys pa sa hlen)

theorem dropProtoPolyEncV2_fnSpecAt (ptr : BitVec 64) (epb : ProtoPolynomialEncoder) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet17PolynomialEncoderEBGAtomId + 0#64)
      (dropGlueV2Spec m ptr 0x38 (ProtoPolyEncoderOwn m.Block ptr .full epb) pa sa (statesSubStackNeed deps)) :=
  fnSpecAt_atom0_of_abiCallOk_conseq (by change deps.dropProtoEncSN ≤ statesSubStackNeed deps; unfold statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (deps.drop_proto_poly_enc_ok ptr epb pa sa)

theorem dropPolyEncV2_fnSpecAt (ptr : BitVec 64) (enc : PolyEncoder) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial11PolyEncoderEBGAtomId + 0#64)
      (dropGlueV2Spec m ptr 0x190 (PolyEncoderOwn m.Block ptr .full enc) pa sa (statesSubStackNeed deps)) :=
  fnSpecAt_atom0_of_abiCallOk_conseq (by change deps.dropPolyEncSN ≤ statesSubStackNeed deps; unfold statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (deps.drop_poly_enc_ok ptr enc pa sa)

theorem dropCt1SentV2_fnSpecAt (ptr : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct7Ct1SentEBIAtomId + 0#64)
      (dropGlueV2Spec m ptr 0x80 (UnchunkedCt1SentOwn m.Block ptr .full uc) pa sa (statesSubStackNeed deps)) :=
  fnSpecAt_atom0_of_abiCallOk_conseq (by change deps.dropCt1SentSN ≤ statesSubStackNeed deps; unfold statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (deps.drop_ct1_sent_ok ptr uc pa sa)

theorem dropEkSentV2_fnSpecAt (ptr : BitVec 64) (uc : EkSent (spqrAuthApi F)) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek6EkSentEBIAtomId + 0#64)
      (dropGlueV2Spec m ptr 0x50 (UnchunkedEkSentOwn m.Block ptr .full uc) pa sa (statesSubStackNeed deps)) :=
  fnSpecAt_atom0_of_abiCallOk_conseq (by change deps.dropEkSentSN ≤ statesSubStackNeed deps; unfold statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (deps.drop_ek_sent_ok ptr uc pa sa)

theorem dropPbCt1EkV2_fnSpecAt (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtNtNtCs9vWyNfiRYgx_4spqr5proto10pq_ratchet8v1_state9unchunked17Ct1SentEkReceivedEBKAtomId + 0#64)
      (dropGlueV2Spec m ptr 0x80 (UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u) pa sa (statesSubStackNeed deps)) :=
  fnSpecAt_atom0_of_abiCallOk_conseq (by change deps.dropPbCt1EkSN ≤ statesSubStackNeed deps; unfold statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (deps.drop_pb_ct1_ek_ok ptr u pa sa)

theorem ct1SentFromPbV2_fnSpecAt (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent) (pa sa : Nat)
    (hmax : StatesFromPbBase.OptAuthMaxOk pb.auth ∨ pa ≤ MAX_MALLOC_REQ) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvMs0_NtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ct9serializeNtB7_7Ct1Sent7from_pbAtomId + 0#64)
      (ct1SentFromPbV2Spec (F := F) m outPtr pbPtr pb pa sa
        (ct1SentFromPbPhysNeed deps pb) (ct1SentFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) :=
  fnSpecAt_atom0_of_abiCallOk_conseq
    (by change ct1SentFromPbStackNeed deps ≤ statesSubStackNeed deps; unfold ct1SentFromPbStackNeed statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (ct1_sent_from_pb_atom_ok m deps outPtr pbPtr pb pa sa
      (ct1SentFromPbPhysNeed deps pb) (ct1SentFromPbSlotsNeed deps pb)
      (ct1SentFromPbStackNeed deps) hpl hcode hmax (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))

theorem ekSentCt1RecvFromPbV2_fnSpecAt (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.EkSentCt1Received) (pa sa : Nat)
    (hmax : StatesFromPbBase.OptAuthMaxOk pb.auth ∨ pa ≤ MAX_MALLOC_REQ) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvMs1_NtNtNtNtCs9vWyNfiRYgx_4spqr2v19unchunked7send_ek9serializeNtB7_17EkSentCt1Received7from_pbAtomId + 0#64)
      (ekSentCt1RecvFromPbV2Spec (F := F) m outPtr pbPtr pb pa sa
        (ekSentCt1RecvFromPbPhysNeed deps pb) (ekSentCt1RecvFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) :=
  fnSpecAt_atom0_of_abiCallOk_conseq
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (ek_sent_ct1_received_from_pb_atom_ok m deps outPtr pbPtr pb pa sa
      (ekSentCt1RecvFromPbPhysNeed deps pb) (ekSentCt1RecvFromPbSlotsNeed deps pb)
      (ekSentCt1RecvFromPbStackNeed deps) hpl hcode hmax (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))

theorem polyEncFromPbV2_fnSpecAt (outPtr pbPtr : BitVec 64) (epb : ProtoPolynomialEncoder)
    (res : Except PolynomialError PolyEncoder) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvMsk_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyEncoder7from_pbAtomId + 0#64)
      (polyEncFromPbV2Spec m outPtr pbPtr epb res pa sa
        (deps.encPhysNeed epb) (deps.encSlotsNeed epb) (statesSubStackNeed deps)) :=
  fnSpecAt_atom0_of_abiCallOk_conseq (by change deps.encStackNeed ≤ statesSubStackNeed deps; unfold statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (deps.poly_enc_from_pb_ok outPtr pbPtr epb res pa sa)

theorem polyDecFromPbV2_fnSpecAt (outPtr pbPtr : BitVec 64) (dpb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder) (pa sa : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvMsn_NtNtCs9vWyNfiRYgx_4spqr8encoding10polynomialNtB5_11PolyDecoder7from_pbAtomId + 0#64)
      (polyDecFromPbV2Spec m outPtr pbPtr dpb res pa sa
        (deps.decPhysNeed dpb) (deps.decSlotsNeed dpb) (statesSubStackNeed deps)) :=
  fnSpecAt_atom0_of_abiCallOk_conseq (by change deps.decStackNeed ≤ statesSubStackNeed deps; unfold statesSubStackNeed; omega)
    (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (deps.poly_dec_from_pb_ok outPtr pbPtr dpb res pa sa)

theorem memcpyV2_fnSpecAt (dq : Dfrac) (srcBs : List (BitVec 8)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (memcpyV2Spec dq srcBs) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (deps.memcpy_ok dq srcBs)

end CalleeFnSpecs

/-! ## 4. Uninit-List Helpers, `StatesV2Ctx`, High-Block Stepper, & Error Epilogue (`B444`, `B443`) -/

@[expose] def ptsToUninitList (base : BitVec 64) (off : Nat) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit (base + BitVec.ofNat 64 off) n
  | n :: ns => ptsToUninit (base + BitVec.ofNat 64 off) n ∗ ptsToUninitList base (off + n) ns

@[expose] def ptsToUninitList0 (base : BitVec 64) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit base n
  | n :: ns => ptsToUninit base n ∗ ptsToUninitList base n ns

theorem ptsToUninit_eq_list (base : BitVec 64) (off : Nat) (ns : List Nat) (h : ns.sum ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 off) ns.sum = ptsToUninitList base off ns := by
  induction ns generalizing off with
  | nil => simp [ptsToUninitList, ptsToUninit_zero]
  | cons n ns ih =>
    cases ns with
    | nil => simp [ptsToUninitList]
    | cons m ms =>
      have hsum : (n :: m :: ms).sum = n + (m :: ms).sum := rfl
      rw [hsum] at h ⊢; simp only [ptsToUninitList]
      rw [ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, ih (off + n) (by omega)]

theorem ptsToUninit_0_eq_list (base : BitVec 64) (ns : List Nat) (h : ns.sum ≤ 2 ^ 64) :
    ptsToUninit base ns.sum = ptsToUninitList0 base ns := by
  cases ns with
  | nil => simp [ptsToUninitList0, ptsToUninit_zero]
  | cons n ns =>
    cases ns with
    | nil => simp [ptsToUninitList0]
    | cons m ms =>
      have hsum : (n :: m :: ms).sum = n + (m :: ms).sum := rfl
      rw [hsum] at h ⊢; simp only [ptsToUninitList0]
      rw [ptsToUninit_add (by omega), ptsToUninit_eq_list base n (m :: ms) (by omega)]

macro "v2_unfold_list " h:ident : tactic =>
  `(tactic| dsimp only [ptsToUninitList0, ptsToUninitList, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceAdd] at $h:term)

abbrev SWP {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail : Nat) (bid : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (statesFromPbV2Cfg deps) spqrStatesFromPbIR allocaBase
    (statesFromPbV2Post m deps allocaBase pbPtr sretPtr pb physAvail slotsAvail)
    bid args (statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail)

abbrev BaseErr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (pbPtr sretPtr : BitVec 64) (pa sa : Nat) : SepProp :=
  ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa

abbrev U0 (a0 : BitVec 64) (o n : Nat) : SepProp := ptsToUninit (a0 + BitVec.ofNat 64 o) n
abbrev W0 (a0 : BitVec 64) (o : Nat) (w : BitVec 64) : SepProp := ptsTo (a0 + BitVec.ofNat 64 o) .full (leBytes64 w)
abbrev P0 (a0 : BitVec 64) (o : Nat) (bs : List (BitVec 8)) : SepProp := ptsTo (a0 + BitVec.ofNat 64 o) .full bs
abbrev Q0 (a0 : BitVec 64) (o : Nat) (v : BitVec 128) : SepProp := ptsTo (a0 + BitVec.ofNat 64 o) .full (leBytes128 v)

structure StatesV2Ctx {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl} where
  deps : SpqrStatesFromPbDeps F onExit pl ctx m
  allocaBase : Nat → BitVec 64
  pbPtr : BitVec 64
  sretPtr : BitVec 64
  pb : V1State
  physAvail : Nat
  slotsAvail : Nat
  hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase
  hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64

section CtxHelpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

abbrev StatesV2Ctx.a0 (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m)) : BitVec 64 := c.allocaBase 0
abbrev StatesV2Ctx.a1 (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m)) : BitVec 64 := c.allocaBase 1

theorem StatesV2Ctx.hab0 (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m)) :
    c.a0.toNat + 2312 ≤ 2 ^ 64 :=
  Nat.le_trans (c.hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)

abbrev StatesV2Ctx.wp (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))
    (bid : Nat) (args : List Val) : SepProp :=
  SWP c.deps c.allocaBase c.pbPtr c.sretPtr c.pb c.physAvail c.slotsAvail bid args

abbrev StatesV2Ctx.base (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))
    (pa sa : Nat) : SepProp :=
  BaseErr ctx m c.pbPtr c.sretPtr pa sa

abbrev StatesV2Ctx.errOk (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))
    (err : Error) (pa sa : Nat) : Prop :=
  States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) ∧
  c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa ∧
  c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa

end CtxHelpers

macro "v2_unfold" : tactic =>
  `(tactic| (try dsimp only [W0, U0, P0, Q0, StatesV2Ctx.base, BaseErr, StatesV2Ctx.a0, StatesV2Ctx.a1]))

macro "v2_frame!" : tactic =>
  `(tactic| ((try dsimp only [W0, U0, P0, Q0, StatesV2Ctx.base, BaseErr, StatesV2Ctx.a0, StatesV2Ctx.a1]); iFrame!))

theorem spqrStatesFromPb_blocks_shard7 (k : Nat) :
    spqrStatesFromPbIR.blocks[432 + k]? = spqrStatesFromPb_shard7_irs[k]? := by
  have hl : spqrStatesFromPb_shard0_irs.length = 68 ∧ spqrStatesFromPb_shard1_irs.length = 46 ∧
      spqrStatesFromPb_shard2_irs.length = 76 ∧ spqrStatesFromPb_shard3_irs.length = 93 ∧
      spqrStatesFromPb_shard4_irs.length = 62 ∧ spqrStatesFromPb_shard5_irs.length = 50 ∧
      spqrStatesFromPb_shard6_irs.length = 37 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [spqrStatesFromPbIR]
  change (((spqrStatesFromPb_shard0_irs ++ spqrStatesFromPb_shard1_irs) ++
      (spqrStatesFromPb_shard2_irs ++ spqrStatesFromPb_shard3_irs)) ++
      ((spqrStatesFromPb_shard4_irs ++ spqrStatesFromPb_shard5_irs) ++
      (spqrStatesFromPb_shard6_irs ++ spqrStatesFromPb_shard7_irs)))[432 + k]? =
      spqrStatesFromPb_shard7_irs[k]?
  rw [List.getElem?_append_right (by simp only [List.length_append, hl]; omega)]
  simp only [List.length_append, hl, show 432 + k - (68 + 46 + (76 + 93)) = 149 + k by omega]
  rw [List.getElem?_append_right (by simp only [List.length_append, hl]; omega)]
  simp only [List.length_append, hl, show 149 + k - (62 + 50) = 37 + k by omega]
  rw [List.getElem?_append_right (by simp only [hl]; omega)]
  simp only [hl, show 37 + k - 37 = k by omega]

theorem spqrStatesFromPb_blocks_ge432 {bid : Nat} (h : 432 ≤ bid) :
    spqrStatesFromPbIR.blocks[bid]? = spqrStatesFromPb_shard7_irs[bid - 432]? := by
  have hk := spqrStatesFromPb_blocks_shard7 (bid - 432)
  rwa [show 432 + (bid - 432) = bid by omega] at hk

macro "wp_block_hi" : tactic => `(tactic| (
  refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpBlockG_step (A := VDec.V2.arm64V2Arch)
      ((spqrStatesFromPb_blocks_ge432 (by decide)).trans rfl)) ?_
  dsimp only [List.reverse, List.reverseAux]))

theorem wp_ret_444 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (StatesResultOwn (F := F) m.Block sretPtr .full (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 444 [] := by
  iStart as [hres hpb hheap ha0 ha1]
  wp_ret_raw; dsimp only [statesFromPbV2Post]
  iSplitL [hres hpb hheap]
  · iExists pa; iExists sa; iSplit; · exact ⟨hpa, hsa⟩
    iFrame!
  · iFrame!

theorem wp_err_443 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (err : Error) (physAvail slotsAvail pa sa : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    (ptsToUninit sretPtr 8 ∗ SpqrErrorOwn (sretPtr + 8#64) .full err ∗
      ptsToUninit (sretPtr + 0x20#64) 0x380 ∗
      ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 443 [.i64 sretPtr, .i64 vecNoneNicheWord] := by
  iStart as [hs0 herrOwn hsTail hpb hheap ha0 ha1]
  iMaterialize hsTail as ⟨%tail, %htail, hsTail⟩
  wp_steps; dsimp only [spqrStatesFromPb_ir_443]; wp_jump
  iApply (wp_ret_444 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail pa sa hpa hsa)
  iFrame!; rw [herr]; dsimp only [StatesResultOwn]
  iExists tail; iSplit; · exact ⟨hsret, htail⟩
  iFrame!

/-! ## 5. Reusable V2 Slice-Load/Store Helpers & Fast O(1) Auto-Stepping Engine -/

theorem leBytes32_length (w : BitVec 32) : (leBytes32 w).length = 4 := rfl
theorem leBytes128_length (w : BitVec 128) : (leBytes128 w).length = 16 := by simp [leBytes128]

theorem writeSlice_length_eq {xs ys : List (BitVec 8)} {off : Nat}
    (h : off + ys.length ≤ xs.length) : (writeSlice xs off ys).length = xs.length := by
  simp only [writeSlice, List.length_append, List.length_take, List.length_drop]; omega

section SliceOps

variable {envCtx : ProcessOutcome → Prop} {cfg : VDec.V2.arm64V2Arch.CallCfg}
  {allocaBase : Nat → BitVec 64}

theorem wpOps_loadPairQ_slice {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} (base : BitVec 64) {dq : Dfrac} (bs : List (BitVec 8))
    (off : Nat) (hbnd : off + 32 ≤ bs.length) :
    (⌜(VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off⌝ ∗ ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase rest
          (.v128 (word128OfBytesLE (readSlice bs (off + 16) 16) 0) ::
           .v128 (word128OfBytesLE (readSlice bs off 16) 0) :: env) K)) ⊢
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase (.loadPairQ addrIdx :: rest) env K := by
  have h1 : (readSlice bs off 16).length = 16 := readSlice_length (by omega)
  have h2 : (readSlice bs (off + 16) 16).length = 16 := readSlice_length (by omega)
  have hsplit : ptsTo (base + BitVec.ofNat 64 off) dq (readSlice bs off 32) =
      (ptsTo (base + BitVec.ofNat 64 off) dq (readSlice bs off 16) ∗
       ptsTo ((base + BitVec.ofNat 64 off) + 16#64) dq (readSlice bs (off + 16) 16)) := by
    rw [← readSlice_adj_append bs off 16 16 hbnd, ptsTo_append (by simp [h1, h2]), h1]
  iStart as [%haddr [hbs hK]]
  iDestruct (AtomSep.IPM.ptsTo_slice_ro off 32 hbnd) with [hbs] as [h32p hback]
  iDestruct (Entails.of_eq hsplit) with [h32p] as [hp1 hp2]
  have hstep := VDec.V2.wpOpsG_loadPairQ (A := VDec.V2.arm64V2Arch) (envCtx := envCtx)
    (cfg := cfg) (allocaBase := allocaBase) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq) h1 h2
  rw [haddr] at hstep; iApply (hstep); iSplitL [hp1]; · iExact hp1
  iSplitL [hp2]; · iExact hp2
  iIntros [hp1 hp2]; iApply hK; iApply hback; iApply (Entails.of_eq hsplit.symm); iFrame!

theorem wpOps_storeQ_slice {addrIdx valIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} (base : BitVec 64) (bs : List (BitVec 8))
    (off : Nat) (hbnd : off + 16 ≤ bs.length) :
    (⌜(VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off⌝ ∗ ptsTo base .full bs ∗
      (ptsTo base .full (writeSlice bs off (leBytes128 (VDec.IR.envGet env valIdx).as128)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase rest env K)) ⊢
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K := by
  have h1 : ((bs.drop off).take 16).length = 16 := readSlice_length hbnd
  have hws : bs.take off ++ leBytes128 (VDec.IR.envGet env valIdx).as128 ++ bs.drop (off + 16) =
      writeSlice bs off (leBytes128 (VDec.IR.envGet env valIdx).as128) := by unfold writeSlice; simp
  iStart as [%haddr [hbs hK]]
  iDestruct (AtomSep.IPM.ptsTo_slice off 16 hbnd) with [hbs] as [hp hback]
  have hstep := VDec.V2.wpOpsG_storeQ_full (A := VDec.V2.arm64V2Arch) (envCtx := envCtx)
    (cfg := cfg) (allocaBase := allocaBase) (addrIdx := addrIdx) (valIdx := valIdx)
    (rest := rest) (env := env) (K := K) (oldBs := (bs.drop off).take 16) h1
  rw [haddr] at hstep; iApply (hstep); iSplitL [hp]; · iExact hp
  iIntros hp; iSpecialize hback with (leBytes128 (VDec.IR.envGet env valIdx).as128)
  iSpecialize hback with %(by simp); iApplyWand hback hp as hbs'; rw [hws]; iApply hK; iExact hbs'

theorem wpOps_store_slice {w : MemWidth} {addrIdx valIdx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    (base : BitVec 64) (bs : List (BitVec 8)) (off : Nat) (hbnd : off + w.bytes ≤ bs.length) :
    (⌜(VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off⌝ ∗ ptsTo base .full bs ∗
      (ptsTo base .full (writeSlice bs off (VDec.IR.encodeStoreVal w (VDec.IR.envGet env valIdx))) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase rest env K)) ⊢
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase (.store w addrIdx valIdx :: rest) env K := by
  have h1 : ((bs.drop off).take w.bytes).length = w.bytes := readSlice_length hbnd
  have hlenE : (VDec.IR.encodeStoreVal w (VDec.IR.envGet env valIdx)).length = w.bytes := by
    cases w <;> simp [VDec.IR.encodeStoreVal, MemWidth.bytes]
  have hws : bs.take off ++ VDec.IR.encodeStoreVal w (VDec.IR.envGet env valIdx) ++ bs.drop (off + w.bytes) =
      writeSlice bs off (VDec.IR.encodeStoreVal w (VDec.IR.envGet env valIdx)) := by unfold writeSlice; rw [hlenE]
  iStart as [%haddr [hbs hK]]
  iDestruct (AtomSep.IPM.ptsTo_slice off w.bytes hbnd) with [hbs] as [hp hback]
  have hstep := VDec.V2.wpOpsG_store_full (A := VDec.V2.arm64V2Arch) (envCtx := envCtx)
    (cfg := cfg) (allocaBase := allocaBase) (w := w) (addrIdx := addrIdx) (valIdx := valIdx)
    (rest := rest) (env := env) (K := K) (oldBs := (bs.drop off).take w.bytes) h1
  rw [haddr] at hstep; iApply (hstep); iSplitL [hp]; · iExact hp
  iIntros hp; iSpecialize hback with (VDec.IR.encodeStoreVal w (VDec.IR.envGet env valIdx))
  iSpecialize hback with %hlenE; iApplyWand hback hp as hbs'; rw [hws]; iApply hK; iExact hbs'

theorem wpOps_loadQ_slice {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} (base : BitVec 64) {dq : Dfrac} (bs : List (BitVec 8))
    (off : Nat) (hbnd : off + 16 ≤ bs.length) :
    (⌜(VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off⌝ ∗ ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase rest
          (.v128 (word128OfBytesLE (readSlice bs off 16) 0) :: env) K)) ⊢
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase (.loadQ addrIdx :: rest) env K := by
  iStart as [%haddr [hbs hK]]
  iDestruct (AtomSep.IPM.ptsTo_slice_ro off 16 hbnd) with [hbs] as [hp hback]
  have hstep := VDec.V2.wpOpsG_loadQ (A := VDec.V2.arm64V2Arch) (envCtx := envCtx)
    (cfg := cfg) (allocaBase := allocaBase) (addrIdx := addrIdx) (rest := rest) (env := env)
    (K := K) (dq := dq) (bs := (bs.drop off).take 16) (readSlice_length hbnd)
  rw [haddr] at hstep; iApply (hstep); iSplitL [hp]; · iExact hp
  iIntros hp; rw [show (bs.drop off).take 16 = readSlice bs off 16 from rfl]
  iApply hK; iApply hback; iExact hp

theorem wpOps_load_slice {w : MemWidth} {signed out64 : Bool} {addrIdx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    (base : BitVec 64) {dq : Dfrac} (bs : List (BitVec 8)) (off : Nat) (hbnd : off + w.bytes ≤ bs.length) :
    (⌜(VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off⌝ ∗ ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase rest
          (VDec.IR.decodeLoadVal w signed out64 (readSlice bs off w.bytes) :: env) K)) ⊢
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase (.load w signed out64 addrIdx :: rest) env K := by
  iStart as [%haddr [hbs hK]]
  iDestruct (AtomSep.IPM.ptsTo_slice_ro off w.bytes hbnd) with [hbs] as [hp hback]
  have hstep := VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (envCtx := envCtx)
    (cfg := cfg) (allocaBase := allocaBase) (w := w) (signed := signed) (out64 := out64)
    (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq)
    (bs := (bs.drop off).take w.bytes) (readSlice_length hbnd)
  rw [haddr] at hstep; iApply (hstep); iSplitL [hp]; · iExact hp
  iIntros hp; rw [show (bs.drop off).take w.bytes = readSlice bs off w.bytes from rfl]
  iApply hK; iApply hback; iExact hp

theorem wpOps_loadPair64_slice {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} (base : BitVec 64) {dq : Dfrac} (bs : List (BitVec 8))
    (off : Nat) (hbnd : off + 16 ≤ bs.length) :
    (⌜(VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off⌝ ∗ ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase rest
          (.i64 (word64OfBytesLE (readSlice bs (off + 8) 8) 0) ::
           .i64 (word64OfBytesLE (readSlice bs off 8) 0) :: env) K)) ⊢
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase (.loadPair64 addrIdx :: rest) env K := by
  have h1 : (readSlice bs off 8).length = 8 := readSlice_length (by omega)
  have h2 : (readSlice bs (off + 8) 8).length = 8 := readSlice_length (by omega)
  have hsplit : ptsTo (base + BitVec.ofNat 64 off) dq (readSlice bs off 16) =
      (ptsTo (base + BitVec.ofNat 64 off) dq (readSlice bs off 8) ∗
       ptsTo ((base + BitVec.ofNat 64 off) + 8#64) dq (readSlice bs (off + 8) 8)) := by
    rw [← readSlice_adj_append bs off 8 8 hbnd, ptsTo_append (by simp [h1, h2]), h1]
  iStart as [%haddr [hbs hK]]
  iDestruct (AtomSep.IPM.ptsTo_slice_ro off 16 hbnd) with [hbs] as [h16p hback]
  iDestruct (Entails.of_eq hsplit) with [h16p] as [hp1 hp2]
  have hstep := VDec.V2.wpOpsG_loadPair64 (A := VDec.V2.arm64V2Arch) (envCtx := envCtx)
    (cfg := cfg) (allocaBase := allocaBase) (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq) h1 h2
  rw [haddr] at hstep; iApply (hstep); iSplitL [hp1]; · iExact hp1
  iSplitL [hp2]; · iExact hp2
  iIntros [hp1 hp2]; iApply hK; iApply hback; iApply (Entails.of_eq hsplit.symm); iFrame!

theorem wpOps_loadD_slice {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} (base : BitVec 64) {dq : Dfrac} (bs : List (BitVec 8))
    (off : Nat) (hbnd : off + 8 ≤ bs.length) :
    (⌜(VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off⌝ ∗ ptsTo base dq bs ∗
      (ptsTo base dq bs -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase rest
          (.v128 ((word64OfBytesLE (readSlice bs off 8) 0).zeroExtend 128) :: env) K)) ⊢
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch envCtx cfg allocaBase (.loadD addrIdx :: rest) env K := by
  iStart as [%haddr [hbs hK]]
  iDestruct (AtomSep.IPM.ptsTo_slice_ro off 8 hbnd) with [hbs] as [hp hback]
  have hstep := VDec.V2.wpOpsG_loadD (A := VDec.V2.arm64V2Arch) (envCtx := envCtx)
    (cfg := cfg) (allocaBase := allocaBase) (addrIdx := addrIdx) (rest := rest) (env := env)
    (K := K) (dq := dq) (bs := readSlice bs off 8) (readSlice_length hbnd)
  rw [haddr] at hstep; iApply (hstep); iSplitL [hp]; · dsimp only [readSlice]; iExact hp
  iIntros hp; iApply hK; iApply hback; dsimp only [readSlice]; iExact hp

end SliceOps

theorem ipm_step_spatial_1to2G (n1 n2 : String)
    {Δp Δs Δs' : AtomSep.IPM.Env SepProp} {P R1 R2 Q G : SepProp}
    (hpull : Δs.interp = (P ∗ Δs'.interp))
    (hstep : (P ∗ ((R1 ∗ R2) -∗ Q)) ⊢ G)
    (hnext : AtomSep.IPM.EnvsEntails Δp (.mkNode (.mkNode Δs' (.leaf n1 R1)) (.leaf n2 R2)) Q) :
    AtomSep.IPM.EnvsEntails Δp Δs G := by
  refine AtomSep.IPM.EnvsEntails.conseq_goal hstep
    (AtomSep.IPM.EnvsEntails.frame_spatial_left hpull Entails.rfl ?_)
  unfold AtomSep.IPM.EnvsEntails at hnext ⊢
  rw [AtomSep.IPM.Env.interp_mkNode, AtomSep.IPM.Env.interp_mkNode, AtomSep.IPM.Env.interp, AtomSep.IPM.Env.interp] at hnext
  apply AtomSep.sepImp_intro
  change (AtomSep.pers Δp.interp ∗ Δs'.interp) ∗ (R1 ∗ R2) ⊢ Q
  rw [sepConj_assoc, ← sepConj_assoc Δs'.interp R1 R2]; exact hnext

theorem v2_leBytes16_len (v : BitVec 16) : (Arm64.leBytes16 v).length = 2 := rfl
theorem v2_leBytes32_len (v : BitVec 32) : (Arm64.leBytes32 v).length = 4 := rfl
theorem v2_leBytes64_len (v : BitVec 64) : (Arm64.leBytes64 v).length = 8 := rfl
theorem v2_leBytes128_len (v : BitVec 128) : (Arm64.leBytes128 v).length = 16 := rfl

theorem v2_bv_ofInt_eq_ofNat (n : Nat) : BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n := rfl
theorem v2_bv_ofInt_lit_eq_ofNat (n : Nat) : BitVec.ofInt 64 (OfNat.ofNat n) = BitVec.ofNat 64 n := rfl
theorem v2_bv_lit_eq_ofNat (n : Nat) : (OfNat.ofNat n : BitVec 64) = BitVec.ofNat 64 n := rfl

theorem v2_bv_ofInt_negSucc_eq_ofNat (k n : Nat)
    (h : (18446744073709551616 - (k + 1) % 18446744073709551616) % 18446744073709551616 = n) :
    BitVec.ofInt 64 (Int.negSucc k) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Int.negSucc_eq]; omega

theorem v2_bv_ofInt_negLit_eq_ofNat (k n : Nat)
    (h : (18446744073709551616 - k % 18446744073709551616) % 18446744073709551616 = n) :
    BitVec.ofInt 64 (-(OfNat.ofNat k : Int)) = BitVec.ofNat 64 n := by
  rw [show (-(OfNat.ofNat k : Int)) = -(k : Int) from rfl, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_neg, BitVec.toNat_ofNat]; rw [← h]; omega

theorem v2_bv_norm_step {a base c : BitVec 64} {m n k : Nat}
    (ha : a = base + BitVec.ofNat 64 m) (hc : c = BitVec.ofNat 64 n)
    (hk : (m + n) % 18446744073709551616 = k) : a + c = base + BitVec.ofNat 64 k := by
  rw [ha, hc, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, ← hk]

theorem v2_bv_eq_of_norm {a b base : BitVec 64} {k : Nat}
    (ha : a = base + BitVec.ofNat 64 k) (hb : b = base + BitVec.ofNat 64 k) : a = b := ha.trans hb.symm

theorem v2_bv_slice_of_norm {addr base b : BitVec 64} {aOff bOff off : Nat}
    (ha : addr = b + BitVec.ofNat 64 aOff) (hb : base = b + BitVec.ofNat 64 bOff)
    (hk : (bOff + off) % 18446744073709551616 = aOff) : addr = base + BitVec.ofNat 64 off := by
  rw [ha, hb, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, ← hk]

theorem v2_bv_step_of_norm {a1 a2 b : BitVec 64} {o1 step o2 : Nat}
    (h1 : a1 = b + BitVec.ofNat 64 o1) (h2 : a2 = b + BitVec.ofNat 64 o2)
    (hk : (o1 + step) % 18446744073709551616 = o2) : a1 + BitVec.ofNat 64 step = a2 := by
  rw [h1, h2, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, ← hk]

theorem v2_bv_eq_add_zero (b : BitVec 64) : b = b + BitVec.ofNat 64 0 := (BitVec.add_zero b).symm
theorem v2_le_of_eq_len {α : Type _} {bs : List α} {k n : Nat} (hlen : bs.length = n) (h : k ≤ n) : k ≤ bs.length := hlen ▸ h
theorem v2_list_append_len {α : Type _} {a b : List α} {na nb : Nat} (ha : a.length = na) (hb : b.length = nb) : (a ++ b).length = na + nb := by rw [List.length_append, ha, hb]
theorem v2_list_take_len {α : Type _} {a : List α} {k na : Nat} (ha : a.length = na) (hle : k ≤ na) : (a.take k).length = k := by rw [List.length_take, ha, Nat.min_eq_left hle]
theorem v2_list_drop_len {α : Type _} {a : List α} {k na m : Nat} (ha : a.length = na) (hm : na - k = m) : (a.drop k).length = m := by rw [List.length_drop, ha, hm]
theorem v2_writeSlice_len {bs val : List (BitVec 8)} {off n m : Nat} (hbs : bs.length = n) (hval : val.length = m) (hle : off + m ≤ n) : (writeSlice bs off val).length = n := (writeSlice_length_eq (by omega)).trans hbs
theorem v2_readSlice_len {bs : List (BitVec 8)} {off len n : Nat} (hbs : bs.length = n) (hle : off + len ≤ n) : (readSlice bs off len).length = len := readSlice_length (by omega)

section FastOps

variable {envCtx : ProcessOutcome → Prop} {cfg : VDec.V2.arm64V2Arch.CallCfg} {allocaBase : Nat → BitVec 64}

theorem wpOps_fast_pure {pOp args rest env v K}
    (hv : VDec.IR.evalPureOp (VDec.V2.arm64V2Arch.symAddr cfg) allocaBase pOp (VDec.IR.envGetList env args) = v) :
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v :: env) K ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.pure pOp args :: rest) env K := by
  rw [← hv]; exact VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch)

theorem wpOps_fast_load {w signed out64 addrIdx rest env K}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {v : Val}
    (ha : (VDec.IR.envGet env addrIdx).as64 = a) (hlen : bs.length = w.bytes)
    (hv : VDec.IR.decodeLoadVal w signed out64 bs = v) :
    (ptsTo a dq bs ∗ (ptsTo a dq bs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v :: env) K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.load w signed out64 addrIdx :: rest) env K := by
  rw [← ha, ← hv]; exact VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) hlen

theorem wpOps_fast_load_slice {w signed out64 addrIdx rest env K}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : Val}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off) (hbound : off + w.bytes ≤ bs.length)
    (hv : VDec.IR.decodeLoadVal w signed out64 (readSlice bs off w.bytes) = v) :
    (ptsTo base dq bs ∗ (ptsTo base dq bs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v :: env) K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.load w signed out64 addrIdx :: rest) env K := by
  rw [← hv]; exact Entails.trans (pure_sepConj_intro_left ha Entails.rfl) (wpOps_load_slice (dq := dq) base bs off hbound)

theorem wpOps_fast_loadD {addrIdx rest env K}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {v : Val}
    (ha : (VDec.IR.envGet env addrIdx).as64 = a) (hlen : bs.length = 8)
    (hv : Val.v128 ((word64OfBytesLE bs 0).zeroExtend 128) = v) :
    (ptsTo a dq bs ∗ (ptsTo a dq bs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v :: env) K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.loadD addrIdx :: rest) env K := by
  rw [← ha, ← hv]; exact VDec.V2.wpOpsG_loadD (A := VDec.V2.arm64V2Arch) hlen

theorem wpOps_fast_loadD_slice {addrIdx rest env K}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : Val}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off) (hbound : off + 8 ≤ bs.length)
    (hv : Val.v128 ((word64OfBytesLE (readSlice bs off 8) 0).zeroExtend 128) = v) :
    (ptsTo base dq bs ∗ (ptsTo base dq bs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v :: env) K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.loadD addrIdx :: rest) env K := by
  rw [← hv]; exact Entails.trans (pure_sepConj_intro_left ha Entails.rfl) (wpOps_loadD_slice (dq := dq) base bs off hbound)

theorem wpOps_fast_loadQ {addrIdx rest env K}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {v : Val}
    (ha : (VDec.IR.envGet env addrIdx).as64 = a) (hlen : bs.length = 16)
    (hv : Val.v128 (word128OfBytesLE bs 0) = v) :
    (ptsTo a dq bs ∗ (ptsTo a dq bs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v :: env) K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.loadQ addrIdx :: rest) env K := by
  rw [← ha, ← hv]; exact VDec.V2.wpOpsG_loadQ (A := VDec.V2.arm64V2Arch) hlen

theorem wpOps_fast_loadQ_slice {addrIdx rest env K}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : Val}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off) (hbound : off + 16 ≤ bs.length)
    (hv : Val.v128 (word128OfBytesLE (readSlice bs off 16) 0) = v) :
    (ptsTo base dq bs ∗ (ptsTo base dq bs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v :: env) K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.loadQ addrIdx :: rest) env K := by
  rw [← hv]; exact Entails.trans (pure_sepConj_intro_left ha Entails.rfl) (wpOps_loadQ_slice (dq := dq) base bs off hbound)

theorem wpOps_fast_loadPairQ_pair {addrIdx rest env K}
    {a1 a2 : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)} {v1 v2 : Val}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 16#64 = a2)
    (h1 : bs1.length = 16) (h2 : bs2.length = 16)
    (hv1 : Val.v128 (word128OfBytesLE bs1 0) = v1) (hv2 : Val.v128 (word128OfBytesLE bs2 0) = v2) :
    (ptsTo a1 dq bs1 ∗ (ptsTo a2 dq bs2 ∗
      ((ptsTo a1 dq bs1 ∗ ptsTo a2 dq bs2) -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v2 :: v1 :: env) K))) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.loadPairQ addrIdx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_loadPairQ (A := VDec.V2.arm64V2Arch) h1 h2

theorem wpOps_fast_loadPairQ_slice {addrIdx rest env K}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v1 v2 : Val}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off) (hbound : off + 32 ≤ bs.length)
    (hv1 : Val.v128 (word128OfBytesLE (readSlice bs off 16) 0) = v1)
    (hv2 : Val.v128 (word128OfBytesLE (readSlice bs (off + 16) 16) 0) = v2) :
    (ptsTo base dq bs ∗ (ptsTo base dq bs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v2 :: v1 :: env) K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.loadPairQ addrIdx :: rest) env K := by
  rw [← hv1, ← hv2]; exact Entails.trans (pure_sepConj_intro_left ha Entails.rfl) (wpOps_loadPairQ_slice (dq := dq) base bs off hbound)

theorem wpOps_fast_loadPair64_pair {addrIdx rest env K}
    {a1 a2 : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)} {v1 v2 : Val}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 8#64 = a2)
    (h1 : bs1.length = 8) (h2 : bs2.length = 8)
    (hv1 : Val.i64 (word64OfBytesLE bs1 0) = v1) (hv2 : Val.i64 (word64OfBytesLE bs2 0) = v2) :
    (ptsTo a1 dq bs1 ∗ (ptsTo a2 dq bs2 ∗
      ((ptsTo a1 dq bs1 ∗ ptsTo a2 dq bs2) -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v2 :: v1 :: env) K))) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.loadPair64 addrIdx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_loadPair64 (A := VDec.V2.arm64V2Arch) h1 h2

theorem wpOps_fast_loadPair64_slice {addrIdx rest env K}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v1 v2 : Val}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off) (hbound : off + 16 ≤ bs.length)
    (hv1 : Val.i64 (word64OfBytesLE (readSlice bs off 8) 0) = v1)
    (hv2 : Val.i64 (word64OfBytesLE (readSlice bs (off + 8) 8) 0) = v2) :
    (ptsTo base dq bs ∗ (ptsTo base dq bs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (v2 :: v1 :: env) K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.loadPair64 addrIdx :: rest) env K := by
  rw [← hv1, ← hv2]; exact Entails.trans (pure_sepConj_intro_left ha Entails.rfl) (wpOps_loadPair64_slice (dq := dq) base bs off hbound)

theorem wpOps_fast_store_uninit {w addrIdx valIdx rest env K}
    {a : BitVec 64} {n : Nat} {vbs : List (BitVec 8)}
    (ha : (VDec.IR.envGet env addrIdx).as64 = a) (hn : w.bytes = n)
    (hv : VDec.IR.encodeStoreVal w (VDec.IR.envGet env valIdx) = vbs) :
    (ptsToUninit a n ∗ (ptsTo a .full vbs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.store w addrIdx valIdx :: rest) env K := by
  rw [← ha, ← hn, ← hv]; exact VDec.V2.wpOpsG_store_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_fast_store_full {w addrIdx valIdx rest env K}
    {a : BitVec 64} {oldBs vbs : List (BitVec 8)}
    (ha : (VDec.IR.envGet env addrIdx).as64 = a) (hlen : oldBs.length = w.bytes)
    (hv : VDec.IR.encodeStoreVal w (VDec.IR.envGet env valIdx) = vbs) :
    (ptsTo a .full oldBs ∗ (ptsTo a .full vbs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.store w addrIdx valIdx :: rest) env K := by
  rw [← ha, ← hv]; exact VDec.V2.wpOpsG_store_full (A := VDec.V2.arm64V2Arch) hlen

theorem wpOps_fast_store_slice {w addrIdx valIdx rest env K}
    {base : BitVec 64} {bs vbs : List (BitVec 8)} {off : Nat}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off) (hbound : off + w.bytes ≤ bs.length)
    (hv : VDec.IR.encodeStoreVal w (VDec.IR.envGet env valIdx) = vbs) :
    (ptsTo base .full bs ∗ (ptsTo base .full (writeSlice bs off vbs) -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.store w addrIdx valIdx :: rest) env K := by
  rw [← hv]; exact Entails.trans (pure_sepConj_intro_left ha Entails.rfl) (wpOps_store_slice base bs off hbound)

theorem wpOps_fast_storeD_uninit {addrIdx valIdx rest env K}
    {a : BitVec 64} {vbs : List (BitVec 8)}
    (ha : (VDec.IR.envGet env addrIdx).as64 = a)
    (hv : leBytes64 ((VDec.IR.envGet env valIdx).as128.truncate 64) = vbs) :
    (ptsToUninit a 8 ∗ (ptsTo a .full vbs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.storeD addrIdx valIdx :: rest) env K := by
  rw [← ha, ← hv]; exact VDec.V2.wpOpsG_storeD_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_fast_storeQ_uninit {addrIdx valIdx rest env K}
    {a : BitVec 64} {vbs : List (BitVec 8)}
    (ha : (VDec.IR.envGet env addrIdx).as64 = a)
    (hv : leBytes128 (VDec.IR.envGet env valIdx).as128 = vbs) :
    (ptsToUninit a 16 ∗ (ptsTo a .full vbs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K := by
  rw [← ha, ← hv]; exact VDec.V2.wpOpsG_storeQ_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_fast_storeQ_full {addrIdx valIdx rest env K}
    {a : BitVec 64} {oldBs vbs : List (BitVec 8)}
    (ha : (VDec.IR.envGet env addrIdx).as64 = a) (hlen : oldBs.length = 16)
    (hv : leBytes128 (VDec.IR.envGet env valIdx).as128 = vbs) :
    (ptsTo a .full oldBs ∗ (ptsTo a .full vbs -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K := by
  rw [← ha, ← hv]; exact VDec.V2.wpOpsG_storeQ_full (A := VDec.V2.arm64V2Arch) hlen

theorem wpOps_fast_storeQ_slice {addrIdx valIdx rest env K}
    {base : BitVec 64} {bs vbs : List (BitVec 8)} {off : Nat}
    (ha : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 off) (hbound : off + 16 ≤ bs.length)
    (hv : leBytes128 (VDec.IR.envGet env valIdx).as128 = vbs) :
    (ptsTo base .full bs ∗ (ptsTo base .full (writeSlice bs off vbs) -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.storeQ addrIdx valIdx :: rest) env K := by
  rw [← hv]; exact Entails.trans (pure_sepConj_intro_left ha Entails.rfl) (wpOps_storeQ_slice base bs off hbound)

theorem wpOps_fast_storePair64_u8 {addrIdx v1Idx v2Idx rest env K}
    {a1 a2 : BitVec 64} {vbs1 vbs2 : List (BitVec 8)}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 8#64 = a2)
    (hv1 : leBytes64 (VDec.IR.envGet env v1Idx).as64 = vbs1) (hv2 : leBytes64 (VDec.IR.envGet env v2Idx).as64 = vbs2) :
    (ptsToUninit a1 8 ∗ (ptsToUninit a2 8 ∗
      ((ptsTo a1 .full vbs1 ∗ ptsTo a2 .full vbs2) -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K))) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.storePair64 addrIdx v1Idx v2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_storePair64_split_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_fast_storePair64_u16 {addrIdx v1Idx v2Idx rest env K}
    {a1 a2 : BitVec 64} {vbs1 vbs2 : List (BitVec 8)}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 8#64 = a2)
    (hv1 : leBytes64 (VDec.IR.envGet env v1Idx).as64 = vbs1) (hv2 : leBytes64 (VDec.IR.envGet env v2Idx).as64 = vbs2) :
    (ptsToUninit a1 16 ∗
      ((ptsTo a1 .full vbs1 ∗ ptsTo a2 .full vbs2) -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.storePair64 addrIdx v1Idx v2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_storePair64_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_fast_storePair64_full {addrIdx v1Idx v2Idx rest env K}
    {a1 a2 : BitVec 64} {oldBs1 oldBs2 vbs1 vbs2 : List (BitVec 8)}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 8#64 = a2)
    (h1 : oldBs1.length = 8) (h2 : oldBs2.length = 8)
    (hv1 : leBytes64 (VDec.IR.envGet env v1Idx).as64 = vbs1) (hv2 : leBytes64 (VDec.IR.envGet env v2Idx).as64 = vbs2) :
    (ptsTo a1 .full oldBs1 ∗ (ptsTo a2 .full oldBs2 ∗
      ((ptsTo a1 .full vbs1 ∗ ptsTo a2 .full vbs2) -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K))) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.storePair64 addrIdx v1Idx v2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_storePair64_full (A := VDec.V2.arm64V2Arch) h1 h2

theorem wpOps_fast_storePairQ_u16 {addrIdx v1Idx v2Idx rest env K}
    {a1 a2 : BitVec 64} {vbs1 vbs2 : List (BitVec 8)}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 16#64 = a2)
    (hv1 : leBytes128 (VDec.IR.envGet env v1Idx).as128 = vbs1) (hv2 : leBytes128 (VDec.IR.envGet env v2Idx).as128 = vbs2) :
    (ptsToUninit a1 16 ∗ (ptsToUninit a2 16 ∗
      ((ptsTo a1 .full vbs1 ∗ ptsTo a2 .full vbs2) -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K))) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.storePairQ addrIdx v1Idx v2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_storePairQ_split_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_fast_storePairQ_u32 {addrIdx v1Idx v2Idx rest env K}
    {a1 a2 : BitVec 64} {vbs1 vbs2 : List (BitVec 8)}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 16#64 = a2)
    (hv1 : leBytes128 (VDec.IR.envGet env v1Idx).as128 = vbs1) (hv2 : leBytes128 (VDec.IR.envGet env v2Idx).as128 = vbs2) :
    (ptsToUninit a1 32 ∗
      ((ptsTo a1 .full vbs1 ∗ ptsTo a2 .full vbs2) -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K)) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.storePairQ addrIdx v1Idx v2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_storePairQ_uninit (A := VDec.V2.arm64V2Arch)

theorem wpOps_fast_storePairQ_full {addrIdx v1Idx v2Idx rest env K}
    {a1 a2 : BitVec 64} {oldBs1 oldBs2 vbs1 vbs2 : List (BitVec 8)}
    (ha1 : (VDec.IR.envGet env addrIdx).as64 = a1) (ha2 : a1 + 16#64 = a2)
    (h1 : oldBs1.length = 16) (h2 : oldBs2.length = 16)
    (hv1 : leBytes128 (VDec.IR.envGet env v1Idx).as128 = vbs1) (hv2 : leBytes128 (VDec.IR.envGet env v2Idx).as128 = vbs2) :
    (ptsTo a1 .full oldBs1 ∗ (ptsTo a2 .full oldBs2 ∗
      ((ptsTo a1 .full vbs1 ∗ ptsTo a2 .full vbs2) -∗ VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest env K))) ⊢
    VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.storePairQ addrIdx v1Idx v2Idx :: rest) env K := by
  rw [← ha2, ← ha1, ← hv1, ← hv2]; exact VDec.V2.wpOpsG_storePairQ_full (A := VDec.V2.arm64V2Arch) h1 h2

theorem wpOps_fast_undef64 {Δp Δs : AtomSep.IPM.Env SepProp} {rest env K}
    (h : ∀ v : BitVec 64, AtomSep.IPM.EnvsEntails Δp Δs
      (VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase rest (.i64 v :: env) K)) :
    AtomSep.IPM.EnvsEntails Δp Δs
      (VDec.V2.wpOpsG (A := VDec.V2.arm64V2Arch) envCtx cfg allocaBase (.undef64 :: rest) env K) := by
  unfold AtomSep.IPM.EnvsEntails at h ⊢
  exact (AtomSep.sepForall_intro h).trans (VDec.V2.wpOpsG_undef64 (A := VDec.V2.arm64V2Arch))

end FastOps

section AutoEngine
open Lean Meta Elab Tactic

private meta partial def v2ParseNatLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => some n
  | _ => match e.getAppFnArgs with
    | (``Nat.zero, #[]) => some 0
    | (``Nat.succ, #[x]) => (v2ParseNatLit? x).map (· + 1)
    | (``OfNat.ofNat, #[_, n, _]) => v2ParseNatLit? n
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => (v2ParseNatLit? a).bind fun x => (v2ParseNatLit? b).map (x + ·)
    | _ => none

private meta def v2M64 : Nat := 18446744073709551616

private meta partial def v2ParseBv64Lit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) | (``BitVec.ofNat, #[_, n]) => (v2ParseNatLit? n).map (· % v2M64)
  | (``BitVec.ofInt, #[_, x]) =>
    match x.consumeMData.getAppFnArgs with
    | (``Int.ofNat, #[n]) | (``OfNat.ofNat, #[_, n, _]) => (v2ParseNatLit? n).map (· % v2M64)
    | (``Int.negSucc, #[k]) => (v2ParseNatLit? k).map fun kv => (v2M64 - (kv + 1) % v2M64) % v2M64
    | (``Neg.neg, #[_, _, y]) => (v2ParseNatLit? y).map fun kv => (v2M64 - kv % v2M64) % v2M64
    | _ => none
  | _ => none

private meta partial def v2ParseAddrBaseOff (e : Expr) : Expr × Nat :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    if let some n := v2ParseBv64Lit? b then
      let (base, m) := v2ParseAddrBaseOff a; (base, (m + n) % v2M64)
    else (e, 0)
  | _ => (e, 0)

private meta def v2BaseEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  let (a', b') := (a.consumeMData, b.consumeMData)
  if a'.getAppFn == b'.getAppFn || a'.isAppOf ``StatesV2Ctx.a0 || a'.isAppOf ``StatesV2Ctx.a1 ||
     b'.isAppOf ``StatesV2Ctx.a0 || b'.isAppOf ``StatesV2Ctx.a1 then
    return (← isDefEq a' b')
  return false

private meta def v2ProveBv64LitEq (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``BitVec.ofNat, #[_, nE]) =>
    if let some n := v2ParseNatLit? nE then
      let n' := n % v2M64
      return some (n', ← mkEqRefl (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n')))
    return none
  | (``OfNat.ofNat, #[_, nE, _]) =>
    return (v2ParseNatLit? nE).map fun n => (n % v2M64, mkApp (mkConst ``v2_bv_lit_eq_ofNat) (mkNatLit n))
  | (``BitVec.ofInt, #[_, x]) =>
    match x.consumeMData.getAppFnArgs with
    | (``Int.ofNat, #[nE]) => return (v2ParseNatLit? nE).map fun n => (n % v2M64, mkApp (mkConst ``v2_bv_ofInt_eq_ofNat) (mkNatLit n))
    | (``OfNat.ofNat, #[_, nE, _]) => return (v2ParseNatLit? nE).map fun n => (n % v2M64, mkApp (mkConst ``v2_bv_ofInt_lit_eq_ofNat) (mkNatLit n))
    | (``Int.negSucc, #[kE]) =>
      if let some k := v2ParseNatLit? kE then
        let n := (v2M64 - (k + 1) % v2M64) % v2M64
        return some (n, mkApp3 (mkConst ``v2_bv_ofInt_negSucc_eq_ofNat) (mkNatLit k) (mkNatLit n) (← mkEqRefl (mkNatLit n)))
      return none
    | (``Neg.neg, #[_, _, yE]) =>
      if let some k := v2ParseNatLit? yE then
        let n := (v2M64 - k % v2M64) % v2M64
        return some (n, mkApp3 (mkConst ``v2_bv_ofInt_negLit_eq_ofNat) (mkNatLit k) (mkNatLit n) (← mkEqRefl (mkNatLit n)))
      return none
    | _ => return none
  | _ => return none

private meta partial def v2ProveNormAddr (e : Expr) : MetaM (Expr × Nat × Expr) := do
  let e := e.consumeMData
  if let (``HAdd.hAdd, #[_, _, _, _, a, c]) := e.getAppFnArgs then
    if let some (n, hc) ← v2ProveBv64LitEq c then
      let (base, m, ha) ← v2ProveNormAddr a
      let k := (m + n) % v2M64
      return (base, k, mkAppN (mkConst ``v2_bv_norm_step) #[a, base, c, mkNatLit m, mkNatLit n, mkNatLit k, ha, hc, ← mkEqRefl (mkNatLit k)])
  return (e, 0, mkApp (mkConst ``v2_bv_eq_add_zero) e)

private meta def v2ProveAddrEq (lhs rhs : Expr) : MetaM (Option Expr) := do
  if lhs == rhs then return some (← mkEqRefl lhs)
  let (b1, o1, h1) ← v2ProveNormAddr lhs; let (b2, o2, h2) ← v2ProveNormAddr rhs
  if o1 == o2 && (← v2BaseEq b1 b2) then
    return some (mkAppN (mkConst ``v2_bv_eq_of_norm) #[lhs, rhs, b2, mkNatLit o1, h1, h2])
  return none

private meta def v2ProveAddrSliceEq (addr base : Expr) (off : Nat) : MetaM (Option Expr) := do
  let (b1, aOff, h1) ← v2ProveNormAddr addr; let (b2, bOff, h2) ← v2ProveNormAddr base
  if !(← v2BaseEq b1 b2) || (bOff + off) % v2M64 != aOff then return none
  return some (mkAppN (mkConst ``v2_bv_slice_of_norm) #[addr, base, b2, mkNatLit aOff, mkNatLit bOff, mkNatLit off, h1, h2, ← mkEqRefl (mkNatLit aOff)])

private meta def v2ProveAddrStepEq (a1 a2 : Expr) (step : Nat) : MetaM (Option Expr) := do
  let (b1, o1, h1) ← v2ProveNormAddr a1; let (b2, o2, h2) ← v2ProveNormAddr a2
  if !(← v2BaseEq b1 b2) || (o1 + step) % v2M64 != o2 then return none
  return some (mkAppN (mkConst ``v2_bv_step_of_norm) #[a1, a2, b2, mkNatLit o1, mkNatLit step, mkNatLit o2, h1, h2, ← mkEqRefl (mkNatLit o2)])

private meta def v2MemWidthBytes? (w : Expr) : Option Nat :=
  match w.consumeMData.constName? with
  | some ``Arm64.MemWidth.B8 | some ``Arm64.MemWidth.W8 => some 1
  | some ``Arm64.MemWidth.H16 | some ``Arm64.MemWidth.W16 => some 2
  | some ``Arm64.MemWidth.W32 => some 4
  | some ``Arm64.MemWidth.X64 | some ``Arm64.MemWidth.W64 => some 8
  | _ => none

private meta def v2ProveNatLe? (k n : Nat) : MetaM (Option Expr) := do
  if k ≤ n then return some (mkApp3 (mkConst ``Nat.le_of_sub_eq_zero) (mkNatLit k) (mkNatLit n) (← mkEqRefl (mkNatLit 0)))
  return none

private meta partial def v2ProveListLen? (bs : Expr) : MetaM (Option (Nat × Expr)) := do
  let bs := bs.consumeMData
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  match bs.getAppFnArgs with
  | (``Arm64.leBytes64, #[w]) => return some (8, mkApp (mkConst ``v2_leBytes64_len) w)
  | (``Arm64.leBytes128, #[w]) => return some (16, mkApp (mkConst ``v2_leBytes128_len) w)
  | (``Arm64.leBytes32, #[w]) => return some (4, mkApp (mkConst ``v2_leBytes32_len) w)
  | (``Arm64.leBytes16, #[w]) => return some (2, mkApp (mkConst ``v2_leBytes16_len) w)
  | (``List.cons, #[_, _, rest]) =>
    if rest.getAppFnArgs.1 == ``List.nil then return some (1, ← mkEqRefl (mkNatLit 1))
  | (``AtomSep.Pure.writeSlice, #[inner, offE, val]) =>
    if let some off := v2ParseNatLit? offE then
      if let some (n, hInner) ← v2ProveListLen? inner then
        if let some (m, hVal) ← v2ProveListLen? val then
          if let some hle ← v2ProveNatLe? (off + m) n then
            return some (n, mkAppN (mkConst ``v2_writeSlice_len) #[inner, val, offE, mkNatLit n, mkNatLit m, hInner, hVal, hle])
  | (``AtomSep.Pure.readSlice, #[inner, offE, lenE]) =>
    if let (some off, some len) := (v2ParseNatLit? offE, v2ParseNatLit? lenE) then
      if let some (n, hInner) ← v2ProveListLen? inner then
        if let some hle ← v2ProveNatLe? (off + len) n then
          return some (len, mkAppN (mkConst ``v2_readSlice_len) #[inner, offE, lenE, mkNatLit n, hInner, hle])
  | (``List.take, #[_, kE, inner]) =>
    if let some k := v2ParseNatLit? kE then
      if let some (n, hInner) ← v2ProveListLen? inner then
        if let some hle ← v2ProveNatLe? k n then
          return some (k, mkAppN (mkConst ``v2_list_take_len [0]) #[bv8, inner, kE, mkNatLit n, hInner, hle])
  | (``List.drop, #[_, kE, inner]) =>
    if let some k := v2ParseNatLit? kE then
      if let some (n, hInner) ← v2ProveListLen? inner then
        let m := n - k
        return some (m, mkAppN (mkConst ``v2_list_drop_len [0]) #[bv8, inner, kE, mkNatLit n, mkNatLit m, hInner, ← mkEqRefl (mkNatLit m)])
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    if let some (na, ha) ← v2ProveListLen? a then
      if let some (nb, hb) ← v2ProveListLen? b then
        return some (na + nb, mkAppN (mkConst ``v2_list_append_len [0]) #[bv8, a, b, mkNatLit na, mkNatLit nb, ha, hb])
  | _ => Pure.pure ()
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if let (``Eq, #[_, lhs, rhs]) := ldecl.type.consumeMData.getAppFnArgs then
      if let (``List.length, #[_, listE]) := lhs.consumeMData.getAppFnArgs then
        if listE == bs || (listE.getAppFn == bs.getAppFn && (← isDefEq listE bs)) then
          if let some n := v2ParseNatLit? rhs then return some (n, mkFVar ldecl.fvarId)
  return none

private meta def v2ProveBoundLe? (bs : Expr) (need : Nat) : MetaM (Option Expr) := do
  let some (n, hlen) ← v2ProveListLen? bs | return none
  let some hle ← v2ProveNatLe? need n | return none
  return some (mkAppN (mkConst ``v2_le_of_eq_len [0]) #[mkApp (mkConst ``BitVec) (mkNatLit 8), bs, mkNatLit need, mkNatLit n, hlen, hle])

private meta def v2MkFastSimpCtx : MetaM (Simp.Context × Simp.Context) := do
  let env ← getEnv; let mut dThms : SimpTheorems := {}; let mut sThms : SimpTheorems := {}
  for c in #[``VDec.IR.evalPureOp, ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.as128,
      ``VDec.IR.Val.asFlags, ``VDec.IR.decodeLoadVal, ``VDec.IR.encodeStoreVal,
      ``Arm64.MemWidth.bytes, ``List.getD, ``VDec.IR.envGet, ``VDec.IR.envGetList] do
    if env.contains c then dThms ← dThms.addDeclToUnfold c
  for c in #[``VDec.V2.bv_ofInt_ofNat, ``VDec.V2.bv_ofInt_zero, ``VDec.V2.bv_ofInt_one,
      ``VDec.V2.bv_ofInt_ofNatLit, ``VDec.V2.bv_add_ofInt_zero, ``VDec.V2.bv_add_ofNat_zero,
      ``VDec.V2.bv_add_ofNat_ofNat, ``VDec.V2.bv_trunc8_zext32, ``VDec.V2.bv_trunc8_zext64,
      ``VDec.V2.bv_trunc8_trunc32, ``AtomSep.word16OfBytesLE_leBytes16, ``AtomSep.word32OfBytesLE_leBytes32,
      ``AtomSep.word64OfBytesLE_leBytes64, ``AtomSep.Pure.word128OfBytesLE_leBytes128,
      ``List.headD_cons, ``List.getElem?_cons_zero, ``List.getElem?_cons_succ, ``BitVec.zero_or, ``BitVec.or_zero] do
    if env.contains c then sThms ← sThms.addConst c
  let cfg : Simp.Config := { zeta := false, beta := true, iota := true, proj := true }
  return (← Simp.mkContext (config := cfg) (simpTheorems := #[dThms]) (congrTheorems := ← getSimpCongrTheorems),
          ← Simp.mkContext (config := cfg) (simpTheorems := #[sThms]) (congrTheorems := ← getSimpCongrTheorems))

private meta def v2SimpTiny (dCtx sCtx : Simp.Context) (e : Expr) : MetaM (Expr × Expr) := do
  let (e1, _) ← dsimp e dCtx
  let (res, _) ← simp e1 sCtx (simprocs := #[])
  return (res.expr, res.proof?.getD (← mkEqRefl res.expr))

private meta partial def v2ParseValList (e : Expr) : Array Expr := go e #[] where
  go (cur : Expr) (acc : Array Expr) : Array Expr :=
    match cur.consumeMData.getAppFnArgs with
    | (``List.cons, #[_, hd, tl]) => go tl (acc.push hd)
    | _ => acc

private meta partial def v2ParseNatList (e : Expr) : Option (Array Nat) := go e #[] where
  go (cur : Expr) (acc : Array Nat) : Option (Array Nat) :=
    match cur.consumeMData.getAppFnArgs with
    | (``List.nil, _) => some acc
    | (``List.cons, #[_, hd, tl]) => (v2ParseNatLit? hd).bind fun n => go tl (acc.push n)
    | _ => none

private meta def v2MkValList (elems : Array Expr) : Expr :=
  let valTy := mkConst ``VDec.IR.Val
  elems.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) valTy x acc) (mkApp (mkConst ``List.nil [0]) valTy)

private meta def v2EvalAs64 (v : Expr) : Expr :=
  match v.consumeMData.getAppFnArgs with | (``VDec.IR.Val.i64, #[x]) => x | _ => mkApp (mkConst ``VDec.IR.Val.as64) v

open AtomSep.IPM.Engine (IpmCtx parseEnvsEntailsCtx? pullEnvCtxBy? normIpmGoal) in
private meta def v2StepOneFast (ctx : IpmCtx) (dCtx sCtx : Simp.Context) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (_, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | return none
  let Q := Q.consumeMData
  let (``VDec.V2.wpOpsG, #[_, arch, envCtx, cfg, allocaBase, ops, env, K]) := Q.getAppFnArgs | return none
  if !arch.isAppOf ``VDec.V2.arm64V2Arch then return none
  if ops.consumeMData.isAppOf ``List.nil then
    let nextQ := K.beta #[env]
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_nil) #[ctx.propTy, arch, envCtx, cfg, allocaBase, env, K]
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs nextQ)
    g.assign (ctx.mkApp ``AtomSep.IPM.EnvsEntails.conseq_goal #[Δp, Δs, Q, nextQ, hstep, nextMv])
    return some nextMv.mvarId!
  let (``List.cons, #[_, op, rest]) := ops.consumeMData.getAppFnArgs | return none
  let envArr := v2ParseValList env
  let consVal (v tail : Expr) := mkApp3 (mkConst ``List.cons [0]) (mkConst ``VDec.IR.Val) v tail
  let mkNextWp (newEnv : Expr) := mkAppN (mkConst ``VDec.V2.wpOpsG) #[ctx.propTy, arch, envCtx, cfg, allocaBase, rest, newEnv, K]
  let applySp1 (hName : String) (p newP rem hpull hstep nextQ : Expr) : MetaM (Option MVarId) := do
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp (ctx.mkEnvMkNode rem (ctx.mkEnvLeaf (mkStrLit hName) newP)) nextQ)
    g.assign (ctx.mkApp ``VDec.V2.ipm_step_spatialG #[mkStrLit hName, Δp, Δs, rem, p, newP, nextQ, Q, hpull, hstep, nextMv])
    return some (← normIpmGoal nextMv.mvarId!)
  let applySp2 (n1 n2 : String) (p1 p2 r1 r2 rem1 rem2 hpull1 hpull2 hstep nextQ : Expr) : MetaM (Option MVarId) := do
    let nextΔs := ctx.mkEnvMkNode (ctx.mkEnvMkNode rem2 (ctx.mkEnvLeaf (mkStrLit n1) r1)) (ctx.mkEnvLeaf (mkStrLit n2) r2)
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp nextΔs nextQ)
    g.assign (ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem1, rem2, p1, p2, r1, r2, nextQ, Q, hpull1, hpull2, hstep, nextMv])
    return some (← normIpmGoal nextMv.mvarId!)
  let applySp1to2 (n1 n2 : String) (p r1 r2 rem hpull hstep nextQ : Expr) : MetaM (Option MVarId) := do
    let nextΔs := ctx.mkEnvMkNode (ctx.mkEnvMkNode rem (ctx.mkEnvLeaf (mkStrLit n1) r1)) (ctx.mkEnvLeaf (mkStrLit n2) r2)
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp nextΔs nextQ)
    g.assign (mkAppN (mkConst ``ipm_step_spatial_1to2G) #[mkStrLit n1, mkStrLit n2, Δp, Δs, rem, p, r1, r2, nextQ, Q, hpull, hstep, nextMv])
    return some (← normIpmGoal nextMv.mvarId!)
  let getEnvVal (idxE : Expr) : Option Expr := (v2ParseNatLit? idxE).bind (envArr[·]?)
  let mkPts (a bs : Expr) := mkApp3 (mkConst ``AtomSep.ptsTo) a (mkConst ``AtomSep.Dfrac.full) bs
  let mkReadSl (bs : Expr) (off len : Nat) := mkApp3 (mkConst ``AtomSep.Pure.readSlice) bs (mkNatLit off) (mkNatLit len)
  let mkWriteSl (bs : Expr) (off : Nat) (vbs : Expr) := mkApp3 (mkConst ``AtomSep.Pure.writeSlice) bs (mkNatLit off) vbs
  let pullExactPts (aBase : Expr) (aOff needLen : Nat) (fullOnly : Bool) (envTree : Expr) :=
    pullEnvCtxBy? ctx envTree fun _ p => do
      let some (pa, dq, bs) := ctx.isPtsTo? p | return false
      if fullOnly && !dq.isAppOf ``AtomSep.Dfrac.full then return false
      let (pb, po) := v2ParseAddrBaseOff pa
      if po != aOff || !(← v2BaseEq pb aBase) then return false
      return (← v2ProveListLen? bs).any (·.1 == needLen)
  let pullSlicePts (aBase : Expr) (aOff needLen : Nat) (fullOnly : Bool) :=
    pullEnvCtxBy? ctx Δs fun _ p => do
      let some (pa, dq, bs) := ctx.isPtsTo? p | return false
      if fullOnly && !dq.isAppOf ``AtomSep.Dfrac.full then return false
      let (pb, po) := v2ParseAddrBaseOff pa
      if aOff < po || !(← v2BaseEq pb aBase) then return false
      return (← v2ProveListLen? bs).any fun (n, _) => (aOff - po) + needLen ≤ n
  let pullUninit (aBase : Expr) (aOff needLen : Nat) (envTree : Expr) :=
    pullEnvCtxBy? ctx envTree fun _ p => do
      let some (pa, lenE) := ctx.isPtsToUninit? p | return false
      let (pb, po) := v2ParseAddrBaseOff pa
      return po == aOff && v2ParseNatLit? lenE == some needLen && (← v2BaseEq pb aBase)
  let baseHdr := #[envCtx, cfg, allocaBase]
  let stepLoad1 (addrIdx : Expr) (wBytes : Nat) (extra : Array Expr) (mkVal : Expr → Expr) (cExact cSlice : Name) : MetaM (Option MVarId) := do
    let some addrVal := getEnvVal addrIdx | return none
    let addr := v2EvalAs64 addrVal; let (aBase, aOff) := v2ParseAddrBaseOff addr
    let pfx := baseHdr ++ extra ++ #[addrIdx, rest, env, K]
    if let some (hName, p, rem, hpull) ← pullExactPts aBase aOff wBytes false Δs then
      let some (pa, dq, bs) := ctx.isPtsTo? p | return none
      let some ha ← v2ProveAddrEq addr pa | return none
      let some (_, hlen) ← v2ProveListLen? bs | return none
      let (v', hv) ← v2SimpTiny dCtx sCtx (mkVal bs)
      return ← applySp1 hName p p rem hpull (mkAppN (mkConst cExact) (pfx ++ #[pa, dq, bs, v', ha, hlen, hv])) (mkNextWp (consVal v' env))
    if let some (hName, p, rem, hpull) ← pullSlicePts aBase aOff wBytes false then
      let some (pa, dq, bs) := ctx.isPtsTo? p | return none
      let off := aOff - (v2ParseAddrBaseOff pa).2
      let some ha ← v2ProveAddrSliceEq addr pa off | return none
      let some hbound ← v2ProveBoundLe? bs (off + wBytes) | return none
      let (v', hv) ← v2SimpTiny dCtx sCtx (mkVal (mkReadSl bs off wBytes))
      return ← applySp1 hName p p rem hpull (mkAppN (mkConst cSlice) (pfx ++ #[pa, dq, bs, mkNatLit off, v', ha, hbound, hv])) (mkNextWp (consVal v' env))
    return none
  let stepLoadPair (addrIdx : Expr) (stepB : Nat) (mkVal : Expr → Expr) (cPair cSlice : Name) : MetaM (Option MVarId) := do
    let some addrVal := getEnvVal addrIdx | return none
    let addr := v2EvalAs64 addrVal; let (aBase, aOff) := v2ParseAddrBaseOff addr
    let pfx := baseHdr ++ #[addrIdx, rest, env, K]
    if let some (n1, p1, rem1, hpull1) ← pullExactPts aBase aOff stepB false Δs then
      let some (pa1, dq1, bs1) := ctx.isPtsTo? p1 | return none
      if let some (n2, p2, rem2, hpull2) ← pullExactPts aBase ((aOff + stepB) % v2M64) stepB false rem1 then
        let some (pa2, dq2, bs2) := ctx.isPtsTo? p2 | return none
        if dq1 == dq2 then
          let some ha1 ← v2ProveAddrEq addr pa1 | return none
          let some ha2 ← v2ProveAddrStepEq pa1 pa2 stepB | return none
          let some (_, h1) ← v2ProveListLen? bs1 | return none
          let some (_, h2) ← v2ProveListLen? bs2 | return none
          let (v1', hv1) ← v2SimpTiny dCtx sCtx (mkVal bs1); let (v2', hv2) ← v2SimpTiny dCtx sCtx (mkVal bs2)
          let hstep := mkAppN (mkConst cPair) (pfx ++ #[pa1, pa2, dq1, bs1, bs2, v1', v2', ha1, ha2, h1, h2, hv1, hv2])
          return ← applySp2 n1 n2 p1 p2 p1 p2 rem1 rem2 hpull1 hpull2 hstep (mkNextWp (consVal v2' (consVal v1' env)))
    if let some (hName, p, rem, hpull) ← pullSlicePts aBase aOff (2 * stepB) false then
      let some (pa, dq, bs) := ctx.isPtsTo? p | return none
      let off := aOff - (v2ParseAddrBaseOff pa).2
      let some ha ← v2ProveAddrSliceEq addr pa off | return none
      let some hbound ← v2ProveBoundLe? bs (off + 2 * stepB) | return none
      let (v1', hv1) ← v2SimpTiny dCtx sCtx (mkVal (mkReadSl bs off stepB))
      let (v2', hv2) ← v2SimpTiny dCtx sCtx (mkVal (mkReadSl bs (off + stepB) stepB))
      let hstep := mkAppN (mkConst cSlice) (pfx ++ #[pa, dq, bs, mkNatLit off, v1', v2', ha, hbound, hv1, hv2])
      return ← applySp1 hName p p rem hpull hstep (mkNextWp (consVal v2' (consVal v1' env)))
    return none
  let stepStore1 (addrIdx valIdx : Expr) (wBytes : Nat) (extra : Array Expr) (rawBs : Expr)
      (cUninit cFull cSlice : Name) (passLenE : Bool) : MetaM (Option MVarId) := do
    let some addrVal := getEnvVal addrIdx | return none
    let addr := v2EvalAs64 addrVal; let (aBase, aOff) := v2ParseAddrBaseOff addr
    let (vbs, hv) ← v2SimpTiny dCtx sCtx rawBs
    let pfx := baseHdr ++ extra ++ #[addrIdx, valIdx, rest, env, K]
    if let some (hName, p, rem, hpull) ← pullUninit aBase aOff wBytes Δs then
      let some (pa, lenE) := ctx.isPtsToUninit? p | return none
      let some ha ← v2ProveAddrEq addr pa | return none
      let args ← if passLenE then do pure (pfx ++ #[pa, lenE, vbs, ha, ← mkEqRefl lenE, hv]) else pure (pfx ++ #[pa, vbs, ha, hv])
      return ← applySp1 hName p (mkPts pa vbs) rem hpull (mkAppN (mkConst cUninit) args) (mkNextWp env)
    if let some (hName, p, rem, hpull) ← pullExactPts aBase aOff wBytes true Δs then
      let some (pa, _, bs) := ctx.isPtsTo? p | return none
      let some ha ← v2ProveAddrEq addr pa | return none
      let some (_, hlen) ← v2ProveListLen? bs | return none
      return ← applySp1 hName p (mkPts pa vbs) rem hpull (mkAppN (mkConst cFull) (pfx ++ #[pa, bs, vbs, ha, hlen, hv])) (mkNextWp env)
    if let some (hName, p, rem, hpull) ← pullSlicePts aBase aOff wBytes true then
      let some (pa, _, bs) := ctx.isPtsTo? p | return none
      let off := aOff - (v2ParseAddrBaseOff pa).2
      let some ha ← v2ProveAddrSliceEq addr pa off | return none
      let some hbound ← v2ProveBoundLe? bs (off + wBytes) | return none
      return ← applySp1 hName p (mkPts pa (mkWriteSl bs off vbs)) rem hpull (mkAppN (mkConst cSlice) (pfx ++ #[pa, bs, vbs, mkNatLit off, ha, hbound, hv])) (mkNextWp env)
    return none
  let stepStorePair (addrIdx v1Idx v2Idx : Expr) (stepB : Nat) (mkBs : Expr → Expr)
      (cSplit cMerged cFull : Name) : MetaM (Option MVarId) := do
    let some addrVal := getEnvVal addrIdx | return none
    let some v1Val := getEnvVal v1Idx | return none
    let some v2Val := getEnvVal v2Idx | return none
    let addr := v2EvalAs64 addrVal; let (aBase, aOff) := v2ParseAddrBaseOff addr
    let (vbs1, hv1) ← v2SimpTiny dCtx sCtx (mkBs v1Val); let (vbs2, hv2) ← v2SimpTiny dCtx sCtx (mkBs v2Val)
    let aOffNext := (aOff + stepB) % v2M64
    let pfx := baseHdr ++ #[addrIdx, v1Idx, v2Idx, rest, env, K]
    if let some (n1, p1, rem1, hpull1) ← pullUninit aBase aOff stepB Δs then
      let some (pa1, _) := ctx.isPtsToUninit? p1 | return none
      if let some (n2, p2, rem2, hpull2) ← pullUninit aBase aOffNext stepB rem1 then
        let some (pa2, _) := ctx.isPtsToUninit? p2 | return none
        let some ha1 ← v2ProveAddrEq addr pa1 | return none
        let some ha2 ← v2ProveAddrStepEq pa1 pa2 stepB | return none
        let hstep := mkAppN (mkConst cSplit) (pfx ++ #[pa1, pa2, vbs1, vbs2, ha1, ha2, hv1, hv2])
        return ← applySp2 n1 n2 p1 p2 (mkPts pa1 vbs1) (mkPts pa2 vbs2) rem1 rem2 hpull1 hpull2 hstep (mkNextWp env)
    if let some (n1, p1, rem1, hpull1) ← pullUninit aBase aOff (2 * stepB) Δs then
      let some (pa1, _) := ctx.isPtsToUninit? p1 | return none
      let pa2 ← mkAppM ``HAdd.hAdd #[aBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit aOffNext)]
      let some ha1 ← v2ProveAddrEq addr pa1 | return none
      let some ha2 ← v2ProveAddrStepEq pa1 pa2 stepB | return none
      let hstep := mkAppN (mkConst cMerged) (pfx ++ #[pa1, pa2, vbs1, vbs2, ha1, ha2, hv1, hv2])
      return ← applySp1to2 n1 (n1 ++ "_hi") p1 (mkPts pa1 vbs1) (mkPts pa2 vbs2) rem1 hpull1 hstep (mkNextWp env)
    if let some (n1, p1, rem1, hpull1) ← pullExactPts aBase aOff stepB true Δs then
      let some (pa1, _, bs1) := ctx.isPtsTo? p1 | return none
      if let some (n2, p2, rem2, hpull2) ← pullExactPts aBase aOffNext stepB true rem1 then
        let some (pa2, _, bs2) := ctx.isPtsTo? p2 | return none
        let some ha1 ← v2ProveAddrEq addr pa1 | return none
        let some ha2 ← v2ProveAddrStepEq pa1 pa2 stepB | return none
        let some (_, h1) ← v2ProveListLen? bs1 | return none
        let some (_, h2) ← v2ProveListLen? bs2 | return none
        let hstep := mkAppN (mkConst cFull) (pfx ++ #[pa1, pa2, bs1, bs2, vbs1, vbs2, ha1, ha2, h1, h2, hv1, hv2])
        return ← applySp2 n1 n2 p1 p2 (mkPts pa1 vbs1) (mkPts pa2 vbs2) rem1 rem2 hpull1 hpull2 hstep (mkNextWp env)
    return none
  let mkV128 (bs : Expr) := mkApp (mkConst ``VDec.IR.Val.v128) (mkApp2 (mkConst ``Arm64.word128OfBytesLE) bs (mkNatLit 0))
  let mkI64 (bs : Expr) := mkApp (mkConst ``VDec.IR.Val.i64) (mkApp2 (mkConst ``Arm64.word64OfBytesLE) bs (mkNatLit 0))
  match op.consumeMData.getAppFnArgs with
  | (``VDec.IR.Op.pure, #[pOp, argIdxs]) =>
    let some idxs := v2ParseNatList argIdxs | return none
    let mut argVals : Array Expr := #[]
    for idx in idxs do
      let some v := envArr[idx]? | return none
      argVals := argVals.push v
    let symAddrCfg := mkApp (mkApp2 (mkConst ``VDec.V2.V2Arch.symAddr) (mkConst ``AtomSep.SepProp) (mkConst ``VDec.V2.arm64V2Arch)) cfg
    let (val', hv) ← v2SimpTiny dCtx sCtx (mkApp4 (mkConst ``VDec.IR.evalPureOp) symAddrCfg allocaBase pOp (v2MkValList argVals))
    let hstep := mkAppN (mkConst ``wpOps_fast_pure) (baseHdr ++ #[pOp, argIdxs, rest, env, val', K, hv])
    let nextQ := mkNextWp (consVal val' env)
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs nextQ)
    g.assign (ctx.mkApp ``AtomSep.IPM.EnvsEntails.conseq_goal #[Δp, Δs, Q, nextQ, hstep, nextMv])
    return some nextMv.mvarId!
  | (``VDec.IR.Op.load, #[w, signed, out64, addrIdx]) =>
    let some wBytes := v2MemWidthBytes? w | return none
    stepLoad1 addrIdx wBytes #[w, signed, out64] (mkApp4 (mkConst ``VDec.IR.decodeLoadVal) w signed out64)
      ``wpOps_fast_load ``wpOps_fast_load_slice
  | (``VDec.IR.Op.loadD, #[addrIdx]) =>
    stepLoad1 addrIdx 8 #[] (fun bs => mkApp (mkConst ``VDec.IR.Val.v128)
      (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 64) (mkNatLit 128) (mkApp2 (mkConst ``Arm64.word64OfBytesLE) bs (mkNatLit 0))))
      ``wpOps_fast_loadD ``wpOps_fast_loadD_slice
  | (``VDec.IR.Op.loadQ, #[addrIdx]) =>
    stepLoad1 addrIdx 16 #[] mkV128 ``wpOps_fast_loadQ ``wpOps_fast_loadQ_slice
  | (``VDec.IR.Op.loadPairQ, #[addrIdx]) =>
    stepLoadPair addrIdx 16 mkV128 ``wpOps_fast_loadPairQ_pair ``wpOps_fast_loadPairQ_slice
  | (``VDec.IR.Op.loadPair64, #[addrIdx]) =>
    stepLoadPair addrIdx 8 mkI64 ``wpOps_fast_loadPair64_pair ``wpOps_fast_loadPair64_slice
  | (``VDec.IR.Op.store, #[w, addrIdx, valIdx]) =>
    let some wBytes := v2MemWidthBytes? w | return none
    let some valVal := getEnvVal valIdx | return none
    stepStore1 addrIdx valIdx wBytes #[w] (mkApp2 (mkConst ``VDec.IR.encodeStoreVal) w valVal)
      ``wpOps_fast_store_uninit ``wpOps_fast_store_full ``wpOps_fast_store_slice true
  | (``VDec.IR.Op.storeD, #[addrIdx, valIdx]) =>
    let some addrVal := getEnvVal addrIdx | return none
    let some valVal := getEnvVal valIdx | return none
    let addr := v2EvalAs64 addrVal; let (aBase, aOff) := v2ParseAddrBaseOff addr
    let rawBs := mkApp (mkConst ``Arm64.leBytes64) (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 64) (mkApp (mkConst ``VDec.IR.Val.as128) valVal))
    let (vbs, hv) ← v2SimpTiny dCtx sCtx rawBs
    if let some (hName, p, rem, hpull) ← pullUninit aBase aOff 8 Δs then
      let some (pa, _) := ctx.isPtsToUninit? p | return none
      let some ha ← v2ProveAddrEq addr pa | return none
      return ← applySp1 hName p (mkPts pa vbs) rem hpull (mkAppN (mkConst ``wpOps_fast_storeD_uninit) (baseHdr ++ #[addrIdx, valIdx, rest, env, K, pa, vbs, ha, hv])) (mkNextWp env)
    return none
  | (``VDec.IR.Op.storeQ, #[addrIdx, valIdx]) =>
    let some valVal := getEnvVal valIdx | return none
    stepStore1 addrIdx valIdx 16 #[] (mkApp (mkConst ``Arm64.leBytes128) (mkApp (mkConst ``VDec.IR.Val.as128) valVal))
      ``wpOps_fast_storeQ_uninit ``wpOps_fast_storeQ_full ``wpOps_fast_storeQ_slice false
  | (``VDec.IR.Op.storePair64, #[addrIdx, v1Idx, v2Idx]) =>
    stepStorePair addrIdx v1Idx v2Idx 8 (fun v => mkApp (mkConst ``Arm64.leBytes64) (mkApp (mkConst ``VDec.IR.Val.as64) v))
      ``wpOps_fast_storePair64_u8 ``wpOps_fast_storePair64_u16 ``wpOps_fast_storePair64_full
  | (``VDec.IR.Op.storePairQ, #[addrIdx, v1Idx, v2Idx]) =>
    stepStorePair addrIdx v1Idx v2Idx 16 (fun v => mkApp (mkConst ``Arm64.leBytes128) (mkApp (mkConst ``VDec.IR.Val.as128) v))
      ``wpOps_fast_storePairQ_u16 ``wpOps_fast_storePairQ_u32 ``wpOps_fast_storePairQ_full
  | (``VDec.IR.Op.undef64, #[]) =>
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let nextBody := ctx.mkEnvsEntails Δp Δs (mkNextWp (consVal (mkApp (mkConst ``VDec.IR.Val.i64) (.bvar 0)) env))
    let nextMv ← mkFreshExprMVar (mkForall `_u .default bv64 nextBody)
    g.assign (mkAppN (mkConst ``wpOps_fast_undef64) (baseHdr ++ #[Δp, Δs, rest, env, K, nextMv]))
    let (_, g') ← nextMv.mvarId!.intro1
    return some g'
  | _ => return none

/-- Fast O(1)-per-op auto-stepper for `wpOpsG`. -/
elab "v2_auto_steps" : tactic => do
  let ctx := AtomSep.IPM.Engine.IpmCtx.ofOps AtomSep.IPM.Engine.atomSepIpmOps
  let (dCtx, sCtx) ← v2MkFastSimpCtx
  let mut g ← Lean.Elab.Tactic.getMainGoal
  for _ in [:500] do
    let some g' ← v2StepOneFast ctx dCtx sCtx g | break
    g := g'
  Lean.Elab.Tactic.replaceMainGoal [g]

theorem v2_pull_acc_step {Δs ΔR ΔR' : AtomSep.IPM.Env SepProp} {PA PB : SepProp}
    (hcur : Δs.interp = (PA ∗ ΔR.interp)) (hpull : ΔR.interp = (PB ∗ ΔR'.interp)) :
    Δs.interp = ((PA ∗ PB) ∗ ΔR'.interp) := by
  rw [hcur, hpull, sepConj_assoc]

theorem v2_pts_to_uninit (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact ptsTo_uninit_of_full addr bs

theorem v2_bupd_lift {P Q : SepProp} (h : P ⊢ Q) : P ⊢ |==> Q := h.trans (bupd_intro Q)

theorem v2_uninit_merge_entails {P1 P2 : SepProp} {a1 a2 : BitVec 64} {n1 n2 m : Nat}
    (h1 : P1 ⊢ ptsToUninit a1 n1) (h2 : P2 ⊢ ptsToUninit a2 n2)
    (ha : a1 + BitVec.ofNat 64 n1 = a2) (hm : n1 + n2 = m)
    (hle : (n1 + n2) - 18446744073709551616 = 0) :
    (P1 ∗ P2) ⊢ ptsToUninit a1 m := by
  subst hm; refine (sepConj_mono h1 h2).trans ?_
  rw [ptsToUninit_add (by omega), ha]; exact Entails.rfl

theorem v2_bupd_merge_uninit {P1 P2 : SepProp} {a1 a2 : BitVec 64} {n1 n2 m : Nat}
    (h1 : P1 ⊢ |==> ptsToUninit a1 n1) (h2 : P2 ⊢ |==> ptsToUninit a2 n2)
    (ha : a1 + BitVec.ofNat 64 n1 = a2) (hm : n1 + n2 = m)
    (hle : (n1 + n2) - 18446744073709551616 = 0) :
    (P1 ∗ P2) ⊢ |==> ptsToUninit a1 m := by
  subst hm; refine (AutoStatesFromEngine.bupd_sep h1 h2).trans (bupd_mono ?_)
  rw [ptsToUninit_add (by omega), ha]; exact Entails.rfl

private meta def v2UnfoldMemHead (ctx : AtomSep.IPM.Engine.IpmCtx) (p : Expr) :
    MetaM (Option (Bool × Expr × Nat × Expr)) := do
  let mut p' := p.consumeMData
  for _ in [:3] do
    match p'.getAppFn.constName? with
    | some ``U0 | some ``W0 | some ``Q0 | some ``P0
    | some ``AtomSep.ptsToU64 | some ``AtomSep.ptsToU128
    | some ``AtomSep.ptsToU32 | some ``AtomSep.ptsToU16 | some ``AtomSep.ptsToU8 =>
      if let some u ← unfoldDefinition? p' then p' := u.consumeMData else break
    | _ => break
  if let some (addr, lenE) := ctx.isPtsToUninit? p' then
    if let some n := v2ParseNatLit? lenE then
      return some (false, addr, n, mkApp (mkConst ``AtomSep.Entails.rfl) p')
  if let some (addr, dq, bs) := ctx.isPtsTo? p' then
    if dq.isAppOf ``AtomSep.Dfrac.full then
      if let some (n, hlen) ← v2ProveListLen? bs then
        return some (true, addr, n, mkApp4 (mkConst ``v2_pts_to_uninit) addr bs (mkNatLit n) hlen)
  return none

open AtomSep.IPM.Engine (IpmCtx parseEnvsEntailsCtx? pullEnvCtxBy? normIpmGoal) in
private meta def v2PullNamed? (ctx : IpmCtx) (ΔR : Expr) (nm : Ident) :
    MetaM (Option (String × Expr × Expr × Expr)) := do
  let exact := nm.getId.toString
  if let some res ← pullEnvCtxBy? ctx ΔR fun n _ => pure (n == exact) then
    return some res
  let bare := nm.getId.eraseMacroScopes.toString
  let strip (s : String) : String := match s.splitOn "._@" with | h :: _ => h | [] => s
  pullEnvCtxBy? ctx ΔR fun n _ => pure (strip n == bare)

open AtomSep.IPM.Engine (IpmCtx parseEnvsEntailsCtx? normIpmGoal) in
/-- Reclaim and contiguously merge any mix of `ptsTo _ .full _` and `ptsToUninit` hypotheses in O(k·depth). -/
elab "v2_reclaim " "[" names:ident* "]" " => " out:ident : tactic => do
  if names.isEmpty then throwError "v2_reclaim: expected at least one hypothesis"
  let ctx := IpmCtx.ofOps AtomSep.IPM.Engine.atomSepIpmOps
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (_, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | throwError "v2_reclaim: not an IPM goal"
    let mkUninit (a : Expr) (n : Nat) := mkApp2 (mkConst ``AtomSep.ptsToUninit) a (mkNatLit n)
    let mut ΔR := Δs
    let mut hcur := mkNatLit 0
    let mut pAcc := mkNatLit 0
    let mut baseAddr := mkNatLit 0
    let mut totLen : Nat := 0
    let mut usedBupd := false
    let mut hAcc := mkNatLit 0
    for i in [:names.size] do
      let target := names[i]!.getId.eraseMacroScopes.toString
      let some (_, p, rem, hpull) ← v2PullNamed? ctx ΔR names[i]!
        | throwError "v2_reclaim: spatial hypothesis '{target}' not found"
      let some (isBupd, addr, len, hPiece) ← v2UnfoldMemHead ctx p
        | throwError "v2_reclaim: '{target}' is not a known-length ptsTo/ptsToUninit: {p}"
      if i == 0 then
        hcur := hpull; pAcc := p; baseAddr := addr; totLen := len; usedBupd := isBupd; hAcc := hPiece
      else
        hcur := mkAppN (mkConst ``v2_pull_acc_step) #[Δs, ΔR, rem, pAcc, p, hcur, hpull]
        let some ha ← v2ProveAddrStepEq baseAddr addr totLen
          | throwError "v2_reclaim: '{target}' at {addr} not contiguous with {baseAddr} + {totLen}"
        let newLen := totLen + len
        if newLen > v2M64 then throwError "v2_reclaim: total length overflow"
        let hm ← mkEqRefl (mkNatLit newLen)
        let hle ← mkEqRefl (mkNatLit 0)
        if !usedBupd && !isBupd then
          hAcc := mkAppN (mkConst ``v2_uninit_merge_entails)
            #[pAcc, p, baseAddr, addr, mkNatLit totLen, mkNatLit len, mkNatLit newLen, hAcc, hPiece, ha, hm, hle]
        else
          let h1 := if usedBupd then hAcc else mkApp3 (mkConst ``v2_bupd_lift) pAcc (mkUninit baseAddr totLen) hAcc
          let h2 := if isBupd then hPiece else mkApp3 (mkConst ``v2_bupd_lift) p (mkUninit addr len) hPiece
          usedBupd := true
          hAcc := mkAppN (mkConst ``v2_bupd_merge_uninit)
            #[pAcc, p, baseAddr, addr, mkNatLit totLen, mkNatLit len, mkNatLit newLen, h1, h2, ha, hm, hle]
        pAcc := mkApp2 (mkConst ``AtomSep.sepConj) pAcc p
        totLen := newLen
      ΔR := rem
    let outP := mkUninit baseAddr totLen
    let outName := out.getId.eraseMacroScopes.toString
    let nextΔs := ctx.mkEnvMkNode ΔR (ctx.mkEnvLeaf (mkStrLit outName) outP)
    let nextMv ← mkFreshExprMVar (ctx.mkEnvsEntails Δp nextΔs Q)
    if !usedBupd then
      g.assign (ctx.mkApp ``AtomSep.IPM.EnvsEntails.elim_spatial_entails
        #[mkStrLit outName, Δp, Δs, ΔR, pAcc, outP, Q, hcur, hAcc, nextMv])
    else
      let inst ← synthInstance (ctx.mkApp ``AtomSep.IPM.ElimBupd #[Q])
      g.assign (ctx.mkApp ``AtomSep.IPM.EnvsEntails.elim_spatial_bupd_entails
        #[mkStrLit outName, Δp, Δs, ΔR, pAcc, outP, Q, inst, hcur, hAcc, nextMv])
    replaceMainGoal [← normIpmGoal nextMv.mvarId!]

end AutoEngine

macro "v2_block " blk:ident : tactic =>
  `(tactic| ((first | wp_block_hi | wp_block); (conv => arg -1; pattern (VDec.IR.BasicBlock.ops $blk); dsimp only [$blk:ident])))

macro "v2_block_hi " blk:ident : tactic =>
  `(tactic| (wp_block_hi; (conv => arg -1; pattern (VDec.IR.BasicBlock.ops $blk); dsimp only [$blk:ident])))

macro "v2_auto_ops " blk:ident : tactic =>
  `(tactic| (v2_block $blk; v2_auto_steps))

macro "v2_auto_ops_hi " blk:ident : tactic =>
  `(tactic| (v2_block_hi $blk; v2_auto_steps))

theorem ipm_split_acc_base (Δs : AtomSep.IPM.Env SepProp) :
    Δs.interp = (AtomSep.IPM.Env.empty.interp ∗ Δs.interp) := (emp_sepConj Δs.interp).symm

theorem ipm_split_acc_step (n : String) {Δs ΔL ΔR ΔR' : AtomSep.IPM.Env SepProp} {P : SepProp}
    (hcur : Δs.interp = (ΔL.interp ∗ ΔR.interp)) (hpull : ΔR.interp = (P ∗ ΔR'.interp)) :
    Δs.interp = ((AtomSep.IPM.Env.mkNode ΔL (.leaf n P)).interp ∗ ΔR'.interp) := by
  rw [hcur, hpull, AtomSep.IPM.Env.interp_mkNode, AtomSep.IPM.Env.interp]
  exact (sepConj_assoc ΔL.interp P ΔR'.interp).symm

open Lean Meta Elab Tactic in
open AtomSep.IPM.Engine (IpmCtx parseEnvsEntailsCtx? pullEnvCtxBy? normIpmGoal) in
/-- O(k · depth) replacement for `iSplitL [h1 ... hk]`. -/
elab "v2_splitL " "[" names:ident* "]" : tactic => do
  let ctx := IpmCtx.ofOps AtomSep.IPM.Engine.atomSepIpmOps
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (_, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | throwError "v2_splitL: not an IPM goal"
    let some (Q1, Q2) := ctx.isSepConj? Q | throwError "v2_splitL: not a separating conjunction"
    let mut ΔL := ctx.mkEnvEmpty; let mut ΔR := Δs
    let mut hcur := mkApp (mkConst ``ipm_split_acc_base) Δs
    for nm in names do
      let exact := nm.getId.toString
      let bare := nm.getId.eraseMacroScopes.toString
      let strip (s : String) : String := match s.splitOn "._@" with | h :: _ => h | [] => s
      let res? ← pullEnvCtxBy? ctx ΔR fun n _ => pure (n == exact)
      let res? ← match res? with
        | some r => pure (some r)
        | none => pullEnvCtxBy? ctx ΔR fun n _ => pure (strip n == bare)
      let some (hName, p, rem, hpull) := res?
        | throwError "v2_splitL: spatial hypothesis '{bare}' not found"
      hcur := mkAppN (mkConst ``ipm_split_acc_step) #[mkStrLit hName, Δs, ΔL, ΔR, rem, p, hcur, hpull]
      ΔL := ctx.mkEnvMkNode ΔL (ctx.mkEnvLeaf (mkStrLit hName) p); ΔR := rem
    let mv1 ← mkFreshExprMVar (ctx.mkEnvsEntails Δp ΔL Q1)
    let mv2 ← mkFreshExprMVar (ctx.mkEnvsEntails Δp ΔR Q2)
    g.assign (ctx.mkApp ``AtomSep.IPM.EnvsEntails.sepConj_intro #[Δp, Δs, ΔL, ΔR, Q1, Q2, hcur, mv1, mv2])
    replaceMainGoal [← normIpmGoal mv1.mvarId!, ← normIpmGoal mv2.mvarId!]

macro "v2_term " blk:ident : tactic =>
  `(tactic| (conv => arg -1; pattern (VDec.IR.BasicBlock.term $blk); whnf))

macro "v2_jump_fast" : tactic =>
  `(tactic| (
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
      (VDec.V2.wpTermG_jump (A := VDec.V2.arm64V2Arch)) ?_
    conv => arg -1; pattern (VDec.IR.envGetList _ _); repeat (whnf; congr; · whnf; rfl); try whnf))

macro "v2_step_jmp " blk:ident : tactic =>
  `(tactic| (v2_auto_ops $blk; v2_term $blk; v2_jump_fast))

macro "v2_step_jmp_hi " blk:ident : tactic =>
  `(tactic| (v2_auto_ops_hi $blk; v2_term $blk; v2_jump_fast))

macro "v2_step_br " blk:ident : tactic =>
  `(tactic| (v2_auto_ops $blk; v2_term $blk))

macro "v2_step_br_hi " blk:ident : tactic =>
  `(tactic| (v2_auto_ops_hi $blk; v2_term $blk))


/-! ## 6. Pure Byte-Slice Engine & Shared `Ok` Epilogue (`B429..B432`, `B301`) -/

theorem bv64_add_eq_of_eq {a b c : BitVec 64} (h : b = c) : a + b = a + c :=
  congrArg (a + ·) h

theorem list_headD_eq_getD0 {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by
  cases l <;> rfl

theorem zext64_zext32_8 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b) = BitVec.zeroExtend 64 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8 <;> simp [BitVec.zeroExtend, hi, h8]

theorem zext64_1_32 : BitVec.zeroExtend 64 1#32 = 1#64 := by decide

theorem trunc8_word64_1byte (b : BitVec 8) : (word64OfBytesLE [b] 0).truncate 8 = b := by
  revert b; decide

theorem headD_readSlice1_eq_trunc8 (src : List (BitVec 8)) (h : 1 ≤ src.length) :
    (readSlice src 0 1).headD 0#8 = (word64OfBytesLE (readSlice src 0 1) 0).truncate 8 := by
  cases src with
  | nil => simp at h
  | cons b _ => exact (trunc8_word64_1byte b).symm

theorem readSlice_append_left {xs ys : List (BitVec 8)} {off len : Nat}
    (h : off + len ≤ xs.length) : readSlice (xs ++ ys) off len = readSlice xs off len := by
  unfold readSlice
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem readSlice_append_right {xs ys : List (BitVec 8)} {off len : Nat}
    (h : xs.length ≤ off) : readSlice (xs ++ ys) off len = readSlice ys (off - xs.length) len := by
  unfold readSlice; rw [List.drop_append, List.drop_of_length_le h, List.nil_append]

theorem leBytes64_word64_exact (bs : List (BitVec 8)) (h : bs.length = 8) :
    bs = leBytes64 (word64OfBytesLE bs 0) := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem leBytes128_word128_exact (bs : List (BitVec 8)) (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem ptsTo_bytes8_eq_u64 (addr : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo addr .full bs ⊢ ptsTo addr .full (leBytes64 (word64OfBytesLE bs 0)) := by
  rw [← leBytes64_word64_exact bs h]; exact Entails.rfl

theorem byte0_append_drop1_u64 (w : BitVec 64) :
    [w.truncate 8] ++ (leBytes64 w).drop 1 = leBytes64 w := by
  have h0 : w.truncate 8 = w.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  unfold leBytes64; simp only [List.drop, h0, List.singleton_append]

theorem writeSlice_take_exact (xs ys : List (BitVec 8)) (off : Nat)
    (h : off + ys.length ≤ xs.length) :
    (writeSlice xs off ys).take (off + ys.length) = xs.take off ++ ys := by
  unfold writeSlice
  rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp)]

private theorem getElem_readSlice {bs : List (BitVec 8)} {off len i : Nat}
    (hb : off + len ≤ bs.length) (hi : i < (readSlice bs off len).length) :
    (readSlice bs off len)[i]'hi = bs[off + i]'(by rw [readSlice_length hb] at hi; omega) := by
  simp [readSlice]

private theorem getElem_writeSlice {xs ys : List (BitVec 8)} {off i : Nat}
    (hb : off + ys.length ≤ xs.length) (hi : i < (writeSlice xs off ys).length) :
    (writeSlice xs off ys)[i]'hi =
      if h1 : i < off then xs[i]'(by rw [writeSlice_length_eq hb] at hi; omega)
      else if h2 : i < off + ys.length then ys[i - off]'(by omega)
      else xs[i]'(by rw [writeSlice_length_eq hb] at hi; omega) := by
  have hx : i < xs.length := by rwa [writeSlice_length_eq hb] at hi
  have ht : (xs.take off).length = off := by rw [List.length_take]; omega
  unfold writeSlice at hi ⊢
  by_cases h1 : i < off
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by rw [List.length_append, ht]; omega),
      List.getElem_append_left (by omega), List.getElem_take]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i < off + ys.length
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [List.length_append, ht]; omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [List.length_append, ht]; omega), List.getElem_drop]
      congr 1; rw [List.length_append, ht]; omega

private theorem x28_bytes7_eq (w : BitVec 64) :
    leBytes32 (w.truncate 32) ++ leBytes16 (((w >>> 32).truncate 32).truncate 16) ++
      [(((w >>> 48).truncate 32).truncate 8)] = (leBytes64 w).take 7 := by
  simp only [leBytes32, leBytes16, leBytes64, List.take, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i
     by_cases hi : i < 8
     · simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight, hi,
         show i < 16 by omega, show i < 32 by omega, show 8 + i < 16 by omega,
         show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega,
         show 32 + (8 + i) = 40 + i by omega]
     · simp [BitVec.truncate_eq_setWidth, hi])

private theorem ws_sret78 (bs8 s360 : List (BitVec 8)) (x21 : BitVec 64)
    (hbs8 : bs8.length = 8) (hs360 : s360.length = 48) :
    writeSlice (writeSlice (bs8 ++ readSlice s360 39 8) 1 (readSlice s360 32 8)) 0 [x21.truncate 8] =
      [x21.truncate 8] ++ readSlice s360 32 15 := by
  have h16 : (bs8 ++ readSlice s360 39 8).length = 16 := by
    simp [hbs8, readSlice_length (by omega : 39 + 8 ≤ s360.length)]
  have hl1 : (writeSlice (bs8 ++ readSlice s360 39 8) 1 (readSlice s360 32 8)).length = 16 :=
    (writeSlice_length_eq (by rw [h16, readSlice_length (by omega)]; omega)).trans h16
  have hl2 : (writeSlice (writeSlice (bs8 ++ readSlice s360 39 8) 1 (readSlice s360 32 8)) 0 [x21.truncate 8]).length = 16 :=
    (writeSlice_length_eq (by rw [hl1]; simp)).trans hl1
  apply List.ext_getElem
  · rw [hl2, List.length_append, List.length_singleton, readSlice_length (by omega)]
  · intro i hL hR
    rw [getElem_writeSlice (by rw [hl1]; simp) hL]
    rcases i with _ | j
    · simp
    · simp only [Nat.not_lt_zero, ↓reduceDIte, List.length_singleton, show ¬ j + 1 < 0 + 1 by omega]
      rw [getElem_writeSlice (by rw [h16, readSlice_length (by omega)]; omega)]
      simp only [show ¬ j + 1 < 1 by omega, ↓reduceDIte, readSlice_length (by omega : 32 + 8 ≤ s360.length)]
      by_cases h9 : j + 1 < 9
      · simp only [show j + 1 < 1 + 8 by omega, ↓reduceDIte]
        rw [getElem_readSlice (by omega), List.getElem_append_right (by simp), getElem_readSlice (by omega)]
        simp
      · simp only [show ¬ j + 1 < 1 + 8 by omega, ↓reduceDIte]
        rw [List.getElem_append_right (by omega), getElem_readSlice (by omega),
          List.getElem_append_right (by simp), getElem_readSlice (by omega)]
        congr 1; simp [hbs8]; omega

private theorem ws_sret90 (bs24 s360 : List (BitVec 8)) (b0 : BitVec 8)
    (hbs24 : bs24.length = 24) (hs360 : s360.length = 48) :
    writeSlice (writeSlice (writeSlice bs24 1 (readSlice s360 0 16)) 16 (readSlice s360 15 8)) 0 [b0] =
      [b0] ++ s360.take 23 := by
  have hl1 : (writeSlice bs24 1 (readSlice s360 0 16)).length = 24 :=
    (writeSlice_length_eq (by rw [hbs24, readSlice_length (by omega)]; omega)).trans hbs24
  have hl2 : (writeSlice (writeSlice bs24 1 (readSlice s360 0 16)) 16 (readSlice s360 15 8)).length = 24 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)])).trans hl1
  have hl3 : (writeSlice (writeSlice (writeSlice bs24 1 (readSlice s360 0 16)) 16 (readSlice s360 15 8)) 0 [b0]).length = 24 :=
    (writeSlice_length_eq (by rw [hl2]; simp)).trans hl2
  apply List.ext_getElem
  · rw [hl3, List.length_append, List.length_singleton, List.length_take, hs360]; decide
  · intro i hL hR
    rw [getElem_writeSlice (by rw [hl2]; simp) hL]
    rcases i with _ | j
    · simp
    · simp only [Nat.not_lt_zero, ↓reduceDIte, List.length_singleton, show ¬ j + 1 < 0 + 1 by omega]
      rw [getElem_writeSlice (by rw [hl1, readSlice_length (by omega)])]
      by_cases h16 : j + 1 < 16
      · simp only [h16, ↓reduceDIte]
        rw [getElem_writeSlice (by rw [hbs24, readSlice_length (by omega)]; omega)]
        simp only [show ¬ j + 1 < 1 by omega, ↓reduceDIte, readSlice_length (by omega : 0 + 16 ≤ s360.length),
          show j + 1 < 1 + 16 by omega]
        rw [getElem_readSlice (by omega), List.getElem_append_right (by simp), List.getElem_take]
        simp
      · simp only [h16, ↓reduceDIte, readSlice_length (by omega : 15 + 8 ≤ s360.length),
          show j + 1 < 16 + 8 by rw [hl3] at hL; omega]
        rw [getElem_readSlice (by omega), List.getElem_append_right (by simp), List.getElem_take]
        congr 1; simp; omega

private theorem ws_sret218 (bs24 s250 : List (BitVec 8)) (b0 : BitVec 8)
    (hbs24 : bs24.length = 24) (hs250 : s250.length = 264) :
    writeSlice (writeSlice (writeSlice bs24 0 [b0]) 16 (readSlice s250 15 8)) 1 (readSlice s250 0 16) =
      [b0] ++ s250.take 23 := by
  have hl1 : (writeSlice bs24 0 [b0]).length = 24 :=
    (writeSlice_length_eq (by rw [hbs24]; simp)).trans hbs24
  have hl2 : (writeSlice (writeSlice bs24 0 [b0]) 16 (readSlice s250 15 8)).length = 24 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)])).trans hl1
  have hl3 : (writeSlice (writeSlice (writeSlice bs24 0 [b0]) 16 (readSlice s250 15 8)) 1 (readSlice s250 0 16)).length = 24 :=
    (writeSlice_length_eq (by rw [hl2, readSlice_length (by omega)]; omega)).trans hl2
  apply List.ext_getElem
  · rw [hl3, List.length_append, List.length_singleton, List.length_take, hs250]; decide
  · intro i hL hR
    rw [getElem_writeSlice (by rw [hl2, readSlice_length (by omega)]; omega) hL]
    rcases i with _ | j
    · simp only [Nat.zero_lt_one, ↓reduceDIte]
      rw [getElem_writeSlice (by rw [hl1, readSlice_length (by omega)])]
      simp only [show (0 : Nat) < 16 by decide, ↓reduceDIte]
      rw [getElem_writeSlice (by rw [hbs24]; simp)]
      simp
    · simp only [show ¬ j + 1 < 1 by omega, ↓reduceDIte, readSlice_length (by omega : 0 + 16 ≤ s250.length)]
      by_cases h17 : j + 1 < 17
      · simp only [show j + 1 < 1 + 16 by omega, ↓reduceDIte]
        rw [getElem_readSlice (by omega), List.getElem_append_right (by simp), List.getElem_take]
        simp
      · simp only [show ¬ j + 1 < 1 + 16 by omega, ↓reduceDIte]
        rw [getElem_writeSlice (by rw [hl1, readSlice_length (by omega)])]
        simp only [show ¬ j + 1 < 16 by omega, ↓reduceDIte, readSlice_length (by omega : 15 + 8 ≤ s250.length),
          show j + 1 < 16 + 8 by rw [hl3] at hL; omega]
        rw [getElem_readSlice (by omega), List.getElem_append_right (by simp), List.getElem_take]
        congr 1; simp; omega

theorem ws_copy24_overlap (u24 s : List (BitVec 8)) (hu : u24.length = 24) (hs : 24 ≤ s.length) :
    writeSlice (writeSlice (writeSlice u24 0 [s.getD 0 0#8]) 1 (readSlice s 1 16)) 16 (readSlice s 16 8) =
      readSlice s 0 24 := by
  have hl1 : (writeSlice u24 0 [s.getD 0 0#8]).length = 24 :=
    (writeSlice_length_eq (by rw [hu]; simp)).trans hu
  have hl2 : (writeSlice (writeSlice u24 0 [s.getD 0 0#8]) 1 (readSlice s 1 16)).length = 24 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)]; omega)).trans hl1
  have hl3 : (writeSlice (writeSlice (writeSlice u24 0 [s.getD 0 0#8]) 1 (readSlice s 1 16)) 16 (readSlice s 16 8)).length = 24 :=
    (writeSlice_length_eq (by rw [hl2, readSlice_length (by omega)])).trans hl2
  apply List.ext_getElem
  · rw [hl3, readSlice_length (by omega)]
  · intro i hL hR
    rw [getElem_writeSlice (by rw [hl2, readSlice_length (by omega)]) hL,
      getElem_readSlice (by omega) hR]
    by_cases h16 : i < 16
    · simp only [h16, ↓reduceDIte]
      rw [getElem_writeSlice (by rw [hl1, readSlice_length (by omega)]; omega)]
      rcases i with _ | j
      · simp only [Nat.zero_lt_one, ↓reduceDIte]
        rw [getElem_writeSlice (by rw [hu]; simp)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < s.length)]
      · simp only [show ¬ j + 1 < 1 by omega, ↓reduceDIte, readSlice_length (by omega : 1 + 16 ≤ s.length),
          show j + 1 < 1 + 16 by omega]
        rw [getElem_readSlice (by omega)]; congr 1; omega
    · simp only [h16, ↓reduceDIte, readSlice_length (by omega : 16 + 8 ≤ s.length),
        show i < 16 + 8 by rw [hl3] at hL; omega]
      rw [getElem_readSlice (by omega)]; congr 1; omega

theorem copy24_b1_q16_u8 (dst24 src : List (BitVec 8))
    (hdst : dst24.length = 24) (hsrc : 24 ≤ src.length) :
    writeSlice
      (writeSlice
        (writeSlice dst24 0 [(word64OfBytesLE (readSlice src 0 1) 0).truncate 8])
        1 (leBytes128 (word128OfBytesLE (readSlice src 1 16) 0)))
      16 (leBytes64 (word64OfBytesLE (readSlice src 16 8) 0)) = src.take 24 := by
  have hb0 : (word64OfBytesLE (readSlice src 0 1) 0).truncate 8 = src.getD 0 0#8 := by
    cases src with | nil => simp at hsrc | cons b _ => exact trunc8_word64_1byte b
  rw [hb0, leBytes128_word128_readSlice16 src 1 (by omega), leBytes64_word64_readSlice8 src 16 (by omega)]
  exact ws_copy24_overlap dst24 src hdst hsrc

theorem ws_s360_lo_take23 (u24 s : List (BitVec 8)) (off : Nat)
    (hu : u24.length = 24) (hs : off + 23 ≤ s.length) :
    (writeSlice (writeSlice u24 0 (readSlice s off 16)) 15 (readSlice s (off + 15) 8)).length = 24 ∧
    (writeSlice (writeSlice u24 0 (readSlice s off 16)) 15 (readSlice s (off + 15) 8)).take 23 =
      readSlice s off 23 := by
  have hl1 : (writeSlice u24 0 (readSlice s off 16)).length = 24 :=
    (writeSlice_length_eq (by rw [hu, readSlice_length (by omega)]; decide)).trans hu
  have hl2 : (writeSlice (writeSlice u24 0 (readSlice s off 16)) 15 (readSlice s (off + 15) 8)).length = 24 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)]; decide)).trans hl1
  refine ⟨hl2, List.ext_getElem (by simp [hl2, readSlice_length hs]) fun i hL hR => ?_⟩
  rw [List.getElem_take, getElem_writeSlice (by rw [hl1, readSlice_length (by omega)]; decide),
    getElem_readSlice hs hR]
  by_cases h15 : i < 15
  · simp only [h15, ↓reduceDIte]
    rw [getElem_writeSlice (by rw [hu, readSlice_length (by omega)]; omega)]
    simp only [Nat.not_lt_zero, ↓reduceDIte, readSlice_length (by omega : off + 16 ≤ s.length),
      show i < 0 + 16 by omega]
    rw [getElem_readSlice (by omega)]; simp
  · simp only [h15, ↓reduceDIte, readSlice_length (by omega : off + 15 + 8 ≤ s.length),
      show i < 15 + 8 by rw [readSlice_length hs] at hR; omega]
    rw [getElem_readSlice (by omega)]; congr 1; omega

theorem ws_s360_hi_take15 (u16 s : List (BitVec 8)) (off : Nat)
    (hu : u16.length = 16) (hs : off + 15 ≤ s.length) :
    (writeSlice (writeSlice u16 0 (readSlice s off 8)) 7 (readSlice s (off + 7) 8)).length = 16 ∧
    (writeSlice (writeSlice u16 0 (readSlice s off 8)) 7 (readSlice s (off + 7) 8)).take 15 =
      readSlice s off 15 := by
  have hl1 : (writeSlice u16 0 (readSlice s off 8)).length = 16 :=
    (writeSlice_length_eq (by rw [hu, readSlice_length (by omega)]; omega)).trans hu
  have hl2 : (writeSlice (writeSlice u16 0 (readSlice s off 8)) 7 (readSlice s (off + 7) 8)).length = 16 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)]; omega)).trans hl1
  refine ⟨hl2, List.ext_getElem (by simp [hl2, readSlice_length hs]) fun i hL hR => ?_⟩
  rw [List.getElem_take, getElem_writeSlice (by rw [hl1, readSlice_length (by omega)]; omega),
    getElem_readSlice hs hR]
  by_cases h7 : i < 7
  · simp only [h7, ↓reduceDIte]
    rw [getElem_writeSlice (by rw [hu, readSlice_length (by omega)]; omega)]
    simp only [Nat.not_lt_zero, ↓reduceDIte, readSlice_length (by omega : off + 8 ≤ s.length),
      show i < 0 + 8 by omega]
    rw [getElem_readSlice (by omega)]; simp
  · simp only [h7, ↓reduceDIte, readSlice_length (by omega : off + 7 + 8 ≤ s.length),
      show i < 7 + 8 by rw [readSlice_length hs] at hR; omega]
    rw [getElem_readSlice (by omega)]; congr 1; omega

theorem ws_s360_hi_take15_rev (u16 s : List (BitVec 8)) (off : Nat)
    (hu : u16.length = 16) (hs : off + 15 ≤ s.length) :
    (writeSlice (writeSlice u16 7 (readSlice s (off + 7) 8)) 0 (readSlice s off 8)).length = 16 ∧
    (writeSlice (writeSlice u16 7 (readSlice s (off + 7) 8)) 0 (readSlice s off 8)).take 15 =
      readSlice s off 15 := by
  have hl1 : (writeSlice u16 7 (readSlice s (off + 7) 8)).length = 16 :=
    (writeSlice_length_eq (by rw [hu, readSlice_length (by omega)]; omega)).trans hu
  have hl2 : (writeSlice (writeSlice u16 7 (readSlice s (off + 7) 8)) 0 (readSlice s off 8)).length = 16 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)]; omega)).trans hl1
  refine ⟨hl2, List.ext_getElem (by simp [hl2, readSlice_length hs]) fun i hL hR => ?_⟩
  rw [List.getElem_take, getElem_writeSlice (by rw [hl1, readSlice_length (by omega)]; omega),
    getElem_readSlice hs hR]
  simp only [Nat.not_lt_zero, ↓reduceDIte, readSlice_length (by omega : off + 8 ≤ s.length)]
  by_cases h8 : i < 8
  · simp only [show i < 0 + 8 by omega, ↓reduceDIte]
    rw [getElem_readSlice (by omega)]; simp
  · simp only [show ¬ i < 0 + 8 by omega, ↓reduceDIte]
    rw [getElem_writeSlice (by rw [hu, readSlice_length (by omega)]; omega)]
    simp only [show ¬ i < 7 by omega, ↓reduceDIte, readSlice_length (by omega : off + 7 + 8 ≤ s.length),
      show i < 7 + 8 by rw [readSlice_length hs] at hR; omega]
    rw [getElem_readSlice (by omega)]; congr 1; omega

theorem ws_s360_lo_rev_take23 (u24 : List (BitVec 8)) (bs : List (BitVec 8)) (off : Nat)
    (hu : u24.length = 24) (hbnd : off + 23 ≤ bs.length) :
    (writeSlice (writeSlice u24 15 (leBytes64 (word64OfBytesLE (readSlice bs (off + 15) 8) 0)))
      0 (leBytes128 (word128OfBytesLE (readSlice bs off 16) 0))).take 23 =
      readSlice bs off 23 := by
  rw [leBytes64_word64_readSlice8 bs (off + 15) (by omega),
    leBytes128_word128_readSlice16 bs off (by omega)]
  have hl1 : (writeSlice u24 15 (readSlice bs (off + 15) 8)).length = 24 :=
    (writeSlice_length_eq (by rw [hu, readSlice_length (by omega)]; omega)).trans hu
  have hl2 : (writeSlice (writeSlice u24 15 (readSlice bs (off + 15) 8)) 0 (readSlice bs off 16)).length = 24 :=
    (writeSlice_length_eq (by rw [hl1, readSlice_length (by omega)]; omega)).trans hl1
  apply List.ext_getElem (by simp [hl2, readSlice_length hbnd])
  intro i hL hR
  rw [List.getElem_take, getElem_writeSlice (by rw [hl1, readSlice_length (by omega)]; omega),
    getElem_readSlice hbnd hR]
  simp only [Nat.not_lt_zero, ↓reduceDIte, readSlice_length (by omega : off + 16 ≤ bs.length)]
  by_cases h16 : i < 16
  · simp only [show i < 0 + 16 by omega, ↓reduceDIte]
    rw [getElem_readSlice (by omega)]; simp
  · simp only [show ¬ i < 0 + 16 by omega, ↓reduceDIte]
    rw [getElem_writeSlice (by rw [hu, readSlice_length (by omega)]; decide)]
    simp only [show ¬ i < 15 by omega, ↓reduceDIte, readSlice_length (by omega : off + 15 + 8 ≤ bs.length),
      show i < 15 + 8 by rw [readSlice_length hbnd] at hR; omega]
    rw [getElem_readSlice (by omega)]; congr 1; omega

theorem v2_copy23_take23 (u24 bs : List (BitVec 8)) (off : Nat) (hu24 : u24.length = 24)
    (hbnd : off + 23 ≤ bs.length) :
    let b := writeSlice (writeSlice u24 0 (leBytes128 (word128OfBytesLE (readSlice bs off 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice bs (off + 15) 8) 0))
    b.length = 24 ∧ b.take 23 = readSlice bs off 23 := by
  dsimp only
  rw [leBytes128_word128_readSlice16 bs off (by omega), leBytes64_word64_readSlice8 bs (off + 15) (by omega)]
  exact ws_s360_lo_take23 u24 bs off hu24 hbnd

theorem v2_copy15_rev (u16 bs : List (BitVec 8)) (off : Nat) (hu16 : u16.length = 16)
    (hbnd : off + 15 ≤ bs.length) :
    let b := writeSlice (writeSlice u16 7 (leBytes64 (word64OfBytesLE (readSlice bs (off + 7) 8) 0)))
      0 (leBytes64 (word64OfBytesLE (readSlice bs off 8) 0))
    b.length = 16 ∧ b.take 15 = readSlice bs off 15 := by
  dsimp only
  rw [leBytes64_word64_readSlice8 bs (off + 7) (by omega), leBytes64_word64_readSlice8 bs off (by omega)]
  exact ws_s360_hi_take15_rev u16 bs off hu16 hbnd

theorem copy23_q16_u8_ov15 (u24 xs : List (BitVec 8)) (hu24 : u24.length = 24) (hxs : 24 ≤ xs.length) :
    let b := writeSlice (writeSlice u24 0 (leBytes128 (word128OfBytesLE (readSlice xs 1 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice xs 16 8) 0))
    b.length = 24 ∧ readSlice b 0 16 = readSlice xs 1 16 ∧ readSlice b 15 8 = readSlice xs 16 8 := by
  intro b
  obtain ⟨hl, ht⟩ := v2_copy23_take23 u24 xs 1 hu24 (by omega)
  refine ⟨hl, ?_, ?_⟩
  · unfold readSlice at ht ⊢; rw [List.drop_zero]
    have h := congrArg (List.take 16) ht
    rw [List.take_take, List.take_take] at h; exact h
  · unfold readSlice at ht ⊢
    have h := congrArg (List.drop 15) ht
    rw [List.drop_take, List.drop_take, List.drop_drop] at h; exact h

@[expose] def mkOk429Regs
    (x9 x28 x1 x0 x2 x27 x20 x18 : BitVec 64) (v3 : BitVec 128)
    (x12 x30 x16 x7 x13 x15 x4 x5 x11 x24 x10 x14 x3 x6 x21 x26 x22 x17 : BitVec 64)
    (v4 : BitVec 128) : MachineRegs :=
  { (default : MachineRegs) with
    x0 := x0, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
    x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14, x15 := x15,
    x16 := x16, x17 := x17, x18 := x18, x20 := x20, x21 := x21, x22 := x22, x24 := x24,
    x26 := x26, x27 := x27, x28 := x28, x30 := x30,
    simd := { (default : SimdRegs) with v3 := v3, v4 := v4 } }

@[expose] def V2SretWritten (sretPtr : BitVec 64) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) : SepProp :=
  ptsToU64 sretPtr .full rb.x20 ∗
  ptsToU64 (sretPtr + 0x08#64) .full rb.x18 ∗
  ptsToU64 (sretPtr + 0x10#64) .full rb.x9 ∗
  ptsToU64 (sretPtr + 0x18#64) .full rb.x12 ∗
  ptsToU64 (sretPtr + 0x20#64) .full rb.x30 ∗
  ptsToU64 (sretPtr + 0x28#64) .full rb.x16 ∗
  ptsToU64 (sretPtr + 0x30#64) .full rb.x7 ∗
  ptsToU64 (sretPtr + 0x38#64) .full rb.x13 ∗
  ptsToU64 (sretPtr + 0x40#64) .full rb.x15 ∗
  ptsToU64 (sretPtr + 0x48#64) .full rb.x1 ∗
  ptsToU64 (sretPtr + 0x50#64) .full rb.x0 ∗
  ptsToU64 (sretPtr + 0x58#64) .full rb.x3 ∗
  ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ∗
  ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) ∗
  ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
  ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗
  ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
  ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20) ∗
  ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗
  ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
  ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗
  ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
  ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗
  ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗
  ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗
  ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗
  ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗
  ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗
  ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗
  ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14 ∗
  ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗
  ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗
  ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) ∗
  ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
  ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
  ptsTo (sretPtr + 0x230#64) .full s100 ∗
  ptsTo (sretPtr + 0x378#64) .full s770

theorem v2_sret_pack_enc008 (blk : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4) :
    (V2SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      PolyEncCoreHeap blk enc core388) ⊢
      (ptsToU64 sretPtr .full rb.x20 ∗ PolyEncoderOwn blk (sretPtr + 0x08#64) .full enc ∗
        ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗ ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗
        ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗ ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗
        ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗ ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗
        ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗ ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗
        ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗ ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗
        ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14 ∗ ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗
        ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗ ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) ∗
        ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
        ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
        ptsTo (sretPtr + 0x230#64) .full s100 ∗ ptsTo (sretPtr + 0x378#64) .full s770) := by
  have henc := pack_polyEncoder_at_008 blk sretPtr rb bbc s250 s360 enc core388 pad4 hsret hs250 hs360 hcore hpad4 htag hbytes
  dsimp only [V2SretWritten]
  iStart as [[h00 [h08 [h10 [h18 [h20 [h28 [h30 [h38 [h40 [h48 [h50 [h58 [h60 [h68 [h78 [h88 [h90 [ha8 [h190 rest]]]]]]]]]]]]]]]]]]] hcoreE]
  iFrame [h00 rest]
  iApply (henc); iFrame!

theorem v2_sret_pack_enc000 (blk : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hx20 : rb.x20 = polyEncTag64 enc)
    (hbytes : leBytes64 rb.x18 ++ sretBytes010_190 rb bbc s250 s360 = core388 ++ pad4) :
    (V2SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      PolyEncCoreHeap blk enc core388) ⊢
      (StatesDefs.PolyEncoderTag64Own blk sretPtr .full enc ∗
        ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗ ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
        ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗ ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
        ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗ ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗
        ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗ ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗
        ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗ ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗
        ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗ ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14 ∗
        ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗ ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗
        ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) ∗ ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
        ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
        ptsTo (sretPtr + 0x230#64) .full s100 ∗ ptsTo (sretPtr + 0x378#64) .full s770) := by
  have henc := pack_polyEncoderTag64_at_000 blk sretPtr rb bbc s250 s360 enc core388 pad4 hsret hs250 hs360 hcore hpad4 hx20 hbytes
  dsimp only [V2SretWritten]
  iStart as [[h00 [h08 [h10 [h18 [h20 [h28 [h30 [h38 [h40 [h48 [h50 [h58 [h60 [h68 [h78 [h88 [h90 [ha8 rest]]]]]]]]]]]]]]]]]] hcoreE]
  iFrame [rest]
  iApply (henc); iFrame!

@[expose] def ptsToQChunks (dst : BitVec 64) (bs : List (BitVec 8)) (off : Nat) : Nat → SepProp
  | 0 => emp
  | 1 => ptsTo (dst + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (readSlice bs off 16) 0))
  | n + 1 =>
      ptsTo (dst + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (readSlice bs off 16) 0)) ∗
      ptsToQChunks dst bs (off + 16) n

theorem ptsToQChunks_entails (dst : BitVec 64) (bs : List (BitVec 8)) (off n : Nat)
    (hn : 0 < n) (hb : off + 16 * n ≤ bs.length) (h64 : 16 * n ≤ 2 ^ 64 := by omega) :
    ptsToQChunks dst bs off n ⊢ ptsTo (dst + BitVec.ofNat 64 off) .full (readSlice bs off (16 * n)) := by
  induction n generalizing off with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      unfold ptsToQChunks; rw [leBytes128_word128_readSlice16 bs off (by omega)]; exact Entails.rfl
    | succ m =>
      change (ptsTo (dst + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (readSlice bs off 16) 0)) ∗
        ptsToQChunks dst bs (off + 16) (m + 1)) ⊢ _
      refine (sepConj_mono Entails.rfl (ih (off + 16) (by omega) (by omega) (by omega))).trans ?_
      rw [leBytes128_word128_readSlice16 bs off (by omega)]
      apply Entails.of_eq
      rw [merge_pts_off (base := dst) (o1 := off) (o2 := off + 16) (n1 := 16) (n2 := 16 * (m + 1)) _ _
        (readSlice_length (by omega)) (readSlice_length (by omega)) rfl (by omega),
        readSlice_adj_append bs off 16 (16 * (m + 1)) (by omega)]
      congr 2; omega

@[expose] def V2OkStageOwn (allocaBase : Nat → BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) : SepProp :=
  ptsTo (allocaBase 0 + 140#64) .full b94 ∗
  ptsTo (allocaBase 0 + 160#64) .full (leBytes64 wa8) ∗
  ptsTo (allocaBase 0 + 180#64) .full bbc ∗
  ptsTo (allocaBase 0 + 184#64) .full (leBytes64 wc0) ∗
  ptsTo (allocaBase 0 + 208#64) .full (leBytes64 wd8) ∗
  ptsTo (allocaBase 0 + 232#64) .full (leBytes64 wf0) ∗
  ptsTo (allocaBase 0 + 248#64) .full s100 ∗
  ptsTo (allocaBase 0 + 584#64) .full s250 ∗
  ptsTo (allocaBase 0 + 856#64) .full s360 ∗
  ptsTo (allocaBase 0 + 1896#64) .full s770 ∗
  ptsTo (allocaBase 1) .full (leBytes64 w918)

@[expose] def V2OkStageGaps (a0 : BitVec 64) : SepProp :=
  ptsToUninit a0 140 ∗ ptsToUninit (a0 + 144#64) 16 ∗ ptsToUninit (a0 + 168#64) 12 ∗
  ptsToUninit (a0 + 192#64) 16 ∗ ptsToUninit (a0 + 216#64) 16 ∗ ptsToUninit (a0 + 240#64) 8 ∗
  ptsToUninit (a0 + 576#64) 8 ∗ ptsToUninit (a0 + 848#64) 8 ∗
  ptsToUninit (a0 + 904#64) 992 ∗ ptsToUninit (a0 + 1936#64) 376

theorem split_alloca0_okStage (a0 : BitVec 64) :
    ptsToUninit a0 2312 =
      (V2OkStageGaps a0 ∗
        ptsToUninit (a0 + 140#64) 4 ∗ ptsToUninit (a0 + 160#64) 8 ∗
        ptsToUninit (a0 + 180#64) 4 ∗ ptsToUninit (a0 + 184#64) 8 ∗
        ptsToUninit (a0 + 208#64) 8 ∗ ptsToUninit (a0 + 232#64) 8 ∗
        ptsToUninit (a0 + 248#64) 328 ∗ ptsToUninit (a0 + 584#64) 264 ∗
        ptsToUninit (a0 + 856#64) 48 ∗ ptsToUninit (a0 + 1896#64) 40) := by
  have h1 := ptsToUninit_0_eq_list a0
    [140, 4, 16, 8, 12, 4, 8, 16, 8, 16, 8, 8, 328, 8, 264, 8, 48, 992, 40, 376] (by decide)
  v2_unfold_list h1; rw [h1]; dsimp only [V2OkStageGaps]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem v2OkStage_reclaim (allocaBase : Nat → BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 328) (hs250 : s250.length = 264)
    (hs360 : s360.length = 48) (hs770 : s770.length = 40) :
    (V2OkStageGaps (allocaBase 0) ∗
      V2OkStageOwn allocaBase b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918) ⊢
      |==> (ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) := by
  dsimp only [V2OkStageOwn]
  iStart as [hgaps [h94 [ha8 [hbc [hc0 [hd8 [hf0 [h100 [h250 [h360 [h770 h918]]]]]]]]]]]
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 140#64) b94) with [h94] as h94
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 160#64) (leBytes64 wa8)) with [ha8] as ha8
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 180#64) bbc) with [hbc] as hbc
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 184#64) (leBytes64 wc0)) with [hc0] as hc0
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 208#64) (leBytes64 wd8)) with [hd8] as hd8
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 232#64) (leBytes64 wf0)) with [hf0] as hf0
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 248#64) s100) with [h100] as h100
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 584#64) s250) with [h250] as h250
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 856#64) s360) with [h360] as h360
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 1896#64) s770) with [h770] as h770
  iMod (ptsTo_uninit_of_full (allocaBase 1) (leBytes64 w918)) with [h918] as h918
  rw [hb94, hbbc, hs100, hs250, hs360, hs770, leBytes64_length] at *
  iModIntro; iSplitR [h918]
  · rw [split_alloca0_okStage]; iFrame!
  · iFrame!

private theorem merge_s250_drop20 (base : BitVec 64) (s250 : List (BitVec 8))
    (hs250 : s250.length = 264) :
    (ptsTo base .full (readSlice s250 32 16) ∗ ptsTo (base + 16#64) .full (readSlice s250 48 16) ∗
      ptsTo (base + 32#64) .full (readSlice s250 64 16) ∗ ptsTo (base + 48#64) .full (readSlice s250 80 16) ∗
      ptsTo (base + 64#64) .full (readSlice s250 96 16) ∗ ptsTo (base + 80#64) .full (readSlice s250 112 16) ∗
      ptsTo (base + 96#64) .full (readSlice s250 128 16) ∗ ptsTo (base + 112#64) .full (readSlice s250 144 16) ∗
      ptsTo (base + 128#64) .full (readSlice s250 160 16) ∗ ptsTo (base + 144#64) .full (readSlice s250 176 16) ∗
      ptsTo (base + 160#64) .full (readSlice s250 192 16) ∗ ptsTo (base + 176#64) .full (readSlice s250 208 16) ∗
      ptsTo (base + 192#64) .full (readSlice s250 224 16) ∗ ptsTo (base + 208#64) .full (readSlice s250 240 16) ∗
      ptsTo (base + 224#64) .full (readSlice s250 256 8)) ⊢
      ptsTo base .full (s250.drop 0x20) := by
  have m16 (o n : Nat) (ho : o + 16 + n ≤ 232 := by decide) :
      (ptsTo (base + BitVec.ofNat 64 o) .full (readSlice s250 (32 + o) 16) ∗
       ptsTo (base + BitVec.ofNat 64 (o + 16)) .full (readSlice s250 (32 + o + 16) n)) =
        ptsTo (base + BitVec.ofNat 64 o) .full (readSlice s250 (32 + o) (16 + n)) := by
    rw [← readSlice_adj_append s250 (32 + o) 16 n (by omega),
      ptsTo_append (by rw [readSlice_length (by omega), readSlice_length (by omega)]; omega),
      readSlice_length (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  apply Entails.of_eq
  rw [m16 208 8, m16 192 24, m16 176 40, m16 160 56, m16 144 72, m16 128 88, m16 112 104,
    m16 96 120, m16 80 136, m16 64 152, m16 48 168, m16 32 184, m16 16 200]
  have h0 := m16 0 216
  simp only [BitVec.add_zero] at h0; rw [h0]
  unfold readSlice; rw [List.take_of_length_le (by simp [List.length_drop, hs250])]

private theorem split_s770_chunks (base : BitVec 64) (s770 : List (BitVec 8))
    (hs770 : s770.length = 40) :
    ptsTo base .full s770 =
      (ptsTo base .full (readSlice s770 0 16) ∗
       ptsTo (base + 16#64) .full (readSlice s770 16 16) ∗
       ptsTo (base + 32#64) .full (readSlice s770 32 8)) := by
  have heq : s770 = readSlice s770 0 16 ++ (readSlice s770 16 16 ++ readSlice s770 32 8) := by
    rw [← List.append_assoc, readSlice_adj_append s770 0 16 16 (by omega),
      readSlice_adj_append s770 0 32 8 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hs770)]
  have h1 : (readSlice s770 0 16).length = 16 := readSlice_length (by omega)
  have h2 : (readSlice s770 16 16).length = 16 := readSlice_length (by omega)
  have h3 : (readSlice s770 32 8).length = 8 := readSlice_length (by omega)
  conv_lhs => rw [heq]
  rw [ptsTo_append (by simp [h1, h2, h3]), h1, ptsTo_append (by simp [h2, h3]), h2,
    show (base + 16#64) + 16#64 = base + 32#64 by bv_omega]

/-- Shared 88-instruction `Ok` epilogue `B429 -> B430 -> B431 -> B432 -> B444`. -/
theorem wp_ok_429 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (x9 x28 x1 x0 x2 x27 x20 x18 : BitVec 64) (v3 : BitVec 128)
    (x12 x30 x16 x7 x13 x15 x4 x5 x11 x24 x10 x14 x3 x6 x21 x26 x22 x17 : BitVec 64)
    (v4 : BitVec 128)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (R_extra : SepProp) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa)
    (hpack : (V2SretWritten sretPtr
        (mkOk429Regs x9 x28 x1 x0 x2 x27 x20 x18 v3 x12 x30 x16 x7 x13 x15 x4 x5 x11 x24
          x10 x14 x3 x6 x21 x26 x22 x17 v4)
        b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ R_extra) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb)) :
    (ctx ∗
      ptsToUninit sretPtr 0x3a0 ∗
      V2OkStageGaps (allocaBase 0) ∗
      V2OkStageOwn allocaBase b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      R_extra ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa) ⊢
      wpBlock onExit (statesFromPbV2Cfg deps) spqrStatesFromPbIR allocaBase
        (statesFromPbV2Post m deps allocaBase pbPtr sretPtr pb physAvail slotsAvail)
        429
        [.i64 sretPtr, .i64 x9, .i64 x28, .i64 x1, .i64 x0, .i64 x2, .i64 x27, .i64 x20, .i64 x18,
         .v128 v3, .i64 x12, .i64 x30, .i64 x16, .i64 x7, .i64 x13, .i64 x15, .i64 x4, .i64 x5,
         .i64 x11, .i64 x24, .i64 x10, .i64 x14, .i64 x3, .i64 x6, .i64 x21, .i64 x26, .i64 x22,
         .i64 x17, .v128 v4]
        (statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail) := by
  have hsret230 : (sretPtr + 0x230#64).toNat + 0x148 ≤ 2 ^ 64 := by bv_omega
  have ha0bnd := (hab 0 2312 (by rfl)).2
  have ha0248 : (allocaBase 0 + 248#64).toNat + 0x148 ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at ha0bnd; bv_omega
  have hsSp := Entails.of_eq (ptsToUninit_0_eq_list sretPtr
    [16, 8, 16, 16, 16, 16, 8, 1, 4, 2, 1, 16, 8, 8, 8, 24,
     16, 16, 16, 16, 16, 16, 32, 32, 32, 32,
     8, 8, 16, 16, 16, 16, 16, 16, 8, 16, 8, 24, 0x148, 32, 8] (by decide))
  v2_unfold_list hsSp
  dsimp only [V2OkStageOwn]
  iStart as [#hctx hsU hgaps [h94 [ha8 [hbc [hc0 [hd8 [hf0 [h100 [h250 [h360 [h770 h918]]]]]]]]]] hR hpb hheap]
  iDestruct (hsSp) with [hsU] as [hs00 [hs10 [hs18 [hs28 [hs38 [hs48
    [hs58 [hs60 [hs61 [hs65 [hs67 [hs68 [hs78 [hs80 [hs88 [hs90
    [hsa8 [hsb8 [hsc8 [hsd8 [hse8 [hsf8 [hs108 [hs128 [hs148 [hs168
    [hs188 [hs190 [hs198 [hs1a8 [hs1b8 [hs1c8 [hs1d8 [hs1e8 [hs1f8
    [hs200 [hs210 [hs218 [hs230 [hs378 hs398]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hs78 as ⟨%bs8, %hbs8, hs78⟩
  iMaterialize hs90 as ⟨%bs24, %hbs24, hs90⟩
  iMaterialize hs218 as ⟨%bs218, %hbs218, hs218⟩
  v2_auto_ops spqrStatesFromPb_ir_429
  v2_term spqrStatesFromPb_ir_429; v2_jump_fast
  v2_auto_ops spqrStatesFromPb_ir_430
  have hm78 : (ptsTo (sretPtr + 0x78#64) .full bs8 ∗
      ptsTo (sretPtr + 0x80#64) .full (leBytes64 (word64OfBytesLE (readSlice s360 39 8) 0))) ⊢
      ptsTo (sretPtr + 0x78#64) .full (bs8 ++ leBytes64 (word64OfBytesLE (readSlice s360 39 8) 0)) := by
    apply Entails.of_eq; rw [ptsTo_append (by simp [hbs8]), hbs8, BitVec.add_assoc]; rfl
  iDestruct (hm78) with [hs78 hs80] as hs78
  v2_auto_steps
  v2_term spqrStatesFromPb_ir_430; v2_jump_fast
  v2_auto_ops spqrStatesFromPb_ir_431
  v2_term spqrStatesFromPb_ir_431; v2_jump_fast
  iDestruct (memcpyV2_fnSpecAt deps .full s100) with [#hctx] as #hmcSpec
  v2_auto_ops_hi spqrStatesFromPb_ir_432
  wp_call
  dsimp only [memcpyV2Spec, CallSpec.fn3, CallSpec.a64, AbiVal.as64]
  v2_splitL [hs230 h100]
  · iSplit; · exact ⟨by simp [hs100], by simpa using hsret230, by simpa using ha0248⟩
    rw [show (BitVec.zeroExtend 64 328#32).toNat = 328 from rfl]
    iSplitL [hs230]; · iExact hs230
    · iExact h100
  iIntros %r0 [hs230 [h100 %hr0]]
  v2_auto_steps
  v2_term spqrStatesFromPb_ir_432; v2_jump_fast
  iMod (v2OkStage_reclaim allocaBase b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
    hb94 hbbc hs100 hs250 hs360 hs770) with [hgaps h94 ha8 hbc hc0 hd8 hf0 h100 h250 h360 h770 h918] as [ha0 ha1]
  iApply (wp_ret_444 deps allocaBase pbPtr sretPtr pb physAvail slotsAvail pa sa hpa hsa)
  iFrame [ha0 ha1 hpb hheap]
  iApply (hpack)
  iFrame [hR]
  have htrunc67 : ((x28 >>> 48).truncate 32).truncate 8 = (x28 >>> 48).truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    by_cases hi : i < 8 <;> simp [BitVec.truncate_eq_setWidth, hi]
  have hbbc8 : (BitVec.truncate 8 (BitVec.zeroExtend 64 (word32OfBytesLE bbc 0))) = bbc.getD 0 0#8 := by
    rw [show (BitVec.truncate 8 (BitVec.zeroExtend 64 (word32OfBytesLE bbc 0))) = (word32OfBytesLE bbc 0).truncate 8 by
      apply BitVec.eq_of_getLsbD_eq; intro i; by_cases hi : i < 8 <;> simp [BitVec.truncate_eq_setWidth, hi]]
    exact truncate8_word32_exact4 bbc hbbc
  have hb948 : (word32OfBytesLE b94 0).truncate 8 = b94.getD 0 0#8 := truncate8_word32_exact4 b94 hb94
  have h60 : (ptsTo (sretPtr + 0x60#64) .full [x6.truncate 8] ∗
      ptsTo (sretPtr + 0x61#64) .full (leBytes32 (x28.truncate 32)) ∗
      ptsTo (sretPtr + 0x65#64) .full (leBytes16 (((x28 >>> 32).truncate 32).truncate 16)) ∗
      ptsTo (sretPtr + 0x67#64) .full [((x28 >>> 48).truncate 32).truncate 8]) ⊢
      ptsTo (sretPtr + 0x60#64) .full ([x6.truncate 8] ++ (leBytes64 x28).take 7) := by
    apply Entails.of_eq
    rw [← x28_bytes7_eq x28, List.append_assoc,
      ptsTo_append (by simp), show ([x6.truncate 8]).length = 1 from rfl,
      show (sretPtr + 0x60#64) + 1#64 = sretPtr + 0x61#64 by bv_omega,
      ptsTo_append (by simp), show (leBytes32 (x28.truncate 32)).length = 4 from rfl,
      show (sretPtr + 0x61#64) + 4#64 = sretPtr + 0x65#64 by bv_omega,
      ptsTo_append (by simp), show (leBytes16 (((x28 >>> 32).truncate 32).truncate 16)).length = 2 from rfl,
      show (sretPtr + 0x65#64) + 2#64 = sretPtr + 0x67#64 by bv_omega]
  have ha8M := merge_s250_drop20 (sretPtr + 0xa8#64) s250 hs250
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at ha8M
  have hs770M := Entails.of_eq (split_s770_chunks (sretPtr + 0x378#64) s770 hs770).symm
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hs770M
  simp only [
    leBytes128_word128_readSlice16 s360 0 (by omega), leBytes64_word64_readSlice8 s360 15 (by omega),
    leBytes64_word64_readSlice8 s360 32 (by omega), leBytes64_word64_readSlice8 s360 39 (by omega),
    leBytes128_word128_readSlice16 s250 0 (by omega), leBytes64_word64_readSlice8 s250 15 (by omega),
    leBytes128_word128_readSlice16 s250 32 (by omega), leBytes128_word128_readSlice16 s250 48 (by omega),
    leBytes128_word128_readSlice16 s250 64 (by omega), leBytes128_word128_readSlice16 s250 80 (by omega),
    leBytes128_word128_readSlice16 s250 96 (by omega), leBytes128_word128_readSlice16 s250 112 (by omega),
    leBytes128_word128_readSlice16 s250 128 (by omega), leBytes128_word128_readSlice16 s250 144 (by omega),
    leBytes128_word128_readSlice16 s250 160 (by omega), leBytes128_word128_readSlice16 s250 176 (by omega),
    leBytes128_word128_readSlice16 s250 192 (by omega), leBytes128_word128_readSlice16 s250 208 (by omega),
    leBytes128_word128_readSlice16 s250 224 (by omega), leBytes128_word128_readSlice16 s250 240 (by omega),
    leBytes64_word64_readSlice8 s250 256 (by omega),
    leBytes128_word128_readSlice16 s770 0 (by omega), leBytes128_word128_readSlice16 s770 16 (by omega),
    leBytes64_word64_readSlice8 s770 32 (by omega),
    hbbc8, hb948, ws_sret78 bs8 s360 x21 hbs8 hs360,
    ws_sret90 bs24 s360 (bbc.getD 0 0#8) hbs24 hs360,
    ws_sret218 bs218 s250 (b94.getD 0 0#8) hbs218 hs250]
  rw [← htrunc67]
  iDestruct (h60) with [hs60 hs61 hs65 hs67] as hs60f
  iDestruct (ha8M) with [hsa8 hsb8 hsc8 hsd8 hse8 hsf8 hs108 hs108_hi hs128 hs128_hi hs148 hs148_hi hs168 hs168_hi hs188] as hsa8f
  iDestruct (hs770M) with [hs378 hs378_hi hs398] as hs378f
  dsimp only [V2SretWritten, mkOk429Regs, ptsToU64]
  iFrame!

/-- Shared 3-load adapter `B301 -> B429` (`KeysSampled` and `EkReceivedCt1Sampled`). -/
theorem wp_ok_301 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (x9 x28 x1 x0 x2 x27 x20 x18 : BitVec 64) (v3 : BitVec 128)
    (x12 x30 x16 x7 x13 x15 x4 x5 x11 x24 x3 x6 x21 x26 x22 : BitVec 64) (v4 : BitVec 128)
    (w78 wd0 we8 : BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (R_extra : SepProp) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa)
    (hpack : (V2SretWritten sretPtr
        (mkOk429Regs x9 x28 x1 x0 x2 x27 x20 x18 v3 x12 x30 x16 x7 x13 x15 x4 x5 x11 x24
          wd0 we8 x3 x6 x21 x26 x22 w78 v4)
        b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ R_extra) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb)) :
    (ctx ∗
      ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit (allocaBase 0) 112 ∗ ptsTo (allocaBase 0 + 112#64) .full (leBytes64 w78) ∗
      ptsToUninit (allocaBase 0 + 120#64) 20 ∗ ptsToUninit (allocaBase 0 + 144#64) 16 ∗
      ptsToUninit (allocaBase 0 + 168#64) 12 ∗ ptsToUninit (allocaBase 0 + 192#64) 8 ∗
      ptsTo (allocaBase 0 + 200#64) .full (leBytes64 wd0) ∗ ptsToUninit (allocaBase 0 + 216#64) 8 ∗
      ptsTo (allocaBase 0 + 224#64) .full (leBytes64 we8) ∗ ptsToUninit (allocaBase 0 + 240#64) 8 ∗
      ptsToUninit (allocaBase 0 + 576#64) 8 ∗ ptsToUninit (allocaBase 0 + 848#64) 8 ∗
      ptsToUninit (allocaBase 0 + 904#64) 992 ∗ ptsToUninit (allocaBase 0 + 1936#64) 376 ∗
      V2OkStageOwn allocaBase b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      R_extra ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa) ⊢
      wpBlock onExit (statesFromPbV2Cfg deps) spqrStatesFromPbIR allocaBase
        (statesFromPbV2Post m deps allocaBase pbPtr sretPtr pb physAvail slotsAvail)
        301
        [.i64 sretPtr, .i64 x9, .i64 x28, .i64 x1, .i64 x0, .i64 x2, .i64 x27, .i64 x20, .i64 x18,
         .v128 v3, .i64 x12, .i64 x30, .i64 x16, .i64 x7, .i64 x13, .i64 x15, .i64 x4, .i64 x5,
         .i64 x11, .i64 x24, .i64 x3, .i64 x6, .i64 x21, .i64 x26, .i64 x22, .v128 v4]
        (statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail) := by
  iStart as [#hctx hsretU hg0 hw78 hg120 hg144 hg168 hg192 hwd0 hg216 hwe8 hg240 hg576 hg848 hg904 hg1936 hstage hR hpb hheap]
  v2_auto_ops spqrStatesFromPb_ir_301; dsimp only [spqrStatesFromPb_ir_301]; wp_jump
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 112#64) _) with [hw78] as hu78
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 200#64) _) with [hwd0] as hud0
  iMod (ptsTo_uninit_of_full (allocaBase 0 + 224#64) _) with [hwe8] as hue8
  have h140 := ptsToUninit_0_eq_list (allocaBase 0) [112, 8, 20] (by decide)
  have h192 := ptsToUninit_eq_list (allocaBase 0) 192 [8, 8] (by decide)
  have h216 := ptsToUninit_eq_list (allocaBase 0) 216 [8, 8] (by decide)
  v2_unfold_list h140; v2_unfold_list h192; v2_unfold_list h216
  iApply (wp_ok_429 deps allocaBase pbPtr sretPtr x9 x28 x1 x0 x2 x27 x20 x18 v3
    x12 x30 x16 x7 x13 x15 x4 x5 x11 x24 wd0 we8 x3 x6 x21 x26 x22 w78 v4
    b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 R_extra pb physAvail slotsAvail pa sa
    hab hsret hb94 hbbc hs100 hs250 hs360 hs770 hpa hsa hpack)
  dsimp only [V2OkStageGaps]; rw [h140, h192, h216]; simp only [leBytes64_length]; iFrame!

/-! ## 7. Jump-Table, Budget, Error-Packing & Parametric `Vec<Vec<u8>>` Drop-Loop -/

theorem statesFromPbJt_entry {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (k : Nat) (hk : 2 * k + 2 ≤ statesFromPbJtAtom.bytes.length) :
    ctx ⊢ ptsTo (pl.atomAddr spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtomId +
        BitVec.ofNat 64 (2 * k))
      .discarded (readSlice statesFromPbJtAtom.bytes (2 * k) 2) := by
  have hlen : statesFromPbJtAtom.bytes.length = statesFromPbJtAtom.size := rfl
  have hpts : RODataAtomLoaded statesFromPbJtAtom pl ⊢
      ptsTo (pl.atomAddr statesFromPbJtAtom.id) .discarded statesFromPbJtAtom.bytes := by
    simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
      roDataAtomLoaded_extract_slice (atom := statesFromPbJtAtom) (pl := pl)
        (off := 0) (len := statesFromPbJtAtom.size) (by decide) rfl hlen
  exact Entails.trans (Entails.trans hro hpts) (AtomSep.IPM.ptsTo_slice_ro_pers (2 * k) 2 hk)

private theorem optAuthMaxOk_of_inline (oa : Option ProtoAuthenticator) (physAvail : Nat)
    (hcost : optInlineAuthPhys oa ≤ physAvail) (hpa : physAvail ≤ MAX_MALLOC_REQ) : OptAuthMaxOk oa := by
  cases oa with
  | none => trivial
  | some a =>
    dsimp only [OptAuthMaxOk, optInlineAuthPhys, inlineAuthPhysCost, optAllocPhysCost] at hcost ⊢
    constructor
    · by_cases hr0 : a.rootKey.length = 0
      · unfold MAX_MALLOC_REQ; omega
      · simp only [hr0, ↓reduceIte] at hcost; exact req_le_max_of_phys_avail (by omega) (Or.inr hpa)
    · by_cases hm0 : a.macKey.length = 0
      · unfold MAX_MALLOC_REQ; omega
      · simp only [hm0, ↓reduceIte] at hcost; exact req_le_max_of_phys_avail (by omega) (Or.inr hpa)

private theorem optAuthMaxOk_of_call {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (oa : Option ProtoAuthenticator) (physAvail : Nat)
    (hcost : optCallAuthPhys deps oa ≤ physAvail) (hpa : physAvail ≤ MAX_MALLOC_REQ) : OptAuthMaxOk oa := by
  cases oa with
  | none => trivial
  | some a =>
    have hge := deps.auth_phys_ge a
    exact optAuthMaxOk_of_inline (some a) physAvail (by dsimp only [optCallAuthPhys, optInlineAuthPhys] at hcost ⊢; omega) hpa

theorem v1StateAuthMaxOk_of_budget {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State) (physAvail : Nat)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) : V1StateAuthMaxOk pb := by
  rcases hmax_or with h | hpa
  · exact h
  · unfold V1StateAuthMaxOk; unfold statesFromPbPhysNeed at hphys
    rcases hpb : pb.innerState with _ | st <;> simp only [hpb] at hphys ⊢
    cases st <;> (
      rename_i v; cases huc : v.uc <;> simp only [huc] at hphys ⊢
      first | exact optAuthMaxOk_of_inline _ physAvail (by omega) hpa
            | exact optAuthMaxOk_of_call deps _ physAvail (by omega) hpa)

theorem pack_stateDecode_1byte (errPtr : BitVec 64) (tail23 : List (BitVec 8))
    (hbnd : errPtr.toNat + 24 ≤ 2 ^ 64) (ht23 : tail23.length = 23) :
    (ptsTo errPtr .full [0#8] ∗ ptsTo (errPtr + 1#64) .full tail23) ⊢
      SpqrErrorOwn errPtr .full .stateDecode := by
  have hm : (ptsTo errPtr .full [0#8] ∗ ptsTo (errPtr + 1#64) .full tail23) =
      ptsTo errPtr .full (0#8 :: tail23) := by
    simpa only [List.singleton_append, List.length_singleton] using
      (ptsTo_append (addr := errPtr) (bs1 := [0#8]) (bs2 := tail23) (by simp [ht23])).symm
  rw [hm]; unfold SpqrErrorOwn; iStart as h; iExists (0#8 :: tail23)
  iSplit; · exact ⟨hbnd, ⟨by simp [ht23], rfl, trivial⟩⟩
  · dsimp only []; iFrame!

theorem pack_stateDecode_3u64 (sretPtr w1 w2 : BitVec 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) :
    (ptsTo (sretPtr + 8#64) .full (leBytes64 0#64) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 w2)) ⊢
      SpqrErrorOwn (sretPtr + 8#64) .full .stateDecode := by
  have hpack := pack_spqrErr_3u64 (sretPtr + 8#64) 0#64 w1 w2 .stateDecode (add_ofNat_bound hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hpack
  iStart as [h8 [h10 h18]]; iApply (hpack); iFrame!
  iApply (spqrErrWitness_stateDecode w1 w2); iFrame!

theorem v2_x28_eq_v1_x28 (w32 : BitVec 32) (w16 : BitVec 16) (b8 : BitVec 8) :
    BitVec.zeroExtend 64 w32 |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 w16 ||| BitVec.zeroExtend 32 b8 <<< 16) <<< 32 =
    BitVec.zeroExtend 64 w32 |||
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 w16 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b8 <<< 16))) <<< 32 := by
  congr 2; apply BitVec.eq_of_getLsbD_eq; intro i
  by_cases hi : i < 32
  · simp [BitVec.truncate_eq_setWidth, hi, show i < 64 by omega]
  · simp [BitVec.truncate_eq_setWidth, hi]

theorem nat_eq_zero_of_ofNat64_beq {n : Nat} (hn : n < 2 ^ 63)
    (h : (BitVec.ofNat 64 n == 0#64) = true) : n = 0 := by
  have ht : (BitVec.ofNat 64 n).toNat = 0 := by rw [beq_iff_eq.mp h]; rfl
  rw [BitVec.toNat_ofNat] at ht; omega

@[expose] def dropLoopHdrBlk (bBody bExit k : Nat) : VDec.IR.BasicBlock :=
  let tail := (List.range k).map (fun i => k + 4 - i)
  { params := List.replicate (2 + k) .i64,
    ops := [.pure (.const64 0x1#64) [], .pure .sub64 [k + 2, 0], .pure .subFlags64 [k + 3, 1],
      .pure (.const64 0x18#64) [], .pure .add64 [k + 4, 0]],
    term := .condBr (.flags .EQ 2) bExit tail bBody (0 :: 3 :: tail) }

@[expose] def dropLoopBodyBlk (bHdr bDealloc k : Nat) : VDec.IR.BasicBlock :=
  let tail := (List.range k).map (fun i => k + 2 - i)
  { params := List.replicate (2 + k) .i64,
    ops := [.pure (.const64 0xfffffffffffffff8#64) [], .pure .add64 [k + 2, 0], .load .X64 false true 0],
    term := .condBr (.eqZero64 0) bHdr ((k + 3) :: (k + 4) :: tail) bDealloc ((k + 4) :: 0 :: (k + 3) :: tail) }

@[expose] def dropLoopDeallocBlk (bHdr k : Nat) : VDec.IR.BasicBlock :=
  let tail := (List.range k).map (fun i => k + 2 - i)
  { params := List.replicate (3 + k) .i64,
    ops := [.load .X64 false true (k + 2), .pure (.const32 0x1#32) [], .pure .zext32to64 [0], .call 1 [2, k + 4, 0] 0],
    term := .jump bHdr ((k + 3) :: (k + 5) :: tail) }

section DropLoop

private theorem envGet_eq_getD (l : List Val) (i : Nat) : VDec.IR.envGet l i = l.getD i (.i64 0#64) := by
  induction l generalizing i with | nil => cases i <;> rfl | cons _ _ ih => cases i with | zero => rfl | succ i => exact ih i

private theorem envGet_pfx_rev_sfx (pfx extras sfx : List Val) (i : Nat) (hi : i < extras.length) :
    VDec.IR.envGet (pfx ++ extras.reverse ++ sfx) (pfx.length + extras.length - 1 - i) = extras[i] := by
  rw [envGet_eq_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
    show pfx.length + extras.length - 1 - i - pfx.length = extras.length - 1 - i by omega,
    List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]
  simp [show extras.length - 1 - (extras.length - 1 - i) = i by omega]

private theorem envGetList_eq_map (env : List Val) (idxs : List Nat) :
    VDec.IR.envGetList env idxs = idxs.map (VDec.IR.envGet env) := by
  induction idxs with | nil => rfl | cons _ _ ih => simp [VDec.IR.envGetList, ih]

private theorem envGetList_pfx_rev_sfx (pfx extras sfx : List Val) :
    VDec.IR.envGetList (pfx ++ extras.reverse ++ sfx)
      ((List.range extras.length).map (fun i => pfx.length + extras.length - 1 - i)) = extras := by
  rw [envGetList_eq_map, List.map_map]
  exact List.ext_getElem (by simp) fun i _ h2 => by
    simp only [List.getElem_map, Function.comp_apply, List.getElem_range]
    exact envGet_pfx_rev_sfx pfx extras sfx i h2

private theorem envGet_sfx (pfx extras sfx : List Val) (j : Nat) (hj : j < sfx.length) :
    VDec.IR.envGet (pfx ++ extras.reverse ++ sfx) (pfx.length + extras.length + j) = sfx[j] := by
  rw [envGet_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
    show (pfx ++ extras.reverse).length = pfx.length + extras.length by simp,
    show pfx.length + extras.length + j - (pfx.length + extras.length) = j by omega,
    List.getElem?_eq_getElem hj]; simp

private theorem envGet_rev_sfx0 (extras sfx : List Val) (x : Val) :
    VDec.IR.envGet (extras.reverse ++ x :: sfx) extras.length = x := by
  have h := envGet_sfx [] extras (x :: sfx) 0 (by simp); simpa using h

private theorem envGet_rev_sfx1 (extras sfx : List Val) (x y : Val) :
    VDec.IR.envGet (extras.reverse ++ x :: y :: sfx) (extras.length + 1) = y := by
  have h := envGet_sfx [] extras (x :: y :: sfx) 1 (by simp); simpa using h

private theorem envGet_rev_sfx2 (extras sfx : List Val) (x y z : Val) :
    VDec.IR.envGet (extras.reverse ++ x :: y :: z :: sfx) (extras.length + 2) = z := by
  have h := envGet_sfx [] extras (x :: y :: z :: sfx) 2 (by simp); simpa using h

private theorem reverseAux_nil (l : List Val) : l.reverseAux [] = l.reverse := rfl

private theorem envGetList_pfx3_rev_sfx (a b c : Val) (extras sfx : List Val) :
    VDec.IR.envGetList (a :: b :: c :: (extras.reverse ++ sfx))
      ((List.range extras.length).map (fun i => extras.length + 2 - i)) = extras := by
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using envGetList_pfx_rev_sfx [a, b, c] extras sfx

private theorem envGetList_pfx5_rev_sfx (a b c d e : Val) (extras sfx : List Val) :
    VDec.IR.envGetList (a :: b :: c :: d :: e :: (extras.reverse ++ sfx))
      ((List.range extras.length).map (fun i => extras.length + 4 - i)) = extras := by
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using envGetList_pfx_rev_sfx [a, b, c, d, e] extras sfx

private theorem drop_vec_hdr24_uninit (base capW bufW lenW : BitVec 64) :
    (ptsTo base .full (leBytes64 capW) ∗ ptsTo (base + 8#64) .full (leBytes64 bufW) ∗
      ptsTo (base + 16#64) .full (leBytes64 lenW)) ⊢ |==> ptsToUninit base 24 := by
  iStart as [h0 h1 h2]
  iMod (ptsTo_uninit_of_full base (leBytes64 capW)) with [h0] as h0
  iMod (ptsTo_uninit_of_full (base + 8#64) (leBytes64 bufW)) with [h1] as h1
  iMod (ptsTo_uninit_of_full (base + 16#64) (leBytes64 lenW)) with [h2] as h2
  iModIntro
  have hm := Entails.of_eq (ptsToUninit_0_eq_list base [8, 8, 8] (by decide)).symm
  v2_unfold_list hm; iApply (hm); simp only [leBytes64_length]; iFrame!

private theorem wp_drop_byteVecSlice_body_step {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail pa sa bHdr bBody bDealloc : Nat) (extras : List Val) (R : SepProp)
    (hbody : spqrStatesFromPbIR.blocks[bBody]? = some (dropLoopBodyBlk bHdr bDealloc extras.length))
    (hdealloc : spqrStatesFromPbIR.blocks[bDealloc]? = some (dropLoopDeallocBlk bHdr extras.length))
    (v : List (BitVec 8)) (base rem' : BitVec 64)
    (hcont : (ctx ∗ ptsToUninit base 24 ∗ m.Heap pa sa ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail bHdr (Val.i64 rem' :: Val.i64 (base + 8#64) :: extras)) :
    (ctx ∗ SpqrByteVecOwn m.Block base .full v ∗ m.Heap pa sa ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail bBody (Val.i64 (base + 8#64) :: Val.i64 rem' :: extras) := by
  iStart as [#hctx hv hheap hR]
  dsimp only [SpqrByteVecOwn, ptsToU64, SWP]
  iDestruct hv as ⟨%cap, %buf, %hvP, hcap, hbuf, hlenV, hbufOwn⟩
  obtain ⟨_, hv_le, hv63, hv_ne, hv_bnd⟩ := hvP; simp only [↓reduceIte]
  iApply (VDec.V2.wpBlock_step (fn := spqrStatesFromPbIR) (bid := bBody) hbody)
  dsimp only [dropLoopBodyBlk]
  rw [show (Val.i64 (base + 8#64) :: Val.i64 rem' :: extras).reverse =
      extras.reverse ++ [Val.i64 rem', Val.i64 (base + 8#64)] by simp [List.append_assoc]]
  iApply (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch))
  iApply (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch))
  simp only [VDec.IR.evalPureOp, envGet_rev_sfx1, VDec.IR.Val.as64]
  rw [show (base + 8#64) + 0xfffffffffffffff8#64 = base by bv_omega]
  iApply (VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (dq := .full) (bs := leBytes64 (BitVec.ofNat 64 cap)) (by simp))
  simp only [VDec.IR.Val.as64]; iSplitL [hcap]; · iExact hcap
  iIntros hcap; iApply (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
  wp_branch hbr
  · have hcap0 : cap = 0 := nat_eq_zero_of_ofNat64_beq hv63 hbr; subst hcap0
    simp only [reverseAux_nil, envGet_rev_sfx0, envGet_rev_sfx1, envGetList_pfx3_rev_sfx, ↓reduceIte]
    iMod (drop_vec_hdr24_uninit base 0#64 buf (BitVec.ofNat 64 v.length)) with [hcap hbuf hlenV] as hb24
    iApply (hcont); iFrame!
  · have hcap0 : cap ≠ 0 := fun h => by simp [h] at hbr
    simp only [reverseAux_nil, envGet_rev_sfx0, envGet_rev_sfx1, envGetList_pfx3_rev_sfx, hcap0, ↓reduceIte]
    iDestruct hbufOwn as [hvPts [hvRem hvBlk]]
    iMod (ptsTo_uninit_of_full buf v) with [hvPts] as hvU
    have hvAll : (ptsToUninit buf v.length ∗ ptsToUninit (buf + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢ ptsToUninit buf cap := by
      conv_rhs => rw [show cap = v.length + (cap - v.length) by omega, ptsToUninit_add (by omega)]
      exact Entails.rfl
    iDestruct (hvAll) with [hvU hvRem] as hvU
    iApply (VDec.V2.wpBlock_step (fn := spqrStatesFromPbIR) (bid := bDealloc) hdealloc)
    dsimp only [dropLoopDeallocBlk]
    rw [show (Val.i64 (base + 8#64) :: Val.i64 (BitVec.ofNat 64 cap) :: Val.i64 rem' :: extras).reverse =
        extras.reverse ++ [Val.i64 rem', Val.i64 (BitVec.ofNat 64 cap), Val.i64 (base + 8#64)] by simp [List.append_assoc]]
    iApply (VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (dq := .full) (bs := leBytes64 buf) (by simp))
    simp only [envGet_rev_sfx2, VDec.IR.Val.as64]; iSplitL [hbuf]; · iExact hbuf
    iIntros hbuf
    iApply (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch))
    iApply (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch))
    simp only [VDec.IR.evalPureOp, VDec.IR.Val.as32, zext64_1_32]
    iDestruct (deallocV2_fnSpecAt deps buf cap pa sa) with [#hctx] as #hdeallocSpec
    wp_call
    simp only [reverseAux_nil, envGet_rev_sfx1, deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    iSplitL [hvU hvBlk hheap]
    · iSplitL []; · iPureIntro; exact ⟨trivial, hv_ne⟩
      · v2_frame!
    iIntros hheap; iApply (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch)); wp_jump
    simp only [reverseAux_nil, envGet_rev_sfx0, envGet_rev_sfx2, envGetList_pfx3_rev_sfx]
    iMod (drop_vec_hdr24_uninit base (BitVec.ofNat 64 cap) buf (BitVec.ofNat 64 v.length)) with [hcap hbuf hlenV] as hb24
    iApply (hcont); iFrame!

private theorem wp_drop_byteVecSlice_cons {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail pa sa bHdr bBody bDealloc bExit : Nat) (extras : List Val) (R : SepProp)
    (hbody : spqrStatesFromPbIR.blocks[bBody]? = some (dropLoopBodyBlk bHdr bDealloc extras.length))
    (hdealloc : spqrStatesFromPbIR.blocks[bDealloc]? = some (dropLoopDeallocBlk bHdr extras.length))
    (v : List (BitVec 8)) (vs' : List (List (BitVec 8))) (base : BitVec 64) (hlen : (v :: vs').length < 2 ^ 59)
    (hexit : (ctx ∗ ptsToUninit base (24 * (v :: vs').length) ∗ m.Heap pa sa ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail bExit extras)
    (htailHdr : ∀ (R' : SepProp),
      ((ctx ∗ ptsToUninit (base + 24#64) (24 * vs'.length) ∗ m.Heap pa sa ∗ R') ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail bExit extras) →
      (ctx ∗ SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ m.Heap pa sa ∗ R') ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail bHdr
          (.i64 (BitVec.ofNat 64 (vs'.length + 1)) :: .i64 (base + 8#64) :: extras)) :
    (ctx ∗ SpqrByteVecSliceOwn m.Block base .full (v :: vs') ∗ m.Heap pa sa ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail bBody
        (.i64 (base + 8#64) :: .i64 (BitVec.ofNat 64 (vs'.length + 1)) :: extras) := by
  iStart as [#hctx hslice hheap hR]
  dsimp only [SpqrByteVecSliceOwn]; iDestruct hslice as [hv hrest]
  have hcont : (ctx ∗ ptsToUninit base 24 ∗ m.Heap pa sa ∗
      SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail bHdr
        (.i64 (BitVec.ofNat 64 (vs'.length + 1)) :: .i64 (base + 8#64) :: extras) := by
    iStart as [#hctx hb24 hheap [hrest hR]]
    have hexit' : (ctx ∗ ptsToUninit (base + 24#64) (24 * vs'.length) ∗ m.Heap pa sa ∗
        ptsToUninit base 24 ∗ R) ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail bExit extras := by
      iStart as [#hctx htail hheap [hb24 hR]]
      have hm : (ptsToUninit base 24 ∗ ptsToUninit (base + 24#64) (24 * vs'.length)) ⊢
          ptsToUninit base (24 * (v :: vs').length) := by
        rw [show 24 * (v :: vs').length = 24 + 24 * vs'.length by simp; omega,
          ptsToUninit_add (by simp only [List.length_cons] at hlen; omega)]; exact Entails.rfl
      iDestruct (hm) with [hb24 htail] as hall; iApply (hexit); iFrame!
    iApply (htailHdr (ptsToUninit base 24 ∗ R) hexit'); iFrame!
  iApply (wp_drop_byteVecSlice_body_step deps allocaBase pbPtr sretPtr pb physAvail slotsAvail pa sa
    bHdr bBody bDealloc extras (SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ R)
    hbody hdealloc v base (BitVec.ofNat 64 (vs'.length + 1)) hcont)
  iFrame!

theorem wp_drop_byteVecSlice_hdr {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail pa sa bHdr bBody bDealloc bExit : Nat) (extras : List Val) (R : SepProp)
    (hhdr : spqrStatesFromPbIR.blocks[bHdr]? = some (dropLoopHdrBlk bBody bExit extras.length))
    (hbody : spqrStatesFromPbIR.blocks[bBody]? = some (dropLoopBodyBlk bHdr bDealloc extras.length))
    (hdealloc : spqrStatesFromPbIR.blocks[bDealloc]? = some (dropLoopDeallocBlk bHdr extras.length))
    (vs : List (List (BitVec 8))) (base curPtr : BitVec 64)
    (hlen : vs.length < 2 ^ 59) (hcur : curPtr + 24#64 = base + 8#64)
    (hexit : (ctx ∗ ptsToUninit base (24 * vs.length) ∗ m.Heap pa sa ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail bExit extras) :
    (ctx ∗ SpqrByteVecSliceOwn m.Block base .full vs ∗ m.Heap pa sa ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail bHdr
        (.i64 (BitVec.ofNat 64 (vs.length + 1)) :: .i64 curPtr :: extras) := by
  induction vs generalizing base curPtr R with
  | nil =>
    iStart as [#hctx hslice hheap hR]; dsimp only [SWP]
    iApply (VDec.V2.wpBlock_step (fn := spqrStatesFromPbIR) (bid := bHdr) hhdr)
    dsimp only [dropLoopHdrBlk, List.length_nil]
    rw [show (Val.i64 (BitVec.ofNat 64 (0 + 1)) :: Val.i64 curPtr :: extras).reverse =
        extras.reverse ++ [Val.i64 curPtr, Val.i64 1#64] by simp [List.append_assoc]]
    iterate 5 iApply (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch))
    iApply (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
    wp_branch hbr
    · clear hbr; simp only [reverseAux_nil, envGetList_pfx5_rev_sfx]
      iApply (hexit); simp only [List.length_nil, Nat.mul_zero, ptsToUninit_zero]; iFrame!
    · exfalso; simp only [reverseAux_nil, envGet_rev_sfx1] at hbr; revert hbr; decide
  | cons v vs' ih =>
    iStart as [#hctx hslice hheap hR]; dsimp only [SWP]
    iApply (VDec.V2.wpBlock_step (fn := spqrStatesFromPbIR) (bid := bHdr) hhdr)
    dsimp only [dropLoopHdrBlk]
    let rem : BitVec 64 := BitVec.ofNat 64 ((v :: vs').length + 1)
    have hsub : rem - 1#64 = BitVec.ofNat 64 (vs'.length + 1) := by dsimp only [rem, List.length_cons]; bv_omega
    rw [show (Val.i64 rem :: Val.i64 curPtr :: extras).reverse =
        extras.reverse ++ [Val.i64 curPtr, Val.i64 rem] by simp [List.append_assoc]]
    iterate 5 iApply (VDec.V2.wpOpsG_pure (A := VDec.V2.arm64V2Arch))
    iApply (VDec.V2.wpOpsG_nil (A := VDec.V2.arm64V2Arch))
    wp_branch hbr
    · exfalso; simp only [reverseAux_nil, envGet_rev_sfx1] at hbr
      have h0 : rem = 1#64 := beq_iff_eq.mp (by rwa [AtomSep.conditionHolds_EQ_subPState] at hbr)
      have ht : rem.toNat = 1 := by rw [h0]; rfl
      dsimp only [rem, List.length_cons] at ht; rw [BitVec.toNat_ofNat] at ht
      simp only [List.length_cons] at hlen; omega
    · clear hbr
      simp only [reverseAux_nil, envGet_rev_sfx0, envGet_rev_sfx1, envGetList_pfx5_rev_sfx, hcur, hsub]
      iApply (wp_drop_byteVecSlice_cons deps allocaBase pbPtr sretPtr pb physAvail slotsAvail pa sa
        bHdr bBody bDealloc bExit extras R hbody hdealloc v vs' base hlen hexit
        (fun R' hex' => ih R' (base + 24#64) (base + 8#64)
          (by simp only [List.length_cons] at hlen; omega) (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) hex'))
      iFrame!

theorem wp_drop_byteVecSlice_body {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail pa sa bHdr bBody bDealloc bExit : Nat) (extras : List Val) (R : SepProp)
    (hhdr : spqrStatesFromPbIR.blocks[bHdr]? = some (dropLoopHdrBlk bBody bExit extras.length))
    (hbody : spqrStatesFromPbIR.blocks[bBody]? = some (dropLoopBodyBlk bHdr bDealloc extras.length))
    (hdealloc : spqrStatesFromPbIR.blocks[bDealloc]? = some (dropLoopDeallocBlk bHdr extras.length))
    (v : List (BitVec 8)) (vs' : List (List (BitVec 8))) (base : BitVec 64) (hlen : (v :: vs').length < 2 ^ 59)
    (hexit : (ctx ∗ ptsToUninit base (24 * (v :: vs').length) ∗ m.Heap pa sa ∗ R) ⊢
      wpBlock onExit (statesFromPbV2Cfg deps) spqrStatesFromPbIR allocaBase
        (statesFromPbV2Post m deps allocaBase pbPtr sretPtr pb physAvail slotsAvail)
        bExit extras (statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail)) :
    (ctx ∗ SpqrByteVecSliceOwn m.Block base .full (v :: vs') ∗ m.Heap pa sa ∗ R) ⊢
      wpBlock onExit (statesFromPbV2Cfg deps) spqrStatesFromPbIR allocaBase
        (statesFromPbV2Post m deps allocaBase pbPtr sretPtr pb physAvail slotsAvail)
        bBody (.i64 (base + 8#64) :: .i64 (BitVec.ofNat 64 (v :: vs').length) :: extras)
        (statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail) :=
  wp_drop_byteVecSlice_cons deps allocaBase pbPtr sretPtr pb physAvail slotsAvail pa sa
    bHdr bBody bDealloc bExit extras R hbody hdealloc v vs' base hlen hexit
    (fun R' hex' => wp_drop_byteVecSlice_hdr deps allocaBase pbPtr sretPtr pb physAvail slotsAvail pa sa
      bHdr bBody bDealloc bExit extras R' hhdr hbody hdealloc vs' (base + 24#64) (base + 8#64)
      (by simp only [List.length_cons] at hlen; omega) (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) hex')

end DropLoop


/-! ## 8. Uninit, Flags, Bitfield, SIMD & Reassembly Helpers -/

theorem addPState_eq_iff (a b : BitVec 64) :
    (Arm64.ConditionHolds .EQ (AtomSep.addPState a b) = true) ↔ (a + b = 0#64) := by
  rw [AtomSep.conditionHolds_EQ_addPState]; simp

theorem addPState_ne_iff (a b : BitVec 64) :
    (Arm64.ConditionHolds .NE (AtomSep.addPState a b) = true) ↔ (a + b ≠ 0#64) := by
  rw [AtomSep.conditionHolds_NE_addPState]; simp

theorem subPState_ne_iff (a b : BitVec 64) :
    (Arm64.ConditionHolds .NE (AtomSep.subPState a b) = true) ↔ (a ≠ b) := by
  rw [AtomSep.conditionHolds_NE_subPState]; simp

theorem subPState32_eq_false {a b : BitVec 32} (h : a ≠ b) :
    Arm64.ConditionHolds .EQ (AtomSep.subPState a b) = false := by
  unfold Arm64.ConditionHolds AtomSep.subPState AtomSep.AddWithCarry
  simp only [↓reduceIte, beq_eq_false_iff_ne]; intro heq; exact h (by bv_omega)

theorem subPState64_ne_true_of_ne {a b : BitVec 64} (h : a ≠ b) :
    Arm64.ConditionHolds .NE (AtomSep.subPState a b) = true := by
  rw [subPState_ne_iff]; exact h

theorem ofNat64_beq_zero_true {n : Nat} (h : n = 0) : (BitVec.ofNat 64 n == 0#64) = true := by simp [h]

theorem ofNat64_beq_zero_false {n : Nat} (hn : n < 2 ^ 63) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h; exact hne (nat_eq_zero_of_ofNat64_beq hn (beq_iff_eq.mpr h))

theorem ofNat64_bne_zero_true {n : Nat} (hn : n < 2 ^ 63) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n != 0#64) = true := by
  simp only [bne, ofNat64_beq_zero_false hn hne, Bool.not_false]

theorem addPState_ls_true_of_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    Arm64.ConditionHolds .LS (AtomSep.addPState (BitVec.ofNat 64 n) 3#64) = true := by
  simp only [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, Bool.not_eq_true']
  have hmsb : ((if false = true then 1#(64 + 1) else 0#(64 + 1)) +
      (BitVec.zeroExtend (64 + 1) 3#64 + BitVec.zeroExtend (64 + 1) (BitVec.ofNat 64 n))).msb = false := by
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, BitVec.toNat_add, BitVec.zeroExtend,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [hmsb]; rfl

theorem addPState_ls_false_niche2 :
    Arm64.ConditionHolds .LS (AtomSep.addPState nicheMinus2Word 3#64) = false := by decide

theorem addPState_ls_false_niche1 :
    Arm64.ConditionHolds .LS (AtomSep.addPState vecNoneNicheWord 3#64) = false := by decide

theorem subPState_cc_true_niche2 :
    Arm64.ConditionHolds .CC (AtomSep.subPState (nicheMinus2Word + 2#64) 2#64) = true := by decide

theorem subPState_cc_true_niche1 :
    Arm64.ConditionHolds .CC (AtomSep.subPState (vecNoneNicheWord + 2#64) 2#64) = true := by decide

theorem subPState_cc_false_of_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n + 2#64) 2#64) = false := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry, Bool.not_eq_false']
  rw [BitVec.msb_eq_decide, decide_eq_true_eq]
  simp only [↓reduceIte, BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_not]; omega

theorem addPState_eq_false_of_lt63 {n : Nat} (hn : n < 2 ^ 63) :
    Arm64.ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 n) 1#64) = false := by
  rw [← Bool.not_eq_true, addPState_eq_iff]; intro h
  exact ofNat64_ne_nicheMinus1 hn (by
    have : BitVec.ofNat 64 n = (BitVec.ofNat 64 n + 1#64) - 1#64 := by bv_omega
    rw [h] at this; exact this)

theorem fmov_roundtrip_trunc64 (v : BitVec 128) (u : BitVec 64) :
    ((((v.truncate 64).zeroExtend 128) &&& 0xffffffffffffffff#128) |||
      (u.zeroExtend 128 <<< 64)).truncate 64 = v.truncate 64 := by
  rw [VDec.IR.truncate64_fmovHiD]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem bfi_zero_trunc8_v2 (w : BitVec 64) :
    (Arm64.evalBitfield .W64 .BFM 0#64 w 56 55).truncate 8 = 0#8 :=
  AutoStatesFromEngine.bfi_zero_trunc8 w

theorem bfi_two_trunc8_v2 (w : BitVec 64) :
    (Arm64.evalBitfield .W64 .BFM 2#64 w 56 55).truncate 8 = 2#8 := by
  change (2#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
    (w &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8).truncate 8 = 2#8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem bfi_lsr8_reassemble_v2 (w : BitVec 64) :
    Arm64.evalBitfield .W64 .BFM (BitVec.zeroExtend 64 (w.truncate 32)) (w >>> 8) 56 55 = w :=
  AutoStatesFromEngine.bfi_lsr8_reassemble w

theorem mul24_shift_v2 (cap : Nat) :
    ((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3) = BitVec.ofNat 64 (cap * 24) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem mul24_shl_eq (cap : Nat) :
    ((BitVec.ofNat 64 cap + (BitVec.ofNat 64 cap <<< 1)) <<< 3) = BitVec.ofNat 64 (24 * cap) := by
  rw [mul24_shift_v2 cap, Nat.mul_comm]

theorem word64_readSlice_append_left {xs ys : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ xs.length) :
    word64OfBytesLE (readSlice (xs ++ ys) off 8) 0 = word64OfBytesLE (readSlice xs off 8) 0 := by
  rw [readSlice_append_left h]

theorem word64_readSlice_append_right {xs ys : List (BitVec 8)} {off : Nat} (h : xs.length ≤ off) :
    word64OfBytesLE (readSlice (xs ++ ys) off 8) 0 = word64OfBytesLE (readSlice ys (off - xs.length) 8) 0 := by
  rw [readSlice_append_right h]

theorem word64_readSlice_0_leBytes64 (w : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 w ++ rest) 0 8) 0 = w := by
  rw [readSlice_append_left (by simp),
    show readSlice (leBytes64 w) 0 8 = leBytes64 w by unfold readSlice; simp]
  exact AtomSep.Pure.word64OfBytesLE_leBytes64 w

theorem word64_readSlice_8_leBytes64 (w0 w1 : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 w0 ++ leBytes64 w1 ++ rest) 8 8) 0 = w1 := by
  rw [List.append_assoc, word64_readSlice_append_right (by simp), leBytes64_length]
  exact word64_readSlice_0_leBytes64 w1 rest

theorem word64_readSlice_16_leBytes64 (w0 w1 w2 : BitVec 64) (rest : List (BitVec 8)) :
    word64OfBytesLE (readSlice (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2 ++ rest) 16 8) 0 = w2 := by
  rw [List.append_assoc, word64_readSlice_append_right (by simp), List.length_append,
    leBytes64_length, leBytes64_length]
  exact word64_readSlice_0_leBytes64 w2 rest

theorem word64_readSlice_leBytes64_exact (w : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 w) 0 8) 0 = w := by
  rw [← List.append_nil (leBytes64 w)]; exact word64_readSlice_0_leBytes64 w []

private theorem leBytes128_eq_lane64 (v : BitVec 128) :
    leBytes128 v = leBytes64 (AtomSep.Pure.lane64 v 0) ++ leBytes64 (AtomSep.Pure.lane64 v 1) := by
  unfold leBytes128
  exact congrArg₂ (· ++ ·)
    (congrArg leBytes64 (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [AtomSep.Pure.lane64, hi]))
    (congrArg leBytes64 (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [AtomSep.Pure.lane64, hi, Nat.add_comm]))

theorem leBytes128_simdIns64_hi (lo hi : BitVec 64) :
    leBytes128 (VDec.IR.evalSimdInsDupVecVal true false 24#5 3#4 (hi.zeroExtend 128) (lo.zeroExtend 128)) =
      leBytes64 lo ++ leBytes64 hi := by
  rw [leBytes128_eq_lane64, VDec.IR.evalSimdInsDupVecVal_ins_gpr]
  change leBytes64 (AtomSep.Pure.lane64 (Arm64.setSimdLane (lo.zeroExtend 128) 64 1 (hi.zeroExtend 128)) 0) ++
    leBytes64 (AtomSep.Pure.lane64 (Arm64.setSimdLane (lo.zeroExtend 128) 64 1 (hi.zeroExtend 128)) 1) = _
  rw [VDec.IR.lane64_setSimdLane (lo.zeroExtend 128) (hi.zeroExtend 128) (by decide) (by decide),
    VDec.IR.lane64_setSimdLane (lo.zeroExtend 128) (hi.zeroExtend 128) (by decide) (by decide)]
  simp [AtomSep.Pure.lane64]

theorem leBytes128_simdIns64_lo (v : BitVec 128) (lo hi : BitVec 64) (hhi : v.extractLsb' 64 64 = hi) :
    leBytes128 (VDec.IR.evalSimdInsDupVecVal true false 8#5 3#4 (lo.zeroExtend 128) v) =
      leBytes64 lo ++ leBytes64 hi := by
  have h1 : AtomSep.Pure.lane64 v 1 = hi := by
    rw [← hhi]; apply BitVec.eq_of_getLsbD_eq; intro i hi_lt; simp [AtomSep.Pure.lane64, hi_lt, Nat.add_comm]
  rw [leBytes128_eq_lane64, VDec.IR.evalSimdInsDupVecVal_ins_gpr]
  change leBytes64 (AtomSep.Pure.lane64 (Arm64.setSimdLane v 64 0 (lo.zeroExtend 128)) 0) ++
    leBytes64 (AtomSep.Pure.lane64 (Arm64.setSimdLane v 64 0 (lo.zeroExtend 128)) 1) = _
  rw [VDec.IR.lane64_setSimdLane v (lo.zeroExtend 128) (by decide) (by decide),
    VDec.IR.lane64_setSimdLane v (lo.zeroExtend 128) (by decide) (by decide)]
  simp [h1]

theorem reassemble_u64_1_4_2_1_v2 (w : BitVec 64) :
    [(leBytes64 w).headD 0#8] ++
      (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice (leBytes64 w) 1 4) 0) |||
        (BitVec.zeroExtend 64 ((word16OfBytesLE (readSlice (leBytes64 w) 5 2) 0).zeroExtend 32 |||
          (((readSlice (leBytes64 w) 7 1).headD 0#8).zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      leBytes64 w := by
  have hb4 : (readSlice (leBytes64 w) 1 4).length = 4 := readSlice_length (by rw [leBytes64_length]; decide)
  have hb2 : (readSlice (leBytes64 w) 5 2).length = 2 := readSlice_length (by rw [leBytes64_length]; decide)
  have h3 : (readSlice (leBytes64 w) 7 1).headD 0#8 = (leBytes64 w)[7]'(by rw [leBytes64_length]; decide) := by
    unfold leBytes64 readSlice; rfl
  rw [h3, v2_x28_eq_v1_x28, pack_x28_bytes7_slices _ _ _ hb4 hb2]
  unfold leBytes64 readSlice; rfl

theorem v2_x28_take7_of_readSlice (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs (off + 1) 4) 0) |||
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs (off + 5) 2) 0) |||
        (BitVec.zeroExtend 32 ((readSlice bs (off + 7) 1).headD 0#8) <<< 16)) <<< 32))).take 7 =
      readSlice bs (off + 1) 7 := by
  set w := word64OfBytesLE (readSlice bs off 8) 0
  have hw : leBytes64 w = readSlice bs off 8 := leBytes64_word64_readSlice8 bs off h
  have hsub : ∀ o n, o + n ≤ 8 → readSlice bs (off + o) n = readSlice (leBytes64 w) o n := fun o n ho => by
    rw [hw]; unfold readSlice; rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hd1 := congrArg (List.drop 1) (reassemble_u64_1_4_2_1_v2 w)
  simp only [List.singleton_append, List.drop_succ_cons, List.drop_zero] at hd1
  rw [hsub 1 4 (by decide), hsub 5 2 (by decide), hsub 7 1 (by decide), hd1, hw]
  unfold readSlice; rw [List.drop_take, List.drop_drop]

private theorem leBytes64_shl8_or_b0 (x : BitVec 64) (b : BitVec 8) :
    leBytes64 ((x <<< 8) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) =
      [b] ++ (leBytes64 x).take 7 := by
  have hb (k : Nat) (hk : k < 7) :
      BitVec.extractLsb' (8 * (k + 1)) 8 ((x <<< 8) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) =
        BitVec.extractLsb' (8 * k) 8 x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb0_ge : b.getLsbD (8 * (k + 1) + i) = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, show ¬ (8 * (k + 1) + i < 8) by omega,
      show 8 * (k + 1) + i < 64 by omega, show 8 * (k + 1) + i - 8 = 8 * k + i by omega,
      hb0_ge, decide_true, decide_false, Bool.true_and, Bool.and_false, Bool.not_false, Bool.or_false]
  have hb0 : BitVec.extractLsb' 0 8 ((x <<< 8) ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi, show i < 64 by omega]
  unfold leBytes64; simp only [List.take_succ_cons, List.take_zero, List.singleton_append]
  exact congrArg₂ List.cons hb0 <| congrArg₂ List.cons (hb 0 (by decide)) <|
    congrArg₂ List.cons (hb 1 (by decide)) <| congrArg₂ List.cons (hb 2 (by decide)) <|
    congrArg₂ List.cons (hb 3 (by decide)) <| congrArg₂ List.cons (hb 4 (by decide)) <|
    congrArg₂ List.cons (hb 5 (by decide)) <| congrArg₂ List.cons (hb 6 (by decide)) rfl

theorem v2_x9_shl8_of_readSlice (bs : List (BitVec 8)) (h : 8 ≤ bs.length) :
    leBytes64 (((BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs 1 4) 0) <<< 8) |||
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs 5 2) 0) |||
        (BitVec.zeroExtend 32 ((readSlice bs 7 1).headD 0#8) <<< 16)) <<< 40)) |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs 0 1).headD 0#8))) = readSlice bs 0 8 := by
  set w0 := word64OfBytesLE (readSlice bs 0 8) 0
  have hw0 : leBytes64 w0 = readSlice bs 0 8 := leBytes64_word64_readSlice8 bs 0 h
  rw [← hw0]
  have hsub : ∀ o n, o + n ≤ 8 → readSlice bs o n = readSlice (leBytes64 w0) o n := fun o n ho => by
    rw [hw0]; unfold readSlice; rw [List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hshl (a b : BitVec 64) : ((a <<< 8) ||| (b <<< 40)) = ((a ||| (b <<< 32)) <<< 8) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · simp [hi, h8, show i < 40 by omega]
    · by_cases h40 : i < 40
      · simp [hi, h8, h40, show i - 8 < 32 by omega]
      · simp [hi, h8, h40, show ¬ (i - 8 < 32) by omega, show i - 8 - 32 = i - 40 by omega]
  rw [hsub 0 1 (by decide), hsub 1 4 (by decide), hsub 5 2 (by decide), hsub 7 1 (by decide),
    hshl, leBytes64_shl8_or_b0, show (readSlice (leBytes64 w0) 0 1).headD 0#8 = (leBytes64 w0).headD 0#8 by
      unfold leBytes64 readSlice; rfl]
  exact reassemble_u64_1_4_2_1_v2 w0

theorem v2_leBytes32_getD0_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off < bs.length) :
    [(leBytes32 (BitVec.zeroExtend 32 ((readSlice bs off 1).headD 0#8))).getD 0 0#8] = readSlice bs off 1 := by
  unfold readSlice; cases hd : bs.drop off with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons b _ =>
    simp only [List.take_succ_cons, List.take_zero, List.headD_cons]
    unfold leBytes32; simp only [List.getD_cons_zero]
    congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi, show i < 32 by omega]

theorem write_u64_b1_w4_h2_b1 (u8 : List (BitVec 8)) (w : BitVec 64) (hu8 : u8.length = 8) :
    writeSlice (writeSlice (writeSlice (writeSlice u8 0
      [w.truncate 8]) 5
      (leBytes16 ((((w >>> 8) >>> 32).truncate 32).truncate 16))) 7
      [((w >>> 8) >>> 48).truncate 8]) 1
      (leBytes32 ((w >>> 8).truncate 32)) = leBytes64 w := by
  rcases u8 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hu8
  unfold writeSlice leBytes32 leBytes16 leBytes64
  dsimp only [List.length_cons, List.length_nil, Nat.add_zero, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  repeat' apply congrArg₂ List.cons
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show j < 32 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show 8 + j < 32 by omega]; congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show 16 + j < 32 by omega]; congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show 24 + j < 32 by omega]; congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show j < 16 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj, show 8 + j < 16 by omega]; congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [BitVec.truncate, hj]
  · rfl

/-! ## 9. Staging, Packing, Unpacking & Scatter Combinators -/

theorem split_a0_240_stage (a0 : BitVec 64) :
    ptsToUninit (a0 + 240#64) 1656 =
      (ptsToUninit (a0 + 240#64) 8 ∗ ptsToUninit (a0 + 248#64) 328 ∗ ptsToUninit (a0 + 576#64) 8 ∗
       ptsToUninit (a0 + 584#64) 32 ∗ ptsToUninit (a0 + 616#64) 16 ∗ ptsToUninit (a0 + 632#64) 16 ∗
       ptsToUninit (a0 + 648#64) 16 ∗ ptsToUninit (a0 + 664#64) 16 ∗ ptsToUninit (a0 + 680#64) 16 ∗
       ptsToUninit (a0 + 696#64) 16 ∗ ptsToUninit (a0 + 712#64) 16 ∗ ptsToUninit (a0 + 728#64) 16 ∗
       ptsToUninit (a0 + 744#64) 16 ∗ ptsToUninit (a0 + 760#64) 16 ∗ ptsToUninit (a0 + 776#64) 16 ∗
       ptsToUninit (a0 + 792#64) 16 ∗ ptsToUninit (a0 + 808#64) 16 ∗ ptsToUninit (a0 + 824#64) 16 ∗
       ptsToUninit (a0 + 840#64) 8 ∗ ptsToUninit (a0 + 848#64) 8 ∗ ptsToUninit (a0 + 856#64) 24 ∗
       ptsToUninit (a0 + 880#64) 8 ∗ ptsToUninit (a0 + 888#64) 16 ∗ ptsToUninit (a0 + 904#64) 992) := by
  have h := ptsToUninit_eq_list a0 240
    [8, 328, 8, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 24, 8, 16, 992] (by decide)
  v2_unfold_list h; exact h

theorem v2_stage_merge_s250_L (a0 : BitVec 64) (u250 bs : List (BitVec 8)) (o : Nat)
    (hu250 : u250.length = 32) (hbnd : o + 232 ≤ bs.length) :
    (((((((((((((((ptsTo (a0 + 584#64) .full u250 ∗
      ptsTo (a0 + 616#64) .full (leBytes128 (word128OfBytesLE (readSlice bs o 16) 0))) ∗
      ptsTo (a0 + 632#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 16) 16) 0))) ∗
      ptsTo (a0 + 648#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 32) 16) 0))) ∗
      ptsTo (a0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 48) 16) 0))) ∗
      ptsTo (a0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 64) 16) 0))) ∗
      ptsTo (a0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 80) 16) 0))) ∗
      ptsTo (a0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 96) 16) 0))) ∗
      ptsTo (a0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 112) 16) 0))) ∗
      ptsTo (a0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 128) 16) 0))) ∗
      ptsTo (a0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 144) 16) 0))) ∗
      ptsTo (a0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 160) 16) 0))) ∗
      ptsTo (a0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 176) 16) 0))) ∗
      ptsTo (a0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 192) 16) 0))) ∗
      ptsTo (a0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 208) 16) 0))) ∗
      ptsTo (a0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice bs (o + 224) 8) 0))) ⊢
      ptsTo (a0 + 584#64) .full (u250 ++ readSlice bs o 232) := by
  have hr (k len : Nat) (h : k + len ≤ bs.length) : (readSlice bs k len).length = len := readSlice_length h
  have m16 (off n1 : Nat) (ho : 616 + n1 = off) (hn : n1 ≤ 224) (h : o + n1 + 16 ≤ bs.length) :
      (ptsTo (a0 + 616#64) .full (readSlice bs o n1) ∗
       ptsTo (a0 + BitVec.ofNat 64 off) .full (readSlice bs (o + n1) 16)) =
        ptsTo (a0 + 616#64) .full (readSlice bs o (n1 + 16)) := by
    rw [← readSlice_adj_append bs o n1 16 h,
      ptsTo_append (by rw [hr o n1 (by omega), hr (o + n1) 16 h]; omega),
      hr o n1 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, ho]
  rw [leBytes128_word128_readSlice16 bs o (by omega), leBytes128_word128_readSlice16 bs (o + 16) (by omega),
    leBytes128_word128_readSlice16 bs (o + 32) (by omega), leBytes128_word128_readSlice16 bs (o + 48) (by omega),
    leBytes128_word128_readSlice16 bs (o + 64) (by omega), leBytes128_word128_readSlice16 bs (o + 80) (by omega),
    leBytes128_word128_readSlice16 bs (o + 96) (by omega), leBytes128_word128_readSlice16 bs (o + 112) (by omega),
    leBytes128_word128_readSlice16 bs (o + 128) (by omega), leBytes128_word128_readSlice16 bs (o + 144) (by omega),
    leBytes128_word128_readSlice16 bs (o + 160) (by omega), leBytes128_word128_readSlice16 bs (o + 176) (by omega),
    leBytes128_word128_readSlice16 bs (o + 192) (by omega), leBytes128_word128_readSlice16 bs (o + 208) (by omega),
    leBytes64_word64_readSlice8 bs (o + 224) (by omega)]
  have hall : (ptsTo (a0 + 584#64) .full u250 ∗ ptsTo (a0 + 616#64) .full (readSlice bs o 232)) =
      ptsTo (a0 + 584#64) .full (u250 ++ readSlice bs o 232) := by
    symm; rw [ptsTo_append (by rw [hu250, hr o 232 hbnd]; decide), hu250, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm8 : (ptsTo (a0 + 616#64) .full (readSlice bs o 224) ∗ ptsTo (a0 + 840#64) .full (readSlice bs (o + 224) 8)) =
      ptsTo (a0 + 616#64) .full (readSlice bs o 232) := by
    rw [← readSlice_adj_append bs o 224 8 hbnd, ptsTo_append (by rw [hr o 224 (by omega), hr (o + 224) 8 hbnd]; decide),
      hr o 224 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  iStart as [[[[[[[[[[[[[[[h584 h0] h1] h2] h3] h4] h5] h6] h7] h8] h9] h10] h11] h12] h13] h14]
  iCombine h0 h1 as h01; rw [m16 632 16 rfl (by decide) (by omega)]
  iCombine h01 h2 as h02; rw [m16 648 32 rfl (by decide) (by omega)]
  iCombine h02 h3 as h03; rw [m16 664 48 rfl (by decide) (by omega)]
  iCombine h03 h4 as h04; rw [m16 680 64 rfl (by decide) (by omega)]
  iCombine h04 h5 as h05; rw [m16 696 80 rfl (by decide) (by omega)]
  iCombine h05 h6 as h06; rw [m16 712 96 rfl (by decide) (by omega)]
  iCombine h06 h7 as h07; rw [m16 728 112 rfl (by decide) (by omega)]
  iCombine h07 h8 as h08; rw [m16 744 128 rfl (by decide) (by omega)]
  iCombine h08 h9 as h09; rw [m16 760 144 rfl (by decide) (by omega)]
  iCombine h09 h10 as h010; rw [m16 776 160 rfl (by decide) (by omega)]
  iCombine h010 h11 as h011; rw [m16 792 176 rfl (by decide) (by omega)]
  iCombine h011 h12 as h012; rw [m16 808 192 rfl (by decide) (by omega)]
  iCombine h012 h13 as h013; rw [m16 824 208 rfl (by decide) (by omega)]
  iCombine h013 h14 as h014; rw [hm8]
  iCombine h584 h014 as hfin; rw [hall]; iExact hfin

theorem v2_merge_s250_24_8_L (a0 : BitVec 64) (s250lo u250m bs : List (BitVec 8)) (o : Nat)
    (h24 : s250lo.length = 24) (h8 : u250m.length = 8) (hbnd : o + 232 ≤ bs.length) :
    ((ptsTo (a0 + 584#64) .full s250lo ∗ ptsTo (a0 + 608#64) .full u250m ∗
      ptsTo (a0 + 616#64) .full (leBytes128 (word128OfBytesLE (readSlice bs o 16) 0)) ∗
      ptsTo (a0 + 632#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 16) 16) 0))) ∗
     (ptsTo (a0 + 648#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 32) 16) 0)) ∗
      ptsTo (a0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 48) 16) 0)) ∗
      ptsTo (a0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 64) 16) 0)) ∗
      ptsTo (a0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 80) 16) 0))) ∗
     (ptsTo (a0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 96) 16) 0)) ∗
      ptsTo (a0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 112) 16) 0)) ∗
      ptsTo (a0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 128) 16) 0)) ∗
      ptsTo (a0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 144) 16) 0))) ∗
     (ptsTo (a0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 160) 16) 0)) ∗
      ptsTo (a0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 176) 16) 0)) ∗
      ptsTo (a0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 192) 16) 0)) ∗
      ptsTo (a0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice bs (o + 208) 16) 0)) ∗
      ptsTo (a0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice bs (o + 224) 8) 0)))) ⊢
      ptsTo (a0 + 584#64) .full (s250lo ++ u250m ++ readSlice bs o 232) := by
  iStart as [[h584 [h608 [h616 h632]]] [[h648 [h664 [h680 h696]]] [[h712 [h728 [h744 h760]]] [h776 [h792 [h808 [h824 h840]]]]]]]
  iCombine h584 h608 as hu250
  rw [merge_pts_off (base := a0) (o1 := 584) (o2 := 608) (n1 := 24) (n2 := 8) s250lo u250m h24 h8]
  iCombine hu250 h616 h632 h648 h664 h680 h696 h712 h728 h744 h760 h776 h792 h808 h824 h840 as hall
  iApply (v2_stage_merge_s250_L a0 (s250lo ++ u250m) bs o (by simp [h24, h8]) hbnd); iExact hall

theorem v2_stage_merge_s360 (a0 : BitVec 64) (lo24 mid8 hi16 : List (BitVec 8))
    (hlo : lo24.length = 24) (hmid : mid8.length = 8) (hhi : hi16.length = 16) :
    (ptsTo (a0 + 856#64) .full lo24 ∗ ptsTo (a0 + 880#64) .full mid8 ∗ ptsTo (a0 + 888#64) .full hi16) ⊢
      ptsTo (a0 + 856#64) .full (lo24 ++ mid8 ++ hi16) := by
  iStart as [h1 [h2 h3]]
  iCombine h1 h2 as h12; rw [merge_pts_off (base := a0) (o1 := 856) (o2 := 880) (n1 := 24) (n2 := 8) _ _ hlo hmid]
  iCombine h12 h3 as h123
  rw [merge_pts_off (base := a0) (o1 := 856) (o2 := 888) (n1 := 32) (n2 := 16) _ _ (by simp [hlo, hmid]) hhi]
  iExact h123

theorem v2_enc392_stage_finish_L (a0 tag : BitVec 64)
    (u250 u360lo u360m u360hi src392 : List (BitVec 8))
    (hu250 : u250.length = 32) (hlo : u360lo.length = 24) (hm : u360m.length = 8)
    (hhi : u360hi.length = 16) (h392 : src392.length = 392) :
    ((((((((((ptsTo (a0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xc8 16) 0)) ∗
              ptsTo (a0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xd8 16) 0))) ∗
              ptsTo (a0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x118 16) 0))) ∗
              ptsTo (a0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x128 16) 0))) ∗
              ptsTo (a0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x138 16) 0))) ∗
              ptsTo (a0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x148 16) 0))) ∗
              ptsTo (a0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x158 16) 0))) ∗
              ptsTo (a0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x168 16) 0))) ∗
              ptsTo (a0 + 856#64) .full (writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice src392 0x81 16) 0))) 15 (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)))) ∗
     ((((((((((((ptsTo (a0 + 584#64) .full u250 ∗
              ptsTo (a0 + 616#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x98 16) 0))) ∗
              ptsTo (a0 + 632#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xa8 16) 0))) ∗
              ptsTo (a0 + 648#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xb8 16) 0))) ∗
              ptsTo (a0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xe8 16) 0))) ∗
              ptsTo (a0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0xf8 16) 0))) ∗
              ptsTo (a0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice src392 0x108 16) 0))) ∗
              ptsTo (a0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice src392 0x178 8) 0))) ∗
              ptsTo (a0 + 880#64) .full u360m) ∗
              ptsTo (a0 + 888#64) .full (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice src392 0x69 8) 0))) 7 (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)))) ∗
              ptsTo (a0 + 1896#64) .full (leBytes64 tag)) ∗
              ptsTo (a0 + 1904#64) .full src392) ∗
              ptsToUninit (a0 + 2296#64) 16))) ⊢
      |==> (∃ₛ s250 s360 s770 : List (BitVec 8),
        ⌜s250.length = 0x108 ∧ s250.drop 0x20 = readSlice src392 0x98 0xe8 ∧
          s360.length = 0x30 ∧ s360.take 23 = readSlice src392 0x81 23 ∧
          readSlice s360 0x20 15 = readSlice src392 0x69 15 ∧ s770.length = 0x28⌝ ∗
        ptsTo (a0 + 584#64) .full s250 ∗ ptsTo (a0 + 856#64) .full s360 ∗
        ptsTo (a0 + 1896#64) .full s770 ∗ ptsToUninit (a0 + 1936#64) 376) := by
  rw [leBytes128_word128_readSlice16 src392 0x81 (by omega), leBytes64_word64_readSlice8 src392 0x90 (by omega),
    leBytes64_word64_readSlice8 src392 0x69 (by omega), leBytes64_word64_readSlice8 src392 0x70 (by omega)]
  obtain ⟨hlo_len, hlo_t23⟩ := ws_s360_lo_take23 u360lo src392 0x81 hlo (by omega)
  obtain ⟨hhi_len, hhi_t15⟩ := ws_s360_hi_take15 u360hi src392 0x69 hhi (by omega)
  set lo24 := writeSlice (writeSlice u360lo 0 (readSlice src392 0x81 16)) 15 (readSlice src392 0x90 8)
  set hi16 := writeSlice (writeSlice u360hi 0 (readSlice src392 0x69 8)) 7 (readSlice src392 0x70 8)
  iStart as [[[[[[[[[h664 h680] h744] h760] h776] h792] h808] h824] hlop]
             [[[[[[[[[[[[hu250p h616] h632] h648] h696] h712] h728] h840] hmp] hhip] htag] hsrc] hg2296]]
  iCombine hu250p h616 h632 h648 h664 h680 h696 h712 h728 h744 h760 h776 h792 h808 h824 h840 as hall250
  iDestruct (v2_stage_merge_s250_L a0 u250 src392 0x98 hu250 (by omega)) with [hall250] as hs250p
  iDestruct (v2_stage_merge_s360 a0 lo24 u360m hi16 hlo_len hm hhi_len) with [hlop hmp hhip] as hs360p
  have hs770_bupd := AutoStatesFromEngine.split_s770_enc392 (a0 - 8#64) tag src392 h392
  rw [show (a0 - 8#64) + 0x770#64 = a0 + 1896#64 by bv_omega, show (a0 - 8#64) + 0x778#64 = a0 + 1904#64 by bv_omega,
    show (a0 - 8#64) + 0x900#64 = a0 + 2296#64 by bv_omega, show (a0 - 8#64) + 0x798#64 = a0 + 1936#64 by bv_omega] at hs770_bupd
  iMod (hs770_bupd) with [htag hsrc hg2296] as [hs770p hg1936]
  iModIntro; iExists (u250 ++ readSlice src392 0x98 0xe8); iExists (lo24 ++ u360m ++ hi16); iExists (leBytes64 tag ++ src392.take 32)
  iSplitL []
  · iPureIntro
    refine ⟨by simp [hu250, readSlice_length (bs := src392) (off := 0x98) (len := 0xe8) (by omega)],
      by rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append],
      by simp [hlo_len, hm, hhi_len],
      by simp only [List.append_assoc]; rw [List.take_append_of_le_length (by omega)]; exact hlo_t23,
      by unfold readSlice; rw [List.drop_append_of_le_length (by simp [hlo_len, hm]),
           List.drop_eq_nil_of_le (by simp [hlo_len, hm]), List.nil_append]; exact hhi_t15,
      by simp [List.length_take, h392]⟩
  · iFrame!

theorem merge_11x16_v2 (dst : BitVec 64) (bs : List (BitVec 8)) (h176 : bs.length = 176) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE (readSlice bs 0 16) 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 16 16) 0)) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 32 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 48 16) 0)) ∗
      ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 64 16) 0)) ∗
      ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 80 16) 0)) ∗
      ptsTo (dst + 96#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 96 16) 0)) ∗
      ptsTo (dst + 112#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 112 16) 0)) ∗
      ptsTo (dst + 128#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 128 16) 0)) ∗
      ptsTo (dst + 144#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 144 16) 0)) ∗
      ptsTo (dst + 160#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 160 16) 0))) ⊢
      ptsTo dst .full bs := by
  rw [leBytes128_word128_readSlice16 bs 0 (by omega), leBytes128_word128_readSlice16 bs 16 (by omega),
    leBytes128_word128_readSlice16 bs 32 (by omega), leBytes128_word128_readSlice16 bs 48 (by omega),
    leBytes128_word128_readSlice16 bs 64 (by omega), leBytes128_word128_readSlice16 bs 80 (by omega),
    leBytes128_word128_readSlice16 bs 96 (by omega), leBytes128_word128_readSlice16 bs 112 (by omega),
    leBytes128_word128_readSlice16 bs 128 (by omega), leBytes128_word128_readSlice16 bs 144 (by omega),
    leBytes128_word128_readSlice16 bs 160 (by omega)]
  have m16 (o n : Nat) (ho : o + 16 + n ≤ 176 := by decide) :
      (ptsTo (dst + BitVec.ofNat 64 o) .full (readSlice bs o 16) ∗
        ptsTo (dst + BitVec.ofNat 64 (o + 16)) .full (readSlice bs (o + 16) n)) =
        ptsTo (dst + BitVec.ofNat 64 o) .full (readSlice bs o (16 + n)) := by
    rw [merge_pts_off (base := dst) (o1 := o) (o2 := o + 16) (n1 := 16) (n2 := n) _ _
      (readSlice_length (by omega)) (readSlice_length (by omega)) (by omega) (by omega),
      readSlice_adj_append bs o 16 n (by omega)]
  apply Entails.of_eq
  rw [m16 144 16, m16 128 32, m16 112 48, m16 96 64, m16 80 80, m16 64 96, m16 48 112, m16 32 128, m16 16 144]
  have h0 := m16 0 160; simp only [BitVec.add_zero] at h0; rw [h0]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h176)]

theorem split_1400_copy_v2 (a0 : BitVec 64) (uBs : List (BitVec 8)) (ekW0 : BitVec 64)
    (ekTail48 : List (BitVec 8)) (huBs : uBs.length = 104) (hek48 : ekTail48.length = 48) :
    let pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
    (ptsTo (a0 + 1400#64) .full (readSlice pbBs 0 16) ∗
      ptsTo (a0 + 1416#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x10 16) 0)) ∗
      ptsTo (a0 + 1432#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x20 16) 0)) ∗
      ptsTo (a0 + 1448#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x30 16) 0)) ∗
      ptsTo (a0 + 1464#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x40 16) 0)) ∗
      ptsTo (a0 + 1480#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x50 16) 0)) ∗
      ptsTo (a0 + 1496#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x60 16) 0)) ∗
      ptsTo (a0 + 1512#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x70 16) 0)) ∗
      ptsTo (a0 + 1528#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x80 16) 0)) ∗
      ptsTo (a0 + 1544#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x90 16) 0))) ⊢
      |==> (ptsToUninit (a0 + 1400#64) 104 ∗ ptsTo (a0 + 1504#64) .full (leBytes64 ekW0) ∗
        ptsTo (a0 + 1512#64) .full ekTail48) := by
  intro pbBs
  have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
  rw [leBytes128_word128_readSlice16 pbBs 0x10 (by omega), leBytes128_word128_readSlice16 pbBs 0x20 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x30 (by omega), leBytes128_word128_readSlice16 pbBs 0x40 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x50 (by omega), leBytes128_word128_readSlice16 pbBs 0x60 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x70 (by omega), leBytes128_word128_readSlice16 pbBs 0x80 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x90 (by omega)]
  have h60 : readSlice pbBs 0x60 16 = readSlice uBs 0x60 8 ++ leBytes64 ekW0 := by
    have h60a : (uBs.drop 0x60).length = 8 := by simp [huBs]
    have hle8 : (leBytes64 ekW0).length = 8 := leBytes64_length ekW0
    unfold readSlice; dsimp only [pbBs]
    rw [List.drop_append_of_le_length (by omega), ← List.append_assoc,
      List.take_append_of_le_length (by simp [h60a, hle8]), List.take_append, h60a, show 16 - 8 = 8 by decide,
      List.take_of_length_le (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have h70 : readSlice pbBs 0x70 16 ++ readSlice pbBs 0x80 16 ++ readSlice pbBs 0x90 16 = ekTail48 := by
    rw [readSlice_adj_append pbBs 0x70 16 16 (by omega), readSlice_adj_append pbBs 0x70 32 16 (by omega)]
    unfold readSlice; dsimp only [pbBs]
    rw [List.drop_append, huBs, List.drop_eq_nil_of_le (by omega), List.nil_append, show 0x70 - 104 = 8 by decide,
      List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append, leBytes64_length, Nat.sub_self,
      List.drop_zero, List.take_of_length_le (Nat.le_of_eq hek48)]
  iStart as [h0 [h1 [h2 [h3 [h4 [h5 [h6 [h7 [h8 h9]]]]]]]]]
  have hr60 : ptsTo (a0 + 1496#64) .full (readSlice pbBs 0x60 16) =
      (ptsTo (a0 + 1496#64) .full (readSlice uBs 0x60 8) ∗ ptsTo (a0 + 1504#64) .full (leBytes64 ekW0)) := by
    rw [h60, ptsTo_append (by simp [readSlice_length (bs := uBs) (off := 0x60) (len := 8) (by omega)]),
      readSlice_length (bs := uBs) (off := 0x60) (len := 8) (by omega), show (a0 + 1496#64) + 8#64 = a0 + 1504#64 by bv_omega]
  rw [hr60]; iDestruct h6 as [h6a h6b]
  iMod (by simpa [readSlice_length (bs := pbBs) (off := 0) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1400#64) (readSlice pbBs 0 16)) with [h0] as u0
  iMod (by simpa [readSlice_length (bs := pbBs) (off := 0x10) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1416#64) (readSlice pbBs 0x10 16)) with [h1] as u1
  iMod (by simpa [readSlice_length (bs := pbBs) (off := 0x20) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1432#64) (readSlice pbBs 0x20 16)) with [h2] as u2
  iMod (by simpa [readSlice_length (bs := pbBs) (off := 0x30) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1448#64) (readSlice pbBs 0x30 16)) with [h3] as u3
  iMod (by simpa [readSlice_length (bs := pbBs) (off := 0x40) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1464#64) (readSlice pbBs 0x40 16)) with [h4] as u4
  iMod (by simpa [readSlice_length (bs := pbBs) (off := 0x50) (len := 16) (by omega)] using ptsTo_uninit_of_full (a0 + 1480#64) (readSlice pbBs 0x50 16)) with [h5] as u5
  iMod (by simpa [readSlice_length (bs := uBs) (off := 0x60) (len := 8) (by omega)] using ptsTo_uninit_of_full (a0 + 1496#64) (readSlice uBs 0x60 8)) with [h6a] as u6
  iModIntro
  have hmU := Entails.of_eq (ptsToUninit_eq_list a0 1400 [16, 16, 16, 16, 16, 16, 8] (by decide)).symm
  v2_unfold_list hmU; iDestruct (hmU) with [u0 u1 u2 u3 u4 u5 u6] as huAll
  iCombine h7 h8 as h78
  rw [merge_pts_off (base := a0) (o1 := 1512) (o2 := 1528) (n1 := 16) (n2 := 16) _ _
    (readSlice_length (by omega)) (readSlice_length (by omega))]
  iCombine h78 h9 as hTail
  rw [merge_pts_off (base := a0) (o1 := 1512) (o2 := 1544) (n1 := 32) (n2 := 16) _ _
    (by simp [readSlice_length (by omega : 0x70 + 16 ≤ pbBs.length), readSlice_length (by omega : 0x80 + 16 ≤ pbBs.length)])
    (readSlice_length (by omega)), h70]
  iFrame!

private theorem readSlice1_zext_trunc8 (bs : List (BitVec 8)) (o : Nat) (ho : o < bs.length) :
    [(BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs o 1).headD 0#8))).truncate 8] = readSlice bs o 1 := by
  have ht : (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs o 1).headD 0#8))).truncate 8 =
      (readSlice bs o 1).headD 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  rw [ht]; unfold readSlice; cases hd : bs.drop o with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons _ _ => rfl

theorem v2_sretBytes010_190_of_enc392 (rb : MachineRegs) (enc392 s250 s360 : List (BitVec 8))
    (henc392_len : enc392.length = 392)
    (hs250_drop : s250.drop 32 = readSlice enc392 152 232)
    (hr23 : s360.take 23 = readSlice enc392 129 23)
    (hr15 : readSlice s360 32 15 = readSlice enc392 105 15)
    (hx9 : leBytes64 rb.x9 = readSlice enc392 0 8)
    (hx12 : rb.x12 = word64OfBytesLE (readSlice enc392 8 8) 0)
    (hx30 : rb.x30 = word64OfBytesLE (readSlice enc392 16 8) 0)
    (hx16 : rb.x16 = word64OfBytesLE (readSlice enc392 24 8) 0)
    (hx7 : rb.x7 = word64OfBytesLE (readSlice enc392 32 8) 0)
    (hx13 : rb.x13 = word64OfBytesLE (readSlice enc392 40 8) 0)
    (hx15 : rb.x15 = word64OfBytesLE (readSlice enc392 48 8) 0)
    (hx1 : rb.x1 = word64OfBytesLE (readSlice enc392 56 8) 0)
    (hx0 : rb.x0 = word64OfBytesLE (readSlice enc392 64 8) 0)
    (hx3 : rb.x3 = word64OfBytesLE (readSlice enc392 72 8) 0)
    (hx6 : rb.x6 = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 80 1).headD 0#8)))
    (hx28 : (leBytes64 rb.x28).take 7 = readSlice enc392 81 7)
    (hv3 : rb.simd.v3 = word128OfBytesLE (readSlice enc392 88 16) 0)
    (hx21 : rb.x21 = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 104 1).headD 0#8)))
    (hx4 : rb.x4 = word64OfBytesLE (readSlice enc392 120 8) 0)
    (hx5 : rb.x5 = word64OfBytesLE (readSlice enc392 384 8) 0) :
    sretBytes010_190 rb (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 128 1).headD 0#8)))
      s250 s360 ++ leBytes64 rb.x5 = enc392 := by
  dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
  rw [hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3, hx6, hx28, hv3, hx21, hx4, hx5]
  have hw8 : ∀ o, o + 8 ≤ 392 → leBytes64 (word64OfBytesLE (readSlice enc392 o 8) 0) = readSlice enc392 o 8 :=
    fun o ho => leBytes64_word64_readSlice8 enc392 o (by omega)
  rw [hw8 8 (by decide), hw8 16 (by decide), hw8 24 (by decide), hw8 32 (by decide),
    hw8 40 (by decide), hw8 48 (by decide), hw8 56 (by decide), hw8 64 (by decide), hw8 72 (by decide),
    readSlice1_zext_trunc8 enc392 80 (by omega), leBytes128_word128_readSlice16 enc392 88 (by omega),
    readSlice1_zext_trunc8 enc392 104 (by omega), hr15, hw8 120 (by decide),
    v2_leBytes32_getD0_readSlice1 enc392 128 (by omega), hr23, hs250_drop, hw8 384 (by decide)]
  simp only [List.append_assoc]
  have cat (o m n : Nat) (ho : o + m + n ≤ 392 := by decide) :
      readSlice enc392 o m ++ readSlice enc392 (o + m) n = readSlice enc392 o (m + n) :=
    readSlice_adj_append enc392 o m n (by omega)
  rw [cat 152 232 8, cat 129 23 240, cat 128 1 263, cat 120 8 264, cat 105 15 272, cat 104 1 287,
    cat 88 16 288, cat 81 7 304, cat 80 1 311, cat 72 8 312, cat 64 8 320, cat 56 8 328,
    cat 48 8 336, cat 40 8 344, cat 32 8 352, cat 24 8 360, cat 16 8 368, cat 8 8 376, cat 0 8 384]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq henc392_len)]

theorem v2_sretBytes008_190_of_enc392 (rb : MachineRegs) (enc392 s250 s360 : List (BitVec 8))
    (henc392_len : enc392.length = 392)
    (hs250_drop : s250.drop 32 = readSlice enc392 160 232)
    (hs360_lo : s360.take 23 = readSlice enc392 137 23)
    (hs360_hi : readSlice s360 32 15 = readSlice enc392 113 15)
    (hx18 : rb.x18 = word64OfBytesLE (readSlice enc392 0 8) 0)
    (hx9 : rb.x9 = word64OfBytesLE (readSlice enc392 8 8) 0)
    (hx12 : rb.x12 = word64OfBytesLE (readSlice enc392 16 8) 0)
    (hx30 : rb.x30 = word64OfBytesLE (readSlice enc392 24 8) 0)
    (hx16 : rb.x16 = word64OfBytesLE (readSlice enc392 32 8) 0)
    (hx7 : rb.x7 = word64OfBytesLE (readSlice enc392 40 8) 0)
    (hx13 : rb.x13 = word64OfBytesLE (readSlice enc392 48 8) 0)
    (hx15 : rb.x15 = word64OfBytesLE (readSlice enc392 56 8) 0)
    (hx1 : rb.x1 = word64OfBytesLE (readSlice enc392 64 8) 0)
    (hx0 : rb.x0 = word64OfBytesLE (readSlice enc392 72 8) 0)
    (hx3 : rb.x3 = word64OfBytesLE (readSlice enc392 80 8) 0)
    (hx6 : rb.x6 = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 88 1).headD 0#8)))
    (hx28 : (leBytes64 rb.x28).take 7 = readSlice enc392 89 7)
    (hv3 : rb.simd.v3 = word128OfBytesLE (readSlice enc392 96 16) 0)
    (hx21 : rb.x21 = BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 112 1).headD 0#8)))
    (hx4 : rb.x4 = word64OfBytesLE (readSlice enc392 128 8) 0) :
    leBytes64 rb.x18 ++
      sretBytes010_190 rb (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 136 1).headD 0#8)))
        s250 s360 = enc392 := by
  dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
  rw [hx18, hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3, hx6, hx28, hv3, hx21, hx4]
  have hw8 : ∀ o, o + 8 ≤ 392 → leBytes64 (word64OfBytesLE (readSlice enc392 o 8) 0) = readSlice enc392 o 8 :=
    fun o ho => leBytes64_word64_readSlice8 enc392 o (by omega)
  rw [hw8 0 (by decide), hw8 8 (by decide), hw8 16 (by decide), hw8 24 (by decide),
    hw8 32 (by decide), hw8 40 (by decide), hw8 48 (by decide), hw8 56 (by decide),
    hw8 64 (by decide), hw8 72 (by decide), hw8 80 (by decide),
    readSlice1_zext_trunc8 enc392 88 (by omega), leBytes128_word128_readSlice16 enc392 96 (by omega),
    readSlice1_zext_trunc8 enc392 112 (by omega), hs360_hi, hw8 128 (by decide),
    v2_leBytes32_getD0_readSlice1 enc392 136 (by omega), hs360_lo, hs250_drop]
  simp only [← List.append_assoc]
  have cat (a n m : Nat) (ho : a + n + m ≤ 392 := by decide) :
      readSlice enc392 a n ++ readSlice enc392 (a + n) m = readSlice enc392 a (n + m) :=
    readSlice_adj_append enc392 a n m (by omega)
  rw [cat 0 8 8, cat 0 16 8, cat 0 24 8, cat 0 32 8, cat 0 40 8, cat 0 48 8, cat 0 56 8,
    cat 0 64 8, cat 0 72 8, cat 0 80 8, cat 0 88 1, cat 0 89 7, cat 0 96 16, cat 0 112 1,
    cat 0 113 15, cat 0 128 8, cat 0 136 1, cat 0 137 23, cat 0 160 232]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq henc392_len)]

theorem unpack_spqrErr_3u64_v2 (errPtr : BitVec 64) (err : Error) :
    SpqrErrorOwn errPtr .full err ⊢
      ∃ₛ w0 w1 w2 : BitVec 64,
        ptsTo errPtr .full (leBytes64 w0) ∗ ptsTo (errPtr + 8#64) .full (leBytes64 w1) ∗
        ptsTo (errPtr + 16#64) .full (leBytes64 w2) ∗ SpqrErrWitness w0 w1 w2 err := by
  dsimp only [SpqrErrorOwn]; iStart as ⟨%bs24, %hbsP, hbs, hextra⟩
  obtain ⟨_, hbsM⟩ := hbsP; have hlen : bs24.length = 24 := hbsM.1
  set w0 := word64OfBytesLE (readSlice bs24 0 8) 0
  set w1 := word64OfBytesLE (readSlice bs24 8 8) 0
  set w2 := word64OfBytesLE (readSlice bs24 16 8) 0
  have heq24 : leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2) = bs24 := by
    dsimp only [w0, w1, w2]
    rw [leBytes64_word64_readSlice8 bs24 0 (by omega), leBytes64_word64_readSlice8 bs24 8 (by omega),
      leBytes64_word64_readSlice8 bs24 16 (by omega), ← List.append_assoc,
      readSlice_adj_append bs24 0 8 8 (by omega), readSlice_adj_append bs24 0 16 8 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hlen)]
  have hsp : ptsTo errPtr .full bs24 =
      (ptsTo errPtr .full (leBytes64 w0) ∗ ptsTo (errPtr + 8#64) .full (leBytes64 w1) ∗
        ptsTo (errPtr + 16#64) .full (leBytes64 w2)) := by
    rw [← heq24, ptsTo_append (by simp), leBytes64_length, ptsTo_append (by simp), leBytes64_length,
      show (errPtr + 8#64) + 8#64 = errPtr + 16#64 by bv_omega]
  rw [hsp]; iDestruct hbs as [h0 [h1 h2]]
  iExists w0; iExists w1; iExists w2
  iSplitL [h0]; · iExact h0
  iSplitL [h1]; · iExact h1
  iSplitL [h2]; · iExact h2
  dsimp only [SpqrErrWitness]; rw [heq24]
  iSplitL []; · iPureIntro; exact hbsM
  cases err <;> dsimp only <;> iExact hextra

theorem ptsTo_merge_eq {base : BitVec 64} {n1 n2 : Nat} (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = n1) (h2 : bs2.length = n2) (hb : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo base .full bs1 ∗ ptsTo (base + BitVec.ofNat 64 n1) .full bs2) =
      ptsTo base .full (bs1 ++ bs2) := by
  symm; rw [ptsTo_append (by rw [h1, h2]; exact hb), h1]

theorem pack_enc56_copy_v2 (dst capW : BitVec 64) (u24 src48 : List (BitVec 8))
    (hu24 : u24.length = 24) (h48 : src48.length = 48) :
    (ptsTo dst .full (leBytes64 capW) ∗
      ptsTo (dst + 8#64) .full (writeSlice (writeSlice (writeSlice u24 0 [(readSlice src48 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice src48 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice src48 16 8) 0))) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice src48 24 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes64 (word64OfBytesLE (readSlice src48 40 8) 0))) ⊢
      ptsToU64 dst .full capW ∗ ptsTo (dst + 8#64) .full src48 := by
  rw [headD_readSlice1_eq_trunc8 src48 (by omega), copy24_b1_q16_u8 u24 src48 hu24 (by omega),
    leBytes128_word128_readSlice16 src48 24 (by omega), leBytes64_word64_readSlice8 src48 40 (by omega)]
  have hcat : src48.take 24 ++ readSlice src48 24 24 = src48 := by
    unfold readSlice; rw [show (src48.drop 24).take 24 = src48.drop 24 from List.take_of_length_le (by simp [h48]),
      List.take_append_drop]
  iStart as [h0 [h1 [h2 h3]]]; iCombine h2 h3 as h23
  rw [merge_pts_off (base := dst) (o1 := 32) (o2 := 48) (n1 := 16) (n2 := 8) _ _
    (readSlice_length (by omega)) (readSlice_length (by omega)), readSlice_adj_append src48 24 16 8 (by omega)]
  iCombine h1 h23 as h123
  rw [merge_pts_off (base := dst) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 24) _ _
    (by simp [h48]) (readSlice_length (by omega)), hcat]
  dsimp only [ptsToU64]; iFrame!

private theorem pack_dec40_copy_v2 (dst capW : BitVec 64) (u24 src32 : List (BitVec 8))
    (hu24 : u24.length = 24) (h32 : src32.length = 32) :
    (ptsTo dst .full (leBytes64 capW) ∗
      ptsTo (dst + 8#64) .full (writeSlice (writeSlice (writeSlice u24 0 [(readSlice src32 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice src32 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice src32 16 8) 0))) ∗
      ptsTo (dst + 32#64) .full (leBytes64 (word64OfBytesLE (readSlice src32 24 8) 0))) ⊢
      ptsToU64 dst .full capW ∗ ptsTo (dst + 8#64) .full src32 := by
  rw [headD_readSlice1_eq_trunc8 src32 (by omega), copy24_b1_q16_u8 u24 src32 hu24 (by omega),
    leBytes64_word64_readSlice8 src32 24 (by omega)]
  have hcat : src32.take 24 ++ readSlice src32 24 8 = src32 := by
    unfold readSlice; rw [show (src32.drop 24).take 8 = src32.drop 24 from List.take_of_length_le (by simp [h32]),
      List.take_append_drop]
  iStart as [h0 [h1 h2]]; iCombine h1 h2 as h12
  rw [merge_pts_off (base := dst) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 8) _ _
    (by simp [h32]) (readSlice_length (by omega)), hcat]
  dsimp only [ptsToU64]; iFrame!

structure EkSentUcParts {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (uc : EkSentCt1Received (spqrAuthApi F)) where
  (capRk : Nat) (bufRk : BitVec 64) (capMk : Nat) (bufMk : BitVec 64)
  (capDk : Nat) (bufDk : BitVec 64) (capCt1 : Nat) (bufCt1 : BitVec 64)
  (rk_le : uc.auth.rootKey.length ≤ capRk) (rk63 : capRk < 2 ^ 63) (rk_ne : bufRk ≠ 0#64) (rk_bnd : bufRk.toNat + capRk ≤ 2 ^ 64)
  (mk_le : uc.auth.macKey.length ≤ capMk) (mk63 : capMk < 2 ^ 63) (mk_ne : bufMk ≠ 0#64) (mk_bnd : bufMk.toNat + capMk ≤ 2 ^ 64)
  (dk_le : uc.dk.length ≤ capDk) (dk63 : capDk < 2 ^ 63) (dk_ne : bufDk ≠ 0#64) (dk_bnd : bufDk.toNat + capDk ≤ 2 ^ 64)
  (ct_le : uc.ct1.length ≤ capCt1) (ct63 : capCt1 < 2 ^ 63) (ct_ne : bufCt1 ≠ 0#64) (ct_bnd : bufCt1.toNat + capCt1 ≤ 2 ^ 64)

@[expose] def EkSentUcParts.liveHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : EkSentCt1Received (spqrAuthApi F)} (up : EkSentUcParts m uc) : SepProp :=
  (if up.capRk = 0 then emp else ptsTo up.bufRk .full uc.auth.rootKey ∗ ptsToUninit (up.bufRk + BitVec.ofNat 64 uc.auth.rootKey.length) (up.capRk - uc.auth.rootKey.length) ∗ m.Block up.bufRk up.capRk) ∗
  (if up.capMk = 0 then emp else ptsTo up.bufMk .full uc.auth.macKey ∗ ptsToUninit (up.bufMk + BitVec.ofNat 64 uc.auth.macKey.length) (up.capMk - uc.auth.macKey.length) ∗ m.Block up.bufMk up.capMk) ∗
  (if up.capDk = 0 then emp else ptsTo up.bufDk .full uc.dk ∗ ptsToUninit (up.bufDk + BitVec.ofNat 64 uc.dk.length) (up.capDk - uc.dk.length) ∗ m.Block up.bufDk up.capDk) ∗
  (if up.capCt1 = 0 then emp else ptsTo up.bufCt1 .full uc.ct1 ∗ ptsToUninit (up.bufCt1 + BitVec.ofNat 64 uc.ct1.length) (up.capCt1 - uc.ct1.length) ∗ m.Block up.bufCt1 up.capCt1)

@[expose] def EkSentUcParts.dropHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : EkSentCt1Received (spqrAuthApi F)} (up : EkSentUcParts m uc) : SepProp :=
  (if up.capRk = 0 then emp else ptsToUninit up.bufRk up.capRk ∗ m.Block up.bufRk up.capRk) ∗
  (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
  (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
  (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)

theorem EkSentUcParts.reclaimHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : EkSentCt1Received (spqrAuthApi F)} (up : EkSentUcParts m uc) :
    up.liveHeaps ⊢ |==> up.dropHeaps :=
  AutoStatesFromEngine.bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufRk uc.auth.rootKey up.capRk up.rk_le (by have := up.rk63; omega))
    (AutoStatesFromEngine.bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufMk uc.auth.macKey up.capMk up.mk_le (by have := up.mk63; omega))
      (AutoStatesFromEngine.bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufDk uc.dk up.capDk up.dk_le (by have := up.dk63; omega))
        (StatesFromPbUtil.reclaim_ite_buf m up.bufCt1 uc.ct1 up.capCt1 up.ct_le (by have := up.ct63; omega))))

theorem unpack_ekSentUcOwn_v2 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (src : BitVec 64) (uc : EkSentCt1Received (spqrAuthApi F)) :
    StatesDefs.UnchunkedEkSentCt1ReceivedOwn m.Block src .full uc ⊢
      ∃ₛ up : EkSentUcParts m uc,
        ptsTo src .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
        ptsTo (src + 0x08#64) .full (leBytes64 up.bufRk) ∗
        ptsTo (src + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
        ptsTo (src + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
        ptsTo (src + 0x20#64) .full (leBytes64 up.bufMk) ∗
        ptsTo (src + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
        ptsTo (src + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 up.capDk)) ∗
        ptsTo (src + 0x38#64) .full (leBytes64 up.bufDk) ∗
        ptsTo (src + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 uc.dk.length)) ∗
        ptsTo (src + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1)) ∗
        ptsTo (src + 0x50#64) .full (leBytes64 up.bufCt1) ∗
        ptsTo (src + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
        ptsTo (src + 0x60#64) .full (leBytes64 uc.epoch) ∗ up.liveHeaps := by
  dsimp only [StatesDefs.UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn, SpqrByteVecOwn, ptsToU64]
  iStart as [%_h1 [[%_h2 [hrk hmk]] [hdk [hct hep]]]]
  iDestruct hrk as ⟨%cR, %bR, %hRP, hcR, hbR, hlR, hRB⟩
  iDestruct hmk as ⟨%cM, %bM, %hMP, hcM, hbM, hlM, hMB⟩
  iDestruct hdk as ⟨%cD, %bD, %hDP, hcD, hbD, hlD, hDB⟩
  iDestruct hct as ⟨%cC, %bC, %hCP, hcC, hbC, hlC, hCB⟩
  obtain ⟨_, hRl, hR63, hRn, hRb⟩ := hRP; obtain ⟨_, hMl, hM63, hMn, hMb⟩ := hMP
  obtain ⟨_, hDl, hD63, hDn, hDb⟩ := hDP; obtain ⟨_, hCl, hC63, hCn, hCb⟩ := hCP
  iExists (⟨cR, bR, cM, bM, cD, bD, cC, bC, hRl, hR63, hRn, hRb, hMl, hM63, hMn, hMb,
    hDl, hD63, hDn, hDb, hCl, hC63, hCn, hCb⟩ : EkSentUcParts m uc)
  dsimp only [EkSentUcParts.liveHeaps]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  iFrame!

structure Ct1SentUcParts {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (uc : Ct1Sent (spqrAuthApi F)) where
  (capRk : Nat) (bufRk : BitVec 64) (capMk : Nat) (bufMk : BitVec 64)
  (capHdr : Nat) (bufHdr : BitVec 64) (capEs : Nat) (bufEs : BitVec 64)
  (capCt1 : Nat) (bufCt1 : BitVec 64)
  (rk_le : uc.auth.rootKey.length ≤ capRk) (rk63 : capRk < 2 ^ 63) (rk_ne : bufRk ≠ 0#64) (rk_bnd : bufRk.toNat + capRk ≤ 2 ^ 64)
  (mk_le : uc.auth.macKey.length ≤ capMk) (mk63 : capMk < 2 ^ 63) (mk_ne : bufMk ≠ 0#64) (mk_bnd : bufMk.toNat + capMk ≤ 2 ^ 64)
  (hdr_le : uc.hdr.length ≤ capHdr) (hdr63 : capHdr < 2 ^ 63) (hdr_ne : bufHdr ≠ 0#64) (hdr_bnd : bufHdr.toNat + capHdr ≤ 2 ^ 64)
  (es_le : uc.es.length ≤ capEs) (es63 : capEs < 2 ^ 63) (es_ne : bufEs ≠ 0#64) (es_bnd : bufEs.toNat + capEs ≤ 2 ^ 64)
  (ct_le : uc.ct1.length ≤ capCt1) (ct63 : capCt1 < 2 ^ 63) (ct_ne : bufCt1 ≠ 0#64) (ct_bnd : bufCt1.toNat + capCt1 ≤ 2 ^ 64)

@[expose] def Ct1SentUcParts.liveHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : Ct1Sent (spqrAuthApi F)} (up : Ct1SentUcParts m uc) : SepProp :=
  (if up.capRk = 0 then emp else ptsTo up.bufRk .full uc.auth.rootKey ∗ ptsToUninit (up.bufRk + BitVec.ofNat 64 uc.auth.rootKey.length) (up.capRk - uc.auth.rootKey.length) ∗ m.Block up.bufRk up.capRk) ∗
  (if up.capMk = 0 then emp else ptsTo up.bufMk .full uc.auth.macKey ∗ ptsToUninit (up.bufMk + BitVec.ofNat 64 uc.auth.macKey.length) (up.capMk - uc.auth.macKey.length) ∗ m.Block up.bufMk up.capMk) ∗
  (if up.capHdr = 0 then emp else ptsTo up.bufHdr .full uc.hdr ∗ ptsToUninit (up.bufHdr + BitVec.ofNat 64 uc.hdr.length) (up.capHdr - uc.hdr.length) ∗ m.Block up.bufHdr up.capHdr) ∗
  (if up.capEs = 0 then emp else ptsTo up.bufEs .full uc.es ∗ ptsToUninit (up.bufEs + BitVec.ofNat 64 uc.es.length) (up.capEs - uc.es.length) ∗ m.Block up.bufEs up.capEs) ∗
  (if up.capCt1 = 0 then emp else ptsTo up.bufCt1 .full uc.ct1 ∗ ptsToUninit (up.bufCt1 + BitVec.ofNat 64 uc.ct1.length) (up.capCt1 - uc.ct1.length) ∗ m.Block up.bufCt1 up.capCt1)

@[expose] def Ct1SentUcParts.dropHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : Ct1Sent (spqrAuthApi F)} (up : Ct1SentUcParts m uc) : SepProp :=
  (if up.capRk = 0 then emp else ptsToUninit up.bufRk up.capRk ∗ m.Block up.bufRk up.capRk) ∗
  (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
  (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
  (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
  (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)

theorem Ct1SentUcParts.reclaimHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {uc : Ct1Sent (spqrAuthApi F)} (up : Ct1SentUcParts m uc) :
    up.liveHeaps ⊢ |==> up.dropHeaps :=
  AutoStatesFromEngine.bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufRk uc.auth.rootKey up.capRk up.rk_le (by have := up.rk63; omega))
    (AutoStatesFromEngine.bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufMk uc.auth.macKey up.capMk up.mk_le (by have := up.mk63; omega))
      (AutoStatesFromEngine.bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufHdr uc.hdr up.capHdr up.hdr_le (by have := up.hdr63; omega))
        (AutoStatesFromEngine.bupd_sep (StatesFromPbUtil.reclaim_ite_buf m up.bufEs uc.es up.capEs up.es_le (by have := up.es63; omega))
          (StatesFromPbUtil.reclaim_ite_buf m up.bufCt1 uc.ct1 up.capCt1 up.ct_le (by have := up.ct63; omega)))))

theorem unpack_ct1SentUcOwn_v2 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (src : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) :
    UnchunkedCt1SentOwn m.Block src .full uc ⊢
      ∃ₛ up : Ct1SentUcParts m uc,
        ptsTo src .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
        ptsTo (src + 0x08#64) .full (leBytes64 up.bufRk) ∗
        ptsTo (src + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
        ptsTo (src + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
        ptsTo (src + 0x20#64) .full (leBytes64 up.bufMk) ∗
        ptsTo (src + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
        ptsTo (src + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
        ptsTo (src + 0x38#64) .full (leBytes64 up.bufHdr) ∗
        ptsTo (src + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 uc.hdr.length)) ∗
        ptsTo (src + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
        ptsTo (src + 0x50#64) .full (leBytes64 up.bufEs) ∗
        ptsTo (src + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 uc.es.length)) ∗
        ptsTo (src + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1)) ∗
        ptsTo (src + 0x68#64) .full (leBytes64 up.bufCt1) ∗
        ptsTo (src + 0x70#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
        ptsTo (src + 0x78#64) .full (leBytes64 uc.epoch) ∗ up.liveHeaps := by
  dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn, SpqrByteVecOwn, ptsToU64]
  iStart as [%_h1 [[%_h2 [hrk hmk]] [hhdr [hes [hct hep]]]]]
  iDestruct hrk as ⟨%cR, %bR, %hRP, hcR, hbR, hlR, hRB⟩
  iDestruct hmk as ⟨%cM, %bM, %hMP, hcM, hbM, hlM, hMB⟩
  iDestruct hhdr as ⟨%cH, %bH, %hHP, hcH, hbH, hlH, hHB⟩
  iDestruct hes as ⟨%cE, %bE, %hEP, hcE, hbE, hlE, hEB⟩
  iDestruct hct as ⟨%cC, %bC, %hCP, hcC, hbC, hlC, hCB⟩
  obtain ⟨_, hRl, hR63, hRn, hRb⟩ := hRP; obtain ⟨_, hMl, hM63, hMn, hMb⟩ := hMP
  obtain ⟨_, hHl, hH63, hHn, hHb⟩ := hHP; obtain ⟨_, hEl, hE63, hEn, hEb⟩ := hEP
  obtain ⟨_, hCl, hC63, hCn, hCb⟩ := hCP
  iExists (⟨cR, bR, cM, bM, cH, bH, cE, bE, cC, bC, hRl, hR63, hRn, hRb, hMl, hM63, hMn, hMb,
    hHl, hH63, hHn, hHb, hEl, hE63, hEn, hEb, hCl, hC63, hCn, hCb⟩ : Ct1SentUcParts m uc)
  dsimp only [Ct1SentUcParts.liveHeaps]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  iFrame!

abbrev IteNestedBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (pts : List (List (BitVec 8))) (cap : Nat) : SepProp :=
  NestedVecHeap m.Block pts cap bufPtr

theorem unpack_optDecHeap_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (d : PolynomialDecoder) (dCap : BitVec 64) (src32 : List (BitVec 8)) :
    OptDecHeap m.Block (some d) dCap src32 ⊢
      ∃ₛ capD : Nat, ∃ₛ bufD : BitVec 64,
        ⌜capD < 2 ^ 59 ∧ d.pts.length ≤ capD ∧ bufD ≠ 0#64 ∧ dCap = BitVec.ofNat 64 capD ∧
          word64OfBytesLE (readSlice src32 0 8) 0 = bufD ∧
          word64OfBytesLE (readSlice src32 8 8) 0 = BitVec.ofNat 64 d.pts.length ∧
          readSlice src32 16 4 = leBytes32 d.ptsNeeded ∧
          src32.take 25 = leBytes64 bufD ++ leBytes64 (BitVec.ofNat 64 d.pts.length) ++
            leBytes32 d.ptsNeeded ++ leBytes32 d.polys ++ [if d.isComplete then 1#8 else 0#8]⌝ ∗
        IteNestedBuf m bufD d.pts capD := by
  dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
  iStart as ⟨%capD, %hcapD, %bufD, %hbufD, hnest⟩
  rcases hcapD with ⟨_hc63, rfl⟩; rcases hbufD with ⟨_, htake25⟩
  dsimp only [NestedVecHeap]; iDestruct hnest as [%hnp hnestBody]
  rcases hnp with ⟨hleD, hc24, hneD, halD, hbndD⟩
  have h25 : ∀ o n, o + n ≤ 25 → readSlice src32 o n = readSlice (src32.take 25) o n := fun o n ho => by
    unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hd0 : word64OfBytesLE (readSlice src32 0 8) 0 = bufD := by
    rw [h25 0 8 (by decide), htake25]; simp only [List.append_assoc]; exact word64_readSlice_0_leBytes64 _ _
  have hd8 : word64OfBytesLE (readSlice src32 8 8) 0 = BitVec.ofNat 64 d.pts.length := by
    rw [h25 8 8 (by decide), htake25]; simp only [List.append_assoc]
    rw [← List.append_assoc (leBytes64 bufD)]; exact word64_readSlice_8_leBytes64 _ _ _
  have hd16 : readSlice src32 16 4 = leBytes32 d.ptsNeeded := by
    rw [h25 16 4 (by decide), htake25]; unfold readSlice; simp only [List.append_assoc]
    rw [List.drop_append, List.drop_of_length_le (by simp), leBytes64_length, show 16 - 8 = 8 from rfl,
      List.nil_append, List.drop_append, List.drop_of_length_le (by simp), leBytes64_length, Nat.sub_self,
      List.nil_append, List.drop_zero, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  iExists capD; iExists bufD; iSplitL []
  · iPureIntro; exact ⟨by omega, hleD, hneD, rfl, hd0, hd8, hd16, htake25⟩
  · dsimp only [IteNestedBuf, NestedVecHeap]; iSplitL []; · iPureIntro; exact ⟨hleD, hc24, hneD, halD, hbndD⟩
    iExact hnestBody

theorem v2_unpack_byteVec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (addr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn m.Block addr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ ptr : BitVec 64, ⌜VecProps ptr bs cap⌝ ∗
        ptsToU64 addr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (addr + 8#64) .full ptr ∗
        ptsToU64 (addr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ IteBuf m ptr bs cap := by
  dsimp only [SpqrByteVecOwn, IteBuf]
  iStart as ⟨%cap, %ptr, %hp, hcap, hptr, hlen, hbuf⟩
  rcases hp with ⟨_, hle, hc63, hne, hbnd⟩
  iExists cap; iExists ptr; iSplitL []; · iPureIntro; exact ⟨hle, hc63, hne, hbnd⟩
  iFrame!

theorem unpack_polyDecFromPb_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderFromPbOutOwn m.Block ptr (.ok dec) ⊢
      ∃ₛ cap0 : Nat, ∃ₛ mid376 : List (BitVec 8), ∃ₛ wDone : BitVec 64,
        ⌜cap0 < 2 ^ 63 ∧ mid376.length = 376 ∧ wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗ ptsTo (ptr + 8#64) .full mid376 ∗
        ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU64 (ptr + 0x188#64) .full wDone ∗ PolyDecCoreHeap m.Block dec cap0 mid376 := by
  dsimp only [PolyDecoderFromPbOutOwn]; iStart as hdec
  iDestruct (unpack_polyDecoderOwn m.Block ptr dec) with [hdec] as ⟨%cap0, %mid376, %pad7, %hp, hcap, hmid, hpts, hdone, hpad, hcore⟩
  rcases hp with ⟨_, hcap63, hmidL, hpadL⟩
  set bs8 := [if dec.isComplete then 1#8 else 0#8] ++ pad7
  set wDone := word64OfBytesLE bs8 0
  have hwd_eq : leBytes64 wDone = bs8 := (leBytes64_word64_exact bs8 (by simp [bs8, hpadL])).symm
  have hwd_t8 : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8 := by
    have h1 := congrArg (fun l => l.headD 0#8) hwd_eq
    have hlb : (leBytes64 wDone).headD 0#8 = wDone.truncate 8 := by
      unfold leBytes64; simp only [List.headD_cons]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
    rw [← hlb, h1]; rfl
  have hm8 : (ptsToU8 (ptr + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗ ptsTo (ptr + 0x189#64) .full pad7) =
      ptsToU64 (ptr + 0x188#64) .full wDone := by
    dsimp only [ptsToU8, ptsToU64]; rw [hwd_eq]
    simpa only [bs8, List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_append (dq := .full) (addr := ptr + 0x188#64) (bs1 := [if dec.isComplete then 1#8 else 0#8]) (bs2 := pad7) (by simp [hpadL])).symm
  iExists cap0; iExists mid376; iExists wDone
  iSplitL []; · iPureIntro; exact ⟨hcap63, hmidL, hwd_t8⟩
  iCombine hdone hpad as hdone8; rw [hm8]; iFrame!

theorem pack_err_3u64_sd_p (sretPtr w0 w1 w2 : BitVec 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hw0 : w0.truncate 8 = 0#8) :
    (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 w2)) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full .stateDecode := by
  have hp := pack_spqrErr_3u64 (sretPtr + 8#64) w0 w1 w2 .stateDecode (add_ofNat_bound hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp
  iStart as [h8 [h10 h18]]; iApply (hp); iFrame!
  iApply (StatesFromPbCommon.spqrErrWitness_of_tag_stateDecode w0 w1 w2 hw0); iPureIntro

theorem pack_err_3u64_md_p (sretPtr w0 w1 w2 : BitVec 64)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hw0 : w0.truncate 8 = 2#8) :
    (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 w2)) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full .msgDecode := by
  have hp := pack_spqrErr_3u64 (sretPtr + 8#64) w0 w1 w2 .msgDecode (add_ofNat_bound hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp
  iStart as [h8 [h10 h18]]; iApply (hp); iFrame!
  iApply (StatesFromPbCommon.spqrErrWitness_of_tag_msgDecode w0 w1 w2 hw0); iPureIntro

abbrev ErrBfmPack (sretPtr x23 x26 x25 : BitVec 64) (err : Error) : Prop :=
  ∀ w : BitVec 64,
    (ptsTo (sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x23 x26 56 55)) ∗
     ptsTo (sretPtr + 16#64) .full (leBytes64 w) ∗
     ptsTo (sretPtr + 24#64) .full (leBytes64 x25)) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full err

theorem v2_err_sd_pack (sretPtr x26 x25 : BitVec 64) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) :
    ErrBfmPack sretPtr (BitVec.zeroExtend 64 0#32) x26 x25 .stateDecode :=
  fun w => pack_err_3u64_sd_p sretPtr _ w x25 hsret (by simpa using bfi_zero_trunc8_v2 x26)

theorem v2_err_md_pack (sretPtr x26 x25 : BitVec 64) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) :
    ErrBfmPack sretPtr (BitVec.zeroExtend 64 2#32) x26 x25 .msgDecode :=
  fun w => pack_err_3u64_md_p sretPtr _ w x25 hsret (by simpa using bfi_two_trunc8_v2 x26)

theorem polyEncoderTag64_to_own {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (hdst : dst.toNat + 0x190 ≤ 2 ^ 64) (hcore : core388.length = 388) (hpad : pad4.length = 4) :
    (ptsTo dst .full (leBytes64 (polyEncTag64 enc)) ∗ ptsTo (dst + 8#64) .full (core388 ++ pad4) ∗
      PolyEncCoreHeap m.Block enc core388) ⊢ PolyEncoderOwn m.Block dst .full enc := by
  have htag : leBytes64 (polyEncTag64 enc) = leBytes32 (polyEncTag32 enc) ++ leBytes32 0#32 := by
    unfold polyEncTag64 polyEncTag32; cases enc.s <;> dsimp only <;> decide
  have hsp_tag : ptsTo dst .full (leBytes64 (polyEncTag64 enc)) =
      (ptsToU32 dst .full (polyEncTag32 enc) ∗ ptsTo (dst + 4#64) .full (leBytes32 0#32)) := by
    rw [htag, ptsTo_append (by simp)]; rfl
  have hsp_core : ptsTo (dst + 8#64) .full (core388 ++ pad4) =
      (ptsTo (dst + 8#64) .full core388 ∗ ptsTo (dst + 0x18c#64) .full pad4) := by
    rw [ptsTo_append (by simp [hcore, hpad]), hcore, BitVec.add_assoc]; rfl
  rw [hsp_tag, hsp_core]; iStart as [[ht hp0] [[hc hp4] hcoreH]]
  iApply (repack_polyEncoderOwn m.Block dst enc (leBytes32 0#32) core388 pad4 hdst (by decide) hcore hpad)
  iFrame!

theorem v2_polyDec_merge_400 (base : BitVec 64) (cap0 : Nat) (mid376 : List (BitVec 8))
    (ptsNeeded : Nat) (wDone : BitVec 64) (hmid : mid376.length = 376) :
    (ptsToU64 base .full (BitVec.ofNat 64 cap0) ∗ ptsTo (base + 8#64) .full mid376 ∗
      ptsToU64 (base + 0x180#64) .full (BitVec.ofNat 64 ptsNeeded) ∗ ptsToU64 (base + 0x188#64) .full wDone) ⊢
      ptsTo base .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
        leBytes64 (BitVec.ofNat 64 ptsNeeded) ++ leBytes64 wDone) := by
  dsimp only [ptsToU64]; iStart as [h0 [h1 [h2 h3]]]
  iCombine h0 h1 as h01; rw [ptsTo_merge_eq (n1 := 8) (n2 := 376) _ _ (leBytes64_length _) hmid]
  iCombine h01 h2 as h012; rw [ptsTo_merge_eq (n1 := 0x180) (n2 := 8) _ _ (by simp [hmid]) (leBytes64_length _)]
  iCombine h012 h3 as h0123; rw [ptsTo_merge_eq (n1 := 0x188) (n2 := 8) _ _ (by simp [hmid]) (leBytes64_length _)]
  iExact h0123

theorem v2_split_400_to_s770 (a0 : BitVec 64) (bs400 : List (BitVec 8)) (h400 : bs400.length = 400) :
    (ptsTo (a0 + 1896#64) .full bs400 ∗ ptsToUninit (a0 + 2296#64) 16) ⊢
      |==> (ptsTo (a0 + 1896#64) .full (bs400.take 40) ∗ ptsToUninit (a0 + 1936#64) 376) := by
  have hsp : ptsTo (a0 + 1896#64) .full bs400 =
      (ptsTo (a0 + 1896#64) .full (bs400.take 40) ∗ ptsTo (a0 + 1936#64) .full (bs400.drop 40)) := by
    conv_lhs => rw [← List.take_append_drop 40 bs400]
    rw [ptsTo_append (by simp [h400]), List.length_take, h400, show min 40 400 = 40 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
  iStart as [hb hu16]; rw [hsp]; iDestruct hb as [h770 hrest]
  iMod (by simpa [List.length_drop, h400] using ptsTo_uninit_of_full (a0 + 1936#64) (bs400.drop 40)) with [hrest] as hu360
  iModIntro; v2_reclaim [hu360 hu16] => hu376; iFrame!

private theorem ptsTo_split_take_readSlice (base : BitVec 64) (bs : List (BitVec 8)) (k n : Nat)
    (hlen : bs.length = k + n) (hb : k + n ≤ 2 ^ 64 := by decide) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take k) ∗ ptsTo (base + BitVec.ofNat 64 k) .full (readSlice bs k n)) := by
  have hcat : bs.take k ++ readSlice bs k n = bs := by
    unfold readSlice; rw [show (bs.drop k).take n = bs.drop k from List.take_of_length_le (by simp [hlen]),
      List.take_append_drop]
  conv_lhs => rw [← hcat]
  rw [ptsTo_append (by simp [List.length_take, readSlice_length (by omega : k + n ≤ bs.length), hlen]; omega),
    show (bs.take k).length = k by simp [hlen]]

theorem v2_split_enc392_24_368 (base : BitVec 64) (enc392 : List (BitVec 8)) (h392 : enc392.length = 392) :
    ptsTo base .full enc392 =
      (ptsTo base .full (enc392.take 24) ∗ ptsTo (base + 24#64) .full (readSlice enc392 24 368)) :=
  ptsTo_split_take_readSlice base enc392 24 368 h392

theorem v2_split_dec400_32_368 (base : BitVec 64) (dec400 : List (BitVec 8)) (h400 : dec400.length = 400) :
    ptsTo base .full dec400 =
      (ptsTo base .full (dec400.take 32) ∗ ptsTo (base + 32#64) .full (readSlice dec400 32 368)) :=
  ptsTo_split_take_readSlice base dec400 32 368 h400

theorem v2_merge_enc392_b24_368 (base : BitVec 64) (u24 enc392 : List (BitVec 8))
    (hu24 : u24.length = 24) (h392 : enc392.length = 392) :
    (ptsTo base .full (writeSlice (writeSlice (writeSlice u24 0 [(readSlice (enc392.take 24) 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice (enc392.take 24) 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice (enc392.take 24) 16 8) 0))) ∗
      ptsTo (base + 24#64) .full (readSlice enc392 24 368)) ⊢ ptsTo base .full enc392 := by
  have hr24 : ∀ o n, o + n ≤ 24 → readSlice (enc392.take 24) o n = readSlice enc392 o n := fun o n ho => by
    unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [hr24 0 1 (by decide), hr24 1 16 (by decide), hr24 16 8 (by decide),
    headD_readSlice1_eq_trunc8 enc392 (by omega), copy24_b1_q16_u8 u24 enc392 hu24 (by omega),
    ← v2_split_enc392_24_368 base enc392 h392]
  exact Entails.rfl

theorem v2_polyEnc_merge_392 (base : BitVec 64) (core388 pad4 : List (BitVec 8))
    (hcore : core388.length = 388) (hpad : pad4.length = 4) :
    (ptsTo base .full core388 ∗ ptsTo (base + 388#64) .full pad4) = ptsTo base .full (core388 ++ pad4) := by
  rw [ptsTo_append (by simp [hcore, hpad]), hcore]

theorem v2_dec400_readSlice_mid (cap0 ptsN : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (hmid : mid376.length = 376) (o n : Nat) (ho : o + n ≤ 376) :
    readSlice (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone) (8 + o) n =
      readSlice mid376 o n := by
  simp only [List.append_assoc]
  rw [readSlice_append_right (by simp), leBytes64_length, show 8 + o - 8 = o by omega,
    readSlice_append_left (by omega)]

theorem v2_dec400_s100_eq (cap0 ptsN : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (hmid : mid376.length = 376) :
    readSlice (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone) 72 328 =
      mid376.drop 64 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone := by
  unfold readSlice; simp only [List.append_assoc]
  rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length,
    show 72 - 8 = 64 from rfl, List.nil_append, List.drop_append, hmid, show 64 - 376 = 0 from rfl,
    List.drop_zero, List.take_of_length_le (by simp [List.length_drop, hmid])]

theorem v2_dec400_readSlice_pts (cap0 ptsN : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (hmid : mid376.length = 376) :
    readSlice (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone) 384 8 =
      leBytes64 (BitVec.ofNat 64 ptsN) := by
  simp only [List.append_assoc]
  rw [readSlice_append_right (by simp), leBytes64_length, show 384 - 8 = 376 from rfl,
    readSlice_append_right (by omega), hmid, Nat.sub_self, readSlice_append_left (by simp)]
  unfold readSlice; simp

theorem v2_dec400_readSlice_done (cap0 ptsN : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (hmid : mid376.length = 376) :
    readSlice (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 ptsN) ++ leBytes64 wDone) 392 8 =
      leBytes64 wDone := by
  simp only [List.append_assoc]
  rw [readSlice_append_right (by simp), leBytes64_length, show 392 - 8 = 384 from rfl,
    readSlice_append_right (by omega), hmid, show 384 - 376 = 8 from rfl,
    readSlice_append_right (by simp), leBytes64_length, Nat.sub_self]
  unfold readSlice; simp

theorem pack_polyDecoder_from_sret_v2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (off : Nat)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 s100 s250 b94 : List (BitVec 8))
    (wd8 x17 wa8 wDone : BitVec 64) (v4 : BitVec 128)
    (hbnd : (sretPtr + BitVec.ofNat 64 off).toNat + 0x190 ≤ 2 ^ 64)
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hs100_eq : s100 = mid376.drop 64 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone)
    (hs250_t23 : s250.take 23 = readSlice mid376 41 23)
    (hwd8 : leBytes64 wd8 = readSlice mid376 0 8) (hx17 : leBytes64 x17 = readSlice mid376 8 8)
    (hv4 : leBytes128 v4 = readSlice mid376 16 16) (hwa8 : leBytes64 wa8 = readSlice mid376 32 8)
    (hb94_0 : [b94.getD 0 0#8] = readSlice mid376 40 1) :
    (ptsToU64 (sretPtr + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 cap0) ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 8)) .full wd8 ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 16)) .full x17 ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 24)) .full (leBytes128 v4) ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 40)) .full wa8 ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 48)) .full ([b94.getD 0 0#8] ++ s250.take 23) ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 72)) .full s100 ∗
      PolyDecCoreHeap m.Block dec cap0 mid376) ⊢
      Defs.PolyDecoderOwn m.Block (sretPtr + BitVec.ofNat 64 off) .full dec := by
  have hlo : (ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 8)) .full wd8 ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 16)) .full x17 ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 24)) .full (leBytes128 v4) ∗
      ptsToU64 (sretPtr + BitVec.ofNat 64 (off + 40)) .full wa8 ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 48)) .full ([b94.getD 0 0#8] ++ s250.take 23)) =
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 8)) .full (mid376.take 64) := by
    have h48 : [b94.getD 0 0#8] ++ s250.take 23 = readSlice mid376 40 24 := by
      rw [hb94_0, hs250_t23, readSlice_adj_append mid376 40 1 23 (by omega)]
    dsimp only [ptsToU64]; rw [hwd8, hx17, hv4, hwa8, h48]; simp only [← sepConj_assoc]
    rw [merge_pts_off (base := sretPtr) (o1 := off + 8) (o2 := off + 16) (n1 := 8) (n2 := 8) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)) (by omega) (by decide),
      readSlice_adj_append mid376 0 8 8 (by omega),
      merge_pts_off (base := sretPtr) (o1 := off + 8) (o2 := off + 24) (n1 := 16) (n2 := 16) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)) (by omega) (by decide),
      readSlice_adj_append mid376 0 16 16 (by omega),
      merge_pts_off (base := sretPtr) (o1 := off + 8) (o2 := off + 40) (n1 := 32) (n2 := 8) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)) (by omega) (by decide),
      readSlice_adj_append mid376 0 32 8 (by omega),
      merge_pts_off (base := sretPtr) (o1 := off + 8) (o2 := off + 48) (n1 := 40) (n2 := 24) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)) (by omega) (by decide),
      readSlice_adj_append mid376 0 40 24 (by omega)]; rfl
  have hhi : ptsTo (sretPtr + BitVec.ofNat 64 (off + 72)) .full s100 =
      (ptsTo (sretPtr + BitVec.ofNat 64 (off + 72)) .full (mid376.drop 64) ∗
        ptsToU64 ((sretPtr + BitVec.ofNat 64 off) + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU64 ((sretPtr + BitVec.ofNat 64 off) + 0x188#64) .full wDone) := by
    have hd312 : (mid376.drop 64).length = 312 := by simp [List.length_drop, hmid]
    rw [hs100_eq, List.append_assoc, ptsTo_append (by simp [hd312]), hd312, ptsTo_leBytes64_pair]
    simp only [ptsToU64, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmidM : (ptsTo (sretPtr + BitVec.ofNat 64 (off + 8)) .full (mid376.take 64) ∗
      ptsTo (sretPtr + BitVec.ofNat 64 (off + 72)) .full (mid376.drop 64)) =
      ptsTo ((sretPtr + BitVec.ofNat 64 off) + 8#64) .full mid376 := by
    have hm := merge_pts_off (base := sretPtr) (o1 := off + 8) (o2 := off + 72) (n1 := 64) (n2 := 312)
      (mid376.take 64) (mid376.drop 64) (by simp [List.length_take, hmid]) (by simp [List.length_drop, hmid]) (by omega) (by decide)
    rw [List.take_append_drop 64 mid376] at hm
    simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using hm
  rw [hhi]; iStart as [hcap [h1 [h2 [h3 [h4 [h5 [[h6 [hpts hdone]] hcore]]]]]]]
  iCombine h1 h2 h3 h4 h5 as hloP; simp only [sepConj_assoc]; rw [hlo]
  iCombine hloP h6 as hmidP; rw [hmidM]
  iApply (StatesFromPbPack.pack_polyDecoder_u64Done m.Block (sretPtr + BitVec.ofNat 64 off) dec cap0 mid376
    (BitVec.ofNat 64 cap0) (BitVec.ofNat 64 dec.ptsNeeded) wDone hbnd hmid rfl rfl hwDone)
  iFrame!

theorem ite_emp_eq_zero {P : SepProp} {n : Nat} (h : n = 0) : (if n = 0 then emp else P) ⊢ emp := by
  simp [h]; exact Entails.rfl

theorem ite_emp_ne_zero {P : SepProp} {n : Nat} (h : n ≠ 0) : (if n = 0 then emp else P) ⊢ P := by
  simp [h]; exact Entails.rfl

theorem iteBuf_to_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (h : VecProps ptr bs cap) :
    IteBuf m ptr bs cap ⊢ |==> (if cap = 0 then emp else ptsToUninit ptr cap ∗ m.Block ptr cap) := by
  dsimp only [IteBuf]; by_cases hc : cap = 0
  · simp only [hc, ↓reduceIte]; exact bupd_intro _
  · simp only [hc, ↓reduceIte]; iStart as [hbs [htail hblk]]
    iMod (ptsTo_uninit_of_full ptr bs) with [hbs] as hu
    have hm : (ptsToUninit ptr bs.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ ptsToUninit ptr cap := by
      have hle := h.hle; have hc63 := h.hc63
      conv_rhs => rw [show cap = bs.length + (cap - bs.length) by omega, ptsToUninit_add (by omega)]
      exact Entails.rfl
    iDestruct (hm) with [hu htail] as hall; iModIntro; iFrame!

theorem iteBuf_open_ne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (h : cap ≠ 0) :
    IteBuf m ptr bs cap ⊢ ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap := by
  dsimp only [IteBuf]; simp only [h, ↓reduceIte]; exact Entails.rfl

theorem iteBuf_close_ne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (h : cap ≠ 0) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap) ⊢ IteBuf m ptr bs cap := by
  dsimp only [IteBuf]; simp only [h, ↓reduceIte]; exact Entails.rfl

theorem v2_repack_optPolyEnc_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : BitVec 64) (epb : PolynomialEncoder) (capE : Nat)
    (enc48 : List (BitVec 8)) (hbnd : base.toNat + 56 ≤ 2 ^ 64) (hc63 : capE < 2 ^ 63) (h48 : enc48.length = 48) :
    (ptsTo base .full (leBytes64 (BitVec.ofNat 64 capE)) ∗ ptsTo (base + 8#64) .full enc48 ∗
      ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) capE (enc48.take 44)) ⊢
      ProtoPolyEncoderOwn m.Block base .full (pbToProtoPolyEncoder epb) := by
  have hre := repack_optPolyEnc_some m.Block base epb (BitVec.ofNat 64 capE) enc48 hbnd h48
  dsimp only [OptEncHeap, ptsToU64] at hre
  iStart as [h0 [h8 hcore]]; iApply (hre); iFrame!; iExists capE; iSplitL []; · iPureIntro; exact ⟨hc63, rfl⟩
  iExact hcore

theorem v2_pack_protoPolyEnc_copy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : BitVec 64) (epb : PolynomialEncoder) (capE : Nat)
    (u24 enc48 : List (BitVec 8))
    (hbnd : base.toNat + 56 ≤ 2 ^ 64) (hc63 : capE < 2 ^ 63) (hu24 : u24.length = 24) (h48 : enc48.length = 48) :
    (ptsTo base .full (leBytes64 (BitVec.ofNat 64 capE)) ∗
      ptsTo (base + 8#64) .full (writeSlice (writeSlice (writeSlice u24 0 [(readSlice enc48 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice enc48 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice enc48 16 8) 0))) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice enc48 24 16) 0)) ∗
      ptsTo (base + 48#64) .full (leBytes64 (word64OfBytesLE (readSlice enc48 40 8) 0)) ∗
      ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) capE (enc48.take 44)) ⊢
      ProtoPolyEncoderOwn m.Block base .full (pbToProtoPolyEncoder epb) := by
  iStart as [h0 [h8 [h32 [h48p hcore]]]]
  iDestruct (pack_enc56_copy_v2 base (BitVec.ofNat 64 capE) u24 enc48 hu24 h48) with [h0 h8 h32 h48p] as [hcap he]
  dsimp only [ptsToU64]; iApply (v2_repack_optPolyEnc_some m base epb capE enc48 hbnd hc63 h48); iFrame!

theorem v2_pack_optDecHeap_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (d : PolynomialDecoder) (capD : Nat) (bufD : BitVec 64)
    (dec32 : List (BitVec 8)) (hc59 : capD < 2 ^ 59)
    (ht25 : dec32.take 25 = leBytes64 bufD ++ leBytes64 (BitVec.ofNat 64 d.pts.length) ++
      leBytes32 d.ptsNeeded ++ leBytes32 d.polys ++ [if d.isComplete then 1#8 else 0#8]) :
    IteNestedBuf m bufD d.pts capD ⊢ OptDecHeap m.Block (some d) (BitVec.ofNat 64 capD) dec32 := by
  iStart as hnest; dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
  iExists capD; iSplitL []; · iPureIntro; exact ⟨by omega, rfl⟩
  iExists bufD; iSplitL []; · iPureIntro; exact ⟨by omega, ht25⟩
  iExact hnest

theorem v2_pack_protoPolyDec_copy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base : BitVec 64) (d : PolynomialDecoder) (capD : Nat) (bufD : BitVec 64)
    (u24 dec32 : List (BitVec 8))
    (hbnd : base.toNat + 40 ≤ 2 ^ 64) (hc59 : capD < 2 ^ 59) (hu24 : u24.length = 24) (h32 : dec32.length = 32)
    (ht25 : dec32.take 25 = leBytes64 bufD ++ leBytes64 (BitVec.ofNat 64 d.pts.length) ++
      leBytes32 d.ptsNeeded ++ leBytes32 d.polys ++ [if d.isComplete then 1#8 else 0#8]) :
    (ptsTo base .full (leBytes64 (BitVec.ofNat 64 capD)) ∗
      ptsTo (base + 8#64) .full (writeSlice (writeSlice (writeSlice u24 0 [(readSlice dec32 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice dec32 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice dec32 16 8) 0))) ∗
      ptsTo (base + 32#64) .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0)) ∗
      IteNestedBuf m bufD d.pts capD) ⊢ ProtoPolyDecoderOwn m.Block base .full (pbToProtoPolyDecoder d) := by
  iStart as [h0 [h8 [h32p hnest]]]
  iDestruct (pack_dec40_copy_v2 base (BitVec.ofNat 64 capD) u24 dec32 hu24 h32) with [h0 h8 h32p] as [hcap hd]
  iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hopt
  iApply (repack_optPolyDec_some m.Block base d (BitVec.ofNat 64 capD) dec32 hbnd h32); iFrame!

theorem v2_merge_vec24 (base w0 w1 w2 : BitVec 64) :
    ((ptsToU64 base .full w0 ∗ ptsToU64 (base + 8#64) .full w1) ∗ ptsToU64 (base + 16#64) .full w2) =
      ptsTo base .full (leBytes64 w0 ++ leBytes64 w1 ++ leBytes64 w2) := by
  dsimp only [ptsToU64]
  rw [List.append_assoc, ptsTo_append (by simp), ptsTo_append (by simp), leBytes64_length, leBytes64_length]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]

theorem v2_flatten_byteVec24 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (addr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn m.Block addr .full bs ⊢
      ∃ₛ u24 : List (BitVec 8), ∃ₛ cap : Nat, ∃ₛ ptr : BitVec 64,
        ⌜u24.length = 24 ∧ VecProps ptr bs cap ∧
          u24 = leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 bs.length) ∧
          word64OfBytesLE (readSlice u24 0 8) 0 = BitVec.ofNat 64 cap ∧
          word64OfBytesLE (readSlice u24 8 8) 0 = ptr ∧
          word64OfBytesLE (readSlice u24 16 8) 0 = BitVec.ofNat 64 bs.length⌝ ∗
        ptsTo addr .full u24 ∗ IteBuf m ptr bs cap := by
  iStart as hv
  iDestruct (v2_unpack_byteVec m addr bs) with [hv] as ⟨%cap, %ptr, %vp, hc, hp, hl, hbuf⟩
  iCombine hc hp hl as hall; rw [v2_merge_vec24]
  iExists (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 bs.length))
  iExists cap; iExists ptr; iSplitL []
  · iPureIntro
    exact ⟨by simp, vp, rfl,
      by rw [List.append_assoc]; exact word64_readSlice_0_leBytes64 _ _,
      word64_readSlice_8_leBytes64 _ _ _,
      by rw [← List.append_nil (leBytes64 (BitVec.ofNat 64 bs.length)), ← List.append_assoc]; exact word64_readSlice_16_leBytes64 _ _ _ []⟩
  · iFrame!

abbrev OptAuthFlatSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (oa : Option ProtoAuthenticator) (u48 : List (BitVec 8)) (H : SepProp) : Prop :=
  match oa with
  | none => word64OfBytesLE (readSlice u48 0 8) 0 = vecNoneNicheWord ∧ H = emp
  | some a =>
      ∃ cRk cMk bRk bMk, VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
        word64OfBytesLE (readSlice u48 0 8) 0 = BitVec.ofNat 64 cRk ∧
        word64OfBytesLE (readSlice u48 8 8) 0 = bRk ∧
        word64OfBytesLE (readSlice u48 16 8) 0 = BitVec.ofNat 64 a.rootKey.length ∧
        word64OfBytesLE (readSlice u48 24 8) 0 = BitVec.ofNat 64 cMk ∧
        word64OfBytesLE (readSlice u48 32 8) 0 = bMk ∧
        word64OfBytesLE (readSlice u48 40 8) 0 = BitVec.ofNat 64 a.macKey.length ∧
        H = (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk)

theorem v2_flatten_optAuth48 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (addr : BitVec 64) (oa : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn m.Block addr .full oa ⊢
      ∃ₛ u48 : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜u48.length = 48 ∧ OptAuthFlatSpec m oa u48 H⌝ ∗ ptsTo addr .full u48 ∗ H := by
  cases oa with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, ptsToU64]
    iStart as ⟨%p40, %hp40, hnic, hp40P⟩
    iCombine hnic hp40P as h48; rw [ptsTo_merge_eq (n1 := 8) (n2 := 40) _ _ (leBytes64_length _) hp40.2]
    iExists (leBytes64 vecNoneNicheWord ++ p40); iExists emp; iSplitL []
    · iPureIntro; exact ⟨by simp [hp40.2], word64_readSlice_0_leBytes64 _ _, rfl⟩
    · iFrame!
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    iStart as [%_hbnd [hrk hmk]]
    iDestruct (v2_flatten_byteVec24 m addr a.rootKey) with [hrk] as ⟨%r24, %cRk, %bRk, %hrP, hrP, hrB⟩
    iDestruct (v2_flatten_byteVec24 m (addr + 24#64) a.macKey) with [hmk] as ⟨%m24, %cMk, %bMk, %hmP, hmP, hmB⟩
    rcases hrP with ⟨hr24, vrk, _, hrc, hrb, hrl⟩; rcases hmP with ⟨hm24, vmk, _, hmc, hmb, hml⟩
    iCombine hrP hmP as h48; rw [ptsTo_merge_eq (n1 := 24) (n2 := 24) _ _ hr24 hm24]
    iExists (r24 ++ m24); iExists (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk); iSplitL []
    · iPureIntro; refine ⟨by simp [hr24, hm24], cRk, cMk, bRk, bMk, vrk, vmk, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [readSlice_append_left (by omega)]; exact hrc
      · rw [readSlice_append_left (by omega)]; exact hrb
      · rw [readSlice_append_left (by omega)]; exact hrl
      · rw [readSlice_append_right (by omega), hr24, Nat.sub_self]; exact hmc
      · rw [readSlice_append_right (by omega), hr24, show 32 - 24 = 8 from rfl]; exact hmb
      · rw [readSlice_append_right (by omega), hr24, show 40 - 24 = 16 from rfl]; exact hml
    · iFrame!

/-! ## 10. Exported V2 Tactics & Macros -/

macro "v2_addr_eq" : tactic =>
  `(tactic| (
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
    try rw [BitVec.add_assoc]; try rw [BitVec.add_assoc]
    try rw [BitVec.add_zero]; try rw [BitVec.add_zero]
    try (apply bv64_add_eq_of_eq; decide)))

macro "wp_br_t" : tactic =>
  `(tactic| (
    wp_branch hbr
    swap
    focus (exfalso; revert hbr; decide)
    clear hbr))

macro "wp_br_f" : tactic =>
  `(tactic| (
    wp_branch hbr
    focus (exfalso; revert hbr; decide)
    clear hbr))

macro "wp_br_true " h:term : tactic =>
  `(tactic| (
    wp_branch hbr; swap
    focus (exfalso; (try dsimp only [VDec.IR.evalCond, VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.asFlags] at hbr); rw [$h:term] at hbr; cases hbr)
    clear hbr))

macro "wp_br_false " h:term : tactic =>
  `(tactic| (
    wp_branch hbr
    focus (exfalso; (try dsimp only [VDec.IR.evalCond, VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.asFlags] at hbr); rw [$h:term] at hbr; cases hbr)
    clear hbr))

macro "v2_split_u " h:ident "," base:term "," ns:term " => " pat:ipat : tactic =>
  `(tactic| (
    have _hsp := Entails.of_eq (ptsToUninit_0_eq_list ($base) ($ns) (by decide))
    v2_unfold_list _hsp; try dsimp only [StatesV2Ctx.a0, StatesV2Ctx.a1] at _hsp
    iDestruct (_hsp) with [$h:ident] as $pat:ipat; clear _hsp))

macro "v2_split_uo " h:ident "," base:term "," off:term "," ns:term " => " pat:ipat : tactic =>
  `(tactic| (
    have _hsp := Entails.of_eq (ptsToUninit_eq_list ($base) ($off) ($ns) (by decide))
    v2_unfold_list _hsp; try dsimp only [StatesV2Ctx.a0, StatesV2Ctx.a1] at _hsp
    iDestruct (_hsp) with [$h:ident] as $pat:ipat; clear _hsp))

macro "v2_dealloc " hctx:ident "," deps:term "," ptr:term "," sz:term "," pa:term "," sa:term "," hu:ident "," hblk:ident "," hheap:ident "," hne:term : tactic =>
  `(tactic| (
    iDestruct (deallocV2_fnSpecAt ($deps) $ptr $sz $pa $sa) with [#$hctx:ident] as #_hde
    wp_call; iClear _hde; dsimp only [deallocV2Spec, CallSpec.fn3_void, CallSpec.a64, AbiVal.as64]
    v2_splitL [$hu:ident $hblk:ident $hheap:ident]
    · iSplitL []
      · iPureIntro; exact ⟨rfl, $hne⟩
      · v2_frame!
    iIntros $hheap:ident))

macro "v2_shim " hctx:ident "," deps:term : tactic =>
  `(tactic| (
    iDestruct (shimV2_fnSpecAt ($deps)) with [#$hctx:ident] as #_hsh
    wp_call; iClear _hsh; dsimp only [shimV2Spec, CallSpec.fn0_void]
    v2_splitL []; · iPureIntro
    iIntros _hshP))

macro "v2_drop_glue " hctx:ident "," fnSpec:term "," hown:ident "," hheap:ident "," hbound:term : tactic =>
  `(tactic| (
    iDestruct ($fnSpec) with [#$hctx:ident] as #_hdg
    wp_call; iClear _hdg; dsimp only [dropGlueV2Spec, CallSpec.fn1_void, CallSpec.a64, AbiVal.as64]
    v2_splitL [$hown:ident $hheap:ident]
    · iSplitL []
      · iPureIntro; exact ⟨by v2_addr_eq, $hbound⟩
      · v2_frame!))

macro "v2_alloc " hctx:ident "," deps:term "," pa:term "," sa:term "," hheap:ident "," hpre:term : tactic =>
  `(tactic| (
    iDestruct (allocV2_fnSpecAt ($deps) $pa $sa) with [#$hctx:ident] as #_hal
    wp_call; iClear _hal; dsimp only [allocV2Spec, CallSpec.fn2, CallSpec.a64, AbiVal.as64]
    v2_splitL [$hheap:ident]
    · iSplitL []
      · iPureIntro; exact $hpre
      · v2_frame!))

macro "v2_memcpy " hctx:ident "," deps:term "," bs:term "," hu:ident "," hsrc:ident "," hlen:term "," hdstB:term "," hsrcB:term : tactic =>
  `(tactic| (
    iDestruct (memcpyV2_fnSpecAt ($deps) .full $bs) with [#$hctx:ident] as #_hmc
    wp_call; iClear _hmc; dsimp only [memcpyV2Spec, CallSpec.fn3, CallSpec.a64, AbiVal.as64]
    v2_splitL [$hu:ident $hsrc:ident]
    · iSplitL []
      · iPureIntro; exact ⟨$hlen, $hdstB, $hsrcB⟩
      · v2_frame!))

macro "v2_opt_dealloc " hctx:ident "," deps:term "," ptr:term "," cap:term ","
    pa:term "," sa:term "," hD:ident "," hheap:ident "," h63:term "," hne:term ","
    bFree:ident " => " k:tactic : tactic =>
  `(tactic| (
    by_cases _hc : $cap = 0
    · iDestruct (ite_emp_eq_zero _hc) with [$hD:ident] as _
      wp_br_true (ofNat64_beq_zero_true _hc); $k
    · iDestruct (ite_emp_ne_zero _hc) with [$hD:ident] as [_hu _hblk]
      wp_br_false (ofNat64_beq_zero_false $h63 _hc)
      v2_auto_ops $bFree:ident
      v2_dealloc $hctx:ident, $deps, $ptr, $cap, $pa, $sa, _hu, _hblk, $hheap:ident, $hne
      v2_auto_steps; v2_term $bFree:ident; v2_jump_fast; $k))

macro "v2_opt_dealloc_hi " hctx:ident "," deps:term "," ptr:term "," cap:term ","
    pa:term "," sa:term "," hD:ident "," hheap:ident "," h63:term "," hne:term ","
    bFree:ident " => " k:tactic : tactic =>
  `(tactic| (
    by_cases _hc : $cap = 0
    · iDestruct (ite_emp_eq_zero _hc) with [$hD:ident] as _
      wp_br_true (ofNat64_beq_zero_true _hc); $k
    · iDestruct (ite_emp_ne_zero _hc) with [$hD:ident] as [_hu _hblk]
      wp_br_false (ofNat64_beq_zero_false $h63 _hc)
      v2_auto_ops_hi $bFree:ident
      v2_dealloc $hctx:ident, $deps, $ptr, $cap, $pa, $sa, _hu, _hblk, $hheap:ident, $hne
      v2_auto_steps; v2_term $bFree:ident; v2_jump_fast; $k))

macro "v2_opt_dealloc_ite " hctx:ident "," deps:term "," m:term "," ptr:term "," bs:term "," cap:term ","
    vp:term "," pa:term "," sa:term "," hB:ident "," hheap:ident "," bFree:ident " => " k:tactic : tactic =>
  `(tactic| (
    iMod (iteBuf_to_uninit $m $ptr $bs $cap $vp) with [$hB:ident] as $hB:ident
    v2_opt_dealloc $hctx:ident, $deps, $ptr, $cap, $pa, $sa, $hB:ident, $hheap:ident, ($vp).hc63, ($vp).hne, $bFree:ident => $k))

macro "v2_opt_dealloc_ite_hi " hctx:ident "," deps:term "," m:term "," ptr:term "," bs:term "," cap:term ","
    vp:term "," pa:term "," sa:term "," hB:ident "," hheap:ident "," bFree:ident " => " k:tactic : tactic =>
  `(tactic| (
    iMod (iteBuf_to_uninit $m $ptr $bs $cap $vp) with [$hB:ident] as $hB:ident
    v2_opt_dealloc_hi $hctx:ident, $deps, $ptr, $cap, $pa, $sa, $hB:ident, $hheap:ident, ($vp).hc63, ($vp).hne, $bFree:ident => $k))

macro "v2_opt_dealloc_cloned " hctx:ident "," deps:term "," m:term "," dst:term "," bs:term ","
    pa:term "," sa:term "," hC:ident "," hheap:ident "," bFree:ident " => " k:tactic : tactic =>
  `(tactic| (
    iMod (reclaim_clonedVecBuf $m $dst $bs) with [$hC:ident] as [%_hP $hC:ident]
    v2_opt_dealloc $hctx:ident, $deps, $dst, ($bs).length, $pa, $sa, $hC:ident, $hheap:ident, _hP.2.2, _hP.1, $bFree:ident => $k))

macro "v2_opt_dealloc_cloned_hi " hctx:ident "," deps:term "," m:term "," dst:term "," bs:term ","
    pa:term "," sa:term "," hC:ident "," hheap:ident "," bFree:ident " => " k:tactic : tactic =>
  `(tactic| (
    iMod (reclaim_clonedVecBuf $m $dst $bs) with [$hC:ident] as [%_hP $hC:ident]
    v2_opt_dealloc_hi $hctx:ident, $deps, $dst, ($bs).length, $pa, $sa, $hC:ident, $hheap:ident, _hP.2.2, _hP.1, $bFree:ident => $k))

macro "v2_err_u64_443 " deps:term "," a0:term "," pbPtr:term "," sretPtr:term "," pb:term ","
    err:term "," physAvail:term "," slotsAvail:term "," pa:term "," sa:term ","
    hsret:term "," herr:term "," hpa:term "," hsa:term "," hpack:term ","
    off:term "," rem:term "," hsretU:ident "," ha0:ident "," blk:ident : tactic =>
  `(tactic| (
    v2_split_u $hsretU:ident, ($sretPtr), [8, 8, 16, 0x380] => [_hs0 [_hs8 [$hsretU:ident _hsTail]]]
    v2_split_u $ha0:ident, ($a0), [$off, 8, $rem] => [_hg0 [_hwu _hgHi]]
    iMaterialize _hwu as ⟨%_wbs, %_hwbs, _hw⟩
    iDestruct (Entails.of_eq (show ptsTo (($a0) + BitVec.ofNat 64 $off) .full _wbs =
        ptsTo (($a0) + BitVec.ofNat 64 $off) .full (leBytes64 (word64OfBytesLE _wbs 0)) from
      congrArg _ (leBytes64_word64_exact _wbs _hwbs))) with [_hw] as _hw
    wp_steps; dsimp only [$blk:ident]; wp_jump
    v2_reclaim [_hg0 _hw _hgHi] => $ha0:ident
    iApply (wp_err_443 ($deps) _ $pbPtr $sretPtr $pb $err $physAvail $slotsAvail $pa $sa $hsret $herr $hpa $hsa)
    iFrame!; iApply ($hpack (word64OfBytesLE _wbs 0)); iFrame!))

macro "v2_drop_nested_loop " deps:term "," m:term "," d:term "," capD:term "," bufD:term ","
    hleD:ident "," hnest:ident ","
    pa:term "," sa:term "," bPreLoop:ident ","
    bHdr:term "," bBody1:term "," bBody2:term "," bCont:term ","
    argsAtCont:term "," R:term "," hFree:ident : tactic =>
  `(tactic| (
    dsimp only [IteNestedBuf, NestedVecHeap]; iDestruct $hnest:ident as [%_hnp $hnest:ident]
    cases _hpts : ($d).pts with
    | nil =>
      rw [List.length_nil]; wp_br_t
      by_cases _hc0 : $capD = 0
      · subst _hc0; iApply ($hFree); simp only [↓reduceIte]; v2_frame!
      · simp only [_hc0, ↓reduceIte, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
        dsimp only [SpqrByteVecSliceOwn]; iDestruct $hnest:ident as [_ [_hu _hblk]]
        rw [Nat.mul_comm ($capD) 24]; iApply ($hFree); simp only [_hc0, ↓reduceIte]; v2_frame!
    | cons _v _vs' =>
      have _hneLen : (_v :: _vs').length ≠ 0 := by simp
      have _hcapNe : $capD ≠ 0 := by simp only [_hpts, List.length_cons] at $hleD:ident; omega
      simp only [_hcapNe, ↓reduceIte]; iDestruct $hnest:ident as [_hslice [_htail _hblk]]
      rw [Nat.mul_comm (_v :: _vs').length 24, Nat.mul_comm ($capD - (_v :: _vs').length) 24, Nat.mul_comm ($capD) 24]
      wp_br_false (ofNat64_beq_zero_false (by simp only [_hpts] at $hleD:ident; omega) _hneLen)
      wp_steps; dsimp only [$bPreLoop:ident]; wp_jump
      iApply (wp_drop_byteVecSlice_body ($deps) _ _ _ _ _ _ $pa $sa $bHdr $bBody1 $bBody2 $bCont ($argsAtCont)
        (($R) ∗ ptsToUninit ($bufD + BitVec.ofNat 64 (24 * (_v :: _vs').length)) (24 * ($capD - (_v :: _vs').length)) ∗ ($m).Block $bufD (24 * $capD))
        (by simp only [List.length_cons, List.length_nil]; decide)
        (by simp only [List.length_cons, List.length_nil]; decide)
        (by simp only [List.length_cons, List.length_nil]; decide)
        _v _vs' $bufD (by simp only [_hpts] at $hleD:ident; omega) ?_)
      · v2_frame!
      · iStart as [#_hctx _hdropU _hheap [_hF [_htail _hblk]]]
        have _hm : (ptsToUninit $bufD (24 * (_v :: _vs').length) ∗
            ptsToUninit ($bufD + BitVec.ofNat 64 (24 * (_v :: _vs').length)) (24 * ($capD - (_v :: _vs').length))) ⊢
            ptsToUninit $bufD (24 * $capD) := by
          conv_rhs =>
            rw [show 24 * $capD = 24 * (_v :: _vs').length + 24 * ($capD - (_v :: _vs').length) by
                  simp only [_hpts] at $hleD:ident; omega,
              ptsToUninit_add (by simp only [_hpts] at $hleD:ident; omega)]
          exact Entails.rfl
        iDestruct (_hm) with [_hdropU _htail] as _hall
        iApply ($hFree); simp only [_hcapNe, ↓reduceIte]; v2_frame!))

macro "v2_clone_vec_fast " hctx:ident "," deps:term "," m:term "," ptr:term "," bs:term "," cap:term ","
    vp:term "," pa:term "," sa:term "," hheap:ident "," hsrc:ident ","
    hleMax:term "," hpa:term "," hsa:term ","
    bZero:ident "," bAlloc:ident "," bMemcpy:ident "," dst:ident "," hC:ident " => " k:tactic : tactic =>
  `(tactic| (
    by_cases _hlen0 : ($bs).length = 0
    · wp_br_true (ofNat64_beq_zero_true _hlen0)
      v2_step_jmp $bZero:ident
      try rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
      iDestruct (clonedVecBuf_empty $m $bs _hlen0) as $hC:ident
      let $dst:ident : BitVec 64 := 1#64
      iDestruct (Entails.of_eq (congrArg₂ ($m).Heap
        (show $pa = $pa - optAllocPhysCost ($bs).length by simp [optAllocPhysCost, _hlen0])
        (show $sa = $sa - optAllocSlotsCost ($bs).length by simp [optAllocSlotsCost, _hlen0])))
        with [$hheap:ident] as $hheap:ident
      $k
    · wp_br_false (ofNat64_beq_zero_false (by have := ($vp).hle; have := ($vp).hc63; omega) _hlen0)
      have _hc63 : ($bs).length < 2 ^ 63 := by have := ($vp).hle; have := ($vp).hc63; omega
      have _hcNe : $cap ≠ 0 := by have := ($vp).hle; omega
      have _hreq : (BitVec.ofNat 64 ($bs).length).toNat = ($bs).length := by
        simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have _hpa1 : optAllocPhysCost ($bs).length = mallocPhysCost ($bs).length := by simp [optAllocPhysCost, _hlen0]
      have _hsa1 : optAllocSlotsCost ($bs).length = mallocSlotsCost ($bs).length := by simp [optAllocSlotsCost, _hlen0]
      have _hpa' : mallocPhysCost ($bs).length ≤ $pa := by rw [← _hpa1]; exact $hpa
      have _hsa' : mallocSlotsCost ($bs).length ≤ $sa := by rw [← _hsa1]; exact $hsa
      v2_auto_ops $bAlloc:ident; v2_shim $hctx:ident, $deps; v2_auto_steps
      v2_alloc $hctx:ident, $deps, $pa, $sa, $hheap:ident,
        ⟨by rw [_hreq]; omega, by rw [_hreq]; exact $hleMax, by decide,
         by rw [_hreq, show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega,
         by rw [_hreq]; exact _hpa', by rw [_hreq]; exact _hsa'⟩
      iIntros %$dst:ident [%_hretP [_hdstU [_hdstBlk $hheap:ident]]]
      rw [_hreq] at _hretP ⊢
      v2_auto_steps; v2_term $bAlloc:ident
      have _hfl : ($dst:ident == 0#64) = false := by simp [_hretP.1]
      wp_br_false _hfl
      iDestruct (iteBuf_open_ne $m $ptr $bs $cap _hcNe) with [$hsrc:ident] as [_hsrcBs [_hsrcTail _hsrcBlk]]
      v2_auto_ops $bMemcpy:ident
      v2_memcpy $hctx:ident, $deps, $bs, _hdstU, _hsrcBs,
        (by rw [_hreq]), (by rw [_hreq]; exact _hretP.2.2.2),
        (by have := ($vp).hle; have := ($vp).hbnd; omega)
      iIntros %_mc [_hdstBs [_hsrcBs %_hmc]]
      v2_auto_steps; v2_term $bMemcpy:ident; v2_jump_fast
      iDestruct (clonedVecBuf_nonempty $m $dst:ident $bs _hlen0 _hretP.1 _hretP.2.2.2 _hc63) with [_hdstBs _hdstBlk] as $hC:ident
      iDestruct (iteBuf_close_ne $m $ptr $bs $cap _hcNe) with [_hsrcBs _hsrcTail _hsrcBlk] as $hsrc:ident
      iDestruct (Entails.of_eq (congrArg₂ ($m).Heap
        (show $pa - mallocPhysCost ($bs).length = $pa - optAllocPhysCost ($bs).length by rw [_hpa1])
        (show $sa - mallocSlotsCost ($bs).length = $sa - optAllocSlotsCost ($bs).length by rw [_hsa1])))
        with [$hheap:ident] as $hheap:ident
      clear _hpa1 _hsa1
      $k))

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
