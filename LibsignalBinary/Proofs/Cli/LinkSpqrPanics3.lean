/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecv
import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
import LibsignalBinary.Proofs.Spqr.TopApiJoin
import LibsignalBinary.Proofs.Spqr.TopApiReloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Pure
import LibsignalBinary.Proofs.Spqr.TopApiV1Helpers
import LibsignalBinary.Proofs.Spqr.TopApiVDecBase
import LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
import LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble
import LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopRecv
import GeneratedLean.VDec.SpqrTopRecvDecomp

/-!
# SPQR `spqr::recv` VDec Panic Path & `spqr_recv_panic_of_deps_ok` (`Cli.LinkSpqrPanics3`)

Proves `spqr_recv_panic_of_deps_ok` via `spqrTopRecvIR`: callee panic environment
(`topApiPanicCallees`), V1 panic path (`B63..B70`), greater-version panic path
(`B24..B27`, `B73..B74`, `B102`), and negotiation dispatch (`B17`, `B19`, `B20..B23`,
`B29`, `B34`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanics3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails Qp SepPersistent SepProp emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append emp_sepConj sepConj_assoc sepConj_mono_right sepConj_elim_left sepImp_mp_symm
)
open AtomSep.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE word128OfBytesLE_leBytes128)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Bytes Chain ChainPB ChainParamsPB Direction Epoch EpochSecret Message MlKem MsgPreamble
  PqRatchetState States V1Recv V1State VersionNegotiationPB
  chainFrom decodeState msgPreamble pbToPqRatchetState spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk dparams)
open CryptoVerification.SpqrV1Sync.SendTotal (BOk RecvSmallTight)
open CryptoVerification.SpqrV1Sync.TopSync (topPb vnOf)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrRecvSym spqrDecodeStateSym spqrStatesFromPbSym spqrChainFromPbSym
  spqrChainAddEpochSym extMemcpySym vecNoneNicheWord SpqrByteVecOwn OptChainParamsPBOwn
  OptChainPBOwn OptVersionNegotiationPBOwn ChainOwn ChainResultOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn PqRatchetStateResultOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn StatesResultOwn statesFromPbSpec)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (
  MessageOwnCt1AckByte MessageDeserializeOutOwnCt1AckByte messageDeserializeCt1AckByteSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom statesRecvAtom StatesRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainNewAtom chainFromAtom chainRecvKeyAtom EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (StatesWf)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  SpqrTopApiPlacement SpqrTopApiCodeCtx OptVnRefOwn msgDeserializeAtom
  chainFromPbSpec chainNewSpec chainFromSpec chainAddEpochSpec
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn optVnPB_to_word optVnWord_to_pb)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (recvRelocFacts_ok optPqInner_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (
  messageOwnCt1AckByte_unpack_tag_tail39 messageOwn_to_uninit
  chainOwn_unpack_word0 statesOwn_unpack_word0
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (
  OptEpochResidualOwn optEpochSecretOwn_unpack optEpochResidual_repack_some
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Helpers (
  OptVnHalfResidualOwn optVnWordOwn_split_ref optVnWordOwn_rejoin_ref
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  topApiLiveCallOffs topApi_noVen_live uninit_split uninit_split_off uninit_merge_off
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (forget_u64 add1_beq_zero_iff add3_beq_zero_iff)
open LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble (preamble_b0_gen)
open LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate (
  spqrDecodeState_eq_map optVnPB_unpack_b17 forget_ptsTo forget_q128
  pqRatchetState_split_3 pqRatchetState_pack_3
  ptsTo_80_split5_off ptsTo_80_rejoin5_off ptsTo_80_forget5_off ptsToU32_split_b0
  optVnSome_unpack_fields optVnSome_repack_fields optChainPB_unpack_word0
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopWitness TopStateTightW)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 (statesWf_of_bok statesRecvCt1AckBytePanicSpec)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 (
  TopRecvPanicCase topStateTight_recv_panic_cases
  chainRecvKeyPanicBudgetSpec spqrRecvPanicBranchCost spqrRecvPanicStackNeed spqrRecvPanicSpec
)
open GeneratedLean.VDec.SpqrTopRecvDecomp (
  spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR
  spqrTopRecv_decompiled spqrTopRecv_all64 spqrTopRecv_noVen_at
  spqrTopRecv_ir_17 spqrTopRecv_ir_19 spqrTopRecv_ir_25 spqrTopRecv_ir_26 spqrTopRecv_ir_27
  spqrTopRecv_ir_34 spqrTopRecv_ir_63 spqrTopRecv_ir_64 spqrTopRecv_ir_65 spqrTopRecv_ir_66
  spqrTopRecv_ir_67 spqrTopRecv_ir_68 spqrTopRecv_ir_69 spqrTopRecv_ir_70 spqrTopRecv_ir_102
)
open VDec.IR (CalleeEnv IRReaches AllocaId AllocaBaseOk Val allocasUninit)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  abiCallSpec abiCallSpecSret abiCallPreSret packArgsSret
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
)

/-! ## 1. Panic Stack Budget, Callee Environment, & IR Helpers -/

section PanicSetup

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

private def topApiPanicMcs (d : SpqrTopApiDeps F K onExit pl ctx m) (statesPanicSN rkPanicSN : Nat) : Nat :=
  spqrRecvPanicStackNeed d statesPanicSN rkPanicSN - 0x1380

private theorem topApiPanicMcs_pos (d : SpqrTopApiDeps F K onExit pl ctx m) (statesPanicSN rkPanicSN : Nat) :
    0 < topApiPanicMcs d statesPanicSN rkPanicSN := by
  dsimp only [topApiPanicMcs, spqrRecvPanicStackNeed]; rw [Nat.add_sub_cancel_left]
  exact Nat.lt_of_lt_of_le (by decide : 0 < 16) (Nat.le_max_left 16 _)

private theorem topApiPanic_stackNeed_eq (d : SpqrTopApiDeps F K onExit pl ctx m) (statesPanicSN rkPanicSN : Nat) :
    spqrRecvPanicStackNeed d statesPanicSN rkPanicSN =
      spqrTopRecvHints.layout.frameSize + topApiPanicMcs d statesPanicSN rkPanicSN := by
  dsimp only [topApiPanicMcs, spqrRecvPanicStackNeed, spqrTopRecvHints]; omega

private def topApiPanicCallees (F : ShaCompress) (K : MlKem) (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (statesPanicPhys statesPanicSlots : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (rkPanicPhys rkPanicSlots : Chain → Epoch → BitVec 32 → Nat)
    (statesPanicSN rkPanicSN : Nat) (abortPre : SepProp) : CalleeEnv :=
  calleeEnvOfList pl spqrTopRecvMachCFG.symSigs [
    fun _ => False,
    fun s => ∃ vp sp dq bs pa sa, s = abiCallSpecSret 1 0
      (spqrDecodeStateSpec m.Heap m.Block vp sp dq bs pa sa (d.decodePhys bs) (d.decodeSlots bs) d.decodeSN),
    fun s => ∃ pbp sp pb pa sa, s = abiCallSpecSret 7 0
      (statesFromPbSpec F m.Heap m.Block pbp sp pb pa sa (d.statesFromPbPhys pb) (d.statesFromPbSlots pb) d.statesFromPbSN),
    fun _ => False,
    fun s => ∃ pbp sp pb pa sa, s = abiCallSpecSret 1 0
      (chainFromPbSpec m.Heap m.Block pbp sp pb pa sa (d.chainFromPbPhys pb) (d.chainFromPbSlots pb) d.chainFromPbSN),
    fun _ => False,
    fun s => ∃ sfp esp ch ch' es pa sa, s = abiCallSpec 2 1
      (chainAddEpochSpec F m.Heap m.Block sfp esp ch ch' es pa sa
        (d.chainAddEpochPhys ch es) (d.chainAddEpochSlots ch es) d.chainAddEpochSN),
    fun _ => False,
    fun s => ∃ dq bs, s = abiCallSpec 3 1 (memcpyUninitSpec dq bs),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False,
    fun s => ∃ sp ocp ovp dqv oc ov pa sa, s = abiCallSpec 3 0
      (chainFromSpec F m.Heap m.Block sp ocp ovp dqv oc ov pa sa
        (d.chainFromPhys oc ov) (d.chainFromSlots oc ov) d.chainFromSN),
    fun _ => False,
    fun s =>
      (∃ op sfp mp dqm st msg pa sa, StatesWf st ∧ s = abiCallSpec 3 0
        (statesRecvCt1AckByteSpec F K m.Heap m.Block op sfp mp dqm st msg
          emp emp pa sa (d.statesRecvPhys st msg) (d.statesRecvSlots st msg) d.statesRecvSN)) ∨
      (∃ op sfp mp dqm st msg pa sa, BOk st ∧ (st.recv K msg).isPanic = true ∧ s = abiCallSpec 3 0
        (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block op sfp mp dqm st msg
          abortPre pa sa (statesPanicPhys st msg) (statesPanicSlots st msg) statesPanicSN)),
    fun s => ∃ op rp dqr ep rem pa sa, s = abiCallSpec 4 2
      (messageDeserializeCt1AckByteSpec m.Heap op rp dqr ep rem pa sa
        (d.msgDeserPhys ep rem) (d.msgDeserSlots ep rem) d.msgDeserSN),
    fun s => ∃ sp akp dqa ak dir cp pa sa, s = abiCallSpec 6 1
      (chainNewSpec F m.Heap m.Block sp akp dqa ak dir cp pa sa
        (d.chainNewPhys ak dir cp) (d.chainNewSlots ak dir cp) d.chainNewSN),
    fun s => ∃ (ak : Bytes) (dir : Direction) (sec : Nat → Bytes) (sCtr : Nat → Nat)
        (rSet : Nat → Finset Nat) (sp sfp : BitVec 64) (ch : Chain) (ep : Epoch)
        (idx : BitVec 32) (pa sa : Nat),
      ChainOk F ak dir sec sCtr rSet ch ∧ RecvSmallTight ch ∧ s = abiCallSpec 4 0
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sp sfp ch ep idx abortPre pa sa
          (rkPanicPhys ch ep idx) (rkPanicSlots ch ep idx) rkPanicSN),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private theorem topApiPanicCallees_ok (F : ShaCompress) (K : MlKem) [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (statesPanicPhys statesPanicSlots : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (rkPanicPhys rkPanicSlots : Chain → Epoch → BitVec 32 → Nat)
    (statesPanicSN rkPanicSN : Nat) (abortPre : SepProp) (hpl : SpqrTopApiPlacement pl)
    (hstates_panic : ∀ outPtr selfPtr msgPtr dqM st msg pa sa,
      BOk st → (st.recv K msg).isPanic = true →
      AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
        (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqM st msg abortPre
          pa sa (statesPanicPhys st msg) (statesPanicSlots st msg) statesPanicSN))
    (hchain_recv_panic : ∀ {ak dir sec sCtr rSet} sretP selfP ch ep idx pa sa,
      ChainOk F ak dir sec sCtr rSet ch → RecvSmallTight ch →
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sretP selfP ch ep idx abortPre
          pa sa (rkPanicPhys ch ep idx) (rkPanicSlots ch ep idx) rkPanicSN)) :
    CalleeAbiEnv onExit spqrRecvAtom pl ctx (topApiPanicMcs d statesPanicSN rkPanicSN)
      spqrTopRecvMachCFG.symSigs
      (topApiPanicCallees F K pl m d statesPanicPhys statesPanicSlots rkPanicPhys rkPanicSlots
        statesPanicSN rkPanicSN abortPre)
      spqrTopRecvMachCFG.sretSyms := by
  have hlive := topApi_noVen_live hpl
  have hmcs : ∀ x : Nat,
      (x ≤ 16 ∨ x ≤ d.decodeSN ∨ x ≤ d.msgDeserSN ∨ x ≤ d.statesFromPbSN ∨
        x ≤ d.statesRecvSN ∨ x ≤ d.chainFromPbSN ∨ x ≤ d.chainNewSN ∨
        x ≤ d.chainFromSN ∨ x ≤ d.chainAddEpochSN ∨ x ≤ statesPanicSN ∨ x ≤ rkPanicSN) →
      x ≤ topApiPanicMcs d statesPanicSN rkPanicSN := by
    intro x hx; dsimp only [topApiPanicMcs, spqrRecvPanicStackNeed]; rw [Nat.add_sub_cancel_left]
    have hstep : ∀ {a b : Nat}, (x ≤ a ∨ x ≤ b) → x ≤ Nat.max a b := fun h =>
      h.elim (fun ha => Nat.le_trans ha (Nat.le_max_left _ _)) (fun hb => Nat.le_trans hb (Nat.le_max_right _ _))
    repeat first | exact hstep (hx.imp_right fun h => h) | refine hstep (hx.imp_right fun hx => ?_)
  apply calleeAbiEnv_ofList; intro i sym hget
  match i with
  | 1 => cases hget; exact (calleeEntryOk_abi_sret (symId := 1) (symName := spqrDecodeStateSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨vp, sp, dq, bs, pa, sa, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [spqrDecodeStateSpec]), d.decode_state_ok vp sp dq bs pa sa⟩)
  | 2 => cases hget; exact (calleeEntryOk_abi_sret (symId := 2) (symName := spqrStatesFromPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨pbp, sp, pb, pa, sa, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [statesFromPbSpec]), d.states_from_pb_ok pbp sp pb pa sa⟩)
  | 4 => cases hget; exact (calleeEntryOk_abi_sret (symId := 4) (symName := spqrChainFromPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨pbp, sp, pb, pa, sa, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [chainFromPbSpec]), d.chain_from_pb_ok pbp sp pb pa sa⟩)
  | 6 => cases hget; exact (calleeEntryOk_abi (symId := 6) (symName := spqrChainAddEpochSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sfp, esp, ch, ch', es, pa, sa, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [chainAddEpochSpec]), d.chain_add_epoch_ok sfp esp ch ch' es pa sa⟩)
  | 8 => cases hget; exact (calleeEntryOk_abi (symId := 8) (symName := extMemcpySym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨dq, bs, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [memcpyUninitSpec]), d.memcpy_ok dq bs⟩)
  | 16 => cases hget; exact (calleeEntryOk_abi_atom (symId := 16) (calleeId := chainFromAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, ocp, ovp, dqv, oc, ov, pa, sa, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [chainFromSpec]), d.chain_from_ok sp ocp ovp dqv oc ov pa sa⟩)
  | 18 => cases hget; exact (calleeEntryOk_abi_atom (symId := 18) (calleeId := statesRecvAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive) fun _ h => h.elim
      (fun ⟨op, sfp, mp, dqm, st, msg, pa, sa, hwf, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [statesRecvCt1AckByteSpec]), d.states_recv_ok op sfp mp dqm st msg pa sa hwf⟩)
      (fun ⟨op, sfp, mp, dqm, st, msg, pa, sa, hbok, hpan, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [statesRecvCt1AckBytePanicSpec]), hstates_panic op sfp mp dqm st msg pa sa hbok hpan⟩))
  | 19 => cases hget; exact (calleeEntryOk_abi_atom (symId := 19) (calleeId := msgDeserializeAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨op, rp, dqr, ep, rem, pa, sa, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [messageDeserializeCt1AckByteSpec]), d.msg_deserialize_ok op rp dqr ep rem pa sa⟩)
  | 20 => cases hget; exact (calleeEntryOk_abi_atom (symId := 20) (calleeId := chainNewAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, akp, dqa, ak, dir, cp, pa, sa, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [chainNewSpec]), d.chain_new_ok sp akp dqa ak dir cp pa sa⟩)
  | 21 => cases hget; exact (calleeEntryOk_abi_atom (symId := 21) (calleeId := chainRecvKeyAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨_, _, _, _, _, sp, sfp, ch, ep, idx, pa, sa, hok, hsm, hs⟩ => ⟨_, hs, {}, hmcs _ (by simp [chainRecvKeyPanicBudgetSpec]), hchain_recv_panic sp sfp ch ep idx pa sa hok hsm⟩)
  | 0 | 3 | 5 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 17
  | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => cases hget; exact calleeEntryOk_data
  | _ + 32 => cases hget

end PanicSetup

private structure TopApiPanicEnv (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrTopApiDeps F K onExit pl ctx m) where
  ab : AllocaId → BitVec 64
  hab : AllocaBaseOk spqrTopRecvIR.allocas ab
  statesPanicPhys : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat
  statesPanicSlots : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat
  rkPanicPhys : Chain → Epoch → BitVec 32 → Nat
  rkPanicSlots : Chain → Epoch → BitVec 32 → Nat
  statesPanicSN : Nat
  rkPanicSN : Nat
  abortPre : SepProp
  retPost : List Val → SepProp
  tailPost : List Val → SepProp
  stateVecPtr : BitVec 64
  msgVecPtr : BitVec 64
  sretPtr : BitVec 64
  dqSt : Dfrac
  dqMsg : Dfrac
  stateBs : List (BitVec 8)
  msgBs : List (BitVec 8)
  hmsg_lt61 : msgBs.length < 2 ^ 61

set_option hygiene false in
local macro "ir_step_blk" blk:ident : tactic =>
  `(tactic| (apply IRReaches.step (b := $blk) rfl; dsimp only [VDec.IR.wpBlock, $blk:ident, List.reverse]))

set_option hygiene false in
local macro "usplit" off:term "," sz:term "," rem:term : tactic =>
  `(tactic| ir_sep_apply (uninit_split_off (e.ab 0) $off $sz $rem (by decide)))

set_option hygiene false in
local macro "umerge" off:term "," sz:term "," rem:term : tactic =>
  `(tactic| ir_sep_apply (uninit_merge_off (e.ab 0) $off $sz $rem (by decide)))

set_option hygiene false in
local macro "pcall" id:num "," spec:term "," wit:term "," pre:term : tactic =>
  `(tactic| (ir_call (show e.callees.hasCall $id $spec from $wit); swap; · exact $pre))

private theorem le128_w128_eq {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [leBytes128_word128OfBytesLE (by simp [h]), List.drop_zero, List.take_of_length_le (by simp [h])]

private theorem le64_w64_eq {xs : List (BitVec 8)} (h : xs.length = 8) :
    leBytes64 (word64OfBytesLE xs 0) = xs := by
  rw [leBytes64_word64OfBytesLE (by simp [h]), List.drop_zero, List.take_of_length_le (by simp [h])]

private theorem ptsTo_920_split (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 920) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
        ptsTo (p + 24#64) .full (bs.drop 24)) := by
  have hcat : bs = bs.take 16 ++ ((bs.drop 16).take 8 ++ bs.drop 24) := by
    rw [show bs.drop 24 = (bs.drop 16).drop 8 by rw [List.drop_drop], List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [hcat]
  rw [le128_w128_eq (by simp [h]), ptsTo_append (by simp [h]), show (bs.take 16).length = 16 by simp [h],
    ptsTo_append (by simp [h]), show ((bs.drop 16).take 8).length = 8 by simp [h],
    show (p + 16#64) + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
  unfold ptsToU64; rw [le64_w64_eq (by simp [h])]

private theorem forget_hdr24 (base : BitVec 64) (off : Nat) (w0 : BitVec 64) (q1 : BitVec 128) (w2 : BitVec 64) :
    (ptsToU64 (base + BitVec.ofNat 64 off) .full w0 ∗
      ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (leBytes128 q1) ∗
      ptsToU64 (base + BitVec.ofNat 64 (off + 24)) .full w2) ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 off) 32 := by
  have hm1 := uninit_merge_off base (off + 8) 16 8 (by decide)
  rw [show off + 8 + 16 = off + 24 by omega] at hm1
  exact (AtomSep.sepConj_mono (forget_u64 _ w0) (AtomSep.sepConj_mono (forget_q128 _ q1) (forget_u64 _ w2))).trans
    ((AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)).trans
      ((AtomSep.bupd_sepConj _ _).trans (AtomSep.bupd_mono
        ((AtomSep.sepConj_mono Entails.rfl hm1).trans (uninit_merge_off base off 8 24 (by decide))))))

private theorem idx_trunc32_zext64 (idx : BitVec 32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 idx))).truncate 32 = idx := by
  bv_solve

private def greaterChainCost (fromPb : ChainPB → Nat) (chainNew : Bytes → Direction → ChainParamsPB → Nat)
    (ch? : Option Chain) (vn? : Option VersionNegotiationPB) : Nat :=
  match ch?.map Chain.intoPb, vn? with
  | some cpb, _ => fromPb cpb
  | none, some vn => match Direction.fromI32? vn.direction, vn.chainParams with
      | some dir, some cp => chainNew vn.authKey dir cp | _, _ => 0
  | none, none => 0

section PanicPaths

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  {d : SpqrTopApiDeps F K onExit pl ctx m}

private abbrev TopApiPanicEnv.callees (e : TopApiPanicEnv F K m d) : CalleeEnv :=
  topApiPanicCallees F K pl m d e.statesPanicPhys e.statesPanicSlots
    e.rkPanicPhys e.rkPanicSlots e.statesPanicSN e.rkPanicSN e.abortPre

private abbrev TopApiPanicEnv.physCost (e : TopApiPanicEnv F K m d) : Nat :=
  spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
    e.statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys
    e.rkPanicPhys e.stateBs e.msgBs

private abbrev TopApiPanicEnv.slotsCost (e : TopApiPanicEnv F K m d) : Nat :=
  spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
    e.statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots
    e.rkPanicSlots e.stateBs e.msgBs

private abbrev PanicReaches (e : TopApiPanicEnv F K m d) (b : Nat) (args : List Val)
    (P : SepProp) : Prop :=
  IRReaches spqrTopRecvIR e.callees e.ab e.retPost b args P e.tailPost

private theorem TopApiPanicEnv.ab0_ok (e : TopApiPanicEnv F K m d) :
    e.ab 0 ≠ 0#64 ∧ (e.ab 0).toNat % 8 = 0 ∧ (e.ab 0).toNat + 4896 ≤ Arm64.USER_VA_LIMIT :=
  e.hab 0 4896 rfl

private theorem TopApiPanicEnv.ab0_off_toNat (e : TopApiPanicEnv F K m d) (off : Nat) (h : off ≤ 4896) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat = (e.ab 0).toNat + off := by
  have ⟨_, _, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem TopApiPanicEnv.ab0_off_nz (e : TopApiPanicEnv F K m d) (off : Nat)
    (h : off ≤ 4896 := by decide) : e.ab 0 + BitVec.ofNat 64 off ≠ 0#64 := fun heq => by
  have ⟨hnz, _, _⟩ := e.ab0_ok
  have h0 : (e.ab 0).toNat + off = 0 := by rw [← e.ab0_off_toNat off h, heq]; rfl
  exact hnz (BitVec.eq_of_toNat_eq (by simp; omega))

private theorem TopApiPanicEnv.ab0_off_al8 (e : TopApiPanicEnv F K m d) (off : Nat)
    (hal : off % 8 = 0 := by decide) (h : off ≤ 4896 := by decide) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨_, ha, _⟩ := e.ab0_ok; rw [e.ab0_off_toNat off h]; omega

private theorem TopApiPanicEnv.ab0_off_bnd (e : TopApiPanicEnv F K m d) (off sz : Nat)
    (h : off + sz ≤ 4896 := by decide) :
    (e.ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have ⟨_, _, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  rw [e.ab0_off_toNat off (by omega)]; omega

/-- Shared V1 panic case payload (`States::recv` panic or `Chain::recv_key` panic) for a remaining
budget `(paRem, saRem)`. -/
private def V1PanicCase (e : TopApiPanicEnv F K m d) (w : TopWitness F) (mp : MsgPreamble)
    (sckaMsg : Message spqrPolyApi) (paRem saRem : Nat) : Prop :=
  ((w.st.recv K sckaMsg).isPanic = true ∧
    e.statesPanicPhys w.st sckaMsg ≤ paRem ∧ e.statesPanicSlots w.st sckaMsg ≤ saRem) ∨
  (∃ (rOut : V1Recv spqrPolyApi (spqrAuthApi F)) (ch1 : Chain) (secret1 : Nat → Bytes),
    w.st.recv K sckaMsg = .ok rOut ∧ mp.epoch ≠ 0#64 ∧
    chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE ∧
    (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1 ∧
    ChainOk F w.authKey w.dir secret1 w.sendCtr w.recvSet ch1 ∧ RecvSmallTight ch1 ∧
    (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index).isPanic = true ∧
    d.statesRecvPhys w.st sckaMsg +
      (d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn? +
        ((match rOut.key with | some es => d.chainAddEpochPhys w.chE es | none => 0) +
          e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index)) ≤ paRem ∧
    d.statesRecvSlots w.st sckaMsg +
      (d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn? +
        ((match rOut.key with | some es => d.chainAddEpochSlots w.chE es | none => 0) +
          e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index)) ≤ saRem)

private theorem v1PanicCase_mono {e : TopApiPanicEnv F K m d} {w : TopWitness F}
    {mp : MsgPreamble} {sckaMsg : Message spqrPolyApi} {p1 s1 p2 s2 : Nat}
    (h : V1PanicCase e w mp sckaMsg p1 s1) (hp : p1 ≤ p2) (hs : s1 ≤ s2) :
    V1PanicCase e w mp sckaMsg p2 s2 :=
  h.elim (fun ⟨h1, h2, h3⟩ => Or.inl ⟨h1, by omega, by omega⟩)
    (fun ⟨rOut, ch1, sec1, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
      Or.inr ⟨rOut, ch1, sec1, h1, h2, h3, h4, h5, h6, h7, by omega, by omega⟩)

/-! ## 2. V1 Panic Path (`B63..B70`) -/

private theorem panic_v1_b67 (e : TopApiPanicEnv F K m d)
    {w : TopWitness F} {mp : MsgPreamble} {rOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    {ch1 : Chain} {secret1 : Nat → Bytes}
    {curVnWord dropFlag preVnWord esW0 esW1 : BitVec 64} {esQ2 : BitVec 128}
    {R : SepProp} {pa sa : Nat}
    (hes_tag : (esW0 = vecNoneNicheWord ↔ rOut.key = none))
    (hcf : chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE)
    (hadd : (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1)
    (hok1 : ChainOk F w.authKey w.dir secret1 w.sendCtr w.recvSet ch1)
    (hsmall1 : RecvSmallTight ch1)
    (hpan : (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index).isPanic = true)
    (hpa : d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn? +
      ((match rOut.key with | some es => d.chainAddEpochPhys w.chE es | none => 0) +
        e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index) ≤ pa)
    (hsa : d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn? +
      ((match rOut.key with | some es => d.chainAddEpochSlots w.chE es | none => 0) +
        e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index) ≤ sa) :
    PanicReaches e 67
      [.i64 e.sretPtr, .i64 esW0, .i64 dropFlag, .i64 mp.epoch,
       .i64 esW1, .i64 (BitVec.zeroExtend 64 mp.index), .i64 preVnWord]
      (OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord w.vn? ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full (w.ch?.map Chain.intoPb) ∗
        ptsTo (e.ab 0 + 0x3c0#64) .full (leBytes128 esQ2) ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0xbb0 ∗
        OptEpochResidualOwn m.Block esW0 esW1 esQ2 rOut.key ∗
        m.Heap pa sa ∗ e.abortPre ∗ R) := by
  ir_step_blk spqrTopRecv_ir_67
  ir_open_inv (optVnWordOwn_split_ref m.Block (e.ab 0 + 0x160#64) curVnWord w.vn?
    (e.ab0_off_nz 0x160) (e.ab0_off_al8 0x160)) as [optVnPtr, hvn_iff, hvn_ptr]
  ir_steps
  ir_sep_apply (sepImp_mp_symm (ptsToU64 (e.ab 0 + 0x160#64) (.own Qp.half) curVnWord)
    (OptVnRefOwn m.Block optVnPtr (.own Qp.half) w.vn? ∗
      OptVnHalfResidualOwn m.Block (e.ab 0 + 0x160#64) curVnWord w.vn?))
  have hcsel_vn : (if ConditionHolds .EQ (AtomSep.addPState curVnWord 1#64) = true
      then 0#64 else e.ab 0 + 0x160#64) = optVnPtr := by
    rw [hvn_ptr, show ConditionHolds .EQ (AtomSep.addPState curVnWord 1#64) = (curVnWord + 1#64 == 0#64) by
      simp [ConditionHolds, AtomSep.addPState_z]]
    cases hb : (curVnWord + 1#64 == 0#64)
    · have hne : curVnWord ≠ vecNoneNicheWord := fun h => by rw [(add1_beq_zero_iff curVnWord).mpr h] at hb; cases hb
      simp [hne]
    · simp [(add1_beq_zero_iff curVnWord).mp hb]
  usplit 0x770, 0x20, 0xb90; usplit 0x790, 0x58, 0xb38
  pcall 16, (abiCallSpec 3 0 (chainFromSpec F m.Heap m.Block (e.ab 0 + 0x790#64)
      (e.ab 0 + 0x190#64) optVnPtr (.own Qp.half) (w.ch?.map Chain.intoPb) w.vn? pa sa
      (d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn?)
      (d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn?) d.chainFromSN)), ⟨_, _, _, _, _, _, _, _, rfl⟩,
    ⟨rfl, rfl, hcsel_vn, e.ab0_off_nz 0x790, e.ab0_off_al8 0x790, e.ab0_off_bnd 0x790 0x58,
      e.ab0_off_nz 0x190, e.ab0_off_al8 0x190, e.ab0_off_bnd 0x190 0x50, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  ir_sep_apply (optVnWordOwn_rejoin_ref m.Block (e.ab 0 + 0x160#64) optVnPtr curVnWord w.vn? hvn_ptr)
  usplit 0x7e8, 0x368, 0x7d0; usplit 0xb50, 0x10, 0x7c0; usplit 0xb60, 0x8, 0x7b8
  rw [hcf]; dsimp only [ChainResultOwn]
  ir_open_inv (chainOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) w.chE)
    as [chW0, chBs, H_ch, _, hchW0_ne, hchBs, hchRepack]
  have hch_sp := ptsTo_80_split5_off (e.ab 0) 0x798 chBs hchBs
  simp only [BitVec.add_assoc] at hch_sp ⊢; ir_sep_rw [hch_sp]
  ir_steps; ir_branch_bv hbr_cf
  · exfalso; exact hchW0_ne ((add1_beq_zero_iff chW0).mp hbr_cf)
  · simp only [word128OfBytesLE_leBytes128]
    ir_step_blk spqrTopRecv_ir_68
    usplit 0xb68, 0x730, 0x88; usplit 0x1298, 0x8, 0x80; usplit 0x12a0, 0x10, 0x70
    usplit 0x12b0, 0x8, 0x68; usplit 0x12b8, 0x20, 0x48; usplit 0x12d8, 0x10, 0x38; usplit 0x12e8, 0x8, 0x30
    ir_steps; simp only [word128OfBytesLE_leBytes128]
    have hch_pack :
        (ptsToU64 (e.ab 0 + 0x1298#64) .full chW0 ∗
          ptsTo (e.ab 0 + 0x12a0#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x12b0#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
          ptsTo (e.ab 0 + 0x12b8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
          ptsTo (e.ab 0 + 0x12b8#64 + 16#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
          ptsTo (e.ab 0 + 0x12d8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x12e8#64) .full (word64OfBytesLE (chBs.drop 72) 0) ∗ H_ch) ⊢
        ChainOwn m.Block (e.ab 0 + 0x1298#64) .full w.chE := by
      refine Entails.trans ?_ (hchRepack (e.ab 0 + 0x1298#64) (e.ab0_off_bnd 0x1298 0x58))
      rw [show (e.ab 0 + 0x1298#64) + OfNat.ofNat 8 = e.ab 0 + 0x12a0#64 by bv_omega,
          show (e.ab 0 + 0x12b8#64) + 16#64 = e.ab 0 + 0x12c8#64 by bv_omega,
          ptsTo_80_split5_off (e.ab 0) 0x12a0 chBs hchBs]; sep_frame
    have hb70 : ∀ {pa2 sa2 : Nat} {R2 : SepProp},
        e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index ≤ pa2 →
        e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index ≤ sa2 →
        PanicReaches e 70
          [.i64 (mp.epoch - 1#64), .i64 (BitVec.zeroExtend 64 mp.index),
           .i64 dropFlag, .i64 e.sretPtr, .i64 curVnWord, .i64 preVnWord]
          (ChainOwn m.Block (e.ab 0 + 0x1298#64) .full ch1 ∗
            ptsToUninit (e.ab 0 + 0x790#64) 0x20 ∗ m.Heap pa2 sa2 ∗ e.abortPre ∗ R2) := by
      intro pa2 sa2 R2 hpa2 hsa2
      ir_step_blk spqrTopRecv_ir_70; ir_steps
      pcall 21, (abiCallSpec 4 0 (chainRecvKeyPanicBudgetSpec F m.Heap m.Block
          (e.ab 0 + 0x790#64) (e.ab 0 + 0x1298#64) ch1 (mp.epoch - 1#64) mp.index e.abortPre pa2 sa2
          (e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index)
          (e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index) e.rkPanicSN)),
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, hok1, hsmall1, rfl⟩,
        ⟨rfl, rfl, by simp, idx_trunc32_zext64 mp.index,
          e.ab0_off_nz 0x790, e.ab0_off_al8 0x790, e.ab0_off_bnd 0x790 0x20,
          e.ab0_off_nz 0x1298, e.ab0_off_al8 0x1298, e.ab0_off_bnd 0x1298 0x58, hpan, hpa2, hsa2⟩
      ir_pure_left h; exact h.elim
    ir_branch_bv hbr_es
    all_goals
      ir_sep_apply hch_pack
      ir_sep_apply (forget_hdr24 (e.ab 0) 0x790 chW0
        (word128OfBytesLE (chBs.take 16) 0) (word64OfBytesLE ((chBs.drop 16).take 8) 0))
    · have hnone : rOut.key = none := hes_tag.mp ((add1_beq_zero_iff esW0).mp hbr_es)
      rw [hnone] at hadd hpa hsa; injection hadd with hch_eq; subst hch_eq
      exact IRReaches.conseq (by sep_cancel; exact Entails.rfl) (hb70 (by omega) (by omega))
    · cases hkey : rOut.key with
      | none => exfalso; exact absurd ((add1_beq_zero_iff esW0).mpr (hes_tag.mpr hkey)) (by rw [hbr_es]; decide)
      | some es =>
        rw [hkey] at hadd hpa hsa; dsimp only at hadd hpa hsa
        ir_step_blk spqrTopRecv_ir_69
        usplit 0x790, 0x8, 0x18; usplit 0x798, 0x8, 0x10
        ir_steps; simp only [word128OfBytesLE_leBytes128]
        ir_sep_apply (show (ptsToU64 (e.ab 0 + 0x790#64) .full esW0 ∗
            ptsToU64 (e.ab 0 + 0x798#64) .full esW1 ∗
            ptsTo (e.ab 0 + 0x7a0#64) .full (leBytes128 esQ2) ∗
            OptEpochResidualOwn m.Block esW0 esW1 esQ2 (some es)) ⊢
            EpochSecretOwn m.Block (e.ab 0 + 0x790#64) .full es by
          have h := optEpochResidual_repack_some m.Block (e.ab 0 + 0x790#64) esW0 esW1 esQ2 es
            (e.ab0_off_bnd 0x790 0x20)
          simp only [BitVec.add_assoc] at h; exact h)
        pcall 6, (abiCallSpec 2 1 (chainAddEpochSpec F m.Heap m.Block
            (e.ab 0 + 0x1298#64) (e.ab 0 + 0x790#64) w.chE ch1 es pa1 sa1
            (d.chainAddEpochPhys w.chE es) (d.chainAddEpochSlots w.chE es) d.chainAddEpochSN)),
          ⟨_, _, _, _, _, _, _, rfl⟩,
          ⟨rfl, rfl, e.ab0_off_nz 0x1298, e.ab0_off_al8 0x1298, e.ab0_off_bnd 0x1298 0x58,
            e.ab0_off_nz 0x790, e.ab0_off_al8 0x790, e.ab0_off_bnd 0x790 0x20, hadd, by omega, by omega⟩
        ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩; ir_steps
        exact IRReaches.conseq (by sep_cancel; exact Entails.rfl)
          (hb70 (pa2 := pa2) (sa2 := sa2) (by omega) (by omega))

private theorem panic_v1_b65 (e : TopApiPanicEnv F K m d)
    {w : TopWitness F} {mp : MsgPreamble} {sckaMsg : Message spqrPolyApi}
    {stW0 dropFlag preVnWord curVnWord : BitVec 64} {stBs : List (BitVec 8)} {H_st R : SepProp}
    {pa sa : Nat} (hbok : BOk w.st) (hst_len : stBs.length = 920)
    (hst_repack : ∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
      (ptsToU64 dst .full stW0 ∗ ptsTo (dst + 8#64) .full stBs ∗ H_st) ⊢
        StatesOwn m.Block dst .full w.st)
    (hcase : V1PanicCase e w mp sckaMsg pa sa) :
    PanicReaches e 65 [.i64 dropFlag, .i64 stW0, .i64 e.sretPtr, .i64 mp.epoch,
        .i64 (BitVec.zeroExtend 64 mp.index), .i64 preVnWord]
      (OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord w.vn? ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full (w.ch?.map Chain.intoPb) ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x190 ∗
        MessageOwnCt1AckByte (e.ab 0 + 0x370#64) .full sckaMsg ∗
        ptsToUninit (e.ab 0 + 0x3a0#64) 0x7d0 ∗ ptsTo (e.ab 0 + 0xb70#64) .full (stBs.drop 24) ∗
        ptsToUninit (e.ab 0 + 0xef0#64) 0x400 ∗
        ptsTo (e.ab 0 + 0x12f0#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x1300#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
        ptsToUninit (e.ab 0 + 0x1308#64) 0x18 ∗ H_st ∗ m.Heap pa sa ∗ e.abortPre ∗ R) := by
  ir_step_blk spqrTopRecv_ir_65
  usplit 0xef0, 0x8, 0x3f8; usplit 0xef8, 0x8, 0x3f0; usplit 0xf00, 0x10, 0x3e0
  usplit 0xf10, 0x8, 0x3d8; usplit 0xf18, 0x380, 0x58; ir_steps
  pcall 8, (abiCallSpec 3 1 (memcpyUninitSpec .full (stBs.drop 24))), ⟨_, _, rfl⟩,
    ⟨by simp [hst_len], e.ab0_off_bnd 0xf18 0x380, e.ab0_off_bnd 0xb70 0x380⟩
  ir_pure_left _; ir_steps; simp only [word128OfBytesLE_leBytes128]
  ir_sep_apply (show (ptsToU64 (e.ab 0 + 0xef8#64) .full stW0 ∗
      ptsTo (e.ab 0 + 0xf00#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
      ptsToU64 (e.ab 0 + 0xf10#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
      ptsTo (e.ab 0 + 0xf18#64) .full (stBs.drop 24) ∗ H_st) ⊢
      StatesOwn m.Block (e.ab 0 + 0xef8#64) .full w.st by
    have hs := ptsTo_920_split (e.ab 0 + 0xf00#64) stBs hst_len; simp only [BitVec.add_assoc] at hs
    refine Entails.trans ?_ (hst_repack (e.ab 0 + 0xef8#64) (e.ab0_off_bnd 0xef8 0x3a0))
    rw [show (e.ab 0 + 0xef8#64) + 8#64 = e.ab 0 + 0xf00#64 by rw [BitVec.add_assoc]; rfl, hs]; sep_frame)
  usplit 0x3a0, 0x3d0, 0x400; usplit 0x770, 0x10, 0x3f0; usplit 0x780, 0x8, 0x3e8
  usplit 0x788, 0x8, 0x3e0; usplit 0x790, 0x3c0, 0x20
  rcases hcase with ⟨hpan, hpa_p, hsa_p⟩ |
    ⟨rOut, ch1, secret1, hsr, hep_nz, hcf, hadd, hok1, hsmall1, hpan, hpa_c, hsa_c⟩
  · pcall 18, (abiCallSpec 3 0 (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block
        (e.ab 0 + 0x790#64) (e.ab 0 + 0xef8#64) (e.ab 0 + 0x370#64) .full w.st sckaMsg e.abortPre pa sa
        (e.statesPanicPhys w.st sckaMsg) (e.statesPanicSlots w.st sckaMsg) e.statesPanicSN)),
      Or.inr ⟨_, _, _, _, _, _, _, _, hbok, hpan, rfl⟩,
      ⟨rfl, rfl, rfl, e.ab0_off_nz 0x790, e.ab0_off_al8 0x790, e.ab0_off_bnd 0x790 0x3c0,
        e.ab0_off_nz 0xef8, e.ab0_off_al8 0xef8, e.ab0_off_bnd 0xef8 0x3a0,
        e.ab0_off_nz 0x370, e.ab0_off_al8 0x370, e.ab0_off_bnd 0x370 0x30, hbok, hpan, hpa_p, hsa_p⟩
    ir_pure_left h; exact h.elim
  · pcall 18, (abiCallSpec 3 0 (statesRecvCt1AckByteSpec F K m.Heap m.Block
        (e.ab 0 + 0x790#64) (e.ab 0 + 0xef8#64) (e.ab 0 + 0x370#64) .full w.st sckaMsg emp emp pa sa
        (d.statesRecvPhys w.st sckaMsg) (d.statesRecvSlots w.st sckaMsg) d.statesRecvSN)),
      Or.inl ⟨_, _, _, _, _, _, _, _, statesWf_of_bok hbok, rfl⟩,
      ⟨rfl, rfl, rfl, e.ab0_off_nz 0x790, e.ab0_off_al8 0x790, e.ab0_off_bnd 0x790 0x3c0,
        e.ab0_off_nz 0xef8, e.ab0_off_al8 0xef8, e.ab0_off_bnd 0xef8 0x3a0,
        e.ab0_off_nz 0x370, e.ab0_off_al8 0x370, e.ab0_off_bnd 0x370 0x30, by rw [hsr]; rfl, by omega, by omega⟩
    ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    ir_sep_apply (forget_ptsTo (show (stBs.drop 24).length = 896 by simp [hst_len]))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x12f0#64) (word128OfBytesLE (stBs.take 16) 0))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x1300#64) (word64OfBytesLE ((stBs.drop 16).take 8) 0))
    ir_sep_apply (messageOwn_to_uninit (e.ab 0 + 0x370#64) sckaMsg)
    umerge 0x370, 0x30, 0x3d0; umerge 0x1e0, 0x190, 0x400; umerge 0x1300, 0x8, 0x18
    umerge 0x12f0, 0x10, 0x20; umerge 0x1298, 0x58, 0x30; umerge 0xef8, 0x3a0, 0x88
    umerge 0xef0, 0x8, 0x428; umerge 0xb70, 0x380, 0x430; umerge 0xb50, 0x20, 0x7b0
    rw [hsr]; dsimp only [StatesRecvResultOwn]
    ir_open_inv (statesOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) rOut.state)
      as [stW0', stBs', H_st', _, hstW0'_ne, hstBs', _]
    have hsp' := ptsTo_920_split (e.ab 0 + 0x798#64) stBs' hstBs'
    simp only [BitVec.add_assoc] at hsp' ⊢; ir_sep_rw [hsp']
    ir_steps; ir_branch_bv hbr_sr
    · exfalso; exact hstW0'_ne ((add1_beq_zero_iff stW0').mp hbr_sr)
    · simp only [word128OfBytesLE_leBytes128]
      ir_step_blk spqrTopRecv_ir_66
      usplit 0x1e0, 0x1e0, 0x3b0; usplit 0x3c0, 0x10, 0x3a0; usplit 0x3d0, 0x8, 0x398
      usplit 0x3d8, 0x10, 0x388; usplit 0x3e8, 0x8, 0x380; ir_steps
      pcall 8, (abiCallSpec 3 1 (memcpyUninitSpec .full (stBs'.drop 24))), ⟨_, _, rfl⟩,
        ⟨by simp [hstBs'], e.ab0_off_bnd 0x3f0 0x380, e.ab0_off_bnd 0x7b0 0x380⟩
      ir_pure_left _
      ir_open_inv (optEpochSecretOwn_unpack m.Block (e.ab 0 + 0xb30#64) rOut.key)
        as [esW0, esW1, esQ2, hes_tag]
      simp only [BitVec.add_assoc]; ir_steps; ir_branch_bv h0
      · exact absurd (beq_iff_eq.mp h0) hep_nz
      · simp only [word128OfBytesLE_leBytes128]
        ir_sep_apply (forget_q128 (e.ab 0 + 0x770#64) (word128OfBytesLE (stBs'.take 16) 0))
        ir_sep_apply (forget_u64 (e.ab 0 + 0x780#64) (word64OfBytesLE ((stBs'.drop 16).take 8) 0))
        ir_sep_apply (forget_hdr24 (e.ab 0) 0x790 stW0'
          (word128OfBytesLE (stBs'.take 16) 0) (word64OfBytesLE ((stBs'.drop 16).take 8) 0))
        ir_sep_apply (forget_ptsTo (p := e.ab 0 + 0x7b0#64) (show (stBs'.drop 24).length = 896 by simp [hstBs']))
        ir_sep_apply (forget_u64 (e.ab 0 + 0xb30#64) esW0)
        ir_sep_apply (forget_u64 (e.ab 0 + 0xb38#64) esW1)
        ir_sep_apply (forget_q128 (e.ab 0 + 0xb40#64) esQ2)
        umerge 0xb38, 0x8, 0x10; umerge 0xb30, 0x8, 0x18; umerge 0xb30, 0x20, 0x7d0
        umerge 0x7b0, 0x380, 0x7f0; umerge 0x788, 0x8, 0x20; umerge 0x788, 0x28, 0xb70
        umerge 0x780, 0x8, 0xb98; umerge 0x770, 0x10, 0xba0
        exact IRReaches.conseq (by sep_cancel; exact Entails.rfl)
          (panic_v1_b67 e hes_tag hcf hadd hok1 hsmall1 hpan (by omega) (by omega))

private theorem ptsTo_tail39_split (p : BitVec 64) (tail39 : List (BitVec 8))
    (h : tail39.length = 39) :
    ptsTo p .full tail39 =
      (ptsTo p .full (tail39.take 15) ∗
        ptsTo (p + 15#64) .full (leBytes128 (word128OfBytesLE ((tail39.drop 15).take 1 ++ (tail39.drop 16).take 15) 0)) ∗
        ptsToU64 (p + 31#64) .full (word64OfBytesLE (tail39.drop 31) 0)) := by
  have h16 : ((tail39.drop 15).take 1 ++ (tail39.drop 16).take 15).length = 16 := by simp [h]
  have hcat : tail39 =
      tail39.take 15 ++ (((tail39.drop 15).take 1 ++ (tail39.drop 16).take 15) ++ tail39.drop 31) := by
    have h1 := List.take_append_drop 15 (tail39.drop 16)
    have h2 := List.take_append_drop 1 (tail39.drop 15)
    simp only [List.drop_drop] at h1 h2; rw [List.append_assoc, h1, h2, List.take_append_drop]
  conv_lhs =>
    rw [hcat, ptsTo_append (by simp [h]), ptsTo_append (by simp [h]),
      show (tail39.take 15).length = 15 by simp [h], h16,
      show BitVec.ofNat 64 15 = 15#64 from rfl, show p + 15#64 + BitVec.ofNat 64 16 = p + 31#64 by bv_omega]
  unfold ptsToU64; rw [le128_w128_eq h16, le64_w64_eq (by simp [h])]

private theorem panic_v1_b63 (e : TopApiPanicEnv F K m d)
    {w : TopWitness F} {mp : MsgPreamble} {sckaMsg : Message spqrPolyApi}
    {remPtr curVnWord dropFlag preVnWord : BitVec 64} {R : SepProp} {pa sa : Nat}
    (hbok : BOk w.st)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st)
    (hrem_lt : mp.remaining.length < 2 ^ 63)
    (hrem_ne : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hpa_md : d.msgDeserPhys mp.epoch mp.remaining + d.statesFromPbPhys w.st.into_pb ≤ pa)
    (hsa_md : d.msgDeserSlots mp.epoch mp.remaining + d.statesFromPbSlots w.st.into_pb ≤ sa)
    (hcase : V1PanicCase e w mp sckaMsg
      (pa - d.msgDeserPhys mp.epoch mp.remaining - d.statesFromPbPhys w.st.into_pb)
      (sa - d.msgDeserSlots mp.epoch mp.remaining - d.statesFromPbSlots w.st.into_pb)) :
    PanicReaches e 63 [.i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
        .i64 e.sretPtr, .i64 dropFlag, .i64 preVnWord, .i64 (BitVec.zeroExtend 64 mp.index)]
      (ptsTo remPtr e.dqMsg mp.remaining ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord w.vn? ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full (w.ch?.map Chain.intoPb) ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x1e0#64) .full w.st.into_pb ∗
        ptsToUninit (e.ab 0 + 0x2c0#64) 0x1060 ∗ m.Heap pa sa ∗ e.abortPre ∗ R) := by
  ir_step_blk spqrTopRecv_ir_63
  usplit 0x2c0, 0x4d0, 0xb90; usplit 0x790, 0x30, 0xb60; ir_steps
  pcall 19, (abiCallSpec 4 2 (messageDeserializeCt1AckByteSpec m.Heap
      (e.ab 0 + 0x790#64) remPtr e.dqMsg mp.epoch mp.remaining pa sa
      (d.msgDeserPhys mp.epoch mp.remaining) (d.msgDeserSlots mp.epoch mp.remaining) d.msgDeserSN)),
    ⟨_, _, _, _, _, _, _, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, e.ab0_off_nz 0x790, e.ab0_off_al8 0x790, e.ab0_off_bnd 0x790 0x30,
      hrem_lt, hrem_ne, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  rw [hdes]; dsimp only [MessageDeserializeOutOwnCt1AckByte]
  ir_open_inv (messageOwnCt1AckByte_unpack_tag_tail39 (e.ab 0 + 0x790#64) sckaMsg)
    as [tag, tail39, _, htag_ne, htail39, hmsg_repack]
  simp only [BitVec.add_assoc]; ir_steps; ir_branch_bv hbr_des
  · exfalso; apply htag_ne
    have h := congrArg BitVec.toNat (beq_iff_eq.mp hbr_des)
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
    exact BitVec.eq_of_toNat_eq (by have := tag.isLt; simp only [BitVec.toNat_ofNat]; omega)
  · let t0 := tail39.take 15
    let b15 := (tail39.drop 15).take 1
    let t1 := (tail39.drop 16).take 15
    let w10 := word128OfBytesLE (b15 ++ t1) 0
    let w14 := word128OfBytesLE (t0 ++ b15) 0
    let w22 := word64OfBytesLE (tail39.drop 31) 0
    have ht0 : t0.length = 15 := by simp [t0, htail39]
    have hb15 : b15.length = 1 := by simp [b15, htail39]
    have ht1 : t1.length = 15 := by simp [t1, htail39]
    have hw10 : leBytes128 w10 = b15 ++ t1 := le128_w128_eq (by simp [hb15, ht1])
    have hw14 : leBytes128 w14 = t0 ++ b15 := le128_w128_eq (by simp [ht0, hb15])
    ir_step_blk spqrTopRecv_ir_64
    usplit 0x2c0, 0xb0, 0x420; usplit 0x370, 0x8, 0x418; usplit 0x378, 0x1, 0x417
    usplit 0x379, 0x10, 0x407; usplit 0x389, 0xf, 0x3f8; usplit 0x398, 0x8, 0x3f0
    usplit 0x3a0, 0xf, 0x3e1; usplit 0x3af, 0x10, 0x3d1
    have hshift : ∀ p : BitVec 64,
        (ptsTo p .full t0 ∗ ptsTo (p + 15#64) .full (leBytes128 w10)) =
        (ptsTo p .full (leBytes128 w14) ∗ ptsTo (p + 16#64) .full t1) := fun p => by
      rw [hw10, hw14, ptsTo_append (by simp [hb15, ht1]), ptsTo_append (by simp [ht0, hb15]),
        ht0, hb15, sepConj_assoc, show p + 15#64 + 1#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
    have hsp799 := ptsTo_tail39_split (e.ab 0 + 0x799#64) tail39 htail39
    simp only [BitVec.add_assoc] at hsp799; ir_sep_rw [hsp799]; ir_steps
    have hsh799 := hshift (e.ab 0 + 0x799#64); simp only [BitVec.add_assoc] at hsh799
    ir_sep_rw [hsh799]; ir_steps
    have hdrop1_w10 : List.drop 1 (leBytes128 (word128OfBytesLE ((tail39.drop 15).take 1 ++ (tail39.drop 16).take 15) 0)) = t1 := by
      change List.drop 1 (leBytes128 w10) = t1; rw [hw10]; simp [hb15]
    simp only [word128OfBytesLE_leBytes128, hdrop1_w10]
    have hsh3a0 := (hshift (e.ab 0 + 0x3a0#64)).symm
    rw [show (e.ab 0 + 0x3a0#64) + 16#64 = e.ab 0 + 0x3b0#64 by bv_omega,
        show (e.ab 0 + 0x3a0#64) + 15#64 = e.ab 0 + 0x3af#64 by bv_omega] at hsh3a0
    ir_sep_rw [hsh3a0]; ir_steps
    simp only [word128OfBytesLE_leBytes128,
      show List.take 15 (leBytes128 w14) = t0 by rw [hw14]; simp [ht0],
      show e.ab 0 + BitVec.ofInt 64 704 + 0xc8#64 = e.ab 0 + 0x388#64 by bv_solve,
      show e.ab 0 + BitVec.ofInt 64 704 + 0xb9#64 = e.ab 0 + 0x379#64 by bv_solve,
      show e.ab 0 + BitVec.ofInt 64 704 + 0xef#64 = e.ab 0 + 0x3af#64 by bv_solve]
    ir_sep_apply (show (ptsToU64 (e.ab 0 + 0x370#64) .full sckaMsg.epoch ∗
        ptsToU8 (e.ab 0 + 0x378#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 64 tag)) ∗
        ptsTo (e.ab 0 + 0x379#64) .full t0 ∗ ptsTo (e.ab 0 + 0x388#64) .full (leBytes128 w10) ∗
        ptsToU64 (e.ab 0 + 0x398#64) .full w22) ⊢ MessageOwnCt1AckByte (e.ab 0 + 0x370#64) .full sckaMsg by
      rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 tag) = tag by bv_solve]
      have hjoin := ptsTo_tail39_split (e.ab 0 + 0x379#64) tail39 htail39
      simp only [BitVec.add_assoc] at hjoin
      refine Entails.trans ?_ (hmsg_repack (e.ab 0 + 0x370#64) (e.ab0_off_bnd 0x370 0x30))
      rw [show (e.ab 0 + 0x370#64) + OfNat.ofNat 8 = e.ab 0 + 0x378#64 by bv_omega,
          show (e.ab 0 + 0x370#64) + OfNat.ofNat 9 = e.ab 0 + 0x379#64 by bv_omega, hjoin]
      sep_frame)
    ir_sep_apply (forget_ptsTo ht0 (p := e.ab 0 + 0x3a0#64))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x3af#64) w10)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) sckaMsg.epoch)
    ir_sep_apply (forget_ptsTo (show ([tag] : List (BitVec 8)).length = 1 from rfl) (p := e.ab 0 + 0x798#64))
    ir_sep_apply (forget_q128 (e.ab 0 + 0x799#64) w14)
    ir_sep_apply (forget_ptsTo ht1 (p := e.ab 0 + 0x7a9#64))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x7b8#64) w22)
    umerge 0x3af, 0x10, 0x3d1; umerge 0x3a0, 0xf, 0x3e1; umerge 0x7a9, 0xf, 0x8
    umerge 0x799, 0x10, 0x17; umerge 0x798, 0x1, 0x27; umerge 0x790, 0x8, 0x28
    umerge 0x790, 0x30, 0xb60; umerge 0x3a0, 0x3f0, 0xb90
    usplit 0x3a0, 0x7b0, 0x7d0; usplit 0xb50, 0x3a0, 0x430
    ir_undef u1; ir_undef u2; ir_undef u3; ir_undef u4; ir_undef u5
    pcall 2, (abiCallSpecSret 7 0 (statesFromPbSpec F m.Heap m.Block
        (e.ab 0 + 0x1e0#64) (e.ab 0 + 0xb50#64) w.st.into_pb pa1 sa1
        (d.statesFromPbPhys w.st.into_pb) (d.statesFromPbSlots w.st.into_pb) d.statesFromPbSN)),
      ⟨_, _, _, _, _, rfl⟩,
      ⟨rfl, rfl, e.ab0_off_bnd 0x1e0 0xe0, e.ab0_off_al8 0x1e0,
        e.ab0_off_bnd 0xb50 0x3a0, e.ab0_off_al8 0xb50, by omega, by omega⟩
    ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
    umerge 0x1e0, 0xe0, 0xb0; usplit 0xef0, 0x400, 0x30
    usplit 0x12f0, 0x10, 0x20; usplit 0x1300, 0x8, 0x18
    rw [hfp]; dsimp only [StatesResultOwn]
    ir_open_inv (statesOwn_unpack_word0 m.Block (e.ab 0 + 0xb50#64) w.st)
      as [stW0, stBs, H_st, _, hstW0_ne, hstBs, hstRepack]
    have hsp := ptsTo_920_split (e.ab 0 + 0xb58#64) stBs hstBs
    simp only [BitVec.add_assoc] at hsp ⊢; ir_sep_rw [hsp]
    ir_steps; ir_branch_bv hbr_fp
    · exfalso; exact hstW0_ne ((add1_beq_zero_iff stW0).mp hbr_fp)
    · simp only [word128OfBytesLE_leBytes128]
      ir_sep_apply (forget_hdr24 (e.ab 0) 0xb50 stW0
        (word128OfBytesLE (stBs.take 16) 0) (word64OfBytesLE ((stBs.drop 16).take 8) 0))
      umerge 0x3a0, 0x7b0, 0x20
      exact IRReaches.conseq (by sep_cancel; exact Entails.rfl)
        (panic_v1_b65 e hbok hstBs hstRepack (v1PanicCase_mono hcase (by omega) (by omega)))

/-! ## 3. Greater-Version Panic Path (`B24 -> B25..B26 / B73..B74..B102 -> B27 -> False`) -/

private theorem panic_greater_b24 (e : TopApiPanicEnv F K m d)
    {w : TopWitness F} {mp : MsgPreamble} {preVnWord : BitVec 64} {R : SepProp} {pa sa : Nat}
    (hw : TopStateTightW F K e.stateBs w)
    (hvn : w.vn? = some (vnOf w.dir w.authKey))
    (hcf : chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE)
    (hpan : (w.chE.recvKey (spqrHkdfWith F) 0#64 mp.index).isPanic = true)
    (hpa : greaterChainCost d.chainFromPbPhys d.chainNewPhys w.ch? w.vn? + e.rkPanicPhys w.chE 0#64 mp.index ≤ pa)
    (hsa : greaterChainCost d.chainFromPbSlots d.chainNewSlots w.ch? w.vn? + e.rkPanicSlots w.chE 0#64 mp.index ≤ sa) :
    PanicReaches e 24 [.i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 mp.index), .i64 preVnWord]
      (OptVnWordOwn m.Block (e.ab 0) preVnWord (some (vnOf w.dir w.authKey)) ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full (w.ch?.map Chain.intoPb) ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗ m.Heap pa sa ∗ e.abortPre ∗ R) := by
  let vn := vnOf w.dir w.authKey
  have hdir_eq : Direction.fromI32? vn.direction = some w.dir := by
    cases hd : w.dir <;> simp [vn, vnOf, hd, Direction.toI32, Direction.fromI32?]
  have hcp_eq : vn.chainParams = some dparams := rfl
  have hb27 : ∀ {chW0 : BitVec 64} {chTail : List (BitVec 8)} {H_ch R2 : SepProp} {pa1 sa1 : Nat},
      chTail.length = 80 →
      (∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
        (ptsToU64 dst .full chW0 ∗ ptsTo (dst + 8#64) .full chTail ∗ H_ch) ⊢
          ChainOwn m.Block dst .full w.chE) →
      e.rkPanicPhys w.chE 0#64 mp.index ≤ pa1 →
      e.rkPanicSlots w.chE 0#64 mp.index ≤ sa1 →
      PanicReaches e 27 [.i64 (BitVec.zeroExtend 64 mp.index), .i64 chW0, .i64 e.sretPtr, .i64 preVnWord]
        (ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗ ptsTo (e.ab 0 + 0xb58#64) .full chTail ∗ H_ch ∗
          ptsToUninit (e.ab 0 + 0xba8#64) 0x778 ∗ m.Heap pa1 sa1 ∗ e.abortPre ∗ R2) := by
    intro chW0 chTail H_ch R2 pa1 sa1 hchTail hchRepack hpa1 hsa1
    ir_step_blk spqrTopRecv_ir_27
    ir_sep_rw [ptsTo_80_split5_off (e.ab 0) 0xb58 chTail hchTail]
    usplit 0x160, 0x160, 0x898; usplit 0x2c0, 0x8, 0x890; usplit 0x2c8, 0x10, 0x880
    usplit 0x2d8, 0x8, 0x878; usplit 0x2e0, 0x10, 0x868; usplit 0x2f0, 0x10, 0x858
    usplit 0x300, 0x10, 0x848; usplit 0x310, 0x8, 0x840; usplit 0x318, 0x478, 0x3c8
    usplit 0x790, 0x20, 0x3a8; usplit 0xba8, 0x748, 0x30; usplit 0x12f0, 0x10, 0x20
    ir_steps; simp only [word128OfBytesLE_leBytes128,
      show e.ab 0 + BitVec.ofInt 64 4896 + 0xffffffffffffffd0#64 = e.ab 0 + 0x12f0#64 by bv_solve]
    ir_sep_apply (ptsTo_80_rejoin5_off (e.ab 0) 0x2c8 chTail hchTail)
    ir_sep_apply (show (ptsToU64 (e.ab 0 + 0x2c0#64) .full chW0 ∗
        ptsTo (e.ab 0 + 0x2c8#64) .full chTail ∗ H_ch) ⊢ ChainOwn m.Block (e.ab 0 + 0x2c0#64) .full w.chE by
      rw [← show (e.ab 0 + 0x2c0#64) + 8#64 = e.ab 0 + 0x2c8#64 by rw [BitVec.add_assoc]; rfl]
      exact hchRepack (e.ab 0 + 0x2c0#64) (e.ab0_off_bnd 0x2c0 0x58))
    pcall 21, (abiCallSpec 4 0 (chainRecvKeyPanicBudgetSpec F m.Heap m.Block
        (e.ab 0 + 0x790#64) (e.ab 0 + 0x2c0#64) w.chE 0#64 mp.index e.abortPre pa1 sa1
        (e.rkPanicPhys w.chE 0#64 mp.index) (e.rkPanicSlots w.chE 0#64 mp.index) e.rkPanicSN)),
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw.htop.hok, hw.hsmall, rfl⟩,
      ⟨rfl, rfl, rfl, idx_trunc32_zext64 mp.index,
        e.ab0_off_nz 0x790, e.ab0_off_al8 0x790, e.ab0_off_bnd 0x790 0x20,
        e.ab0_off_nz 0x2c0, e.ab0_off_al8 0x2c0, e.ab0_off_bnd 0x2c0 0x58, hpan, hpa1, hsa1⟩
    ir_pure_left h; exact h.elim
  ir_open_inv (optChainPB_unpack_word0 m.Block (e.ab 0 + 0x30#64) (w.ch?.map Chain.intoPb))
    as [chW0, H_och, hchW0, hrepack_och]
  ir_enter; ir_steps; ir_branch_bv hbr
  · have hch_none : w.ch?.map Chain.intoPb = none := hchW0.mp ((add1_beq_zero_iff chW0).mp hbr)
    ir_sep_apply hrepack_och; dsimp only [greaterChainCost] at hpa hsa
    rw [hch_none, hvn] at hcf hpa hsa
    have hcf' : Chain.new (spqrHkdfWith F) vn.authKey w.dir dparams = .ok w.chE := by
      simpa only [chainFrom, CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation,
        Bind.bind, Except.bind, vn, hdir_eq, hcp_eq] using hcf
    have hpa' : d.chainNewPhys vn.authKey w.dir dparams + e.rkPanicPhys w.chE 0#64 mp.index ≤ pa := by
      simpa only [vn, hdir_eq, hcp_eq] using hpa
    have hsa' : d.chainNewSlots vn.authKey w.dir dparams + e.rkPanicSlots w.chE 0#64 mp.index ≤ sa := by
      simpa only [vn, hdir_eq, hcp_eq] using hsa
    ir_sep_apply (optVnSome_unpack_fields m.Block (e.ab 0) preVnWord vn)
    ir_exists cap; ir_exists buf; ir_exists pad; ir_pure_left hvn_p
    ir_enter; ir_steps; ir_branch_bv hbr_dir
    · exfalso; cases hd : w.dir <;> simp [vn, vnOf, hd, Direction.toI32] at hbr_dir
    · rw [hcp_eq]; dsimp only [OptChainParamsPBOwn]; ir_pure_left hcp_b
      ir_enter; ir_steps; ir_branch_bv hbr_cp
      · ir_step_blk spqrTopRecv_ir_102
        let cpW64 : BitVec 64 := dparams.maxOooKeys ++ dparams.maxJump
        have hcp_join : (ptsToU32 (e.ab 0 + 24#64 + 4#64) .full dparams.maxJump ∗
            ptsToU32 (e.ab 0 + 24#64 + 8#64) .full dparams.maxOooKeys) =
            ptsToU64 (e.ab 0 + 0x1c#64) .full cpW64 := by
          rw [show e.ab 0 + 24#64 + 4#64 = e.ab 0 + 0x1c#64 by rw [BitVec.add_assoc]; rfl]
          unfold ptsToU32 ptsToU64
          rw [← show (e.ab 0 + 0x1c#64) + BitVec.ofNat 64 4 = e.ab 0 + 24#64 + 8#64 by bv_omega,
            ← AtomSep.Pure.leBytes32_length dparams.maxJump,
            ← ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]), AtomSep.leBytes64_eq_append32,
            show cpW64.extractLsb' 0 32 = dparams.maxJump by decide,
            show cpW64.extractLsb' 32 32 = dparams.maxOooKeys by decide]
        ir_sep_rw [hcp_join]
        usplit 0x160, 0x9f0, 0x7d0; usplit 0xb50, 0x58, 0x778
        let H_ak : SepProp := if cap = 0 then emp else ptsTo buf .full vn.authKey ∗
          ptsToUninit (buf + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗ m.Block buf cap
        have hbuf_split : H_ak ⊢
            ptsTo buf (.own Qp.half) vn.authKey ∗ (ptsTo buf (.own Qp.half) vn.authKey -∗ H_ak) := by
          dsimp only [H_ak]; by_cases hc0 : cap = 0
          · subst hc0; simp only [↓reduceIte, List.eq_nil_of_length_eq_zero (by omega : vn.authKey.length = 0), AtomSep.ptsTo_nil]
            exact Entails.trans (by rw [emp_sepConj]; exact Entails.rfl)
              (sepConj_mono_right _ (AtomSep.sepImp_intro (by rw [emp_sepConj]; exact Entails.rfl)))
          · simp only [hc0, ↓reduceIte]
            rw [show ptsTo buf .full vn.authKey =
                (ptsTo buf (.own Qp.half) vn.authKey ∗ ptsTo buf (.own Qp.half) vn.authKey) by
              rw [show Dfrac.full = .own (Qp.half + Qp.half) from congrArg Dfrac.own Qp.full_eq_half_add_half,
                AtomSep.ptsTo_split_own]]
            exact Entails.trans (by sep_perm) (sepConj_mono_right _ (AtomSep.sepImp_intro (by sep_perm)))
        ir_sep_apply hbuf_split; ir_steps
        pcall 20, (abiCallSpec 6 1 (chainNewSpec F m.Heap m.Block (e.ab 0 + 0xb50#64)
            buf (.own Qp.half) vn.authKey w.dir dparams pa sa
            (d.chainNewPhys vn.authKey w.dir dparams) (d.chainNewSlots vn.authKey w.dir dparams) d.chainNewSN)),
          ⟨_, _, _, _, _, _, _, _, rfl⟩,
          ⟨rfl, rfl, rfl, by cases hd : w.dir <;> simp [vn, vnOf, hd, Direction.toI32], by decide, by decide,
            e.ab0_off_nz 0xb50, e.ab0_off_al8 0xb50, e.ab0_off_bnd 0xb50 0x58,
            hvn_p.2.2.2.2.2.1, by omega, by omega, by omega, by omega⟩
        ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
        rw [hcf']; dsimp only [ChainResultOwn]
        ir_open_inv (chainOwn_unpack_word0 m.Block (e.ab 0 + 0xb50#64) w.chE)
          as [cW0, cTail, H_ch, _, hcW0_ne, hcTail, hcRepack]
        ir_steps; ir_branch_bv hbr_cn
        · ir_sep_apply (forget_u64 (e.ab 0 + 0xb50#64) cW0)
          umerge 0x160, 0x9f0, 0x8; simp only [BitVec.add_assoc]
          exact IRReaches.conseq (by sep_cancel; exact Entails.rfl) (hb27 hcTail hcRepack (by omega) (by omega))
        · exfalso; exact hcW0_ne ((add1_beq_zero_iff cW0).mp (by simpa using hbr_cn))
      · exfalso; exact absurd hbr_cp (by decide)
  · have ⟨cpb, hch_eq⟩ : ∃ cpb, w.ch?.map Chain.intoPb = some cpb := by
      cases hc : w.ch?.map Chain.intoPb with
      | some cpb => exact ⟨cpb, rfl⟩
      | none => exfalso; exact absurd ((add1_beq_zero_iff chW0).mpr (hchW0.mpr hc)) (by rw [hbr]; decide)
    ir_sep_apply hrepack_och; dsimp only [greaterChainCost] at hpa hsa
    rw [hch_eq] at hcf hpa hsa ⊢; dsimp only [chainFrom, OptChainPBOwn] at hcf hpa hsa ⊢
    ir_step_blk spqrTopRecv_ir_25
    usplit 0x160, 0x210, 0xfb0; usplit 0x370, 0x10, 0xfa0; usplit 0x380, 0x8, 0xf98
    usplit 0x388, 0x408, 0xb90; usplit 0x790, 0x58, 0xb38; ir_steps
    pcall 4, (abiCallSpecSret 1 0 (chainFromPbSpec m.Heap m.Block
        (e.ab 0 + 0x30#64) (e.ab 0 + 0x790#64) cpb pa sa
        (d.chainFromPbPhys cpb) (d.chainFromPbSlots cpb) d.chainFromPbSN)),
      ⟨_, _, _, _, _, rfl⟩,
      ⟨rfl, rfl, e.ab0_off_bnd 0x30 0x50, e.ab0_off_al8 0x30,
        e.ab0_off_bnd 0x790 0x58, e.ab0_off_al8 0x790, by omega, by omega⟩
    ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    rw [hcf]; dsimp only [ChainResultOwn]
    ir_open_inv (chainOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) w.chE)
      as [cW0, cTail, H_ch, _, hcW0_ne, hcTail, hcRepack]
    simp only [BitVec.add_assoc]; ir_sep_rw [ptsTo_80_split5_off (e.ab 0) 0x798 cTail hcTail]
    ir_steps; ir_branch_bv hbr_fp
    · exfalso; exact hcW0_ne ((add1_beq_zero_iff cW0).mp hbr_fp)
    · ir_step_blk spqrTopRecv_ir_26
      usplit 0x7e8, 0x370, 0x7c8; usplit 0xb58, 0x10, 0x7b8; usplit 0xb68, 0x8, 0x7b0
      usplit 0xb70, 0x10, 0x7a0; usplit 0xb80, 0x10, 0x790; usplit 0xb90, 0x10, 0x780; usplit 0xba0, 0x8, 0x778
      ir_steps; simp only [word128OfBytesLE_leBytes128]
      ir_sep_apply (ptsTo_80_rejoin5_off (e.ab 0) 0xb58 cTail hcTail)
      ir_sep_apply (ptsTo_80_forget5_off (e.ab 0) 0x798 cTail hcTail)
      ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) cW0)
      ir_sep_apply (forget_q128 (e.ab 0 + 0x370#64) (word128OfBytesLE (cTail.take 16) 0))
      ir_sep_apply (forget_u64 (e.ab 0 + 0x380#64) (word64OfBytesLE ((cTail.drop 16).take 8) 0))
      umerge 0x370, 0x10, 0x8; umerge 0x370, 0x18, 0x408; umerge 0x160, 0x210, 0x420
      umerge 0x790, 0x8, 0x50; umerge 0x790, 0x58, 0x370; umerge 0x160, 0x630, 0x3c8
      exact IRReaches.conseq (by sep_cancel; exact Entails.rfl) (hb27 hcTail hcRepack (by omega) (by omega))

/-! ## 4. Negotiation Dispatch (`B17 -> B19 -> B20..B23 / B29..B34`) -/

private theorem panic_b34 (e : TopApiPanicEnv F K m d)
    {w : TopWitness F} {mp : MsgPreamble} {sckaMsg : Message spqrPolyApi}
    {remPtr preVnWord : BitVec 64} {R : SepProp} {pa sa : Nat}
    (hbok : BOk w.st)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st)
    (hrem_lt : mp.remaining.length < 2 ^ 63)
    (hrem_ne : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hpa_md : d.msgDeserPhys mp.epoch mp.remaining + d.statesFromPbPhys w.st.into_pb ≤ pa)
    (hsa_md : d.msgDeserSlots mp.epoch mp.remaining + d.statesFromPbSlots w.st.into_pb ≤ sa)
    (hcase : V1PanicCase e w mp sckaMsg
      (pa - d.msgDeserPhys mp.epoch mp.remaining - d.statesFromPbPhys w.st.into_pb)
      (sa - d.msgDeserSlots mp.epoch mp.remaining - d.statesFromPbSlots w.st.into_pb)) :
    PanicReaches e 34
      [.i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
       .i64 e.sretPtr, .i64 preVnWord, .i64 (BitVec.zeroExtend 64 mp.index)]
      (ptsTo remPtr e.dqMsg mp.remaining ∗ OptVnWordOwn m.Block (e.ab 0) preVnWord w.vn? ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full (w.ch?.map Chain.intoPb) ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full w.st.into_pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗ m.Heap pa sa ∗ e.abortPre ∗ R) := by
  let stPb : PqRatchetState := pbToPqRatchetState (topPb w.st w.vn? w.ch?)
  have hrel := recvRelocFacts_ok F m.Block
  have hab0_bnd : (e.ab 0).toNat + 4896 ≤ 2 ^ 64 := Nat.le_trans e.ab0_ok.2.2 (by decide)
  ir_sep_apply (optVnWord_to_pb m.Block (e.ab 0) preVnWord w.vn?)
  ir_sep_apply (show (OptVersionNegotiationPBOwn m.Block (e.ab 0) .full w.vn? ∗
      OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full (w.ch?.map Chain.intoPb) ∗
      V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full w.st.into_pb) ⊢
      PqRatchetStatePBOwn m.Block (e.ab 0) .full stPb by
    refine Entails.trans ?_ (pqRatchetState_pack_3 m.Block (e.ab 0) stPb (by omega))
    simp only [stPb, pbToPqRatchetState, topPb, Option.map, OptPqRatchetInnerPBOwn]; exact Entails.rfl)
  ir_open_inv (hrel.reloc_pq_pb stPb (e.ab 0) (by omega)) as [pqBs, H_pq, hpqLen, hpqRepack]
  ir_step_blk spqrTopRecv_ir_34; usplit 0x160, 0x160, 0x1060; ir_steps
  pcall 8, (abiCallSpec 3 1 (memcpyUninitSpec .full pqBs)), ⟨_, _, rfl⟩,
    ⟨by rw [hpqLen]; rfl, e.ab0_off_bnd 0x160 0x160,
      by rw [show (BitVec.zeroExtend 64 352#32).toNat = 352 from rfl]; omega⟩
  ir_pure_left _
  ir_sep_apply (hpqRepack (e.ab 0 + 0x160#64) (e.ab0_off_bnd 0x160 0x160))
  ir_sep_apply (pqRatchetState_split_3 m.Block (e.ab 0 + 0x160#64) stPb)
  simp only [stPb, pbToPqRatchetState, topPb, Option.map, BitVec.add_assoc]
  ir_sep_apply (optVnPB_to_word m.Block (e.ab 0 + 0x160#64) w.vn?)
  ir_exists curVnWord
  ir_open_inv (optPqInner_unpack_word0 m.Block (e.ab 0 + 0x1e0#64) (some (.v1 w.st.into_pb))
    (e.ab0_off_bnd 0x1e0 0xe0)) as [inW0, inTail, H_in, _, hinW0, hinRepack]
  ir_steps; ir_branch_bv hbr
  · ir_sep_apply (hinRepack (e.ab 0 + 0x1e0#64) (e.ab0_off_bnd 0x1e0 0xe0))
    dsimp only [OptPqRatchetInnerPBOwn]
    exact IRReaches.conseq (by sep_cancel; exact Entails.rfl)
      (panic_v1_b63 e hbok hdes hfp hrem_lt hrem_ne hpa_md hsa_md hcase)
  · exfalso; have hnone := hinW0.mp ((add3_beq_zero_iff inW0).mp (by simpa using hbr)); cases hnone

/-- Extracts `V1PanicCase` and `msgDeser + statesFromPb` budgets from a non-`greater` `TopRecvPanicCase`. -/
private theorem v1_case_extract {e : TopApiPanicEnv F K m d} {w : TopWitness F}
    {mp : MsgPreamble} {pa sa pa1 sa1 : Nat}
    (hmp : msgPreamble e.msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) e.stateBs = .ok (topPb w.st w.vn? w.ch?))
    (hphys : e.physCost ≤ pa) (hslots : e.slotsCost ≤ sa)
    (hpa1 : pa - d.decodePhys e.stateBs ≤ pa1) (hsa1 : sa - d.decodeSlots e.stateBs ≤ sa1)
    {hcase : TopRecvPanicCase F K w mp}
    (hng : ∀ h1 h2 h3 h4, hcase ≠ .greater h1 h2 h3 h4) :
    ∃ sckaMsg, mp.version = 1#8 ∧
      Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg ∧
      States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st ∧
      d.msgDeserPhys mp.epoch mp.remaining + d.statesFromPbPhys w.st.into_pb ≤ pa1 ∧
      d.msgDeserSlots mp.epoch mp.remaining + d.statesFromPbSlots w.st.into_pb ≤ sa1 ∧
      V1PanicCase e w mp sckaMsg
        (pa1 - d.msgDeserPhys mp.epoch mp.remaining - d.statesFromPbPhys w.st.into_pb)
        (sa1 - d.msgDeserSlots mp.epoch mp.remaining - d.statesFromPbSlots w.st.into_pb) := by
  unfold TopApiPanicEnv.physCost spqrRecvPanicBranchCost at hphys
  unfold TopApiPanicEnv.slotsCost spqrRecvPanicBranchCost at hslots
  rw [hmp, hdec] at hphys hslots; dsimp only at hphys hslots
  cases hcase with
  | greater h1 h2 h3 h4 => exact absurd rfl (hng h1 h2 h3 h4)
  | v1States sckaMsg hv1 hdes hfp hpan =>
    rw [hv1] at hphys hslots; simp only [↓reduceIte, topPb, hdes, hfp] at hphys hslots
    cases hsr : w.st.recv K sckaMsg with
    | ok _ => rw [hsr] at hpan; cases hpan
    | error e1 =>
      cases e1 with
      | err _ => rw [hsr] at hpan; cases hpan
      | panic _ =>
        rw [hsr] at hphys hslots; dsimp only at hphys hslots
        repeat rw [← Nat.add_assoc] at hphys hslots
        exact ⟨sckaMsg, hv1, hdes, hfp, by omega, by omega, Or.inl ⟨hpan, by omega, by omega⟩⟩
  | v1Chain sckaMsg rOut ch1 sec1 hv1 hdes hfp hsr hep_nz hcf hadd hok1 hsmall1 hpan =>
    rw [hv1] at hphys hslots; simp only [↓reduceIte, topPb, hdes, hfp, hsr, hcf, hadd] at hphys hslots
    repeat rw [← Nat.add_assoc] at hphys hslots
    refine ⟨sckaMsg, hv1, hdes, hfp, by omega, by omega,
      Or.inr ⟨rOut, ch1, sec1, hsr, hep_nz, hcf, hadd, hok1, hsmall1, hpan, ?_, ?_⟩⟩
    · cases hk : rOut.key <;> simp only [hk] at hphys ⊢ <;> omega
    · cases hk : rOut.key <;> simp only [hk] at hslots ⊢ <;> omega

private theorem panic_negotiate_b17 (e : TopApiPanicEnv F K m d)
    {w : TopWitness F} {mp : MsgPreamble} {remPtr : BitVec 64} {R : SepProp} {pa sa : Nat}
    (hw : TopStateTightW F K e.stateBs w) (hst_len : e.stateBs.length ≤ 286196)
    (hst_al : e.stateVecPtr.toNat % 8 = 0) (hst_bnd : e.stateVecPtr.toNat + 24 ≤ 2 ^ 64)
    (hmp : msgPreamble e.msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) e.stateBs = .ok (topPb w.st w.vn? w.ch?))
    (hcase : TopRecvPanicCase F K w mp)
    (hrem_lt : mp.remaining.length < 2 ^ 63)
    (hrem_ne : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hphys : e.physCost ≤ pa) (hslots : e.slotsCost ≤ sa) :
    PanicReaches e 17
      [.i64 e.stateVecPtr, .i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 mp.version),
       .i64 mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 mp.remaining.length),
       .i64 (BitVec.zeroExtend 64 mp.index)]
      (ptsToUninit (e.ab 0) 4896 ∗ ptsTo remPtr e.dqMsg mp.remaining ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗ m.Heap pa sa ∗ e.abortPre ∗ R) := by
  have hphys_raw := hphys; have hslots_raw := hslots
  unfold TopApiPanicEnv.physCost spqrRecvPanicBranchCost at hphys
  unfold TopApiPanicEnv.slotsCost spqrRecvPanicBranchCost at hslots
  rw [hmp, hdec] at hphys hslots; dsimp only at hphys hslots
  have hrel := recvRelocFacts_ok F m.Block
  have hab0_bnd : (e.ab 0).toNat + 4896 ≤ 2 ^ 64 := Nat.le_trans e.ab0_ok.2.2 (by decide)
  ir_step_blk spqrTopRecv_ir_17
  ir_sep_apply (uninit_split (e.ab 0) 0x790 0xb90 (by decide))
  usplit 0x790, 0x160, 0xa30; usplit 0x8f0, 0x260, 0x7d0
  usplit 0xb50, 0x10, 0x7c0; usplit 0xb60, 0x8, 0x7b8; ir_steps
  pcall 1, (abiCallSpecSret 1 0 (spqrDecodeStateSpec m.Heap m.Block e.stateVecPtr
      (e.ab 0 + 0x790#64) e.dqSt e.stateBs pa sa (d.decodePhys e.stateBs) (d.decodeSlots e.stateBs) d.decodeSN)),
    ⟨_, _, _, _, _, _, rfl⟩,
    ⟨rfl, rfl, hst_bnd, hst_al, e.ab0_off_bnd 0x790 0x160, e.ab0_off_al8 0x790,
      Nat.lt_of_le_of_lt hst_len (by decide),
      Nat.le_trans (Nat.le_add_right _ _) hphys, Nat.le_trans (Nat.le_add_right _ _) hslots⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  rw [spqrDecodeState_eq_map F K e.stateBs, hdec]
  dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
  let stPb : PqRatchetState := pbToPqRatchetState (topPb w.st w.vn? w.ch?)
  ir_sep_apply (pqRatchetState_split_3 m.Block (e.ab 0 + 0x790#64) stPb)
  simp only [stPb, pbToPqRatchetState, topPb, BitVec.add_assoc]
  ir_open_inv (optVnPB_unpack_b17 m.Block (e.ab 0 + 0x790#64) w.vn? (e.ab0_off_bnd 0x790 48))
    as [vnW0, vnW16, vnW8, vnTail16, H_vn, hvnW0_ne2, hvnW0_none, hvnTail16, hvnRepack]
  ir_open_inv (hrel.reloc_opt_chain_pb (w.ch?.map Chain.intoPb) (e.ab 0 + 0x7c0#64) (e.ab0_off_bnd 0x7c0 0x50))
    as [chBs, H_ch, hchLen, hchRepack]
  ir_open_inv (hrel.reloc_opt_inner_pb (some (.v1 w.st.into_pb)) (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0))
    as [inBs, H_in, hinLen, hinRepack]
  simp only [BitVec.add_assoc]; ir_steps; ir_branch_bv hbr
  swap
  · exfalso; apply hvnW0_ne2
    have h0 : vnW0 + 2#64 = 0#64 := eq_of_beq (by simpa using hbr)
    unfold nicheMinus2Word; bv_omega
  let tail320 : List (BitVec 8) := vnTail16 ++ chBs ++ inBs
  have htail320 : tail320.length = 320 := by simp [tail320, hvnTail16, hchLen, hinLen]
  have htail3 : ∀ p : BitVec 64,
      ptsTo p .full tail320 =
      (ptsTo p .full vnTail16 ∗ ptsTo (p + 16#64) .full chBs ∗ ptsTo (p + 96#64) .full inBs) := fun p => by
    dsimp only [tail320]
    rw [ptsTo_append (by simp [hvnTail16, hchLen, hinLen]), ptsTo_append (by simp [hvnTail16, hchLen]),
      List.length_append, hvnTail16, hchLen, sepConj_assoc]
  have hjoin_src := (htail3 (e.ab 0 + 0x7b0#64)).symm
  have hsplit_dst := htail3 (e.ab 0 + 0x20#64)
  simp only [BitVec.add_assoc] at hjoin_src hsplit_dst; ir_sep_rw [hjoin_src]
  ir_step_blk spqrTopRecv_ir_19
  ir_sep_apply (uninit_split (e.ab 0) 0x20 0x770 (by decide)); usplit 0x20, 0x140, 0x630; ir_steps
  pcall 8, (abiCallSpec 3 1 (memcpyUninitSpec .full tail320)), ⟨_, _, rfl⟩,
    ⟨by rw [htail320]; rfl, e.ab0_off_bnd 0x20 320, e.ab0_off_bnd 0x7b0 320⟩
  ir_pure_left _; ir_sep_rw [hsplit_dst]
  ir_sep_apply (hchRepack (e.ab 0 + 0x30#64) (e.ab0_off_bnd 0x30 0x50))
  ir_sep_apply (hinRepack (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0))
  ir_open_inv (optPqInner_unpack_word0 m.Block (e.ab 0 + 0x80#64) (some (.v1 w.st.into_pb))
    (e.ab0_off_bnd 0x80 0xe0)) as [innerW0, inTail216, H_in2, _, hinnerW, hinRepack2]
  ir_sep_apply (uninit_split (e.ab 0) 0x8 0x18 (by decide)); usplit 0x8, 0x10, 0x8; ir_steps
  have hin_ne3 : (innerW0 + 3#64 == 0#64) = false := by
    cases h0 : (innerW0 + 3#64 == 0#64)
    · rfl
    · exfalso; have h := hinnerW.mp ((add3_beq_zero_iff innerW0).mp h0); cases h
  have hstVer_1 : (if ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = true then 0#32 else 0#32 + 1#32) = 1#32 := by
    simp [ConditionHolds, AtomSep.addPState_z, hin_ne3]
  have htr8 : ∀ v : BitVec 8, (BitVec.truncate 32 (BitVec.zeroExtend 64 v)).toNat = v.toNat := fun v => by
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 8 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 8 < 2 ^ 32))]
  ir_branch_bv hbr_vn
  all_goals
    simp only [word128OfBytesLE_leBytes128]
    ir_sep_apply (hvnRepack (e.ab 0) (by omega))
    ir_sep_apply (hinRepack2 (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0))
    ir_sep_apply (forget_hdr24 (e.ab 0) 0x790 vnW0 vnW16 vnW8)
    ir_sep_apply (forget_ptsTo htail320 (p := e.ab 0 + 0x7b0#64))
    ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) vnW16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) vnW8)
    umerge 0x790, 0x20, 0x140; umerge 0x790, 0x160, 0x260
    umerge 0xb50, 0x10, 0x8; umerge 0xb50, 0x18, 0x7b8
    umerge 0x790, 0x3c0, 0x7d0; umerge 0x160, 0x630, 0xb90; rw [hstVer_1]
  · have hvn_none : w.vn? = none := hvnW0_none.mp ((add1_beq_zero_iff vnW0).mp hbr_vn)
    obtain ⟨sckaMsg, hv1, hdes, hfp, hpa_m, hsa_m, hvc⟩ :=
      v1_case_extract hmp hdec hphys_raw hslots_raw hpa1 hsa1 (hcase := hcase)
        (fun _ hvn_s _ _ _ => by rw [hvn_none] at hvn_s; cases hvn_s)
    rw [hv1]; ir_enter; ir_branch_bv hbr_cs
    · ir_enter; ir_branch_bv hbr_ne
      · exfalso; exact absurd hbr_ne (by decide)
      · ir_enter; ir_branch_bv hbr_in
        · exfalso; exact absurd hin_ne3 (by rw [hbr_in]; decide)
        · dsimp only [OptPqRatchetInnerPBOwn]
          exact IRReaches.conseq (by sep_cancel; exact Entails.rfl)
            (panic_b34 e hw.hbok.1 hdes hfp hrem_lt hrem_ne hpa_m hsa_m hvc)
    · exfalso; exact absurd hbr_cs (by decide)
  · have hvn_some : w.vn? = some (vnOf w.dir w.authKey) :=
      hw.htop.hvn.elim
        (fun h0 => absurd ((add1_beq_zero_iff vnW0).mpr (hvnW0_none.mpr h0)) (by rw [hbr_vn]; decide)) id
    let vn := vnOf w.dir w.authKey; rw [hvn_some]
    ir_sep_apply (optVnSome_unpack_fields m.Block (e.ab 0) vnW0 vn)
    ir_exists cap; ir_exists buf; ir_exists pad; ir_pure_left hvn_p
    ir_sep_rw [ptsToU32_split_b0 (e.ab 0 + 40#64) vn.minVersion]; ir_enter; ir_steps
    have hge1 : 1 ≤ mp.version.toNat := by
      cases hcase with
      | greater hgt =>
        change 1#8 < mp.version at hgt; rw [BitVec.lt_def] at hgt
        simp only [BitVec.toNat_ofNat] at hgt; omega
      | v1States _ hv1 | v1Chain _ _ _ _ hv1 => rw [hv1]; decide
    ir_branch_bv hbr_min
    · exfalso
      rw [show vn.minVersion.truncate 8 = 1#8 from rfl] at hbr_min
      simp only [decide_eq_true_eq, htr8, BitVec.toNat_ofNat] at hbr_min; omega
    · ir_sep_rw [← ptsToU32_split_b0 (e.ab 0 + 40#64) vn.minVersion]
      ir_sep_apply (optVnSome_repack_fields m.Block (e.ab 0) vnW0 vn cap buf pad hvn_p)
      ir_enter; ir_branch_bv hbr_in
      · exfalso; exact absurd hin_ne3 (by rw [hbr_in]; decide)
      · dsimp only [OptPqRatchetInnerPBOwn]
        by_cases hgt_case : ∃ h1 h2 h3 h4, hcase = .greater h1 h2 h3 h4
        · rcases hgt_case with ⟨hgt, _, hcf, hpan, _⟩
          have hgt1 : 1 < mp.version.toNat := by
            change 1#8 < mp.version at hgt; rw [BitVec.lt_def] at hgt
            simp only [BitVec.toNat_ofNat] at hgt; omega
          have hne1 : mp.version ≠ 1#8 := fun h => by rw [h] at hgt1; exact absurd hgt1 (by decide)
          simp only [hne1, ↓reduceIte, topPb, hcf] at hphys hslots
          have hcs : decide ((1#32).toNat ≤ (BitVec.truncate 32 (BitVec.zeroExtend 64 mp.version)).toNat) = true := by
            rw [htr8, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat]; omega
          have hls : decide ((BitVec.truncate 32 (BitVec.zeroExtend 64 mp.version)).toNat ≤ (1#32).toNat) = false := by
            rw [htr8, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega
          ir_enter; ir_branch_bv hbr22
          · exfalso; rw [hcs, hls] at hbr22; exact absurd hbr22 (by decide)
          · ir_enter; ir_branch_bv hbr23
            · exfalso; rw [hcs, hls] at hbr23; exact absurd hbr23 (by decide)
            · change d.decodePhys e.stateBs + (greaterChainCost d.chainFromPbPhys d.chainNewPhys w.ch? w.vn? +
                  e.rkPanicPhys w.chE 0#64 mp.index) ≤ pa at hphys
              change d.decodeSlots e.stateBs + (greaterChainCost d.chainFromPbSlots d.chainNewSlots w.ch? w.vn? +
                  e.rkPanicSlots w.chE 0#64 mp.index) ≤ sa at hslots
              exact IRReaches.conseq (by sep_cancel; exact Entails.rfl)
                (panic_greater_b24 e hw hvn_some hcf hpan (by omega) (by omega))
        · obtain ⟨sckaMsg, hv1, hdes, hfp, hpa_m, hsa_m, hvc⟩ :=
            v1_case_extract hmp hdec hphys_raw hslots_raw hpa1 hsa1 (hcase := hcase)
              (fun h1 h2 h3 h4 heq => hgt_case ⟨h1, h2, h3, h4, heq⟩)
          rw [hv1]; ir_enter; ir_branch_bv hbr22
          · rw [← hvn_some]
            exact IRReaches.conseq (by sep_cancel; exact Entails.rfl)
              (panic_b34 e hw.hbok.1 hdes hfp hrem_lt hrem_ne hpa_m hsa_m hvc)
          · exfalso; exact absurd hbr22 (by decide)

end PanicPaths

/-! ## 5. Top-Level `spqrRecvSym` Panic Assembly -/

/-- Verifies `spqrRecvSym` (`spqr::recv`) on reachable panics given `SpqrTopApiDeps` and callee panic contracts. -/
theorem spqr_recv_panic_of_deps_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (statesPanicPhys statesPanicSlots :
      States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (rkPanicPhys rkPanicSlots : Chain → Epoch → BitVec 32 → Nat)
    (statesPanicSN rkPanicSN : Nat) (abortPre : SepProp)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat)
    (hpl : SpqrTopApiPlacement pl) (hcode : ctx ⊢ SpqrTopApiCodeCtx pl)
    (hstates_panic : ∀ outPtr selfPtr msgPtr dqM st msg pa sa,
      BOk st → (st.recv K msg).isPanic = true →
      AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
        (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqM st msg abortPre
          pa sa (statesPanicPhys st msg) (statesPanicSlots st msg) statesPanicSN))
    (hchain_recv_panic : ∀ {ak dir sec sCtr rSet} sretP selfP ch ep idx pa sa,
      ChainOk F ak dir sec sCtr rSet ch → RecvSmallTight ch →
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sretP selfP ch ep idx abortPre
          pa sa (rkPanicPhys ch ep idx) (rkPanicSlots ch ep idx) rkPanicSN))
    (hstack : spqrRecvPanicStackNeed d statesPanicSN rkPanicSN ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvPanicSpec F K m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs abortPre
        physAvail slotsAvail
        (spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
          statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys rkPanicPhys stateBs msgBs)
        (spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
          statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots rkPanicSlots stateBs msgBs)
        stackNeed) := by
  let spSpec := spqrRecvPanicSpec F K m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg
    stateBs msgBs abortPre physAvail slotsAvail
    (spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
      statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys rkPanicPhys stateBs msgBs)
    (spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
      statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots rkPanicSlots stateBs msgBs)
    (spqrRecvPanicStackNeed d statesPanicSN rkPanicSN)
  refine AbiCallOk.conseq (spec := spSpec) hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  rw [hpl.sym_recv]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
    spqrRecvAtom spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR
    (topApiPanicCallees F K pl m d statesPanicPhys statesPanicSlots rkPanicPhys rkPanicSlots
      statesPanicSN rkPanicSN abortPre) spSpec 2 0 (topApiPanicMcs d statesPanicSN rkPanicSN)
    (Entails.trans hcode (sepConj_elim_left _ _)) spqrTopRecv_decompiled spqrTopRecv_all64
    rfl rfl rfl (topApiPanic_stackNeed_eq d statesPanicSN rkPanicSN) {}
    (topApiPanicCallees_ok F K m d statesPanicPhys statesPanicSlots rkPanicPhys rkPanicSlots
      statesPanicSN rkPanicSN abortPre hpl hstates_panic hchain_recv_panic) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
      (topApiPanicMcs_pos d statesPanicSN rkPanicSN))
  intro ab args hab
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩⟩ <;>
    try (try cases v0) <;> try (try cases v1) <;> try (try cases v2) <;>
    try (dsimp only [abiCallSpecSret, abiCallPreSret, packArgsSret, VDec.Lift.packArgsAux, Option.elim]
         ir_pure_left h; exact h.elim)
  dsimp only [abiCallSpecSret, abiCallPreSret]; rw [VDec.Lift.packArgsSret_2]
  dsimp only [Option.elim, spSpec, spqrRecvPanicSpec]
  ir_pure_left ⟨hx0, hx1, hx8, _, hst_al, hst_bnd, _, _, _, _, _, _, htight, hmsg_lt61, hpan, hphys, hslots⟩
  rw [hx0, hx1, hx8]
  obtain ⟨w, mp, _, _, _, hw, hst_len, hmp, _, _, _, _, _, _, hdec_top, hcase⟩ :=
    topStateTight_recv_panic_cases htight hpan
  let tp := VDec.Lift.abiCallPostSret spSpec [.i64 sretPtr, .i64 stateVecPtr, .i64 msgVecPtr] 0
  let e : TopApiPanicEnv F K m d :=
    { ab, hab, statesPanicPhys, statesPanicSlots, rkPanicPhys, rkPanicSlots, statesPanicSN, rkPanicSN,
      abortPre, retPost := fun rv => tp rv ∗ allocasUninit ab spqrTopRecvIR.allocas 0, tailPost := tp,
      stateVecPtr, msgVecPtr, sretPtr, dqSt, dqMsg, stateBs, msgBs, hmsg_lt61 }
  exact IRReaches.conseq (by dsimp only [e, spqrTopRecvIR, allocasUninit]; sep_frame)
    (preamble_b0_gen e.callees e.ab e.retPost e.tailPost m.Block
      e.stateVecPtr e.msgVecPtr e.sretPtr e.dqMsg e.msgBs e.hmsg_lt61
      (ctx ∗ ptsToUninit sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block stateVecPtr dqSt stateBs ∗ m.Heap physAvail slotsAvail ∗ abortPre)
      (fun herr => by rw [hmp] at herr; cases herr)
      (fun mp' remPtr msgRest hmp' hrem_lt hrem_ne _ => by
        rw [hmp] at hmp'; injection hmp' with hEq; subst hEq
        exact IRReaches.conseq (by sep_cancel; exact Entails.rfl)
          (panic_negotiate_b17 e hw hst_len hst_al hst_bnd hmp hdec_top hcase hrem_lt hrem_ne hphys hslots)))

end LibsignalBinary.Proofs.Cli.LinkSpqrPanics3
