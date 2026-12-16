/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.CHistStepPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
public import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvWire.RcvByPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OwnKeyBranch -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.Basic
import DY.EquationalTheory.KdfExtract
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecStepPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBRatchetPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3GlueSkOkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHProvPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainLeafA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA
import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSepGood
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.TR.PureRecvStepBridge
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepRatchetDHAtPureA
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Whisper Receive `SkippedInstallByteFresh`, `SpkOwnerBob`, and Seed-Exclusion Dischargers

Consolidates:
- `decTailTr` / `decRatchetPreTr` prefix and `SkippedKeyStored` inversion lemmas,
- `SpkOwnerBob`, `a2b_owner_alice_or_bob`, and `a2b_hrkAlias` (ratchet-key alias exclusion),
- `rcv_skippedInstallByteFresh_step₂`, `rcv_currentRead_of_clean_pure`, `rcv_hcross_pure`, and
  `rcv_hshapeEq_pure`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure

open Symbolic.Swarm.CREF.TR
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.CliPureRcv.TRPure
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding SpqrSem StEntry TREntry
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepAtPure
open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureSerializeRole)
open Symbolic.Swarm.TRREF.GrowthRecordPure (pureSpqr)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.DiffieHellman DY.Libsignal DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem
open CryptoVerification.E2E.Record CryptoVerification.E2E.RecordX
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec encodeRecord
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoProofLib.Refinement (ExternInterpretation)
open LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey (mem_set_or mem_of_mem_eraseIdx)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Proofs.libsignal.SR (messageDecryptSignalW)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec
  receiverChainToChainRec)
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState)

/-! ## Run-Facts Bundle and Branch Predicates -/

/-- Run invariants at `ms = ms₀ ++ pre` used by the receive case dispatch. -/
structure A2bRunFacts (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (acc : List MachineEvent) : Prop where
  role : RoleSnapshots r₀ (runTraceMoves r₀ ms)
  atF : RecvDecStepAt.RecvAtFacts interpretation r₀ S g ms
  abs' : Symbolic.Swarm.CREF.TR.G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g ms
  seedEq : A2bSkStepSeedEq interpretation r₀ S g ms acc

theorem a2b_modelRun_pre {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {m : Move} {acc blk : List MachineEvent}
    (hB : XplBlock interpretation r₀ S who g ms₀ (pre ++ m :: post) acc blk) :
    ModelRun r₀ (ms₀ ++ pre) := by
  have hreach : (runTraceMoves r₀ (ms₀ ++ pre)).Reachable reachability := by
    have h := hB.run.2.2.1.2.2 (ms₀ ++ pre).length
    rwa [← List.append_assoc, List.take_left] at h
  have h := hB.run
  rw [← List.append_assoc] at h
  exact modelRun_prefix_of_reachable h hreach

/-- Three-way evaluation branch disjunction for `pureEvalRecvWireWithCoinsW`. -/
@[expose] def A2bBranches (g_rw : RecvWireGhost) (m : SignalMessage)
    (mid : List MachineEvent) (coins : BitVec 256) : Prop :=
  (∃ (ci : Nat) (rc : ReceiverChain) (ck : ChainKey), mid = [] ∧ coins = 0#256 ∧
    g_rw.sess.state.receiverChains[ci]? = some rc ∧
    rc.senderRatchetKey = m.senderRatchetKey ∧
    rc.chainKey = some ck ∧ m.counter < ck.index) ∨
  (∃ (ci : Nat) (rc : ReceiverChain) (ck : ChainKey), mid = [] ∧ coins = 0#256 ∧
    g_rw.sess.state.receiverChains[ci]? = some rc ∧
    rc.senderRatchetKey = m.senderRatchetKey ∧
    rc.chainKey = some ck ∧ ck.index ≤ m.counter) ∨
  (∃ rngBytes : HwBytes, mid = [.rng rngBytes] ∧ rngBytes.length = 32 ∧
    coins = purePinCoins (some rngBytes) ∧
    (∀ rc ∈ g_rw.sess.state.receiverChains, rc.senderRatchetKey ≠ m.senderRatchetKey))

/-! ## DH-Ratchet Tie Core -/

private theorem a2b_spqr'_gam {interpretation : ExternInterpretation}
    (hceh : ExternCryptoLawsHold interpretation) {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (hS : S = compSemOf interpretation r₀)
    {g : Ghost} {ms : List Move} {body : HwBytes}
    {sess : Session (List (BitVec 8))} {st : TRState} {t : DY.Bytes} {msg : TRSignalMsg}
    {m : SignalMessage} {spqr' key : DY.Bytes} {spqrMsgIdx : UInt32}
    {newPqrState : HwBytes} {pqrKey : HKDF.Salt}
    (hpq : sess.state.pqRatchetState = gamma interpretation S g st.spqr)
    (hrep : t ∈ recvRepresentations interpretation r₀ S g ms body)
    (hparse : parseTrSignalMsg t = some msg)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hrecv_spqr : (spqrModelOf interpretation).recv
      sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey)) :
    gamma interpretation S g spqr' = newPqrState := by
  let g_rw : RecvWireGhost :=
    { who := 0, aPtr := 0, meBytes := [], stateBytes := [], sess := sess,
      wirePtr := 0, wireBytes := wireWhisperTag :: body, cur := 0, rest := [], tlsInit := none }
  have hspqr'_eq : spqr' =
      ({ st := st.spqr, msg := msg.pqRatchet } : DY.Spqr.RecvState.SubF DY.Bytes).pack :=
    DY.Spqr.spqrRecv_state _ _ _ _ hspqr
  rw [hspqr'_eq]
  exact (spqrRecv_step_gamma_state_and_key interpretation hceh r₀ S hS g ms body st g_rw
    t msg m newPqrState pqrKey hpq hrep hparse htry hrecv_spqr).1

private theorem a2b_recordBytes_set_rc {recBytes newState : HwBytes}
    {sess s' : Session (List (BitVec 8))} {ci : Nat} {rc_new : ReceiverChain}
    (hr_enc : newState = CryptoVerification.E2E.Record.encodeRecord ⟨some s'⟩)
    (hlt : newState.length < 2 ^ 64)
    (hcanon : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q recBytes sess)
    (hs_eq : s'.state.receiverChains = sess.state.receiverChains.set ci rc_new)
    (halice : s'.aliceBaseKey = sess.aliceBaseKey)
    (hpend : sessionToRecordRecPending s' = sessionToRecordRec s')
    (hnew_rc : ∀ mk ∈ rc_new.messageKeys, mk.seed.length < 2 ^ 63) :
    newState = recordBytes (sessionToRecordRec s') := by
  have h := a2b_recordBytes_of_encodeRecord_lt hr_enc hlt hcanon halice fun rc' hrc' mk hmk => by
    rw [hs_eq] at hrc'
    rcases mem_set_or _ _ _ rc' hrc' with rfl | hrc_old
    · exact hnew_rc mk hmk
    · have h32 := (hcanon.2.2.2.2.1 rc' hrc_old).2 mk hmk; omega
  rwa [hpend] at h

/-- Shared DH-ratchet decrypt tie core; `hnew_fn` allows callers either to supply `hnew` directly
or derive it from the post-step seed length bound without duplicating the ratchet unpack. -/
theorem a2b_tieB_ratchet_tail_of_steps {Z : PureTRSlots}
    (interpretation : ExternInterpretation) (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (hwf : ProtocolSetupWF r₀)
    (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    (g : Ghost) (ms : List Move) (sent : List HwBytes)
    (p : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool)
    (rec body rngBytes newState : HwBytes) (sess sess' : Session (List (BitVec 8)))
    (m : SignalMessage) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (c' : RecvChain)
    (seed spqr' key pqSalt ptTerm : DY.Bytes)
    (ck ck_adv ck_next : ChainKey) (r1 r_adv r2 : RatchetState) (st' : SessionState HwBytes)
    (hRng : g.σ (runTraceMoves r₀ ms).length 32 = rngBytes)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st)
    (hmsg : (runTraceMoves r₀ ms).getMessageSentAt msgIdx = some t)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hlow : x25519LowOrder msg.ratchetKey = false)
    (hcons : consumeMessageKey (trDhRatchetState st msg.ratchetKey
      (runTraceMoves r₀ ms).length).2 msg.counter = some (seed, c'))
    (hspqr : Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey
      (runTraceMoves r₀ ms).length).1.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((((runTraceMoves r₀ ms).append ({ length := 32 } : Random.ExecEntryT)).append
      (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1.peerIk
      (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
      (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability) (hrun : ModelRun r₀ ms)
    (hcompat : GhostAndSemMatchSetup interpretation r₀ S g)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true)
    (hrep : t ∈ recvRepresentations interpretation r₀ S g ms body)
    (hrr : PureTRRecordStateInv interpretation r₀ S Z g ms
      (fun q => if q = p then some rec else none))
    (hns : TRNsBound r₀ ms sent) (hrole : RoleSnapshots r₀ (runTraceMoves r₀ ms))
    (hat : RecvDecStepAt.RecvAtFacts interpretation r₀ S g ms)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec sess)
    (hrng_len : rngBytes.length = 32)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hFind : (ratchetStateOf sess.state).findReceiverChainKey m.senderRatchetKey = .ok none)
    (hDh : Mut.exec (RatchetState.dhRatchetStep (cryptoOf' interpretation) m.senderRatchetKey
      (purePinCoins (some rngBytes))) (ratchetStateOf sess.state) = (.ok ck, r1))
    (hNotLt : ¬ m.counter < ck.index)
    (hJump : (m.counter - ck.index).toNat ≤ CryptoGames.LibsignalSession.maxForwardJumps)
    (hAdv : Mut.exec (RatchetState.advanceChain (cryptoOf' interpretation).F
      m.senderRatchetKey m.counter (m.counter - ck.index).toNat ck) r1 =
      (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey (cryptoOf' interpretation).F = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey m.senderRatchetKey ck_next) r_adv =
      (.ok (), r2))
    (hrecv_spqr : (spqrModelOf interpretation).recv
      sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hSt' : st' = { sess.state with
      rootKey := r2.rootKey, previousCounter := r2.previousCounter,
      senderChain := r2.senderChain, receiverChains := r2.receiverChains,
      pqRatchetState := newPqrState, pendingPreKey := false })
    (hsess'_st : sess'.state = st')
    (hnew_fn : (∀ rc' ∈ sess'.state.receiverChains,
      ∀ mk ∈ rc'.messageKeys, mk.seed.length < 2 ^ 63) →
      newState = recordBytes (sessionToRecordRecPending sess'))
    (hcanon' : newState.length < 2 ^ 32 - 2 ^ 20 → (pureTrSlots r₀).canon p newState) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g
        (ms ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = p then some newState else none) ∧
      TRNsBound r₀ (ms ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) sent := by
  obtain ⟨hp_mem, hrel_sess, hsk_pre_sess, hks₀, hnd_sess, _, hpq_sess⟩ :=
    a2b_unpack_pre_state hrr (by simp) hrole hst hcur hcanon_q
  have hspqr'_gam := a2b_spqr'_gam hceh hS hpq_sess hrep hparse htry hspqr hrecv_spqr
  obtain ⟨_, _, _, hfld⟩ := hrep.2.2.2 msg hparse
  obtain ⟨_, hrk_m, _, hctr_m, _⟩ := hfld m htry
  have hTheir' : m.senderRatchetKey.bytes.toList = gamma interpretation S g msg.ratchetKey :=
    hrk_m.symm
  have hPkLen : (gamma interpretation S g msg.ratchetKey).length = 32 :=
    hTheir' ▸ m.senderRatchetKey.bytes.2
  have hTheir : m.senderRatchetKey = ⟨vec32 (gamma interpretation S g msg.ratchetKey)⟩ :=
    (publicKey_eq_vec32_of_toList_eq hTheir').1
  have hctr_eq : UInt32.ofBitVec m.counter = msg.counter := UInt32.ext hctr_m.symm
  have hst_rci := trStateRkCkIk_of_getLocalState hrun hst
  have hRkLen := hst_rci.rk_len interpretation S g hwf hcompat
  have hCkLens := hst_rci.recv_ck_len interpretation S g hwf hcompat
  obtain ⟨_, mks', seed₀, c₀', hcons₀_bv, _, _, _, _, _, _, hR2Eq', hRel_c, hRcMem, hMks'⟩ :=
    stateRel_and_consumeMessageKey_of_dhRatchetStep_tr interpretation S g hceh
      (hrel := hrel_sess) (hRkLen := hRkLen) (hDhsLen := hks₀.1) (hCkLens := hCkLens)
      (hTheir := hTheir) (hPkLen := hPkLen) (hRng := hRng) (hRngLen := hrng_len)
      (hspqr' := hspqr'_gam) (hFindNone := hFind) (hStep := hDh) (hNotLt := hNotLt)
      (hJump := hJump) (hAdv := hAdv) (hNext := hNext) (hSet := hSet)
  have hcons_eq : some (seed₀, c₀') = some (seed, c') := hcons₀_bv.symm.trans (hctr_eq ▸ hcons)
  injection hcons_eq with hpair_eq; injection hpair_eq with hseed_eq hc'_eq
  cases hseed_eq; cases hc'_eq
  have hs'_rc : sess'.state.receiverChains = r2.receiverChains := by rw [hsess'_st, hSt']
  have hnew : newState = recordBytes (sessionToRecordRecPending sess') := by
    apply hnew_fn
    intro rc' hrc' mk hmk
    rcases hRcMem rc' (hs'_rc ▸ hrc') with hrc_old | rfl
    · have h32 := (hcanon_q.2.2.2.2.1 rc' hrc_old).2 mk hmk; omega
    · obtain ⟨_, _, _, _, _, _, hlen32⟩ := hMks' mk hmk; omega
  have hrel' : StateRel interpretation S g
      { (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms).length).1 with
        recv := setRecvChain (trDhRatchetState st msg.ratchetKey
          (runTraceMoves r₀ ms).length).1.recv c', spqr := spqr' }
      (sessionToRecordRecPending sess') :=
    (stateRel_sessionToRecordRecPending_iff interpretation S g _ sess').mpr (by
      dsimp only [StateRel, sessionToRecordRec, sessionToSessionRec] at hRel_c ⊢
      rwa [hsess'_st, hSt'])
  have hR1Rc : r1.receiverChains = RatchetState.evictReceiverChains
      (sess.state.receiverChains ++ [⟨m.senderRatchetKey, some ck, []⟩]) :=
    (dhRatchetStep_ok_eq_gamma_trDhRatchetState interpretation S g hceh
      (hrel := hrel_sess) (hRkLen := hRkLen) (hDhsLen := hks₀.1) (hCkLens := hCkLens)
      (hTheir := hTheir) (hPkLen := hPkLen) (hRng := hRng) (hRngLen := hrng_len)
      (hStep := hDh)).2.2.2.2.2.2.2.2.2.1
  have htr := a2b_runTrace_decrypt_ratchet (wrapped := wrapped)
    hst hmsg hparse hver hfind hlow hcons hspqr hpqSalt hmac_eq hdec
  have hsk' := a2b_skippedOk_ratchet_decTail hreach
    (hat.fresh p stateIdx st hp_mem hst hcur).1 htr hrel_sess hnd_sess.1 hsk_pre_sess
    hTheir' hR1Rc (congrArg RatchetState.receiverChains hR2Eq') (fun k hk => by
      obtain ⟨j, hj, hk1, hk2, hk3, hk4, hk5⟩ := hMks' k hk
      have hj' : j < msg.counter.toNat := by
        change j < (UInt32.ofBitVec m.counter).toNat - 0 at hj
        rw [Nat.sub_zero, hctr_eq] at hj; exact hj
      exact ⟨j, hj', hk1.trans (BitVec.zero_add _), hk2.trans (UInt32.zero_add _),
        hctr_eq ▸ hk3, hk4, hk5⟩) hs'_rc
  have hnd' := nodup_and_lt_of_dhRatchetStep_tr hFind hDh hNotLt hAdv hNext hSet hs'_rc hnd_sess
  exact ⟨a2b_trRecordStateInv_decRatchet_single hp_mem htr hnew hrel' hsk' hcanon' hks₀
      (hRng.symm ▸ hrng_len) hnd',
    a2b_trNsBound_decRatchet hns htr⟩

/-! ## Cached Skipped-Key Tie Core -/

/-- Shared cached-skipped-key decrypt tie core given unpacked model-step and binary-step hypotheses. -/
theorem a2b_tieB_skip_tail_of_steps
    (interpretation : ExternInterpretation) (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    (g : Ghost) (ms : List Move) (records : Participant → Option HwBytes) (sent : List HwBytes)
    (hrsi : PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g ms records)
    (hns : TRNsBound r₀ ms sent) (hrole : RoleSnapshots r₀ (runTraceMoves r₀ ms))
    (hat : RecvDecStepAt.RecvAtFacts interpretation r₀ S g ms)
    (p : Participant) (stateIdx msgIdx skIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) (wrapped : Bool)
    (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (seed : DY.Bytes)
    (rIdx srcIdx : Nat) (spqr' key pqSalt ptTerm : DY.Bytes)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true)
    (hmsg : (runTraceMoves r₀ ms).getMessageSentAt msgIdx = some t)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hsk : ((runTraceMoves r₀ ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p)
        msg.ratchetKey msg.counter seed rIdx srcIdx⟩)
    (hunused : skippedKeyUsedB (runTraceMoves r₀ ms) skIdx = false)
    (hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : (((runTraceMoves r₀ ms).append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx :
      Option Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac =
      computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
      (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm)
    (hfind : (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true)
    (recBytes body newState : HwBytes) (sess sess' : Session (List (BitVec 8)))
    (rec_new : RecordRec) (m : SignalMessage) (r2 : RatchetState)
    (mkGen : MessageKeyGenerator) (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (st' : SessionState HwBytes)
    (hrec : records p = some recBytes)
    (hrep : t ∈ recvRepresentations interpretation r₀ S g ms body)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q recBytes sess)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hTake : Mut.exec (RatchetState.takeSkippedKey m.senderRatchetKey m.counter)
      ⟨sess.state.rootKey, sess.state.senderChain, sess.state.receiverChains,
        sess.state.previousCounter, CryptoGames.LibsignalSession.maxForwardJumps⟩ =
      (.ok (some mkGen), r2))
    (hrecv_spqr : (spqrModelOf interpretation).recv
      sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hSt' : st' = { sess.state with
      rootKey := r2.rootKey, previousCounter := r2.previousCounter,
      senderChain := r2.senderChain, receiverChains := r2.receiverChains,
      pqRatchetState := newPqrState, pendingPreKey := false })
    (hsess'_st : sess'.state = st') (hnew : newState = recordBytes rec_new)
    (hrel_tr : StateRel interpretation S g { st with spqr := spqr' } (sessionToRecordRec sess') →
      StateRel interpretation S g { st with spqr := spqr' } rec_new)
    (hrc_eq : rec_new.current.receiverChains =
      (sessionToRecordRec sess').current.receiverChains)
    (hcanon' : newState.length < 2 ^ 32 - 2 ^ 20 → (pureTrSlots r₀).canon p newState) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g
        (ms ++ [.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = p then some newState else none) ∧
      TRNsBound r₀
        (ms ++ [.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped]) sent := by
  obtain ⟨hp_mem, hrel_sess, hsk_pre_sess, hks₀, hnd_sess, hnodup_rc, hpq_sess⟩ :=
    a2b_unpack_pre_state hrsi hrec hrole hst hcur hcanon_q
  have hMksNodup : ∀ ch ∈ sess.state.receiverChains,
      (ch.messageKeys.map MessageKeyGenerator.counter).Nodup := fun ch hch => by
    simpa only [sessionToRecordRec, sessionToSessionRec, receiverChainToChainRec,
      List.map_map, Function.comp_def] using hnd_sess.2.1 _ (List.mem_map_of_mem hch)
  have hspqr'_gam := a2b_spqr'_gam hceh hS hpq_sess hrep hparse htry hspqr hrecv_spqr
  let s' : Session (List (BitVec 8)) :=
    { sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }
  have hrel' : StateRel interpretation S g { st with spqr := spqr' } rec_new :=
    hrel_tr (by
      have hrel'_s' := (stateRel_of_takeSkippedKey_tr_g1 interpretation S g hrel_sess hTake
        hspqr'_gam).2
      dsimp only [StateRel, sessionToRecordRec, sessionToSessionRec] at hrel'_s' ⊢
      rwa [hsess'_st, hSt'])
  have hnd'_s' : RecordChainsWF3 (sessionToRecordRec s') := by
    have := nodup_and_lt_of_takeSkippedKey_tr_g1 (newPqrState := newPqrState) hTake hnd_sess
    dsimp only [s']; rwa [← hSt'] at this
  have hrc_pend : rec_new.current.receiverChains =
      (sessionToRecordRec s').current.receiverChains := by
    rw [hrc_eq]; dsimp only [sessionToRecordRec, sessionToSessionRec, s']; rw [hsess'_st]
  have hnd' : RecordChainsWF3 rec_new :=
    ⟨hrc_pend ▸ hnd'_s'.1, hrc_pend ▸ hnd'_s'.2.1, hrc_pend ▸ hnd'_s'.2.2⟩
  obtain ⟨_, _, _, hfld⟩ := hrep.2.2.2 msg hparse
  obtain ⟨_, hrk_m, _, hctr_m, _⟩ := hfld m htry
  have hctr_eq : UInt32.ofBitVec m.counter = msg.counter := UInt32.ext hctr_m.symm
  have hRIdxFun := (hat.fresh p stateIdx st hp_mem hst hcur).2.1
  have htr := a2b_runTrace_decryptSkipped (msgIdx := msgIdx) (wrapped := wrapped)
    hst hmsg hparse hver hsk hunused hspqr hpqSalt hmac_eq hdec hfind
  refine ⟨a2b_trRecordStateInv_decSkipped_single hp_mem htr hnew hrel' (fun c_k hc_k k hk => by
    rw [hrc_pend] at hc_k
    obtain ⟨c_old, hc_old, hsrk_eq, hk_old, hNeOrSrk⟩ :=
      takeSkippedKey_remaining_counter_ne_or_srk_ne hTake
        (by dsimp only [s']; rw [hSt']) hnodup_rc hMksNodup hc_k hk
    obtain ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k,
      hlog_k, hsu_k, hru_k, hgam_k, hpk_k, hfind_k⟩ := hsk_pre_sess c_old hc_old k hk_old
    have hne_triple : ¬ (seed = seed_k ∧ msg.counter = UInt32.ofBitVec k.1 ∧ rIdx = rIdx_k) := by
      rintro ⟨rfl, hctr_k, rfl⟩
      rcases hNeOrSrk with hCntNe | hSrkNe
      · exact hCntNe (hctr_k.symm.trans hctr_eq.symm)
      · have hpk_eq := hRIdxFun _ _ _ _ _ _ _ _ _ _ _
          (by rwa [DY.Trace.EventLoggedAt_eq_1]) hlog_k
        apply hSrkNe; rw [hpk_k, ← hpk_eq, hrk_m]; rfl
    rw [htr]
    exact ⟨pk_k, rIdx_k, srcIdx_k, skIdx_k, seed_k,
      a2b_hsk'_decSkipped hsk hlog_k hsu_k hru_k hgam_k (hsrk_eq.symm.trans hpk_k)
        hfind_k hne_triple⟩) hcanon' hks₀ hnd',
    a2b_trNsBound_decSkipped hns hst htr⟩

/-! ## Unified Block-Level Dispatchers -/

private theorem rcvAccBlk_nil_no_rng (body : HwBytes) (r : StateAndMessage) :
    ∀ e ∈ rcvAccBlk body [] r, eventKind e ≠ .rng := by
  intro e he
  rcases he with _ | ⟨_, _ | ⟨_, he⟩⟩ <;> first | (intro h; cases h) | cases he

private theorem a2b_pureCRecRel_exists {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {p : Participant} {rec : HwBytes}
    (hrel : PureCRecRel interpretation r₀ S g ms p rec) :
    ∃ Z, PureTRRecordStateInv interpretation r₀ S Z g ms
      (fun q => if q = p then some rec else none) :=
  hrel.elim (fun h => ⟨_, h⟩) fun ⟨hp, hpend⟩ =>
    ⟨_, trRecordStateInv_pend_of_aliceInitPending hp hpend⟩

/-- Preserves `PureTRRecordStateInv` and `TRNsBound` across `Move.decrypt` in an accepting block. -/
theorem a2b_tie_decrypt (interpretation : ExternInterpretation)
    (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (hwf : ProtocolSetupWF r₀)
    (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    {who : List Participant}
    (g : Ghost) (ms₀ pre post : List Move) (acc mid : List MachineEvent) (sent : List HwBytes)
    (p : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool)
    (rec body : HwBytes) (r : StateAndMessage)
    (hB : XplBlock interpretation r₀ S who g ms₀
      (pre ++ .decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc
      (rcvAccBlk body mid r))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hcurR : RcvCurrentRead interpretation r₀ S g (ms₀ ++ pre) body
      (.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped))
    (hrel : PureCRecRel interpretation r₀ S g (ms₀ ++ pre) p rec)
    (hns : TRNsBound r₀ (ms₀ ++ pre) sent)
    (hF : A2bRunFacts interpretation r₀ S g (ms₀ ++ pre) acc)
    (g_rw : RecvWireGhost) (coins : BitVec 256) (m : SignalMessage)
    (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hstate_lt : r.state.length < 2 ^ 64)
    (hcanon' : r.state.length < 2 ^ 32 - 2 ^ 20 → (pureTrSlots r₀).canon p r.state)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec g_rw.sess)
    (heval : TR.PureRecvEval.pureEvalRecvWireWithCoinsW (cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation) (spqrModelOf interpretation) g_rw coins =
        some (r.state, r.message))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrecv_spqr : (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hbr : A2bBranches g_rw m mid coins) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g
        (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = p then some r.state else none) ∧
      TRNsBound r₀
        (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) sent := by
  have hacc : ∃ e ∈ rcvAccBlk body mid r, eventKind e = .accept :=
    ⟨.accept r.message, by simp [rcvAccBlk], rfl⟩
  have ⟨Z, hrr⟩ := a2b_pureCRecRel_exists hrel
  have hmatch := a2b_block_vis hB hpre hpost
  have hrun := a2b_modelRun_pre hB
  rcases hbr with ⟨ci, rc, ck, rfl, rfl, hrc, hrc_key, hck, hidx⟩ |
      ⟨ci, rc, ck, rfl, rfl, hrc, hrc_key, hck, hidx⟩ |
      ⟨rngBytes, rfl, hrng_len, rfl, hrc_none⟩
  · exact (a2b_not_decrypt_of_binSkip_gen interpretation r₀ S g ms₀ pre post acc _ p stateIdx
      msgIdx pqIdx spqrMsgIdx wrapped rec body hB hpre hpost
      (rcvAccBlk_nil_no_rng body r) hacc hcurR hrr hF.role g_rw m ci rc ck hcanon_q htry
      hrc hrc_key hck hidx).elim
  · obtain ⟨st, t, msg, c, c', seed, spqr', key, pqSalt, ptTerm, hst, hmsg, hparse, hver,
        _, hfind, _, hcons, hspqr, hpqSalt, hmac_eq, hdec, _⟩ :=
      noRatchet_of_matched hmatch (rcvAccBlk_nil_no_rng body r) hacc
    have hrep := hcurR.2 t hmsg
    obtain ⟨hp_mem, hrel_sess, hsk_pre_sess, hks₀, hnd_sess, hnodup_rc, hpq_sess⟩ :=
      a2b_unpack_pre_state hrr (by simp) hF.role hst hcurR.1 hcanon_q
    obtain ⟨_, _, _, ck_next, _, r2, _, st',
        _, _, _, hFind, hNotLt, hJump, hAdv, hNext, hSet, _, _, _, hSt', hr_enc⟩ :=
      evalRecvWireWithCoinsW_noRatchet_inv interpretation body r g_rw m ci rc ck
        newPqrState pqrKey hwire htry hrc hrc_key hck hidx hnodup_rc hrecv_spqr heval
    let s' : Session (List (BitVec 8)) :=
      { g_rw.sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }
    have hspqr'_gam := a2b_spqr'_gam hceh hS hpq_sess hrep hparse htry hspqr hrecv_spqr
    have hst_avail := Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r₀ (ms₀ ++ pre)
      (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
    have hCkLens := (trStateRkCkIk_of_getLocalState hrun hst).recv_ck_len
      interpretation S g hwf hB.pre.1
    obtain ⟨ci₀, ch, c₀, mks', seed₀, c₀', hch0, hc0, _, hsrk0, htheir, _, _,
        hcons₀_bv, _, _, _, _, hR2Eq, hRel_c, hMks'⟩ :=
      stateRel_and_consumeMessageKey_of_existing_tr interpretation S g hrel_sess
        (nodup_ratchetKey_of_stateRel_tr hrel_sess hnd_sess.1) hCkLens hspqr'_gam
        hFind hNotLt hJump hAdv hNext hSet
    have hc₀_mem := List.mem_of_getElem? hc0
    have hch_mem := List.mem_of_getElem? hch0
    obtain ⟨_, hrk_m, _, hctr_m, _⟩ := (hrep.2.2.2 msg hparse).2.2.2 m htry
    have hγ_c₀_rk : gamma interpretation S g c₀.ratchetKey = m.senderRatchetKey.bytes.toList := by
      rw [htheir]; simp [vec32, hF.atF.lens st hst_avail c₀ hc₀_mem]
    have hfind' := hfind; unfold findRecvChain at hfind'
    have hc_mem := List.mem_of_find?_eq_some hfind'
    have hc_rk : c.ratchetKey = msg.ratchetKey := by simpa using List.find?_some hfind'
    cases a2b_recvChain_eq_of_gamma hrel_sess hnd_sess.1 hc₀_mem hc_mem
      (by rw [hγ_c₀_rk, hc_rk, hrk_m])
    have hctr_eq : UInt32.ofBitVec m.counter = msg.counter := UInt32.ext hctr_m.symm
    have hcons_eq : some (seed₀, c₀') = some (seed, c') := hcons₀_bv.symm.trans (hctr_eq ▸ hcons)
    injection hcons_eq with hpair_eq; injection hpair_eq with hseed_eq hc'_eq
    cases hseed_eq; cases hc'_eq
    have hRcs' : s'.state.receiverChains = g_rw.sess.state.receiverChains.set ci₀
        { ch with chainKey := some ck_next, messageKeys := mks' } := by
      dsimp only [s']; rw [hSt', hR2Eq]; rfl
    have hnew := a2b_recordBytes_set_rc hr_enc hstate_lt hcanon_q hRcs' rfl rfl fun mk hmk =>
      (hMks' mk hmk).elim
        (fun h => by have h32 := (hcanon_q.2.2.2.2.1 ch hch_mem).2 mk h; omega)
        (fun ⟨_, _, _, _, _, _, h32⟩ => by omega)
    have hrel' : StateRel interpretation S g
        { st with recv := setRecvChain st.recv c', spqr := spqr' } (sessionToRecordRec s') :=
      stateRel_of_decrypt_update_tr (by rw [hR2Eq]) (by rw [hR2Eq]) (by rw [hR2Eq])
        (by dsimp [s']; rw [hSt']) hRel_c
    have htr := a2b_runTrace_decrypt_noRatchet (wrapped := wrapped)
      hst hmsg hparse hver hfind hcons hspqr hpqSalt hmac_eq hdec
    have hsk' := a2b_skippedOk_existing_decTail (rec' := sessionToRecordRec s') hrun.2.2.1.1
      (hF.atF.fresh p stateIdx st hp_mem hst hcurR.1).1 hc_mem hc_rk hcons htr hsk_pre_sess
      (fun c_k hc_k k hk => by
        simp only [sessionToRecordRec, sessionToSessionRec, hRcs', List.mem_map] at hc_k
        rcases hc_k with ⟨rc', hrc', rfl⟩
        simp only [receiverChainToChainRec, List.mem_map] at hk
        rcases hk with ⟨mk, hmk, rfl⟩
        rcases mem_set_or _ _ _ rc' hrc' with rfl | hrc_old
        · rcases hMks' mk hmk with hmk_old | ⟨j, hjLt, _, hjU32, hjNe, hjSeed, _⟩
          · left; exact ⟨receiverChainToChainRec ch, List.mem_map_of_mem hch_mem,
              rfl, List.mem_map.mpr ⟨mk, hmk_old, rfl⟩⟩
          · right; refine ⟨?_, j, hctr_eq ▸ hjLt, hjU32, hctr_eq ▸ hjNe, hjSeed⟩
            show ch.senderRatchetKey.serialize = serializedKey (gamma interpretation S g msg.ratchetKey)
            rw [hsrk0, hrk_m]; rfl
        · left; exact ⟨receiverChainToChainRec rc', List.mem_map_of_mem hrc_old,
            rfl, List.mem_map.mpr ⟨mk, hmk, rfl⟩⟩)
    have hnd' := nodup_and_lt_of_existing_tr hFind hNotLt hAdv hNext hSet
      (show s'.state.receiverChains = r2.receiverChains by dsimp [s']; rw [hSt']) hnd_sess
    exact ⟨TR.PureRecvEval.pureTRRecordStateInv_decTail_single hp_mem htr hnew hrel' hsk'
        hcanon' hks₀ hnd',
      a2b_trNsBound_decTail hns hst htr⟩
  · have hrng_mem : MachineEvent.rng rngBytes ∈ rcvAccBlk body [.rng rngBytes] r := by
      simp [rcvAccBlk]
    obtain ⟨hRng, st, t, msg, c', seed, spqr', key, pqSalt, ptTerm, hst, hmsg, hparse, hver,
        hfind, hlow, hcons, hspqr, hpqSalt, hmac_eq, hdec, _⟩ :=
      ratchet_of_matched hmatch hrng_mem hacc
    obtain ⟨_, _, ck, ck_adv, ck_next, r1, r_adv, r2, _, st',
        _, _, _, hFind, hDh, hNotLt, hJump, hAdv, hNext, hSet, _, _, _, hSt', hr_enc⟩ :=
      evalRecvWireWithCoinsW_ratchetDH_inv_at interpretation body rngBytes r g_rw m
        newPqrState pqrKey hwire htry hrc_none hrecv_spqr heval
    have hJump' : (m.counter - ck.index).toNat ≤
        CryptoGames.LibsignalSession.maxForwardJumps := by
      obtain ⟨_, _, _, _, _, _, _, hr1⟩ := dhRatchetStep_ok_inv hDh
      rwa [hr1] at hJump
    let s' : Session (List (BitVec 8)) :=
      { g_rw.sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }
    exact a2b_tieB_ratchet_tail_of_steps interpretation hceh r₀ hwf S hS g (ms₀ ++ pre) sent p
      stateIdx msgIdx pqIdx spqrMsgIdx wrapped rec body rngBytes r.state g_rw.sess s' m
      newPqrState pqrKey st t msg c' seed spqr' key pqSalt ptTerm ck ck_adv ck_next r1 r_adv
      r2 st' hRng hst hmsg hparse hver hfind hlow hcons hspqr hpqSalt hmac_eq hdec
      hrun.2.2.1.1 hrun hB.pre.1 hcurR.1 (hcurR.2 t hmsg) hrr hns hF.role hF.atF hcanon_q
      hrng_len htry hFind hDh hNotLt hJump' hAdv hNext hSet hrecv_spqr hSt' rfl
      (fun hseeds' => a2b_recordBytes_of_encodeRecord_lt hr_enc hstate_lt hcanon_q rfl hseeds')
      hcanon'

/-- Preserves `PureTRRecordStateInv` and `TRNsBound` across `Move.decryptSkipped` in an accepting block. -/
theorem a2b_tie_decryptSkipped (interpretation : ExternInterpretation)
    (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    {who : List Participant}
    (g : Ghost) (ms₀ pre post : List Move) (acc mid : List MachineEvent) (sent : List HwBytes)
    (p : Participant) (stateIdx msgIdx skIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) (wrapped : Bool) (rec body : HwBytes) (r : StateAndMessage)
    (hB : XplBlock interpretation r₀ S who g ms₀
      (pre ++ .decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped :: post) acc
      (rcvAccBlk body mid r))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hnocol : ∀ t, rcvMoveTerm (runTraceMoves r₀ (ms₀ ++ pre))
        (.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped) = some t →
      ¬ RecvCollision interpretation r₀ S g (ms₀ ++ pre) t)
    (hcurR : RcvCurrentRead interpretation r₀ S g (ms₀ ++ pre) body
      (.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped))
    (hrel : PureCRecRel interpretation r₀ S g (ms₀ ++ pre) p rec)
    (hns : TRNsBound r₀ (ms₀ ++ pre) sent)
    (hF : A2bRunFacts interpretation r₀ S g (ms₀ ++ pre) acc)
    (g_rw : RecvWireGhost) (coins : BitVec 256) (m : SignalMessage)
    (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hstate_lt : r.state.length < 2 ^ 64)
    (hcanon' : r.state.length < 2 ^ 32 - 2 ^ 20 → (pureTrSlots r₀).canon p r.state)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec g_rw.sess)
    (heval : TR.PureRecvEval.pureEvalRecvWireWithCoinsW (cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation) (spqrModelOf interpretation) g_rw coins =
        some (r.state, r.message))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrecv_spqr : (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (hbr : A2bBranches g_rw m mid coins) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlots r₀) g
        (ms₀ ++ pre ++ [.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped])
        (fun q => if q = p then some r.state else none) ∧
      TRNsBound r₀
        (ms₀ ++ pre ++ [.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped])
        sent := by
  have hacc : ∃ e ∈ rcvAccBlk body mid r, eventKind e = .accept :=
    ⟨.accept r.message, by simp [rcvAccBlk], rfl⟩
  rcases hbr with ⟨ci, rc, ck, rfl, rfl, hrc, hrc_key, hck, hidx⟩ |
      ⟨ci, rc, ck, rfl, rfl, hrc, hrc_key, hck, hidx⟩ |
      ⟨rngBytes, rfl, _, rfl, _⟩
  · rcases hrel with hrr | ⟨_, hpend⟩
    · obtain ⟨st, t, msg, seed, rIdx, srcIdx, spqr', key, pqSalt, ptTerm, hst, hmsg, hparse,
          hver, hsk, hunused, hspqr, hpqSalt, hmac_eq, hdec, _, hfind⟩ :=
        skippedHit_of_decryptSkipped (a2b_acc_vis_of_match (a2b_block_vis hB hpre hpost) hacc)
      obtain ⟨_, _, _, _, _, hnodup_rc, _⟩ :=
        a2b_unpack_pre_state hrr (by simp) hF.role hst hcurR.1 hcanon_q
      obtain ⟨_, _, r2, mkGen, st', _, _, _, hTake, _, _, hSt', hr_enc⟩ :=
        evalRecvWireWithCoinsW_skipped_inv_g1 interpretation body r g_rw m ci rc ck
          newPqrState pqrKey hwire htry hrc hrc_key hck hidx hnodup_rc hrecv_spqr heval
      let s' : Session (List (BitVec 8)) :=
        { g_rw.sess with state := st', pendingPreKey := none, pendingKyberPreKey := none }
      have hnew : r.state = recordBytes (sessionToRecordRec s') := by
        obtain ⟨ci_t, ch_t, idx_t, _, hch_t, _, _, _, _, _, hr2_t, _⟩ :=
          takeSkippedKey_ok_some_inv hTake
        exact a2b_recordBytes_set_rc hr_enc hstate_lt hcanon_q
          (by dsimp only [s']; rw [hSt', hr2_t]; rfl) rfl rfl fun mk hmk => by
            have h32 := (hcanon_q.2.2.2.2.1 ch_t (List.mem_of_getElem? hch_t)).2 mk
              (mem_of_mem_eraseIdx _ _ mk hmk); omega
      exact a2b_tieB_skip_tail_of_steps interpretation hceh r₀ S hS g (ms₀ ++ pre)
        (fun q => if q = p then some rec else none) sent hrr hns hF.role hF.atF
        p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped st t msg seed rIdx srcIdx spqr' key
        pqSalt ptTerm hst hcurR.1 hmsg hparse hver hsk hunused hspqr hpqSalt hmac_eq hdec
        hfind rec body r.state g_rw.sess s' (sessionToRecordRec s') m r2 mkGen newPqrState
        pqrKey st' (by simp) (hcurR.2 t hmsg) hcanon_q htry hTake hrecv_spqr hSt' rfl hnew
        id rfl hcanon'
    · exact (a2b_not_skipped_branch_of_pending interpretation r₀ S g (ms₀ ++ pre) rec body
        r g_rw m ci rc ck newPqrState pqrKey hpend hwire hcanon_q htry hrc hrc_key hck hidx
        hrecv_spqr heval).elim
  · have ⟨Z, hrr⟩ := a2b_pureCRecRel_exists hrel
    exact (a2b_not_decryptSkipped_of_binStep interpretation r₀ S g ms₀ pre post acc _ p
      stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped rec body hB hpre hpost hacc hnocol
      hcurR Z hrr hF.role hF.atF (skippedSeed_ne_chainSeed (a2b_modelRun_pre hB)) hF.seedEq
      r g_rw m ci rc ck hwire hcanon_q htry hrc hrc_key hck hidx heval newPqrState pqrKey
      hrecv_spqr).elim
  · exact (a2b_not_decryptSkipped_of_rng interpretation r₀ S g ms₀ pre post acc _ p stateIdx
      msgIdx skIdx pqIdx spqrMsgIdx wrapped hB hpre hpost hacc
      ⟨.rng rngBytes, by simp [rcvAccBlk], rfl⟩).elim

/-! ## Quiet Prefix Transfer Helpers -/

theorem a2b_trRecvFreshAll_of_quietExt {r₀ : ProtocolSetup} {ms ms' : List Move}
    (hq : PureXplQuiet.QuietExt (runTraceMoves r₀ ms) (runTraceMoves r₀ ms'))
    (h : TRRecvFreshAll r₀ ms) : TRRecvFreshAll r₀ ms' := by
  intro q stateIdx st hqab hget hcur
  rw [PureXplQuiet.quiet_getLocalState hq] at hget
  rw [PureXplQuiet.quiet_isCurrentSnapshot hq] at hcur
  obtain ⟨hc, hs⟩ := h q stateIdx st hqab hget hcur
  exact ⟨trRecvCountersFresh_of_imp
      (fun _ _ _ _ _ _ hl => (PureXplQuiet.quiet_eventLoggedAt hq _ _).mp hl)
      (fun _ _ _ _ _ _ hl => (PureXplQuiet.quiet_eventLoggedAt hq _ _).mp hl) hc,
    trSkippedRIdxChainRel_of_imp
      (fun _ _ _ _ _ _ hl => (PureXplQuiet.quiet_eventLoggedAt hq _ _).mp hl) hs⟩

theorem a2b_recvAtFacts_of_quietPre {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms₀ pre : List Move}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hhist : TR.CHistStep.CHist interpretation r₀ S g ms₀)
    (hfresh : TRRecvFreshAll r₀ ms₀) :
    RecvDecStepAt.RecvAtFacts interpretation r₀ S g (ms₀ ++ pre) := by
  have hq := a2b_quietPre hpre
  obtain ⟨hlen, hlow, hbf, hh⟩ := PureXplQuiet.quiet_cHist hq hhist
  exact ⟨hlen, hlow, hbf, hh, a2b_trRecvFreshAll_of_quietExt hq hfresh⟩

theorem a2b_roleSnapshots_of_quietPre {r₀ : ProtocolSetup} {ms₀ pre : List Move}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hrole : RoleSnapshots r₀ (runTraceMoves r₀ ms₀)) :
    RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)) := by
  rw [runTrace_append]
  exact roleSnapshots_of_movesFrom_noSessionEffect
    (movesFrom_mono (fun _ _ h => h.2) _ _ hpre) hrole

theorem a2b_runFacts_of_cHistBy {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms₀ pre : List Move} {acc : List MachineEvent}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hch : CHistBy interpretation r₀ S g ms₀) (hfresh : TRRecvFreshAll r₀ ms₀)
    (habs : G1.G1cAttackerBuiltSeedExcl' interpretation r₀ S g (ms₀ ++ pre))
    (hseed : A2bSkStepSeedEq interpretation r₀ S g (ms₀ ++ pre) acc) :
    A2bRunFacts interpretation r₀ S g (ms₀ ++ pre) acc :=
  ⟨a2b_roleSnapshots_of_quietPre hpre hch.2,
   a2b_recvAtFacts_of_quietPre hpre hch.1 hfresh, habs, hseed⟩

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure

namespace Symbolic.Swarm.CREF.TR.G1

open DY DY.Comparse DY.DiffieHellman DY.Libsignal DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles PreKeyMsgHandles)
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE TRStE PQEvE TREvE CEvE TREntry TRStEntry
  TRStateStoredAt at?_append_of_lt at?_append_here getLocalState_tr_fst trStateStoredAt_mono
  run_bind_fst run_bind_snd)
open Symbolic.Proofs.DyWP.CompStepWP (reachability_of_steps)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP

private theorem at?_eq_none_of_le {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) {i : Nat}
    (hi : tr.length ≤ i) : (tr.at? i : Option E) = none := by
  have h : ¬ i < tr.length := by omega
  simp only [Trace.at?, h, ↓reduceDIte]

private theorem at?_append_non_entry {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = none)
    (i : Nat) : ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) :=
  _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.at?_append_non_entry tr e hnone i

/-- The receive chain created by `dhRatchetStep st pk`. -/
@[expose] def freshRecvChain (st : TRState) (pk : DY.Bytes) : RecvChain :=
  { ratchetKey := pk, chainKey := (createChain st.rk pk st.dhs).2, index := 0, rIdx := st.rIdx + 2 }

/-- Lineage witness for a `TREvent.SkippedKeyStored s pk n seed rIdx src` entry on `tr`. -/
@[expose] def SkippedPkLineageAt (tr : ExecTrace) (s : SessionInfo) (pk : DY.Bytes) (n : UInt32)
    (seed : DY.Bytes) (rIdx src : Nat) : Prop :=
  ∃ (p : Participant) (k_post : Nat) (st_post st : TRState) (c c' : RecvChain)
    (cnt : UInt32) (seed_m : DY.Bytes),
    ((PersistentLocalState.getLocalState p k_post : Traceful TRState).run tr).1 = some st_post ∧
    st_post.sessionInfo p = s ∧
    c' ∈ st_post.recv ∧
    c.ratchetKey = pk ∧
    c.rIdx = rIdx ∧
    (consumeMessageKey c n).map Prod.fst = some seed ∧
    n < cnt ∧
    consumeMessageKey c cnt = some (seed_m, c') ∧
    ((PersistentLocalState.getLocalState p src : Traceful TRState).run tr).1 = some st ∧
    st.sessionInfo p = s ∧
    (c ∈ st.recv ∨ c = freshRecvChain st pk ∨ (k_post = src ∧ st = st_post ∧ rIdx = 2 ∧ c.index = 0))

/-- Trace invariant: every `SkippedKeyStored` event on `tr` satisfies `SkippedPkLineageAt`. -/
@[expose] def SkippedPkLineageInv (tr : ExecTrace) : Prop :=
  ∀ (i : Nat) (s : SessionInfo) (pk : DY.Bytes) (n : UInt32) (seed : DY.Bytes) (rIdx src : Nat),
    (tr.at? i : Option TREntry) = some ⟨TREvent.SkippedKeyStored s pk n seed rIdx src⟩ →
    SkippedPkLineageAt tr s pk n seed rIdx src

theorem getLocalState_some_iff_trStateStoredAt {p : Participant} {st : TRState} {idx : Nat}
    {tr : ExecTrace} :
    ((PersistentLocalState.getLocalState p idx : Traceful TRState).run tr).1 = some st ↔
      TRStateStoredAt p st idx tr := by
  rw [getLocalState_tr_fst]; unfold TRStateStoredAt
  rcases h : (tr.at? idx : Option TRStEntry) with _ | ⟨⟨q, st'⟩⟩
  · simp
  · simp only [Option.some.injEq, PersistentGlobalState.State.ExecEntryT.mk.injEq,
      PersistentLocalState.LocalState.mk.injEq]
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq]

private theorem SkippedPkLineageAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {s : SessionInfo} {pk : DY.Bytes} {n : UInt32} {seed : DY.Bytes} {rIdx src : Nat}
    (h : SkippedPkLineageAt tr s pk n seed rIdx src) :
    SkippedPkLineageAt tr' s pk n seed rIdx src := by
  obtain ⟨p, k_post, st_post, st, c, c', cnt, seed_m, hpost, hsp, hc', hrk, hridx,
    hseed, hlt, hcons, hsrc, hss, hdisj⟩ := h
  exact ⟨p, k_post, st_post, st, c, c', cnt, seed_m,
    getLocalState_some_iff_trStateStoredAt.mpr
      (trStateStoredAt_mono hle (getLocalState_some_iff_trStateStoredAt.mp hpost)),
    hsp, hc', hrk, hridx, hseed, hlt, hcons,
    getLocalState_some_iff_trStateStoredAt.mpr
      (trStateStoredAt_mono hle (getLocalState_some_iff_trStateStoredAt.mp hsrc)),
    hss, hdisj⟩

private theorem mem_setRecvChain_of_mem {recv : List RecvChain} {c c' : RecvChain}
    (hc : c ∈ recv) (hrk : c.ratchetKey = c'.ratchetKey) : c' ∈ setRecvChain recv c' := by
  unfold setRecvChain; rw [List.mem_map]; exact ⟨c, hc, by simp [hrk]⟩

private theorem mem_drop_append_singleton_maxReceiverChains (recv : List RecvChain) (c : RecvChain) :
    c ∈ (recv ++ [c]).drop ((recv.length + 1) - maxReceiverChains) := by
  have hle : (recv.length + 1) - maxReceiverChains ≤ recv.length := by
    unfold maxReceiverChains; omega
  rw [List.drop_append_of_le_length hle]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

private theorem consumeMessageKey_ratchetKey_eq {c c' : RecvChain} {cnt : UInt32} {seed_m : DY.Bytes}
    (hcons : consumeMessageKey c cnt = some (seed_m, c')) : c.ratchetKey = c'.ratchetKey := by
  unfold consumeMessageKey at hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  cases hcons; rfl

private theorem consumeMessageKey_skipped_at {c c' : RecvChain} {cnt : UInt32} {seed_m : DY.Bytes}
    (hcons : consumeMessageKey c cnt = some (seed_m, c'))
    {j : Nat} (hj : j < cnt.toNat - c.index.toNat) :
    c.index + UInt32.ofNat j < cnt ∧
      (consumeMessageKey c (c.index + UInt32.ofNat j)).map Prod.fst =
        some (kdfCk (chainKeyAt c.chainKey j)).2 := by
  unfold consumeMessageKey at hcons
  split at hcons; · cases hcons
  next hnot_lt =>
    split at hcons; · cases hcons
    next hnot_jmp =>
      split at hcons; · cases hcons
      next =>
        have hidx_le : c.index.toNat ≤ cnt.toNat := Nat.le_of_not_lt hnot_lt
        have hjmp_le : cnt.toNat - c.index.toNat ≤ maxForwardJumps := Nat.le_of_not_lt hnot_jmp
        have hcnt_lt_size : cnt.toNat < 4294967296 := cnt.toBitVec.isLt
        have hn_toNat : (c.index + UInt32.ofNat j).toNat = c.index.toNat + j := by
          have hj_mod : (UInt32.ofNat j).toNat = j := Nat.mod_eq_of_lt (by omega)
          rw [UInt32.toNat_add, hj_mod, Nat.mod_eq_of_lt (by omega)]
        have hn_lt_cnt : c.index + UInt32.ofNat j < cnt := by
          rw [UInt32.lt_iff_toNat_lt, hn_toNat]; omega
        have hnot_n_lt : ¬ (c.index + UInt32.ofNat j < c.index) := by
          rw [UInt32.lt_iff_toNat_lt, hn_toNat]; omega
        have hsub_eq : (c.index + UInt32.ofNat j).toNat - c.index.toNat = j := by
          rw [hn_toNat]; omega
        have hnot_n_jmp : ¬ (maxForwardJumps < (c.index + UInt32.ofNat j).toNat - c.index.toNat) := by
          rw [hsub_eq]; omega
        have hnot_n_max : c.index + UInt32.ofNat j ≠ u32Max := by
          intro heq
          have h1 : (c.index + UInt32.ofNat j).toNat = u32Max.toNat := congrArg UInt32.toNat heq
          have h2 : u32Max.toNat = 4294967295 := rfl
          omega
        refine ⟨hn_lt_cnt, ?_⟩
        unfold consumeMessageKey
        rw [ite_eq_right_iff.mpr fun h => absurd h hnot_n_lt,
          ite_eq_right_iff.mpr fun h => absurd h hnot_n_jmp,
          ite_eq_right_iff.mpr fun h => absurd h hnot_n_max, hsub_eq]; rfl

private theorem skippedPkLineageInv_append_non_tr {tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E]
    {e : E} (hInv : SkippedPkLineageInv tr)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option TREntry) = none := by rfl) :
    SkippedPkLineageInv (tr.append e) := fun i s pk n seed rIdx src hat => by
  rw [at?_append_non_entry tr e hnone i] at hat
  exact (hInv i s pk n seed rIdx src hat).mono (Trace.append_le tr e)

private theorem skippedPkLineageInv_append_trEv_nonSkip {tr : ExecTrace} {ev : TREvent}
    (hne : ∀ s pk n seed rIdx src, ev ≠ TREvent.SkippedKeyStored s pk n seed rIdx src)
    (hInv : SkippedPkLineageInv tr) : SkippedPkLineageInv (tr.append (TREvE ev)) := by
  intro i s pk n seed rIdx src hat
  have hle := Trace.append_le tr (TREvE ev)
  by_cases hlt : i < tr.length
  · rw [at?_append_of_lt tr (TREvE ev) hlt] at hat
    exact (hInv i s pk n seed rIdx src hat).mono hle
  · by_cases heq : i = tr.length
    · subst heq; rw [Trace.at?_append] at hat
      injection hat with h1; injection h1 with h2
      exact absurd h2 (hne s pk n seed rIdx src)
    · rw [at?_eq_none_of_le (tr.append (TREvE ev))
        (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat
      cases hat

private theorem skippedPkLineageInv_decryptTail {tr : ExecTrace}
    (me : Participant) (st1 st_src : TRState) (pk : DY.Bytes) (c c' : RecvChain)
    (cnt : UInt32) (seed_m pqSalt m spqr' : DY.Bytes) (src parIdx : Nat)
    (hInv : SkippedPkLineageInv tr) (hc_rk : c.ratchetKey = pk) (hc_mem1 : c ∈ st1.recv)
    (hcons : consumeMessageKey c cnt = some (seed_m, c'))
    (hsrc :
      (((PersistentLocalState.getLocalState me src : Traceful TRState).run tr).1 = some st_src ∧
        st_src.sessionInfo me = st1.sessionInfo me ∧
        (c ∈ st_src.recv ∨ c = freshRecvChain st_src pk)) ∨
      (src = tr.length + (cnt.toNat - c.index.toNat) + 2 ∧
        st_src = { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } ∧
        c.rIdx = 2 ∧ c.index = 0)) :
    let skipped := cnt.toNat - c.index.toNat
    let st_post : TRState := { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
    SkippedPkLineageInv (((do
      logSkippedKeys (st1.sessionInfo me) pk c.rIdx src c.chainKey c.index skipped
      ProtocolEvent.logEvent (TREvent.Received me st1.peer pk cnt m)
      logMessageKeyAndStore me (st1.sessionInfo me) .receiver seed_m pqSalt
        cnt c.rIdx parIdx st_post).run tr).2.val) := by
  intro skipped st_post
  let tr₁ := TR.RecvDec.logSkippedKeysTr (st1.sessionInfo me) pk c.rIdx src c.chainKey c.index skipped tr
  let tr₂ := tr₁.append (TREvE (.Received me st1.peer pk cnt m))
  let tr₃ := tr₂.append (TREvE (.MessageKey (st1.sessionInfo me) .receiver seed_m pqSalt cnt c.rIdx parIdx))
  let tr_end := tr₃.append (TRStE me st_post)
  have hrun : (((do
      logSkippedKeys (st1.sessionInfo me) pk c.rIdx src c.chainKey c.index skipped
      ProtocolEvent.logEvent (TREvent.Received me st1.peer pk cnt m)
      logMessageKeyAndStore me (st1.sessionInfo me) .receiver seed_m pqSalt
        cnt c.rIdx parIdx st_post).run tr).2.val) = tr_end := by
    simp only [logMessageKeyAndStore, DY.ProtocolEvent.logEvent_eq_1,
      DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
      DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_pure, Traceful.run_mk,
      TR.RecvDec.logSkippedKeys_run]; rfl
  rw [hrun]
  have hle₀₄ : tr ≤ tr_end :=
    Trace.le_trans _ _ _ (TR.RecvDec.logSkippedKeysTr_le _ _ _ _ _ _ _ tr)
      (Trace.le_trans _ _ _ (Trace.append_le tr₁ _)
        (Trace.le_trans _ _ _ (Trace.append_le tr₂ _) (Trace.append_le tr₃ _)))
  have hlen₁ : tr₁.length = tr.length + skipped := TR.RecvDec.logSkippedKeysTr_length _ _ _ _ _ _ _ tr
  have hlen₃ : tr₃.length = tr.length + skipped + 2 := by
    simp only [tr₃, tr₂, DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  have hst_post_get :
      ((PersistentLocalState.getLocalState me tr₃.length : Traceful TRState).run tr_end).1 = some st_post :=
    getLocalState_some_iff_trStateStoredAt.mpr (at?_append_here tr₃ (TRStE me st_post))
  have hc'_mem : c' ∈ st_post.recv :=
    mem_setRecvChain_of_mem hc_mem1 (consumeMessageKey_ratchetKey_eq hcons)
  intro i s' pk' n' seed' rIdx' src' hat
  rw [at?_append_non_entry tr₃ (TRStE me st_post) rfl i] at hat
  have hat₂ : (tr₂.at? i : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src'⟩ := by
    by_cases hlt₂ : i < tr₂.length
    · rwa [at?_append_of_lt tr₂ _ hlt₂] at hat
    · by_cases heq₂ : i = tr₂.length
      · subst heq₂; rw [Trace.at?_append] at hat; nomatch hat
      · rw [at?_eq_none_of_le tr₃
          (by simp only [tr₃, DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat
        cases hat
  have hat₁ : (tr₁.at? i : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src'⟩ := by
    by_cases hlt₁ : i < tr₁.length
    · rwa [at?_append_of_lt tr₁ _ hlt₁] at hat₂
    · by_cases heq₁ : i = tr₁.length
      · subst heq₁; rw [Trace.at?_append] at hat₂; nomatch hat₂
      · rw [at?_eq_none_of_le tr₂
          (by simp only [tr₂, DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat₂
        cases hat₂
  rcases Nat.lt_or_ge i tr.length with hi_lt | hi_ge
  · rw [TR.RecvDec.at?_trEntry_logSkippedKeysTr_lt _ _ _ _ _ _ _ tr hi_lt] at hat₁
    exact (hInv i s' pk' n' seed' rIdx' src' hat₁).mono hle₀₄
  · have hi_lt₁ : i < tr₁.length := by
      have hlen := Trace.at?_eq_some_implies_length_le (EntryT := TREntry) tr₁ i
      rwa [hat₁] at hlen
    have hj_lt : i - tr.length < skipped := by omega
    have hi_eq : i = tr.length + (i - tr.length) := by omega
    rw [hi_eq, TR.RecvDec.at?_trEntry_logSkippedKeysTr_add
      (st1.sessionInfo me) pk c.rIdx src c.chainKey c.index skipped tr hj_lt] at hat₁
    injection hat₁ with hE; injection hE with hE'
    injection hE' with hs_eq hpk_eq hn_eq hseed_eq hridx_eq hsrc_eq
    subst hs_eq hpk_eq hn_eq hseed_eq hridx_eq hsrc_eq
    obtain ⟨hn_lt_cnt, hcons_n⟩ := consumeMessageKey_skipped_at hcons hj_lt
    rcases hsrc with ⟨hst_src_tr, hs_src, hdisj_src⟩ | ⟨hsrc_eq, _, hridx2, hidx0⟩
    · refine ⟨me, tr₃.length, st_post, st_src, c, c', cnt, seed_m,
        hst_post_get, rfl, hc'_mem, hc_rk, rfl, hcons_n, hn_lt_cnt, hcons,
        getLocalState_some_iff_trStateStoredAt.mpr
          (trStateStoredAt_mono hle₀₄ (getLocalState_some_iff_trStateStoredAt.mp hst_src_tr)),
        hs_src, ?_⟩
      rcases hdisj_src with hmem | hfresh
      · exact .inl hmem
      · exact .inr (.inl hfresh)
    · have hk_post_eq : tr₃.length = src := by omega
      exact ⟨me, tr₃.length, st_post, st_post, c, c', cnt, seed_m,
        hst_post_get, rfl, hc'_mem, hc_rk, rfl, hcons_n, hn_lt_cnt, hcons,
        hk_post_eq ▸ hst_post_get, rfl, .inr (.inr ⟨hk_post_eq, rfl, hridx2, hidx0⟩)⟩

/-- `SkippedPkLineageInv` holds on every reachable trace `tr`. -/
theorem skippedPkLineageInv_reachable (tr : ExecTrace) (hreach : ReachableTrace tr) :
    SkippedPkLineageInv tr :=
  reachability_of_steps SkippedPkLineageInv
    (fun i _ _ _ _ _ _ hat => by
      rw [at?_eq_none_of_le Trace.nil (by rw [DY.Trace.length_eq_1]; exact Nat.zero_le i)] at hat
      cases hat)
    (fun _ _ h => skippedPkLineageInv_append_non_tr h)
    (fun _ _ h => skippedPkLineageInv_append_non_tr h)
    (fun _ _ h => skippedPkLineageInv_append_non_tr h)
    (fun _ _ _ h => skippedPkLineageInv_append_non_tr h)
    (fun _ _ _ hne h => skippedPkLineageInv_append_trEv_nonSkip hne h)
    (fun a b idH regB bh t _ hJ => preserves_aliceStart_at a b idH regB bh hJ
      (skippedPkLineageInv_append_non_tr hJ)
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        skippedPkLineageInv_append_non_tr (skippedPkLineageInv_append_non_tr
          (skippedPkLineageInv_append_trEv_nonSkip (by intros; rintro ⟨⟩)
            (skippedPkLineageInv_append_non_tr (skippedPkLineageInv_append_non_tr
              (skippedPkLineageInv_append_non_tr (skippedPkLineageInv_append_non_tr
                (skippedPkLineageInv_append_non_tr (skippedPkLineageInv_append_non_tr hJ)))))))))
    (fun b a kh regA mh pq sp t _ hJ => preserves_bobStart_tail_at b a kh regA mh pq sp hJ
      (skippedPkLineageInv_append_non_tr ·)
      (fun _ _ _ _ _ h => skippedPkLineageInv_append_non_tr h)
      (fun _ _ h => skippedPkLineageInv_append_non_tr h)
      fun sB sS sQ o ikA ek ct keys _ msg seed c' spqr' _ pqSalt m
          _ _ _ _ _ _ _ hCons _ _ _ _ _ hJpre =>
        skippedPkLineageInv_decryptTail b _ _ msg.ratchetKey _ c' msg.counter seed pqSalt m spqr'
          _ _ (skippedPkLineageInv_append_non_tr
            (skippedPkLineageInv_append_trEv_nonSkip (by intros; rintro ⟨⟩)
              (skippedPkLineageInv_append_trEv_nonSkip (by intros; rintro ⟨⟩)
                (skippedPkLineageInv_append_non_tr hJpre))))
          rfl (List.mem_singleton.mpr rfl) hCons (.inr ⟨rfl, rfl, rfl, rfl⟩))
    (fun me stH coins pq t _ _ hJ => preserves_messageEncrypt_at me stH coins pq hJ
      (fun _ _ h => skippedPkLineageInv_append_non_tr h)
      (fun _ _ _ h => skippedPkLineageInv_append_non_tr h)
      (fun _ _ hne h => skippedPkLineageInv_append_trEv_nonSkip hne h)
      fun _ _ _ _ _ _ hJ5 => skippedPkLineageInv_append_non_tr (skippedPkLineageInv_append_non_tr hJ5))
    (fun me stH msgH pq sp t _ _ hJ => preserves_messageDecrypt_tail_at me stH msgH pq sp hJ
      (skippedPkLineageInv_append_non_tr ·)
      (fun _ _ _ _ _ _ h => skippedPkLineageInv_append_non_tr h)
      (fun _ _ hne _ _ h => skippedPkLineageInv_append_trEv_nonSkip hne h)
      fun st0 st c c' _ msg seed spqr' _ pqSalt m _ tr_t hst0 _ _ hspec hCons _ _ hle_t _ _ hJt => by
        have hget0_t := getLocalState_some_iff_trStateStoredAt.mpr (trStateStoredAt_mono hle_t hst0)
        rcases hspec with ⟨_, rfl, hfind⟩ | ⟨_, rfl, rfl, _⟩
        · have hmem : c ∈ st.recv := List.mem_of_find?_eq_some hfind
          have hrk : c.ratchetKey = msg.ratchetKey := by simpa [findRecvChain] using List.find?_some hfind
          exact skippedPkLineageInv_decryptTail me st st msg.ratchetKey c c' msg.counter seed pqSalt m spqr'
            stH stH hJt hrk hmem hCons (.inl ⟨hget0_t, rfl, .inl hmem⟩)
        · exact skippedPkLineageInv_decryptTail me _ st0 msg.ratchetKey _ c' msg.counter seed pqSalt m spqr'
            stH stH hJt rfl (mem_drop_append_singleton_maxReceiverChains st0.recv _) hCons
            (.inl ⟨hget0_t, rfl, .inr rfl⟩))
    (fun me stH msgH evH pq sp t _ _ hJ => preserves_messageDecryptSkipped_at me stH msgH evH pq sp hJ
      (fun _ _ _ _ _ h => skippedPkLineageInv_append_non_tr h)
      (fun _ _ hne h => skippedPkLineageInv_append_trEv_nonSkip hne h)
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJ4 => skippedPkLineageInv_append_non_tr hJ4)
    hreach

end Symbolic.Swarm.CREF.TR.G1

namespace Symbolic.Swarm.CREF.TR.RecvDecStep

cref_open
open DY DY.Libsignal.TripleRatchet
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.TR.G1 Symbolic.Swarm.COMPOSED

export Symbolic.Swarm.CREF.TR.G1 (
  ReachableTrace
  freshRecvChain
  SkippedPkLineageAt
  SkippedPkLineageInv
  skippedPkLineageInv_reachable
)

/-- Every `SkippedKeyStored` entry on `runTraceMoves r₀ ms` satisfies `SkippedPkLineageAt`. -/
@[expose] def SkippedPkLineage (r₀ : ProtocolSetup) (ms : List Move) : Prop :=
  SkippedPkLineageInv (runTraceMoves r₀ ms)

theorem skippedPkLineage_of_reachable {r₀ : ProtocolSetup} {ms : List Move}
    (hreach : ReachableTrace (runTraceMoves r₀ ms)) : SkippedPkLineage r₀ ms :=
  skippedPkLineageInv_reachable (runTraceMoves r₀ ms) hreach

end Symbolic.Swarm.CREF.TR.RecvDecStep

namespace Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure hiding StEntry TREntry
open _root_.Symbolic.Proofs.Swarm.Compress
open TR.PureRecvEval (pureDrawsCoins)

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain findRecvChain consumeMessageKey
  computeMac messageVersion hmac kdfCk KeyDir logSkippedKeys)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.InMem
open CryptoVerification.E2E.Record CryptoVerification.E2E.RecordX
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec encodeRecord
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)
open Symbolic.Swarm.TRREF
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.TR.G1
open Symbolic.Swarm.CREF.TR.RecvDecStep Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep

/-! ## Quiet Prefix Transfer Aliases -/

theorem a2b_trRecvFreshAll_of_quietExt {r₀ : ProtocolSetup} {ms ms' : List Move}
    (hq : PureXplQuiet.QuietExt (runTraceMoves r₀ ms) (runTraceMoves r₀ ms'))
    (h : TRRecvFreshAll r₀ ms) : TRRecvFreshAll r₀ ms' :=
  _root_.Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_trRecvFreshAll_of_quietExt hq h

theorem a2b_roleSnapshots_of_quietPre {r₀ : ProtocolSetup} {ms₀ pre : List Move}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hrole : RoleSnapshots r₀ (runTraceMoves r₀ ms₀)) :
    RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)) :=
  _root_.Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_roleSnapshots_of_quietPre
    hpre hrole

theorem a2b_modelRun_pre {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {m : Move} {acc blk : List MachineEvent}
    (hB : XplBlock interpretation r₀ S who g ms₀ (pre ++ m :: post) acc blk) :
    ModelRun r₀ (ms₀ ++ pre) :=
  _root_.Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_modelRun_pre hB

/-! ## `decTailTr` / `decRatchetPreTr` Prefix and `SkippedKeyStored` Inversion -/

abbrev TieStEntry :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState)

abbrev TieTREntry := TR.RecvDec.TREntry

theorem le_decTailTr (tr₀ : ExecTrace) (me : Participant) (stateIdx : Nat) (st : TRState)
    (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    tr₀ ≤ TR.RecvDec.decTailTr tr₀ me stateIdx st c c' pk seed pqSalt ptTerm spqr' n := by
  unfold TR.RecvDec.decTailTr
  exact DY.Trace.le_trans _ _ _ (TR.RecvDec.logSkippedKeysTr_le _ _ _ _ _ _ _ _)
    (DY.Trace.le_trans _ _ _
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))
      (DY.Trace.append_le _ _))

theorem le_decRatchetPreTr (tr₀ : ExecTrace) (me : Participant) (st1 : TRState)
    (pk key : DY.Bytes) :
    tr₀ ≤ TR.RecvDec.decRatchetPreTr tr₀ me st1 pk key := by
  unfold TR.RecvDec.decRatchetPreTr
  exact DY.Trace.le_trans _ _ _
    (DY.Trace.le_trans _ _ _
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))
      (DY.Trace.append_le _ _))
    (DY.Trace.append_le _ _)

private theorem eventLoggedAt_append_two_non_sk {tr : ExecTrace} {e₁ e₂ : TREvent}
    {s' : SessionInfo} {pk' seed' : DY.Bytes} {n' : UInt32} {rIdx' src' i' : Nat}
    (h1 : e₁ ≠ TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src')
    (h2 : e₂ ≠ TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src')
    (h : ((tr.append (⟨e₁⟩ : TieTREntry)).append (⟨e₂⟩ : TieTREntry)).EventLoggedAt
      (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i') :
    tr.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' := by
  rw [DY.Trace.EventLoggedAt_eq_1] at h ⊢
  rcases Nat.lt_or_ge i' (tr.length + 1) with hlt1 | hge1
  · rw [TR.RecvDec.at?_append_of_lt _ _
      (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; exact hlt1)] at h
    rcases Nat.lt_or_ge i' tr.length with hlt0 | hge0
    · rwa [TR.RecvDec.at?_append_of_lt _ _ hlt0] at h
    · have : i' = tr.length := by omega
      subst this; rw [Trace.at?_append] at h
      injection h with he; injection he with he; exact absurd he h1
  · rcases Nat.eq_or_lt_of_le hge1 with rfl | hgt1
    · have hlen : tr.length + 1 = (tr.append (⟨e₁⟩ : TieTREntry)).length := by
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      rw [hlen, Trace.at?_append] at h
      injection h with he; injection he with he; exact absurd he h2
    · rw [TR.RecvDec.at?_eq_none_of_le _ (by
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at h
      cases h

theorem eventLoggedAt_decTailTr_skippedKeyStored
    {tr₀ : ExecTrace} {me : Participant} {stateIdx : Nat} {st : TRState}
    {c c' : RecvChain} {pk seed pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    {s' : SessionInfo} {pk' seed' : DY.Bytes} {n' : UInt32} {rIdx' src' i' : Nat}
    (h : (TR.RecvDec.decTailTr tr₀ me stateIdx st c c' pk seed pqSalt ptTerm spqr' n).EventLoggedAt
      (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i') :
    tr₀.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' ∨
      (pk' = pk ∧ src' = stateIdx) := by
  let tr_sk := TR.RecvDec.logSkippedKeysTr (st.sessionInfo me) pk c.rIdx stateIdx
    c.chainKey c.index (n.toNat - c.index.toNat) tr₀
  have hlog_sk : tr_sk.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' := by
    have h' : ((tr_sk.append (⟨.Received me st.peer pk n ptTerm⟩ : TieTREntry)).append
        (⟨.MessageKey (st.sessionInfo me) .receiver seed pqSalt n c.rIdx stateIdx⟩ : TieTREntry)).EventLoggedAt
        (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' := by
      rw [DY.Trace.EventLoggedAt_eq_1] at h ⊢
      unfold TR.RecvDec.decTailTr at h; dsimp only at h
      rwa [TR.RecvDec.at?_append_non_entry _ _ rfl] at h
    exact eventLoggedAt_append_two_non_sk (by rintro ⟨⟩) (by rintro ⟨⟩) h'
  by_cases hi : i' < tr₀.length
  · left; rw [DY.Trace.EventLoggedAt_eq_1] at hlog_sk ⊢
    rwa [← TR.RecvDec.at?_trEntry_logSkippedKeysTr_lt _ _ _ _ _ _ _ _ hi]
  · have hi_lt : i' < tr_sk.length := by
      by_contra hge
      have hlog_sk' := (DY.Trace.EventLoggedAt_eq_1 ..).mp hlog_sk
      rw [TR.RecvDec.at?_eq_none_of_le tr_sk (Nat.le_of_not_lt hge)] at hlog_sk'; cases hlog_sk'
    have hlen_sk : tr_sk.length = tr₀.length + (n.toNat - c.index.toNat) :=
      TR.RecvDec.logSkippedKeysTr_length (st.sessionInfo me) pk c.rIdx stateIdx
        c.chainKey c.index (n.toNat - c.index.toNat) tr₀
    have hj : i' - tr₀.length < n.toNat - c.index.toNat := by omega
    have hat := TR.RecvDec.at?_trEntry_logSkippedKeysTr_add (st.sessionInfo me) pk c.rIdx
      stateIdx c.chainKey c.index (n.toNat - c.index.toNat) tr₀ hj
    have hlog_sk' := (DY.Trace.EventLoggedAt_eq_1 ..).mp hlog_sk
    rw [show i' = tr₀.length + (i' - tr₀.length) by omega, hat] at hlog_sk'
    cases hlog_sk'; exact Or.inr ⟨rfl, rfl⟩

theorem eventLoggedAt_decRatchetPreTr_skippedKeyStored
    {tr₀ : ExecTrace} {me : Participant} {st1 : TRState} {pk key : DY.Bytes}
    {s' : SessionInfo} {pk' seed' : DY.Bytes} {n' : UInt32} {rIdx' src' i' : Nat}
    (h : (TR.RecvDec.decRatchetPreTr tr₀ me st1 pk key).EventLoggedAt
      (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i') :
    tr₀.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' := by
  have h2 := eventLoggedAt_append_two_non_sk (by rintro ⟨⟩) (by rintro ⟨⟩) h
  rw [DY.Trace.EventLoggedAt_eq_1] at h2 ⊢
  rwa [TR.RecvDec.at?_append_non_entry _ _ rfl, TR.RecvDec.at?_append_non_entry _ _ rfl] at h2

/-! ## `SpkOwnerBob` and Ratchet-Key Alias Discharger (`a2b_hrkAlias`) -/

def SpkOwnerBob (r : ProtocolSetup) (tr : ExecTrace) : Prop :=
  ∀ b pk i, tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.SignedPrekeyPublished b pk) i →
    b = r.bob

section SpkOwnerWalks

open Symbolic.Swarm.COMPOSED.CompTrace
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState)

private theorem spk_other {r : ProtocolSetup} {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT PQXDHEvent)) = none)
    (h : SpkOwnerBob r tr) : SpkOwnerBob r (tr.append e) :=
  fun b pk i hev => h b pk i (eventLoggedAt_append_other hnone hev)

private theorem spk_nonSetup (r : ProtocolSetup) :
    CompPres.NonSetupTRPres (SpkOwnerBob r) (fun _ _ => True) :=
  CompPres.NonSetupTRPres.mkNoSpk
    (fun m => spk_other (e := TR.NetE m) rfl)
    (fun n => spk_other (e := TR.RndE n) rfl)
    (fun ev hne h b pk i hl =>
      (eventLoggedAt_append_same hl).elim (fun ⟨_, hl'⟩ => h b pk i hl')
        fun ⟨_, heq⟩ => by subst heq; cases hne)
    (fun ev => spk_other (e := TREvE ev) rfl)
    (fun ev => spk_other (e := CEvE ev) rfl)
    (fun p st _ => spk_other (e := TRStE p st) rfl)
    (fun _ _ _ _ _ => trivial)

private theorem spk_setupTrace (r : ProtocolSetup) : SpkOwnerBob r (setupTrace r) :=
  CompPres.preserves_setupAct r.alice r.bob r.withOpk
    (fun m => spk_other (e := TR.NetE m) rfl) (fun n => spk_other (e := TR.RndE n) rfl)
    (fun _ _ _ h b pk i hl =>
      (eventLoggedAt_append_same hl).elim (fun ⟨_, hl'⟩ => h b pk i hl') fun ⟨_, heq⟩ => by cases heq)
    (fun _ h b pk i hl =>
      (eventLoggedAt_append_same hl).elim (fun ⟨_, hl'⟩ => h b pk i hl') fun ⟨_, heq⟩ => by cases heq; rfl)
    (fun _ h b pk i hl =>
      (eventLoggedAt_append_same hl).elim (fun ⟨_, hl'⟩ => h b pk i hl') fun ⟨_, heq⟩ => by cases heq)
    (fun _ h b pk i hl =>
      (eventLoggedAt_append_same hl).elim (fun ⟨_, hl'⟩ => h b pk i hl') fun ⟨_, heq⟩ => by cases heq)
    (fun p st => spk_other (e := PQStE p st) rfl)
    Trace.nil fun _ _ _ h => (Symbolic.Swarm.COMPOSED.CompInv.eventLoggedAt_nil h).elim

private theorem spk_move_next {r : ProtocolSetup} (m : Move) (hsetup : m.isSetup = false) :
    Preserves (SpkOwnerBob r) m.act :=
  let h := spk_nonSetup r
  CompPres.preserves_move_inertTR m (fun _ => spk_other rfl) (fun _ => spk_other rfl)
    (fun _ => spk_other rfl) (fun _ _ => spk_other rfl)
    (fun ev hev => h.pqEv ev (by cases ev <;> first | exact hev.elim | trivial))
    (fun _ _ _ hm => by rw [hm] at hsetup; cases hsetup)
    (fun a b i reg bh _ _ => h.aliceStart a b i reg bh fun _ _ => trivial)
    (fun b a kh reg mh pq sp _ _ => h.bobStart b a kh reg mh pq sp fun _ _ => trivial)

private theorem spk_runMoves {r : ProtocolSetup} : ∀ (ms : List Move) (tr : ExecTrace),
    (∀ m ∈ ms, m.isSetup = false) → SpkOwnerBob r tr → SpkOwnerBob r (runMoves ms tr).1
  | [], _, _, h => h
  | m :: ms, tr, hms, h =>
    spk_runMoves ms (m.next tr) (fun m' hm' => hms m' (List.mem_cons_of_mem m hm'))
      (spk_move_next m (hms m List.mem_cons_self) tr h)

theorem spkOwnerBob_runTrace {r : ProtocolSetup} {ms : List Move}
    (hms : ∀ m ∈ ms, m.isSetup = false) : SpkOwnerBob r (runTraceMoves r ms) :=
  spk_runMoves ms (setupTrace r) hms (spk_setupTrace r)

end SpkOwnerWalks

theorem a2b_owner_alice_or_bob
    {r : ProtocolSetup} {ms : List Move} {q : Participant} {stateIdx : Nat} {st : TRState}
    (hrole : RoleSnapshots r (runTraceMoves r ms)) (hrun : ModelRun r ms)
    (hst : ((PersistentLocalState.getLocalState q stateIdx : Traceful TRState).run
      (runTraceMoves r ms)).1 = some st) :
    q = r.alice ∨ q = r.bob := by
  have hr := hrole q st stateIdx (FreshSigma.at?_eq_some_of_getLocalState_some hst)
  have hreach : ReachableTrace (runTraceMoves r ms) := hrun.2.2.1.1
  obtain ⟨_, _, _, ⟨doneIdx_c, _, _, hs_c, _, _, _⟩, _⟩ :=
    (Symbolic.Swarm.COMPOSED.CompRatchet.compScheduleInv_reachable hreach).stateOK q st stateIdx
      (getLocalState_some_iff_trStateStoredAt.mp hst)
  have hrole_c := hs_c.2.2
  cases hinit : st.initiator with
  | true => exact Or.inl (of_decide_eq_true (hr.symm.trans hinit))
  | false =>
    change (st.sessionInfo q).initiator = false at hinit
    simp only [hinit, Bool.false_eq_true, ↓reduceIte] at hrole_c
    obtain ⟨b, a, _, _, _, _, _, _, _, _, _, _, _, _, _, hevB, hme, _⟩ := hrole_c
    obtain ⟨_, _, _, _, _, _, _, ⟨t, _, _, _, hpub⟩, _⟩ :=
      (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable (runTraceMoves r ms) hreach).bobDone
        b a _ _ _ _ _ _ _ _ doneIdx_c hevB
    exact Or.inr (hme.trans (spkOwnerBob_runTrace hrun.2.1 b _ (t + 2) hpub))

theorem a2b_rkAlias_rIdx_ne {r : ProtocolSetup} {ms : List Move} {q : Participant}
    {skIdx rIdx_s srcIdx : Nat} {st : TRState} {c : RecvChain} {msg : TRSignalMsg}
    {seed_s : DY.Bytes} (hskRel : TR.TRSkippedRIdxChainRel (runTraceMoves r ms) q st)
    (hc : c ∈ st.recv) (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hsk : ((runTraceMoves r ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo q) msg.ratchetKey msg.counter
        seed_s rIdx_s srcIdx⟩) :
    rIdx_s ≠ c.rIdx := by
  intro hrIdx_eq
  have hpk_eq := hskRel.2 c hc msg.ratchetKey msg.counter seed_s srcIdx skIdx
    (hrIdx_eq ▸ (DY.Trace.EventLoggedAt_eq_1 ..).mpr hsk)
  have hfind' : st.recv.find? (·.ratchetKey == msg.ratchetKey) = none := hfind
  exact List.find?_eq_none.mp hfind' c hc (by simp [hpk_eq])

theorem a2b_rkAlias_false_of_shape_eq {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {q : Participant} {stateIdx skIdx rIdx_s srcIdx : Nat} {st : TRState} {c c' : RecvChain}
    {msg : TRSignalMsg} {seed_s seed_c : DY.Bytes}
    (hreach : ReachableTrace (runTraceMoves r ms))
    (hskRel : TR.TRSkippedRIdxChainRel (runTraceMoves r ms) q st)
    (hst : ((PersistentLocalState.getLocalState q stateIdx : Traceful TRState).run
      (runTraceMoves r ms)).1 = some st)
    (hc : c ∈ st.recv) (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hcons : consumeMessageKey c msg.counter = some (seed_c, c'))
    (hsk : ((runTraceMoves r ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo q) msg.ratchetKey msg.counter
        seed_s rIdx_s srcIdx⟩)
    (hshape : (gamma' interpretation S g seed_c).shape =
      (gamma' interpretation S g seed_s).shape) : False := by
  have hInv := Symbolic.Swarm.COMPOSED.CompRatchet.compScheduleInv_reachable hreach
  obtain ⟨_, _, _, ⟨_, _, _, hs_c, _, _, hrecv_c⟩, _⟩ :=
    hInv.stateOK q st stateIdx (getLocalState_some_iff_trStateStoredAt.mp hst)
  have hc_sched := hrecv_c c hc; have hc_pos : 1 ≤ c.rIdx := hc_sched.1
  obtain ⟨_, _, _, _, _, ck₀_c, hroot_c, _, hseed_c, _⟩ :=
    Symbolic.Swarm.COMPOSED.CompRatchet.consumeMessageKey_compSchedule hc_sched hcons
  obtain ⟨hs_pos, _, _, _, _, ck₀_s, hs_s, hroot_s, hseed_s⟩ :=
    hInv.eventOK (TREvent.SkippedKeyStored (st.sessionInfo q) msg.ratchetKey msg.counter
      seed_s rIdx_s srcIdx) ⟨skIdx, (DY.Trace.EventLoggedAt_eq_1 ..).mpr hsk⟩
  obtain ⟨rfl, rfl⟩ := compSessionAt_same_sinfo_eq hs_c hs_s
  have hsh_kdf : (gamma' interpretation S g (kdfCk (chainKeyAt ck₀_c msg.counter.toNat)).2).shape =
      (gamma' interpretation S g (kdfCk (chainKeyAt ck₀_s msg.counter.toNat)).2).shape := by
    rwa [← hseed_c, ← hseed_s]
  have hm_eq := compChainRootFrom1_depth_eq_of_shape_eq interpretation S g hroot_c hroot_s
    (shape_chainKeyAt_inj' interpretation S g msg.counter.toNat
      (shape_kdfCk_snd_inj' interpretation S g hsh_kdf))
  exact a2b_rkAlias_rIdx_ne hskRel hc hfind hsk (by omega)

/-- Ratchet-key alias configuration where the cached skipped seed and chain seed share equal
bytes with distinct shapes. -/
@[expose] def A2bRkAliasShapeNe (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (t : DY.Bytes) : Prop :=
  let tr := runTraceMoves r ms
  ∃ msg, parseTrSignalMsg t = some msg ∧ msg.version = messageVersion ∧
    ∃ seed_s ∈ skippedSeedsFor tr msg, (∃ ks ms_, seed_s = hmac ks ms_) ∧
      ∃ pqSalt st, st ∈ availableStates r tr ∧
        msg.mac = computeMac (trMsgKeys pqSalt seed_s).macKey st.peerIk st.myIk msg.wire ∧
      ∃ c ∈ st.toDRState.recv, ∃ seed_c c', findRecvChain st.recv msg.ratchetKey = none ∧
        gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey ∧
        consumeMessageKey c msg.counter = some (seed_c, c') ∧
        gamma interpretation S g seed_c = gamma interpretation S g seed_s ∧
        (gamma' interpretation S g seed_c).shape ≠ (gamma' interpretation S g seed_s).shape

@[expose] def A2bRkAliasShapeNeExcl (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (acc : List MachineEvent) : Prop :=
  ∀ t, A2bRkAliasShapeNe interpretation r S g ms t → RecvCollision interpretation r S g ms t

theorem a2b_rkAliasShapeNeExcl {interpretation : ExternInterpretation}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (acc : List MachineEvent) : A2bRkAliasShapeNeExcl interpretation r S g ms acc := by
  intro t ⟨msg, hparse, hver, seed_s, _, ⟨ks, ms_, hs_form⟩, pqSalt, st, hst_av, hmac_eq,
    c, hc, seed_c, c', _, hγrk, hcons, hγ, hsh⟩
  obtain ⟨kc, mc, hc_form⟩ := TR.RecvDecStepTiePure.a2b_consume_seed_hmac hcons
  unfold RecvCollision; simp only [hparse]; refine Or.inl ?_; unfold MemoCollisionOn; dsimp only
  have hs_t : (seed_s, (gamma' interpretation S g seed_s).shape, gamma interpretation S g seed_s) ∈
      (gamma' interpretation S g t).memo := by
    rw [TR.G1.parseTrSignalMsg_eq_concat hparse]
    refine TR.G1.memo_rhs_subset_memo_concat interpretation S g _ _ ?_
    rw [hmac_eq]
    exact TR.RecvDecStepTiePure.a2b_memo_mem_computeMac_seed interpretation S g _ _ _ _ _
      (TR.RecvDecStepTiePure.a2b_self_memo_of_hmac interpretation S g hs_form)
  have hc_rt : DY.Libsignal.TripleRatchet.computeMac
      (trMsgKeys DY.Spqr.zeroKey seed_c).macKey st.peerIk st.myIk msg.wire ∈
      (whisperTrials interpretation r S g (runTraceMoves r ms) msg).flatMap
        (trialTerms (honestSalts r ms) msg) :=
    Symbolic.Swarm.Stage1Trials.computeMac_mem_whisperTrialTerms_of_byteChain
      hver hst_av hc hγrk hcons (List.mem_cons_self ..)
  have hc_new : (seed_c, (gamma' interpretation S g seed_c).shape, gamma interpretation S g seed_c) ∈
      (t :: (whisperTrials interpretation r S g (runTraceMoves r ms) msg).flatMap
        (trialTerms (honestSalts r ms) msg)).flatMap (fun u => (gamma' interpretation S g u).memo) :=
    List.mem_flatMap.mpr ⟨_, List.mem_cons_of_mem _ hc_rt,
      TR.RecvDecStepTiePure.a2b_memo_mem_computeMac_seed interpretation S g _ _ _ _ _
        (TR.RecvDecStepTiePure.a2b_self_memo_of_hmac interpretation S g hc_form)⟩
  have hnpt : ∀ {u k m : DY.Bytes}, u = hmac k m → u ∉ plaintextTerms (runVis r ms) :=
    fun {u _ _} hu => by
      have h := TR.G1.not_mem_ptAtoms_of_view_random_isNone r ms []
        (fun _ h => absurd h List.not_mem_nil) u (by
          subst hu; dsimp only [hmac, DY.KdfExtract.kdfExtract, DY.KdfExtract.CanKdfExtract.kdfExtract]
          rw [DY.BytesView.view?_pack_eq_none DY.Random.Random _]; rfl)
      rwa [List.append_nil] at h
  refine ⟨_, List.mem_flatMap.mpr ⟨t, List.mem_cons_self .., hs_t⟩, _, List.mem_append_right _ hc_new,
    fun h => hsh h.symm, Or.inl (by
      subst hs_form
      dsimp only [assumedInjective, hmac, DY.KdfExtract.kdfExtract, DY.KdfExtract.CanKdfExtract.kdfExtract]
      rw [DY.BytesView.view_pack (SubF := DY.KdfExtract.KdfExtract.SubF)]; simp),
    fun h => by rw [List.append_nil] at h; exact (hnpt hs_form h).elim,
    fun h => by rw [List.append_nil] at h; exact (hnpt hc_form h).elim, hγ.symm⟩

theorem a2b_hrkAlias {interpretation : ExternInterpretation}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) {who : List Participant}
    (g : Ghost) (ms₀ pre : List Move) (m : Move) (post : List Move) (acc blk : List MachineEvent)
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hch₀ : CHistBy interpretation r S g ms₀) (hfresh₀ : TR.TRRecvFreshAll r ms₀) :
    TR.RecvDecStepTiePure.A2bSeedRkAliasRes interpretation r S g (ms₀ ++ pre) acc := by
  intro q stateIdx st c c' t msg skIdx rIdx_s srcIdx seed_s seed_c pqSalt _
    hst hcur hc hfind _ hparse hver hnc hsk hmac_eq hγrk hcons hγ
  have hrole := a2b_roleSnapshots_of_quietPre hpre hch₀.2
  have hfresh := a2b_trRecvFreshAll_of_quietExt (a2b_quietPre hpre) hfresh₀
  have hrun := a2b_modelRun_pre hB
  have hreach : ReachableTrace (runTraceMoves r (ms₀ ++ pre)) := hrun.2.2.1.1
  obtain ⟨_, hskRel⟩ := hfresh q stateIdx st (a2b_owner_alice_or_bob hrole hrun hst) hst hcur
  by_cases hshape : (gamma' interpretation S g seed_c).shape =
      (gamma' interpretation S g seed_s).shape
  · exact (a2b_rkAlias_false_of_shape_eq hreach hskRel hst hc hfind hcons hsk hshape).elim
  · have hst_avail := Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r (ms₀ ++ pre)
      (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
    exact (hnc (a2b_rkAliasShapeNeExcl r S g (ms₀ ++ pre) acc t
      ⟨msg, hparse, hver, seed_s, a2b_mem_skippedSeedsFor hsk,
        TR.RecvDecStepTiePure.a2b_skippedSeed_hmac hreach hsk, pqSalt, st,
        hst_avail, hmac_eq, c, hc, seed_c, c', hfind, hγrk, hcons, hγ, hshape⟩)).elim

/-! ## Per-Move `SkippedInstallByteFresh` and Clean-Read / Seed Dischargers -/

variable (interpretation : ExternInterpretation)

theorem rcv_accBlk_has_accept (body : HwBytes) (mid : List MachineEvent) (sm : StateAndMessage) :
    ∃ e ∈ rcvAccBlk body mid sm, eventKind e = .accept :=
  ⟨.accept sm.message,
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩

/-- No-ratchet `Move.decrypt` step preserves `SkippedInstallByteFresh`. -/
theorem rcv_skippedInstallByteFresh_decrypt_noRatchet
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {p : Participant} {stateIdx msgIdx pqIdx : Nat}
    {spqrMsgIdx : UInt32} {wrapped : Bool} {acc : List MachineEvent} {body : HwBytes}
    {sm : StateAndMessage}
    (hB : XplBlock interpretation r₀ S who g ms₀
      (pre ++ .decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc
      (rcvAccBlk body [] sm))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hBF : TR.SkippedInstallByteFresh interpretation S g r₀ (ms₀ ++ pre)) :
    TR.SkippedInstallByteFresh interpretation S g r₀
      (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) := by
  let ms := ms₀ ++ pre
  obtain ⟨st, t, msg, c, c', seed, spqr', key, pqSalt, ptTerm, hst, hmsg, hparse, hver, _,
      hfind, _, hcons, hspqr, hpqSalt, hmac_eq, hdec, _⟩ :=
    noRatchet_of_matched (a2b_block_vis hB hpre hpost)
      (fun d hd => by rcases hd with _ | ⟨_, _ | ⟨_, hd⟩⟩ <;> first | (intro h; cases h) | cases hd)
      (rcv_accBlk_has_accept body [] sm)
  let tr₀ := runTraceMoves r₀ ms
  let tr_k := tr₀.append (⟨key⟩ : DY.Network.ExecEntryT)
  have htr_post : runTraceMoves r₀ (ms ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) =
      TR.RecvDec.decTailTr tr_k p stateIdx st c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter := by
    rw [TR.runTrace_snoc]
    exact TR.RecvDec.decrypt_next_noRatchet_eq hst hmsg hparse hver hfind hcons hspqr hpqSalt hmac_eq hdec
  have hno_new : ∀ s' pk' n' seed' rIdx' src' i',
      tr_k.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' →
      tr₀.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') i' := fun _ _ _ _ _ _ _ hl => by
    rw [DY.Trace.EventLoggedAt_eq_1] at hl ⊢; dsimp only [tr_k] at hl
    rwa [TR.RecvDec.at?_append_non_entry _ _ rfl] at hl
  have hst_pre : ∀ {p₀ st₀ src}, src < tr₀.length →
      TR.TRStateStoredAt p₀ st₀ src
        (TR.RecvDec.decTailTr tr_k p stateIdx st c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter) →
      TR.TRStateStoredAt p₀ st₀ src tr₀ := fun hlt ht =>
    TR.trStateStoredAt_of_le_of_lt (by
      rw [← htr_post, TR.runTrace_snoc]; exact TR.le_runMoves_fst [_] tr₀) hlt ht
  have hstH : TR.TRStateStoredAt p st stateIdx tr_k := by
    change (tr_k.at? stateIdx : Option TieStEntry) = some ⟨⟨p, st⟩⟩
    dsimp only [tr_k]; rw [TR.RecvDec.at?_append_non_entry _ _ rfl]
    exact TR.FreshSigma.at?_eq_some_of_getLocalState_some hst
  intro s' pk' n' seed' rIdx' src' i' p₀ st₀ c₀ hlog hst₀ hrc c_m hc_m
  rw [htr_post] at hlog hst₀
  exact TR.skippedInstallByteFresh_decTailTr_of_findRecvChain_some interpretation S g r₀ ms
    (Trace.append_le tr₀ _) hno_new hst_pre hstH hfind
    (RpkCli.Skr.skippedKeySrcLt_runTrace r₀ ms) hBF s' pk' n' seed' rIdx' src' i' p₀ st₀ c₀
    hlog hst₀ hrc c_m hc_m

private theorem rcv_byteFresh_new_of_no_binChain {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {st : TRState} {sess : Session (List (BitVec 8))}
    {msg : TRSignalMsg} {m_bin : SignalMessage}
    (hrel_sess : TR.StateRel interpretation S g st (sessionToRecordRec sess))
    (hrc_none : ∀ rc ∈ sess.state.receiverChains, rc.senderRatchetKey ≠ m_bin.senderRatchetKey)
    (hrk_m : gamma interpretation S g msg.ratchetKey = m_bin.senderRatchetKey.bytes.toList) :
    ∀ c_m ∈ st.recv,
      gamma interpretation S g c_m.ratchetKey ≠ gamma interpretation S g msg.ratchetKey := by
  have hTheir : m_bin.senderRatchetKey = ⟨vec32 (gamma interpretation S g msg.ratchetKey)⟩ :=
    (publicKey_eq_vec32_of_toList_eq hrk_m.symm).1
  intro c_m hc_m hγ_eq
  have hmem : serializedKey (gamma interpretation S g c_m.ratchetKey) ∈
      (sessionToRecordRec sess).current.receiverChains.map ChainRec.senderRatchetKey := by
    rw [RecvHistStep.map_senderRatchetKey_of_stateRel hrel_sess, List.map_map]
    exact List.mem_map_of_mem (f := serializedKey ∘ fun c : RecvChain =>
      gamma interpretation S g c.ratchetKey) hc_m
  dsimp only [sessionToRecordRec, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec] at hmem
  rw [List.map_map] at hmem
  obtain ⟨rc, hrcMem, hSrk⟩ := List.mem_map.mp hmem
  have hSrk' : 5#8 :: rc.senderRatchetKey.bytes.toList =
      5#8 :: gamma interpretation S g c_m.ratchetKey := hSrk
  have htoList : rc.senderRatchetKey.bytes.toList = gamma interpretation S g msg.ratchetKey := by
    injection hSrk' with _ htl; rwa [hγ_eq] at htl
  exact hrc_none rc hrcMem ((publicKey_eq_vec32_of_toList_eq htoList).1.trans hTheir.symm)

/-- DH-ratchet `Move.decrypt` step under `PureRcvAcceptCall` preserves `SkippedInstallByteFresh`. -/
theorem rcv_skippedInstallByteFresh_decrypt_ratchet₂
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {j : Nat} {p : Participant} {records : Participant → Option HwBytes}
    {sent accepted : List HwBytes} {opkUsed : Bool} {acc : List MachineEvent}
    {rec body rngBytes : HwBytes} {sm : StateAndMessage} {g : Ghost} {ms₀ pre post : List Move}
    {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    (hC : PureRcvAcceptCall interpretation r₀ S who ok j p records sent accepted opkUsed acc
      [.rng rngBytes] rec body sm)
    (hB : XplBlock interpretation r₀ S who g ms₀
      (pre ++ .decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc
      (rcvAccBlk body [.rng rngBytes] sm))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hcurR : RcvCurrentRead interpretation r₀ S g (ms₀ ++ pre) body
      (.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped))
    (hrr : PureCRecRel interpretation r₀ S g (ms₀ ++ pre) p rec)
    (hrole : RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)))
    (hBF : TR.SkippedInstallByteFresh interpretation S g r₀ (ms₀ ++ pre)) :
    TR.SkippedInstallByteFresh interpretation S g r₀
      (ms₀ ++ pre ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) := by
  let ms := ms₀ ++ pre
  have hrng_blk : MachineEvent.rng rngBytes ∈ rcvAccBlk body [.rng rngBytes] sm := by
    simp [rcvAccBlk]
  obtain ⟨_, st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
      hst, hmsg, hparse, hver, hfind, hlow, hcons, hspqr, hpqSalt, hmac_eq, hdec, _⟩ :=
    ratchet_of_matched (a2b_block_vis hB hpre hpost) hrng_blk
      (rcv_accBlk_has_accept body [.rng rngBytes] sm)
  obtain ⟨g_rw, coins, _, hwire, hcanon_q, hmid_cases, _, heval_u⟩ := hC.heval
  obtain ⟨body', m_bin, _, hwire', htry, _, _⟩ :=
    TR.PureRecvEval.pureEvalRecvWireWithCoinsW_some_inv heval_u
  have hb_eq : body' = body := List.cons.inj (hwire'.symm.trans hwire) |>.2
  subst hb_eq
  have hdraws : TR.PureRecvEval.pureDrawsCoins (cryptoOf' interpretation) g_rw.sess.state
      m_bin.senderRatchetKey = true :=
    hmid_cases.elim (fun ⟨_, hmid, _⟩ => nomatch hmid) (fun ⟨_, _, _, _, hdr⟩ => hdr m_bin htry)
  have hfind_bin := (TR.PureRecvEval.pureDrawsCoins_cases _ _ _ hdraws).1
  have hci := findReceiverChainKey_ok_none (ratchetStateOf g_rw.sess.state) m_bin.senderRatchetKey hfind_bin
  have hrc_none : ∀ rc ∈ g_rw.sess.state.receiverChains, rc.senderRatchetKey ≠ m_bin.senderRatchetKey := by
    intro rc hMem hEq
    unfold RatchetState.findReceiverChainIndex at hci
    have hFalse := List.findIdx?_eq_none_iff.mp hci rc hMem; simp [hEq] at hFalse
  have ⟨Z, hrsi⟩ : ∃ Z, PureTRRecordStateInv interpretation r₀ S Z g ms
      (fun q => if q = p then some rec else none) :=
    hrr.elim (fun h => ⟨_, h⟩) fun ⟨hp, hpend⟩ =>
      ⟨_, trRecordStateInv_pend_of_aliceInitPending hp hpend⟩
  obtain ⟨_, hrel_sess, _, _, _, _, _⟩ :=
    a2b_unpack_pre_state hrsi (by simp) hrole hst hcurR.1 hcanon_q
  obtain ⟨_, hrk_m, _, _, _⟩ := ((hcurR.2 t hmsg).2.2.2 msg hparse).2.2.2 m_bin htry
  have hByteFresh_new := rcv_byteFresh_new_of_no_binChain interpretation (r₀ := r₀) (ms := ms)
    hrel_sess hrc_none hrk_m
  let tr₀ := runTraceMoves r₀ ms
  let st1 := (RecvDec.trDhRatchetState st msg.ratchetKey tr₀.length).1
  let c_new := (RecvDec.trDhRatchetState st msg.ratchetKey tr₀.length).2
  let tr_pre := RecvDec.decRatchetPreTr tr₀ p st1 msg.ratchetKey key
  let T := RecvDec.decTailTr tr_pre p stateIdx st1 c_new c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter
  have htr : runTraceMoves r₀ (ms ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) = T := by
    rw [runTrace_snoc]
    exact RecvDec.decrypt_next_ratchet_eq hst hmsg hparse hver hfind hlow hcons hspqr hpqSalt hmac_eq hdec
  have hle : tr₀ ≤ T := DY.Trace.le_trans _ _ _
    (le_decRatchetPreTr _ _ _ _ _) (le_decTailTr _ _ _ _ _ _ _ _ _ _ _ _)
  intro s pk n' seed' rIdx src i p₀ st_src c₀ hev hsrc hrcf
  rw [htr] at hev hsrc
  rcases eventLoggedAt_decTailTr_skippedKeyStored hev with hev_pre | ⟨rfl, hsrc_eq⟩
  · have hev₀ := eventLoggedAt_decRatchetPreTr_skippedKeyStored hev_pre
    have hlt_src := RpkCli.Skr.skippedKeySrcLt_runTrace r₀ ms s pk n' seed' rIdx src i hev₀
    exact hBF s pk n' seed' rIdx src i p₀ st_src c₀ hev₀
      (trStateStoredAt_of_le_of_lt hle hlt_src hsrc) hrcf
  · subst hsrc_eq
    have hat₀ : TR.TRStateStoredAt p st src tr₀ := FreshSigma.at?_eq_some_of_getLocalState_some hst
    have hlt_idx : src < tr₀.length := by
      have hlen := Trace.at?_eq_some_implies_length_le (EntryT := TieStEntry) tr₀ src
      change (tr₀.at? src : Option TieStEntry) = some _ at hat₀; rwa [hat₀] at hlen
    have heq : (some ⟨⟨p, st⟩⟩ : Option TieStEntry) = some ⟨⟨p₀, st_src⟩⟩ :=
      hat₀.symm.trans (trStateStoredAt_of_le_of_lt hle hlt_idx hsrc)
    injection heq with h1; injection h1 with h2; injection h2 with _ hst_eq; subst hst_eq
    exact hByteFresh_new

/-- Combined per-move `SkippedInstallByteFresh` step under `PureRcvAcceptCall`. -/
theorem rcv_skippedInstallByteFresh_step₂
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {j : Nat} {p : Participant} {records : Participant → Option HwBytes}
    {sent accepted : List HwBytes} {opkUsed : Bool} {mid acc : List MachineEvent}
    {rec body : HwBytes} {sm : StateAndMessage} {g : Ghost} {ms₀ pre post : List Move} {m : Move}
    (hC : PureRcvAcceptCall interpretation r₀ S who ok j p records sent accepted opkUsed acc mid
      rec body sm)
    (hB : XplBlock interpretation r₀ S who g ms₀ (pre ++ m :: post) acc (rcvAccBlk body mid sm))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre) (hm : DecryptBy p m)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hcurR : RcvCurrentRead interpretation r₀ S g (ms₀ ++ pre) body m)
    (hrr : PureCRecRel interpretation r₀ S g (ms₀ ++ pre) p rec)
    (hrole : RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)))
    (hBF : TR.SkippedInstallByteFresh interpretation S g r₀ (ms₀ ++ pre)) :
    TR.SkippedInstallByteFresh interpretation S g r₀ (ms₀ ++ pre ++ [m]) := by
  cases m with
  | decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped =>
    exact RpkCli.Skr.skippedInstallByteFresh_decryptSkipped' interpretation S g r₀ (ms₀ ++ pre)
      me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped hBF
  | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
    have hme : me = p := hm; subst hme
    rcases hC.hmid with rfl | ⟨_, _, rfl⟩
    · exact rcv_skippedInstallByteFresh_decrypt_noRatchet interpretation hB hpre hpost hBF
    · exact rcv_skippedInstallByteFresh_decrypt_ratchet₂ interpretation hC hB hpre hpost hcurR
        hrr hrole hBF
  | _ => nomatch hm

/-- Under `CleanBy` on the extended trace, `RcvCurrentRead` holds at `ms₀ ++ pre`. -/
theorem rcv_currentRead_of_clean_pure {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost} {ms₀ pre post : List Move} {m : Move}
    {acc mid : List MachineEvent} {body : HwBytes} {sm : StateAndMessage}
    (hc : CleanBy interpretation r S who ok g (ms₀ ++ (pre ++ m :: post))
      (acc ++ rcvAccBlk body mid sm))
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc (rcvAccBlk body mid sm))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post) :
    RcvCurrentRead interpretation r S g (ms₀ ++ pre) body m := by
  have hcur := TR.rcvCurrentSnapshot_of_xplBlock hB hpre hpost (rcv_accBlk_has_accept body mid sm)
  cases m <;> first | exact trivial | exact ⟨hcur, fun _ ht => rcv_rep_of_clean interpretation hc hB hpre hpost ht⟩

/-- Discharges `A2bCrossSeedExcl` via `MacTagForgeryOrCollision`. -/
theorem rcv_hcross_pure {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} :
    A2bCrossSeedExcl interpretation r S g ms acc := by
  intro t ⟨msg, hparse, hver, seed, hseed_mem, salt, st₀, hst₀_av, hfind₀, hmac_eq,
    st, hst_av, c, hc, seed', c', hγrk, hcons, hγ, k, hk, hmacγ⟩
  unfold skippedSeedsFor at hseed_mem
  obtain ⟨idx, _, hidx_ev⟩ := List.mem_filterMap.mp hseed_mem
  cases hget : (runTraceMoves r ms).getEventAt TREvent idx with
  | none => simp [hget] at hidx_ev
  | some ev =>
    rw [hget] at hidx_ev
    cases ev with
    | SkippedKeyStored s pk n seed₀ rIdx src =>
      dsimp only at hidx_ev; split at hidx_ev
      · next hcond =>
        injection hidx_ev with hseed_eq; subst hseed_eq
        rcases hcond with ⟨rfl, rfl⟩
        have hev : (runTraceMoves r ms).EventLoggedAt
            (TREvent.SkippedKeyStored s msg.ratchetKey msg.counter seed₀ rIdx src) idx := by
          rwa [DY.Trace.EventLoggedAt_eq_getEventAt]
        exact Symbolic.Swarm.Stage1Trials.RecvCollision.of_ownSaltMacCollision hparse
          (Symbolic.Swarm.Stage1Trials.MacTagForgeryOrCollision.of_crossSeedTerm_exact
            (Symbolic.Swarm.Stage1Trials.whisperTrials_mem_of_byteChain_some
              hver hst_av hc hγrk hcons) rfl hk hmacγ
            (Symbolic.Swarm.Stage1Trials.whisperTrials_mem_of_skippedKeyStored
              (interpretation := interpretation) (S := S) (g := g)
              hver hst₀_av hfind₀ hev rfl) rfl hγ hmac_eq)
      · cases hidx_ev
    | _ => cases hidx_ev

/-- Discharges `A2bSeedShapeEqRes` from `XplBlock` via `a2b_sameOrigin_seed_eq_core`. -/
theorem rcv_hshapeEq_pure {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant}
    {g : Ghost} {ms₀ pre : List Move} {m : Move} {post : List Move}
    {acc mid : List MachineEvent} {body : HwBytes} {sm : StateAndMessage}
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc (rcvAccBlk body mid sm)) :
    A2bSeedShapeEqRes interpretation r S g (ms₀ ++ pre) acc := by
  have hreach : TR.G1.ReachableTrace (runTraceMoves r (ms₀ ++ pre)) :=
    (a2b_modelRun_pre hB).2.2.1.1
  intro p₀ _ st c c' _ msg skIdx rIdx_s srcIdx seed_s seed_c _ _
    hst _ _ hfind _ _ _ _ hsk _ hcons _ hsh
  obtain ⟨_, _, _, st₀, c₀, _, _, _, _, _, _, hc₀_rk, _, hc₀_seed, _, _, hst₀, _, hdisj⟩ :=
    TR.RecvDecStep.skippedPkLineage_of_reachable hreach skIdx (st.sessionInfo p₀) msg.ratchetKey
      msg.counter seed_s rIdx_s srcIdx hsk
  exact (a2b_sameOrigin_seed_eq_core interpretation S g hreach
    (TR.G1.Spine.recvLinkStored_of_reachable hreach)
    (fun h₁ h₂ hd => (TR.G1.trStateStoredAt_rk_eq_of_dhs_eq hreach h₁ h₂ hd).1)
    hst hfind hcons hsk hsh hst₀ hc₀_rk hc₀_seed
    (hdisj.imp id (Or.imp id fun ⟨_, _, hr, hi⟩ => ⟨hr, hi⟩))).1

end Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
