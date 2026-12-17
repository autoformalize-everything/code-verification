/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Hooks2.BridgeXPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.SendSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SkippedSeedLineage -- proof-setup: allow-public-import
import Batteries.Data.UInt
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep
import Symbolic.Proofs.Swarm.CREF.TR.G1.RatchetDHRkSwapPeelTR
import Symbolic.Proofs.Swarm.CREF.TR.PureRecvStepBridge
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainLeafA
import Symbolic.Proofs.Swarm.CREF.TR.ByteChainReselect.C16
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.SharedHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure

/-!
# Whisper Receive Base Helpers, Branch Exclusions, Same-Origin Seed Pinning, and Shape Bridges

Consolidates `RcvCurrentRead`, cached-skip trace/invariant lemmas, `pureTrSlotsPend` bridges,
shared pre-state unpacking, same-session `gamma'` shape seed pinning
(`a2b_sameOrigin_seed_eq_core`), branch-mismatch exclusions, and `a2b_skStepSeedEq_of_shapeRes`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv

/-- Current-snapshot and `recvRepresentations` premise for a decrypt move `m` at `ms`. -/
@[expose] def RcvCurrentRead (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (body : HwBytes) : Move → Prop
  | m@(.decrypt _ stateIdx ..) =>
      TripleRatchet.isCurrentSnapshot (runTraceMoves r ms) stateIdx = true ∧
      ∀ t, rcvMoveTerm (runTraceMoves r ms) m = some t →
        t ∈ recvRepresentations interpretation r S g ms body
  | m@(.decryptSkipped _ stateIdx ..) =>
      TripleRatchet.isCurrentSnapshot (runTraceMoves r ms) stateIdx = true ∧
      ∀ t, rcvMoveTerm (runTraceMoves r ms) m = some t →
        t ∈ recvRepresentations interpretation r S g ms body
  | _ => True

theorem a2b_quietPre {r : ProtocolSetup} {ms₀ pre : List Move}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre) :
    PureXplQuiet.QuietExt (runTraceMoves r ms₀) (runTraceMoves r (ms₀ ++ pre)) := by
  rw [TR.runTrace_append]
  exact PureXplQuiet.quietExt_of_movesFrom _ pre
    (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)

theorem a2b_quietPost {r : ProtocolSetup} {ms₀ pre post : List Move} {m : Move}
    (hpost : MovesFrom InvisibleNoEffect
      (m.next (runMoves pre (runTraceMoves r ms₀)).1) post) :
    PureXplQuiet.QuietExt (runTraceMoves r (ms₀ ++ pre ++ [m]))
      (runTraceMoves r (ms₀ ++ (pre ++ m :: post))) := by
  rw [show ms₀ ++ (pre ++ m :: post) = ms₀ ++ pre ++ [m] ++ post by simp,
    TR.runTrace_append (ms₁ := ms₀ ++ pre ++ [m]),
    TR.runTrace_snoc, TR.runTrace_append]
  exact PureXplQuiet.quietExt_of_movesFrom _ post
    (movesFrom_mono (fun _ _ h => h.2) _ _ hpost)

end Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure

namespace Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure

open Symbolic.Swarm.CREF.TR hiding SpqrSem
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep

cref_open

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet (computeMac messageVersion)
open DY.Libsignal.TripleRatchet
open CryptoVerification.E2E CryptoVerification.E2E.InMem
open CryptoVerification.E2E.Record CryptoVerification.E2E.RecordX
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry
  at?_append_of_lt at?_eq_none_of_le trace_snoc_at_length trace_append_at_length
  at?_append_non_entry isCurrentSnapshot_append_non_st logSkippedKeysTr
  logSkippedKeysTr_length at?_trEntry_logSkippedKeysTr_lt decTailTr
  decTailTr_length at?_trEntry_decTailTr_lt run_bind_fst run_bind_snd
  getLocalState_fst

theorem a2b_runTrace_decryptSkipped
    {r₀ : ProtocolSetup} {ms : List Move} {p : Participant}
    {stateIdx msgIdx skIdx pqIdx rIdx srcIdx : Nat}
    {spqrMsgIdx : UInt32} {wrapped : Bool}
    {st : TRState} {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st)
    (hmsg : (runTraceMoves r₀ ms).getMessageSentAt msgIdx = some t)
    (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion)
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
    (hfind : (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true) :
    runTraceMoves r₀
        (ms ++ [.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped]) =
      decSkippedTr (runTraceMoves r₀ ms) p stateIdx skIdx rIdx srcIdx st
        msg.ratchetKey seed key pqSalt ptTerm spqr' msg.counter := by
  rw [runTrace_snoc]
  exact decryptSkipped_next_eq hst hmsg hparse hver hsk hunused hspqr hpqSalt
    hmac_eq hdec hfind

theorem a2b_trNsBound_decSkipped
    {r₀ : ProtocolSetup} {ms : List Move} {sent : List HwBytes} {m : Move}
    {p : Participant} {stateIdx skIdx rIdx srcIdx : Nat} {st : TRState}
    {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    (hns : TRNsBound r₀ ms sent)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st)
    (htr : runTraceMoves r₀ (ms ++ [m]) =
      decSkippedTr (runTraceMoves r₀ ms) p stateIdx skIdx rIdx srcIdx st
        pk seed key pqSalt ptTerm spqr' n) :
    TRNsBound r₀ (ms ++ [m]) sent := by
  let tr2 := (((runTraceMoves r₀ ms).append (⟨key⟩ : Network.ExecEntryT)).append
    (⟨TREvent.SkippedKeyUsed (st.sessionInfo p) skIdx⟩ : TREntry)).append
    (⟨TREvent.Received p st.peer pk n ptTerm⟩ : TREntry)
  let tr_mid := tr2.append
    (⟨TREvent.MessageKey (st.sessionInfo p) .receiver seed pqSalt n rIdx stateIdx⟩ : TREntry)
  refine trNsBound_of_append_stEntry (tr₀ := tr_mid) (me := p)
    (st' := { st with spqr := spqr' }) htr (fun i => ?_) (hns p stateIdx st hst) hns
  dsimp only [tr_mid, tr2]
  rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
      at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl]

/-- Establishes `PureTRRecordStateInv` for the singleton table at `p` after `decSkippedTr`. -/
theorem a2b_trRecordStateInv_decSkipped_single
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : SpqrSem} {Z : PureTRSlots} {g : Ghost} {ms : List Move} {m : Move}
    {p : Participant} {stateIdx skIdx rIdx srcIdx : Nat}
    {st : TRState} {rec' : RecordRec} {newBytes : HwBytes}
    {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    (hp_mem : p = r₀.alice ∨ p = r₀.bob)
    (htr : runTraceMoves r₀ (ms ++ [m]) =
      decSkippedTr (runTraceMoves r₀ ms) p stateIdx skIdx rIdx srcIdx st
        pk seed key pqSalt ptTerm spqr' n)
    (hnew : newBytes = recordBytes rec')
    (hrel' : StateRel interpretation S g { st with spqr := spqr' } rec')
    (hsk' : ∀ c_k ∈ rec'.current.receiverChains, ∀ k ∈ c_k.messageKeys,
        ∃ pk_k rIdx_k srcIdx_k skIdx_k seed_k,
          (runTraceMoves r₀ (ms ++ [m])).EventLoggedAt
            (TREvent.SkippedKeyStored (st.sessionInfo p) pk_k
              (UInt32.ofBitVec k.1) seed_k rIdx_k srcIdx_k) skIdx_k ∧
          !skippedKeyUsedB (runTraceMoves r₀ (ms ++ [m])) skIdx_k ∧
          !receiverKeyUsedB (runTraceMoves r₀ (ms ++ [m])) (st.sessionInfo p)
            seed_k (UInt32.ofBitVec k.1) rIdx_k ∧
          gamma interpretation S g seed_k = k.2 ∧
          c_k.senderRatchetKey = serializedKey (gamma interpretation S g pk_k) ∧
          (findRecvChain st.toDRState.recv pk_k).isSome = true)
    (hcanon' : newBytes.length < 2 ^ 32 - 2 ^ 20 → Z.canon p newBytes)
    (hks : TRKeyShape interpretation S g st)
    (hnd' : (rec'.current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
      (∀ c_k ∈ rec'.current.receiverChains, (c_k.messageKeys.map Prod.fst).Nodup) ∧
      ∀ c_k ∈ rec'.current.receiverChains, ∀ k ∈ c_k.messageKeys,
        ∃ ck, c_k.chainKey = some ck ∧ k.1 < ck.1) :
    PureTRRecordStateInv interpretation r₀ S Z g (ms ++ [m])
      (fun q => if q = p then some newBytes else none) := by
  intro q b hqb
  by_cases hqp : q = p
  · subst hqp
    simp only [↓reduceIte, Option.some.injEq] at hqb
    subst hqb
    refine ⟨hp_mem, rec', { st with spqr := spqr' }, (runTraceMoves r₀ ms).length + 4,
      hnew, ?_, ?_, hrel', hsk', hcanon',
      (trKeyShape_with_spqr_g1 interpretation S g st spqr').mpr hks, hnd'⟩
    · rw [htr]; exact getLocalState_decSkippedTr_last_g1 ..
    · rw [htr]; exact isCurrentSnapshot_decSkippedTr_last_g1 ..
  · simp only [hqp, ↓reduceIte] at hqb; cases hqb

/-- Preserves skipped-key ghost invariants across `decSkippedTr` for any unconsumed triple. -/
theorem a2b_hsk'_decSkipped
    {interpretation : ExternInterpretation} {S : SpqrSem} {g : Ghost}
    {tr : ExecTrace} {p : Participant} {stateIdx skIdx rIdx srcIdx : Nat} {st : TRState}
    {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {ctr : UInt32}
    {pk_k seed_k : DY.Bytes} {rIdx_k srcIdx_k skIdx_k : Nat}
    {k : BitVec 32 × HwBytes} {srk : HwBytes}
    (hsk : (tr.at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p) pk ctr seed rIdx srcIdx⟩)
    (hlog : tr.EventLoggedAt
      (TREvent.SkippedKeyStored (st.sessionInfo p) pk_k
        (UInt32.ofBitVec k.1) seed_k rIdx_k srcIdx_k) skIdx_k)
    (hsu : (!skippedKeyUsedB tr skIdx_k) = true)
    (hru : (!receiverKeyUsedB tr (st.sessionInfo p) seed_k
      (UInt32.ofBitVec k.1) rIdx_k) = true)
    (hgam : gamma interpretation S g seed_k = k.2)
    (hpk_ser : srk = serializedKey (gamma interpretation S g pk_k))
    (hfind_k : (findRecvChain st.toDRState.recv pk_k).isSome = true)
    (hne : ¬ (seed = seed_k ∧ ctr = UInt32.ofBitVec k.1 ∧ rIdx = rIdx_k)) :
    let tr_post := decSkippedTr tr p stateIdx skIdx rIdx srcIdx st
      pk seed key pqSalt ptTerm spqr' ctr
    tr_post.EventLoggedAt (TREvent.SkippedKeyStored (st.sessionInfo p) pk_k
      (UInt32.ofBitVec k.1) seed_k rIdx_k srcIdx_k) skIdx_k ∧
    (!skippedKeyUsedB tr_post skIdx_k) = true ∧
    (!receiverKeyUsedB tr_post (st.sessionInfo p) seed_k
      (UInt32.ofBitVec k.1) rIdx_k) = true ∧
    gamma interpretation S g seed_k = k.2 ∧
    srk = serializedKey (gamma interpretation S g pk_k) ∧
    (findRecvChain st.toDRState.recv pk_k).isSome = true := by
  intro tr_post
  have hsk_ne : skIdx ≠ skIdx_k := by
    intro hEq; subst hEq
    have hlog_at := (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hlog
    rw [hsk] at hlog_at
    injection hlog_at with hEntry; injection hEntry with hEv
    injection hEv with _ _ hCtr hSeed hRIdx _
    exact hne ⟨hSeed, hCtr, hRIdx⟩
  have hsu' : skippedKeyUsedB tr skIdx_k = false := by simpa using hsu
  have hru' : receiverKeyUsedB tr (st.sessionInfo p) seed_k
      (UInt32.ofBitVec k.1) rIdx_k = false := by simpa using hru
  refine ⟨?_, ?_, ?_, hgam, hpk_ser, hfind_k⟩
  · exact eventLoggedAt_decSkippedTr_of_old_g1 tr p stateIdx skIdx rIdx srcIdx st
      pk seed key pqSalt ptTerm spqr' ctr _ hlog
  · dsimp only [tr_post]; rw [skippedKeyUsedB_decSkippedTr_g1]; simp [hsk_ne, hsu']
  · dsimp only [tr_post]; rw [receiverKeyUsedB_decSkippedTr_g1]; simp [hne, hru']

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure

namespace Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure

open Symbolic.Swarm.CREF.TR hiding TRStateStoredAt
  kemDecap_eq_some_iff mem_availableStates_of_trStateStoredAt
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPureRcv
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.CliPureRcv.TR
open Symbolic.Swarm.CREF.CliPureRcv.TRPure
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding SpqrSem StEntry TREntry
open Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepPure
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt

cref_open
cref_open_tr
attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

open DY DY.Comparse DY.Literal DY.Libsignal DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys pqxdhKdf)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Refinement (sha256CompressFunction ExternCryptoLawsHold)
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
open Swarm.Phase0WholeFunctionBridge
  (sessionToRecordRec sessionToSessionRec receiverChainToChainRec)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoins
  (stateRel_sessionToRecordRec_extract_TR gamma_trMsgKeys_eq_generateKeys gamma_computeMac_tr
   recordBytes_sessionToRecordRecPending_eq_encodeRecord_64
   encSession_length_le_encodeRecord pqRatchetState_length_le_encSession)
open Symbolic.Swarm.CREF.TR.G1 Symbolic.Swarm.CREF.TR.G1.Spine
open Symbolic.Swarm.TRREF.SpqrSemOf (saltToBytes spqrModelOf)
open Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompKeyInversion Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Swarm.COMPOSED.CompRatchet
open Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval (pureEvalRecvWireWithCoinsW)
open Symbolic.Swarm.CREF.TR.Pure (slots_NonEmptyV1Q slots_RecordCanonical_Q)

abbrev StEntry := Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.StEntry
abbrev TREntry := Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.TREntry

private theorem a2b_not_lt_of_current {tr : ExecTrace} {p : Participant} {a b : Nat}
    {sa sb : TRState}
    (ha : (tr.at? a : Option (PersistentGlobalState.State.ExecEntryT
      (PersistentLocalState.LocalState TRState))) = some ⟨⟨p, sa⟩⟩)
    (hb : (tr.at? b : Option (PersistentGlobalState.State.ExecEntryT
      (PersistentLocalState.LocalState TRState))) = some ⟨⟨p, sb⟩⟩)
    (hca : isCurrentSnapshot tr a = true)
    (hinit : sa.initiator = sb.initiator) : ¬ a < b := by
  intro hlt
  have hblt : b < tr.length := by
    by_contra hge
    have hnone : (tr.at? b : Option (PersistentGlobalState.State.ExecEntryT
        (PersistentLocalState.LocalState TRState))) = none := by
      simp only [Trace.at?, hge, ↓reduceDIte]
    rw [hnone] at hb; cases hb
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hca
  rw [ha] at hca
  have hmem : b ∈ List.range' (a + 1) (tr.length - (a + 1)) :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hall := List.all_eq_true.mp hca b hmem
  rw [hb] at hall
  simp [hinit] at hall

/-- Two current snapshots of `p` with the same role have the same trace index. -/
theorem a2b_currentSnapshot_unique {tr : ExecTrace} {p : Participant} {i j : Nat}
    {st₁ st₂ : TRState}
    (h₁ : ((PersistentLocalState.getLocalState p i : Traceful TRState).run tr).1 = some st₁)
    (h₂ : ((PersistentLocalState.getLocalState p j : Traceful TRState).run tr).1 = some st₂)
    (hc₁ : isCurrentSnapshot tr i = true) (hc₂ : isCurrentSnapshot tr j = true)
    (hinit : st₁.initiator = st₂.initiator) : i = j := by
  have ha₁ := FreshSigma.at?_eq_some_of_getLocalState_some h₁
  have ha₂ := FreshSigma.at?_eq_some_of_getLocalState_some h₂
  rcases lt_trichotomy i j with h | h | h
  · exact absurd h (a2b_not_lt_of_current ha₁ ha₂ hc₁ hinit)
  · exact h
  · exact absurd h (a2b_not_lt_of_current ha₂ ha₁ hc₂ hinit.symm)

theorem a2b_currentSnapshot_unique_of_role {r : ProtocolSetup} {tr : ExecTrace}
    {p : Participant} {i j : Nat} {st₁ st₂ : TRState} (hrole : RoleSnapshots r tr)
    (h₁ : ((PersistentLocalState.getLocalState p i : Traceful TRState).run tr).1 = some st₁)
    (h₂ : ((PersistentLocalState.getLocalState p j : Traceful TRState).run tr).1 = some st₂)
    (hc₁ : isCurrentSnapshot tr i = true) (hc₂ : isCurrentSnapshot tr j = true) : i = j :=
  a2b_currentSnapshot_unique h₁ h₂ hc₁ hc₂
    ((hrole p st₁ i (FreshSigma.at?_eq_some_of_getLocalState_some h₁)).trans
      (hrole p st₂ j (FreshSigma.at?_eq_some_of_getLocalState_some h₂)).symm)

theorem a2b_invisible_vis_nil :
    ∀ (δ : List Move) (tr : ExecTrace),
      MovesFrom InvisibleNoEffect tr δ → (runMoves δ tr).2 = []
  | [], _, _ => rfl
  | m :: δ, tr, ⟨⟨hv, _⟩, hδ⟩ => by
      rw [runMoves_cons_snd, hv, a2b_invisible_vis_nil δ (m.next tr) hδ, List.nil_append]

/-- The active move `m` between invisible `pre` and `post` matches `blk`. -/
theorem a2b_block_vis {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {m : Move} {acc blk : List MachineEvent}
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      (m.next (runMoves pre (runTraceMoves r ms₀)).1) post) :
    List.Forall₂ (EventMatchesEntry interpretation r S g) blk
      (m.vis (runTraceMoves r (ms₀ ++ pre))) := by
  have hm := hB.matched
  rw [b5_runMoves_append_snd, a2b_invisible_vis_nil pre _ hpre, List.nil_append,
    runMoves_cons_snd, a2b_invisible_vis_nil post _ hpost, List.append_nil] at hm
  rwa [TR.runTrace_append]

/-- Under `StateRel` with nodup ratchet keys, equal `gamma` pins the receiver chain. -/
theorem a2b_recvChain_eq_of_gamma {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {rec : RecordRec} (hrel : StateRel interpretation S g st rec)
    (hnd : (rec.current.receiverChains.map ChainRec.senderRatchetKey).Nodup)
    {c₁ c₂ : RecvChain} (h₁ : c₁ ∈ st.recv) (h₂ : c₂ ∈ st.recv)
    (hγ : gamma interpretation S g c₁.ratchetKey = gamma interpretation S g c₂.ratchetKey) :
    c₁ = c₂ :=
  List.inj_on_of_nodup_map (RecvHistStep.recvRk_nodup_of_stateRel hrel hnd) h₁ h₂ hγ

/-! ## Shared Pre-State Unpacking and `recordBytes` Encoding -/

private theorem nodup_senderRatchetKey_of_rec {sess : Session (List (BitVec 8))}
    (hnd : ((sessionToRecordRec sess).current.receiverChains.map
      ChainRec.senderRatchetKey).Nodup) :
    (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup := by
  have hmap : (sessionToRecordRec sess).current.receiverChains.map ChainRec.senderRatchetKey =
      (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).map PublicKey.serialize := by
    dsimp only [sessionToRecordRec, sessionToSessionRec]
    rw [List.map_map, List.map_map]; rfl
  exact List.Nodup.of_map PublicKey.serialize (hmap ▸ hnd)

/-- Unpacks `PureTRRecordStateInv` at `(p, stateIdx, st, recBytes)` into session-level
`StateRel`, skipped-key invariants, `TRKeyShape`, `RecordChainsWF3`, nodup receiver
keys, and `pqRatchetState = gamma st.spqr`. -/
theorem a2b_unpack_pre_state {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {Z : PureTRSlots} {g : Ghost}
    {ms : List Move} {records : Participant → Option HwBytes}
    {p : Participant} {stateIdx : Nat} {st : TRState}
    {recBytes : HwBytes} {sess : Session (List (BitVec 8))}
    (hrsi : PureTRRecordStateInv interpretation r₀ S Z g ms records)
    (hrec : records p = some recBytes)
    (hrole : RoleSnapshots r₀ (runTraceMoves r₀ ms))
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true)
    (hcanon_q : slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes sess) :
    (p = r₀.alice ∨ p = r₀.bob) ∧
    StateRel interpretation S g st (sessionToRecordRec sess) ∧
    (∀ c ∈ (sessionToRecordRec sess).current.receiverChains, ∀ k ∈ c.messageKeys,
      ∃ pk rIdx srcIdx skIdx seed,
        (runTraceMoves r₀ ms).EventLoggedAt
          (TREvent.SkippedKeyStored (st.sessionInfo p) pk
            (UInt32.ofBitVec k.1) seed rIdx srcIdx) skIdx ∧
        !skippedKeyUsedB (runTraceMoves r₀ ms) skIdx ∧
        !receiverKeyUsedB (runTraceMoves r₀ ms) (st.sessionInfo p) seed
          (UInt32.ofBitVec k.1) rIdx ∧
        gamma interpretation S g seed = k.2 ∧
        c.senderRatchetKey = serializedKey (gamma interpretation S g pk) ∧
        (findRecvChain st.toDRState.recv pk).isSome = true) ∧
    TRKeyShape interpretation S g st ∧
    (((sessionToRecordRec sess).current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
      (∀ c_k ∈ (sessionToRecordRec sess).current.receiverChains,
        (c_k.messageKeys.map Prod.fst).Nodup) ∧
      ∀ c_k ∈ (sessionToRecordRec sess).current.receiverChains,
        ∀ k ∈ c_k.messageKeys, ∃ ck, c_k.chainKey = some ck ∧ k.1 < ck.1) ∧
    (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup ∧
    sess.state.pqRatchetState = gamma interpretation S g st.spqr := by
  obtain ⟨hp_mem, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, hsk_pre₀,
      _, hks₀, hnd₀⟩ := hrsi p recBytes hrec
  cases a2b_currentSnapshot_unique_of_role hrole hst hst₀ hcur hcur₀
  cases Option.some.inj (hst.symm.trans hst₀)
  have hnorm_eq : normPending rec₀ = normPending (sessionToRecordRecPending sess) :=
    Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.rec_eq_sessionToRecordRec_of_pureCanonical_Q
      hrecBytes₀ hcanon_q
  have hrc_rec₀ : rec₀.current.receiverChains =
      (sessionToRecordRec sess).current.receiverChains :=
    congrArg (fun r => r.current.receiverChains) hnorm_eq
  have hrel_sess : StateRel interpretation S g st (sessionToRecordRec sess) := by
    rw [← stateRel_sessionToRecordRecPending_iff, ← stateRel_normPending_iff]
    change StateRel interpretation S g st (normPending (sessionToRecordRecPending sess))
    rw [← hnorm_eq, stateRel_normPending_iff]; exact hrel₀
  have hnd1 : ((sessionToRecordRec sess).current.receiverChains.map
      ChainRec.senderRatchetKey).Nodup := hrc_rec₀ ▸ hnd₀.1
  let g_rw : RecvWireGhost :=
    { who := 0, aPtr := 0, meBytes := [], stateBytes := recBytes, sess := sess,
      wirePtr := 0, wireBytes := [], cur := 0, rest := [], tlsInit := none }
  obtain ⟨_, _, hpq_sess, _, _, _, _⟩ :=
    Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.pqRatchetState_eq_gamma_pending_pure
      interpretation S g recBytes rec₀ st st g_rw hrecBytes₀ hrel₀ hcanon_q rfl
  exact ⟨hp_mem, hrel_sess, hrc_rec₀ ▸ hsk_pre₀, hks₀,
    ⟨hnd1, hrc_rec₀ ▸ hnd₀.2.1, hrc_rec₀ ▸ hnd₀.2.2⟩,
    nodup_senderRatchetKey_of_rec hnd1, hpq_sess⟩

/-- Converts `rState = encodeRecord ⟨some s'⟩` with `< 2^64` length bound and bounded seeds
into `rState = recordBytes (sessionToRecordRecPending s')`. -/
theorem a2b_recordBytes_of_encodeRecord_lt {rState recBytes : HwBytes}
    {sess s' : Session (List (BitVec 8))}
    (hr_enc : rState = CryptoVerification.E2E.Record.encodeRecord ⟨some s'⟩)
    (hstate_lt : rState.length < 2 ^ 64)
    (hcanon_q : slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes sess)
    (halice_eq : s'.aliceBaseKey = sess.aliceBaseKey)
    (hseeds' : ∀ rc' ∈ s'.state.receiverChains,
      ∀ mk ∈ rc'.messageKeys, mk.seed.length < 2 ^ 63) :
    rState = recordBytes (sessionToRecordRecPending s') := by
  have hsess'_len :=
    lt_of_le_of_lt (encSession_length_le_encodeRecord s') (hr_enc ▸ hstate_lt)
  have hpq'_len :=
    lt_of_le_of_lt (pqRatchetState_length_le_encSession s') hsess'_len
  obtain ⟨_, _, ⟨_, _, _, halice_lt, _, _, _⟩⟩ := hcanon_q
  change rState = recordBytes (SendRetCoins.sessionToRecordRecPending s')
  rw [hr_enc, recordBytes_sessionToRecordRecPending_eq_encodeRecord_64 s'
    (by rw [halice_eq]; omega) hpq'_len hseeds' hsess'_len]

/-! ## Pending Pre-Key Bridges -/

/-- `PureTRSlots` variant with trivial `.canon`, satisfied by `PureAliceInitPending`. -/
def pureTrSlotsPend (r₀ : ProtocolSetup) : PureTRSlots :=
  { pureTrSlots r₀ with canon := fun _ _ => True }

theorem trRecordStateInv_pend_of_aliceInitPending
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {p : Participant} {recBytes : HwBytes} (hp : p = r₀.alice)
    (hpend : PureAliceInitPending interpretation r₀ S g ms recBytes) :
    PureTRRecordStateInv interpretation r₀ S (pureTrSlotsPend r₀) g ms
      (fun q => if q = p then some recBytes else none) := by
  subst hp
  obtain ⟨_, _, _, _, _, st, stateIdx, _, _, _, _,
    _, _, _, hst, hcur, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, recR, hrecR, hrel, hks, hmks_nil, hnd⟩ := hpend
  intro q b hqb
  by_cases hqa : q = r₀.alice
  · subst hqa
    simp only [↓reduceIte, Option.some.injEq] at hqb
    subst hqb
    refine ⟨Or.inl rfl, recR, st, stateIdx, hrecR, hst, hcur, hrel,
      ?_, fun _ => trivial, hks, ⟨hnd, ?_, ?_⟩⟩
    · intro c hc k hk; rw [hmks_nil c hc] at hk; cases hk
    · intro c hc; rw [hmks_nil c hc]; exact List.nodup_nil
    · intro c hc k hk; rw [hmks_nil c hc] at hk; cases hk
  · simp only [hqa, ↓reduceIte] at hqb; cases hqb

/-- Under `PureAliceInitPending`, the cached-skipped-key branch of `pureEvalRecvWireWithCoinsW`
is impossible because every receiver chain has empty `messageKeys`. -/
theorem a2b_not_skipped_branch_of_pending
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (recBytes body : HwBytes) (r : StateAndMessage) (g_rw : RecvWireGhost)
    (m : SignalMessage) (ci : Nat) (rc : ReceiverChain) (ck : ChainKey)
    (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hpend : PureAliceInitPending interpretation r₀ S g ms recBytes)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (hcanon_q : slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes g_rw.sess)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrc : g_rw.sess.state.receiverChains[ci]? = some rc)
    (hrc_key : rc.senderRatchetKey = m.senderRatchetKey)
    (hck : rc.chainKey = some ck) (hskip_idx : m.counter < ck.index)
    (hrecv_spqr : (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey))
    (heval : pureEvalRecvWireWithCoinsW (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation)
        (spqrModelOf interpretation) g_rw 0#256 = some (r.state, r.message)) :
    False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, recR, hrecR, _, _, hmks_nil, hnd⟩ := hpend
  have hrc_eq : recR.current.receiverChains =
      (sessionToRecordRec g_rw.sess).current.receiverChains :=
    congrArg (fun r => r.current.receiverChains)
      (Symbolic.Swarm.CREF.CliPure.TR.PureRecvEval.rec_eq_sessionToRecordRec_of_pureCanonical_Q
        hrecR hcanon_q)
  obtain ⟨_, _, _, _, _, _, _, _, hTake, _, _, _, _⟩ :=
    evalRecvWireWithCoinsW_skipped_inv_g1 interpretation body r g_rw m ci rc ck newPqrState
      pqrKey hwire htry hrc hrc_key hck hskip_idx
      (nodup_senderRatchetKey_of_rec (hrc_eq ▸ hnd)) hrecv_spqr heval
  obtain ⟨_, ch_t, _, _, hch_t, _, _, _, _, hmk_mem_t, _, _⟩ := takeSkippedKey_ok_some_inv hTake
  have hmem_map : receiverChainToChainRec ch_t ∈ recR.current.receiverChains := by
    rw [hrc_eq]; dsimp only [sessionToRecordRec, sessionToSessionRec]
    exact List.mem_map_of_mem (List.mem_of_getElem? hch_t)
  have hnil := List.map_eq_nil_iff.mp (hmks_nil _ hmem_map)
  rw [hnil] at hmk_mem_t; cases hmk_mem_t

/-! ## Same-Session Seed Pinning Under `gamma'` Shape -/

theorem compSessionAt_same_sinfo_eq {tr : ExecTrace} {s : SessionInfo} {d₁ d₂ : Nat}
    {ikm₁ ikm₂ dh₁ dh₂ : DY.Bytes}
    (hs₁ : CompSessionAt tr s d₁ ikm₁ dh₁) (hs₂ : CompSessionAt tr s d₂ ikm₂ dh₂) :
    ikm₁ = ikm₂ ∧ dh₁ = dh₂ := by
  have hrole₁ := hs₁.2.2; have hrole₂ := hs₂.2.2
  cases hinit : s.initiator with
  | false =>
    simp only [hinit, Bool.false_eq_true, ↓reduceIte] at hrole₁ hrole₂
    obtain ⟨_, _, _, _, _, spkSk₁, _, _, _, _, _, _, _, _, hne₁, _, _, _, hikm₁, _, hsid₁, hdh₁⟩ :=
      hrole₁
    obtain ⟨_, _, _, _, _, spkSk₂, _, _, _, _, _, _, _, _, _, _, _, _, hikm₂, _, hsid₂, hdh₂⟩ :=
      hrole₂
    obtain ⟨hpk_eq, hrk_eq⟩ := concat_inj (hsid₁.symm.trans hsid₂)
    have hikm : ikm₁ = ikm₂ := pqxdhKdf_rk_inj hrk_eq
    subst hikm
    obtain ⟨_, hdh2_eq, hdh3_eq, _⟩ := pqxdhIkm_inj_parts (hikm₁.symm.trans hikm₂)
    have hspk_eq : spkSk₁ = spkSk₂ := Classical.byContradiction fun hne_spk => by
      obtain ⟨hek₁, hek₂⟩ := dh_eq_of_sk_ne hne_spk hdh3_eq
      rw [hek₁, hek₂] at hdh2_eq
      rcases dh_eq_dh_dhPk_cases hdh2_eq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne_spk (dhPk_inj h1).symm
      · exact hne₁ h2
    exact ⟨rfl, by rw [hdh₁, hdh₂, hpk_eq, hspk_eq]⟩
  | true =>
    simp only [hinit, ↓reduceIte] at hrole₁ hrole₂
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs₁_eq, _, _⟩ := hrole₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs₂_eq, _, _⟩ := hrole₂
    have hikm := pqxdhKdf_rk_inj (concat_inj
      ((congrArg SessionInfo.sid hs₁_eq).symm.trans (congrArg SessionInfo.sid hs₂_eq))).2
    subst hikm
    exact ⟨rfl, (hs₁.eq_of_initiator_ikm_eq hs₂ hinit hinit).2.2⟩

section SaltDepthSchedule

local notation "sd" => Symbolic.Swarm.COMPOSED.CompRatchet.saltDepth

variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

private theorem a2b_saltDepth_shape_hmac' (k m : DY.Bytes) :
    sd (gamma' i S g (hmac k m)).shape = sd (gamma' i S g k).shape + 1 := by
  unfold hmac; rw [shape_kdfExtract_tr]; exact saltDepth_kdfExtract _ _

theorem a2b_saltDepth_shape_kdfRk_fst (rk dhOut : DY.Bytes) :
    sd (gamma' i S g (kdfRk rk dhOut).1).shape = sd (gamma' i S g rk).shape + 2 := by
  show sd (gamma' i S g (hkdfBlock1 (hmac rk dhOut) _)).shape = _
  unfold hkdfBlock1; rw [a2b_saltDepth_shape_hmac', a2b_saltDepth_shape_hmac']

theorem a2b_saltDepth_shape_kdfRk_snd (rk dhOut : DY.Bytes) :
    sd (gamma' i S g (kdfRk rk dhOut).2).shape = sd (gamma' i S g rk).shape + 2 := by
  show sd (gamma' i S g (hkdfBlock2 (hmac rk dhOut) _)).shape = _
  unfold hkdfBlock2; rw [a2b_saltDepth_shape_hmac', a2b_saltDepth_shape_hmac']

theorem a2b_saltDepth_shape_createChain_fst (rk pk sk : DY.Bytes) :
    sd (gamma' i S g (createChain rk pk sk).1).shape = sd (gamma' i S g rk).shape + 2 :=
  a2b_saltDepth_shape_kdfRk_fst i S g rk _

theorem a2b_saltDepth_shape_pqxdhKdf_ck_eq_rk (ikm : DY.Bytes) :
    sd (gamma' i S g (pqxdhKdf ikm).ck).shape = sd (gamma' i S g (pqxdhKdf ikm).rk).shape :=
  (a2b_saltDepth_shape_hmac' i S g (hmac zeroSalt ikm) _).trans
    (a2b_saltDepth_shape_hmac' i S g (hmac zeroSalt ikm) _).symm

theorem a2b_saltDepth_shape_compRkSteps {dh₁ rk₀ rk : DY.Bytes} {d : Nat}
    (h : CompRkSteps dh₁ d rk₀ rk) :
    sd (gamma' i S g rk).shape = sd (gamma' i S g rk₀).shape + 2 * d := by
  induction h with
  | zero => simp
  | step_one _ => rw [a2b_saltDepth_shape_kdfRk_fst]
  | step_succ _ ih => rw [a2b_saltDepth_shape_createChain_fst, ih]; omega

theorem a2b_saltDepth_shape_compChainRootFrom1 {dh₁ ikm ck₀ : DY.Bytes} {m : Nat}
    (h : CompChainRootFrom1 dh₁ ikm m ck₀) :
    sd (gamma' i S g ck₀).shape = sd (gamma' i S g (pqxdhKdf ikm).rk).shape + 2 * m := by
  rcases m with _ | _ | k
  · subst h; rw [a2b_saltDepth_shape_pqxdhKdf_ck_eq_rk]; omega
  · subst h; rw [a2b_saltDepth_shape_kdfRk_snd]
  · obtain ⟨_, _, _, hrk, rfl⟩ := h
    rw [show (createChain ..).2 = (kdfRk ..).2 from rfl,
      a2b_saltDepth_shape_kdfRk_snd, a2b_saltDepth_shape_compRkSteps i S g hrk]; omega

theorem compChainRootFrom1_depth_eq_of_shape_eq {dh₁ ikm ck₁ ck₂ : DY.Bytes} {m₁ m₂ : Nat}
    (h₁ : CompChainRootFrom1 dh₁ ikm m₁ ck₁) (h₂ : CompChainRootFrom1 dh₁ ikm m₂ ck₂)
    (hsh : (gamma' i S g ck₁).shape = (gamma' i S g ck₂).shape) : m₁ = m₂ := by
  have hd := congrArg (fun b => sd b) hsh
  rw [a2b_saltDepth_shape_compChainRootFrom1 i S g h₁,
      a2b_saltDepth_shape_compChainRootFrom1 i S g h₂] at hd
  omega

private theorem shape_hmac_inj' {k₁ m₁ k₂ m₂ : DY.Bytes}
    (h : (gamma' i S g (hmac k₁ m₁)).shape = (gamma' i S g (hmac k₂ m₂)).shape) :
    (gamma' i S g k₁).shape = (gamma' i S g k₂).shape ∧
    (gamma' i S g m₁).shape = (gamma' i S g m₂).shape := by
  unfold hmac at h; rw [shape_kdfExtract_tr, shape_kdfExtract_tr] at h
  exact kdfExtract_inj h

theorem shape_kdfCk_fst_inj' {ck₁ ck₂ : DY.Bytes}
    (h : (gamma' i S g (kdfCk ck₁).1).shape = (gamma' i S g (kdfCk ck₂).1).shape) :
    (gamma' i S g ck₁).shape = (gamma' i S g ck₂).shape :=
  (shape_hmac_inj' i S g h).1

theorem shape_kdfCk_snd_inj' {ck₁ ck₂ : DY.Bytes}
    (h : (gamma' i S g (kdfCk ck₁).2).shape = (gamma' i S g (kdfCk ck₂).2).shape) :
    (gamma' i S g ck₁).shape = (gamma' i S g ck₂).shape :=
  (shape_hmac_inj' i S g h).1

theorem shape_chainKeyAt_inj' : ∀ (n : Nat) {ck₁ ck₂ : DY.Bytes},
    (gamma' i S g (chainKeyAt ck₁ n)).shape = (gamma' i S g (chainKeyAt ck₂ n)).shape →
    (gamma' i S g ck₁).shape = (gamma' i S g ck₂).shape
  | 0, _, _, h => h
  | n + 1, _, _, h => shape_kdfCk_fst_inj' i S g (shape_chainKeyAt_inj' n h)

theorem stored_dhs_eq_of_createChain_snd_shape_eq
    {tr : ExecTrace} (hInv : CompScheduleInv tr)
    {p₁ p₂ : Participant} {st₁ st₂ : TRState} {i₁ i₂ : Nat} {pk : DY.Bytes}
    (hst₁ : CompTrace.TRStateStoredAt p₁ st₁ i₁ tr)
    (hst₂ : CompTrace.TRStateStoredAt p₂ st₂ i₂ tr)
    (hsh : (gamma' i S g (createChain st₁.rk pk st₁.dhs).2).shape =
      (gamma' i S g (createChain st₂.rk pk st₂.dhs).2).shape) :
    st₁.dhs = st₂.dhs := by
  have hdh : (gamma' i S g (DiffieHellman.dh (DY.X25519.normalizeX25519Key pk) st₁.dhs)).shape =
      (gamma' i S g (DiffieHellman.dh (DY.X25519.normalizeX25519Key pk) st₂.dhs)).shape :=
    (shape_hmac_inj' i S g (shape_hmac_inj' i S g hsh).1).2
  obtain ⟨_, _, _, _, ⟨t₁, _, _, hdhs₁⟩⟩ := hInv.stateOK p₁ st₁ i₁ hst₁
  obtain ⟨_, _, _, _, ⟨t₂, _, _, hdhs₂⟩⟩ := hInv.stateOK p₂ st₂ i₂ hst₂
  change st₁.dhs = randTerm t₁ 32 at hdhs₁; change st₂.dhs = randTerm t₂ 32 at hdhs₂
  rw [hdhs₁, hdhs₂] at hdh ⊢
  rcases notRandDhPkShape_or_eq_dhPk_randTerm32 i S g (DY.X25519.normalizeX25519Key pk) with
    hnr | ⟨_, hpk⟩
  · rw [(dh_shape_eq_of_notRandDhPkShape i S g hnr hdh).2]
  · rw [hpk] at hdh; exact dh_left_inj (dh_eq_of_shape_eq_dh_dhPk_randTerm32 i S g hdh).2

end SaltDepthSchedule

abbrev LocalRecvRoot (tr : ExecTrace) (pk R : DY.Bytes) : Prop :=
  (∃ (p : Participant) (st₀ : TRState) (i₀ : Nat), CompTrace.TRStateStoredAt p st₀ i₀ tr ∧
    R = (createChain st₀.rk pk st₀.dhs).2) ∨
  (∃ (keys : HandshakeKeys) (t : Nat) (b : Participant) (idx : Nat),
    (∃ b' a ikB ikA spk pqpk opk ek ct j,
      tr.EventLoggedAt (PQXDHEvent.BobDone b' a ikB ikA spk pqpk opk ek ct keys) j) ∧
    CompTrace.PQXDHStoredAt tr b { kind := .signedPrekey, sk := randTerm t 32 } idx ∧
    R = (createChain keys.rk pk (randTerm t 32)).2) ∨
  (∃ keys : HandshakeKeys, (∃ a b ikA ikB spk pqpk opk ek ct j,
      tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) j) ∧
    R = keys.ck)

private theorem getLocalState_some_iff_trStateStoredAt' {p : Participant} {st : TRState}
    {idx : Nat} {tr : ExecTrace} :
    ((PersistentLocalState.getLocalState p idx : Traceful TRState).run tr).1 = some st ↔
      CompTrace.TRStateStoredAt p st idx tr := by
  rw [CompTrace.getLocalState_tr_fst]; unfold CompTrace.TRStateStoredAt
  rcases (tr.at? idx : Option CompTrace.TRStEntry) with _ | ⟨⟨q, st'⟩⟩
  · simp
  · by_cases hq : q = p <;> simp [hq]

theorem recvRoot_isChainRoot {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {pk R : DY.Bytes} (hR : LocalRecvRoot tr pk R) : IsChainRoot R := by
  rcases hR with ⟨_, st₀, _, _, rfl⟩ | ⟨keys, t, _, _, _, _, rfl⟩ | ⟨keys, halice, rfl⟩
  · exact isChainRoot_createChain_snd st₀.rk pk st₀.dhs
  · exact isChainRoot_createChain_snd keys.rk pk (randTerm t 32)
  · obtain ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, j, hev⟩ := halice
    obtain ⟨ikm, rfl⟩ := (compSessionOriginInv_reachable hreach).handshakeKdf j keys
      ⟨a, b, ikA, ikB, spk, pqpk, opk, .inl ⟨ek, ct, hev⟩⟩
    exact isChainRoot_pqxdhKdf_ck ikm

theorem recvRoot_of_compChainRootFrom1_succ_succ {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {dh₁ ikm pk ck₀ : DY.Bytes} {k : Nat} (hroot : CompChainRootFrom1 dh₁ ikm (k + 2) ck₀)
    (hR : LocalRecvRoot tr pk ck₀) :
    ∃ p₁ st₁ i₁, CompTrace.TRStateStoredAt p₁ st₁ i₁ tr ∧
      ck₀ = (createChain st₁.rk pk st₁.dhs).2 := by
  have hsd := hroot.saltDepth_eq
  rcases hR with hst | ⟨keys, t, _, _, hbob, _, hck⟩ | ⟨keys, halice, hck⟩
  · exact hst
  · obtain ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, j, hev⟩ := hbob
    obtain ⟨ikm', rfl⟩ := (compSessionOriginInv_reachable hreach).handshakeKdf j keys
      ⟨a, b, ikA, ikB, spk, pqpk, opk, .inr ⟨ek, ct, hev⟩⟩
    rw [hck, saltDepth_createChain_snd, saltDepth_pqxdhKdf_rk] at hsd; omega
  · obtain ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, j, hev⟩ := halice
    obtain ⟨ikm', rfl⟩ := (compSessionOriginInv_reachable hreach).handshakeKdf j keys
      ⟨a, b, ikA, ikB, spk, pqpk, opk, .inl ⟨ek, ct, hev⟩⟩
    rw [hck, saltDepth_pqxdhKdf_ck] at hsd; omega

theorem a2b_sameOrigin_seed_eq_core (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    (hlink : ∀ {p : Participant} {st : TRState} {i₀ : Nat},
      CompTrace.TRStateStoredAt p st i₀ tr →
      ∀ c ∈ st.recv, ∃ R j, c.chainKey = chainKeyAt R j ∧ LocalRecvRoot tr c.ratchetKey R)
    (hrk_uniq : ∀ {p₁ p₂ : Participant} {st₁ st₂ : TRState} {i₁ i₂ : Nat},
      CompTrace.TRStateStoredAt p₁ st₁ i₁ tr → CompTrace.TRStateStoredAt p₂ st₂ i₂ tr →
      st₁.dhs = st₂.dhs → st₁.rk = st₂.rk)
    {p p₀ : Participant} {stIdx k₀ skIdx rIdx_s srcIdx : Nat}
    {st st₀ : TRState} {msg : TRSignalMsg} {c c' c₀ : RecvChain} {seed_c seed_s : DY.Bytes}
    (hst : ((PersistentLocalState.getLocalState p stIdx : Traceful TRState).run tr).1 = some st)
    (hfind : findRecvChain st.recv msg.ratchetKey = some c)
    (hcons : consumeMessageKey c msg.counter = some (seed_c, c'))
    (hsk : (tr.at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p)
        msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩)
    (hshape : (gamma' interpretation S g seed_c).shape =
      (gamma' interpretation S g seed_s).shape)
    (hst₀ : ((PersistentLocalState.getLocalState p₀ k₀ : Traceful TRState).run tr).1 = some st₀)
    (hc₀_rk : c₀.ratchetKey = msg.ratchetKey)
    (hc₀_seed : (consumeMessageKey c₀ msg.counter).map Prod.fst = some seed_s)
    (hc₀_origin : c₀ ∈ st₀.recv ∨
      c₀ = { ratchetKey := msg.ratchetKey, chainKey := (createChain st₀.rk msg.ratchetKey st₀.dhs).2,
             index := 0, rIdx := st₀.rIdx + 2 } ∨
      (rIdx_s = 2 ∧ c₀.index = 0)) :
    seed_s = seed_c ∧ rIdx_s = c.rIdx := by
  have hInv := compScheduleInv_reachable hreach
  have hst_at := getLocalState_some_iff_trStateStoredAt'.mp hst
  have hfind' : st.recv.find? (·.ratchetKey == msg.ratchetKey) = some c := hfind
  have hc_mem := List.mem_of_find?_eq_some hfind'
  have hc_rk : c.ratchetKey = msg.ratchetKey := by simpa using List.find?_some hfind'
  obtain ⟨_, _, _, ⟨_, _, _, hs_c, _, _, hrecv_c⟩, _⟩ := hInv.stateOK p st stIdx hst_at
  have hc_sched := hrecv_c c hc_mem
  have hc_pos : 1 ≤ c.rIdx := hc_sched.1
  obtain ⟨_, _, _, _, _, ck₀_c, hroot_c, hck_c, hseed_c, _⟩ :=
    consumeMessageKey_compSchedule hc_sched hcons
  obtain ⟨hs_pos, _, _, _, _, ck₀_s, hs_s, hroot_s, hseed_s⟩ :=
    hInv.eventOK (TREvent.SkippedKeyStored (st.sessionInfo p) msg.ratchetKey msg.counter
      seed_s rIdx_s srcIdx) ⟨skIdx, by rwa [DY.Trace.EventLoggedAt_eq_1]⟩
  obtain ⟨rfl, rfl⟩ := compSessionAt_same_sinfo_eq hs_c hs_s
  have hsh_kdf : (gamma' interpretation S g (kdfCk (chainKeyAt ck₀_c msg.counter.toNat)).2).shape =
      (gamma' interpretation S g (kdfCk (chainKeyAt ck₀_s msg.counter.toNat)).2).shape := by
    rwa [← hseed_c, ← hseed_s]
  have hsh_ck₀ := shape_chainKeyAt_inj' interpretation S g msg.counter.toNat
    (shape_kdfCk_snd_inj' interpretation S g hsh_kdf)
  have hm_eq := compChainRootFrom1_depth_eq_of_shape_eq interpretation S g hroot_c hroot_s hsh_ck₀
  have hrIdx_eq : rIdx_s = c.rIdx := by omega
  suffices hck₀_eq : ck₀_s = ck₀_c by exact ⟨by rw [hseed_s, hseed_c, hck₀_eq], hrIdx_eq⟩
  rcases hm : c.rIdx - 1 with _ | _ | k
  · rw [hm] at hroot_c hm_eq; rw [← hm_eq] at hroot_s; exact hroot_s.trans hroot_c.symm
  · rw [hm] at hroot_c hm_eq; rw [← hm_eq] at hroot_s; exact hroot_s.trans hroot_c.symm
  · rw [hm] at hroot_c; rw [hm_eq.symm.trans hm] at hroot_s
    obtain ⟨R_c, j_c, hck_Rc, hR_c⟩ := hlink hst_at c hc_mem
    rw [hc_rk] at hR_c
    have hck₀_c_eq := (chainKeyAt_root_inj hroot_c.isChainRoot (recvRoot_isChainRoot hreach hR_c)
      (hck_c.symm.trans hck_Rc)).1
    subst hck₀_c_eq
    obtain ⟨p₁, st₁, i₁, hst₁, hck₀_c⟩ :=
      recvRoot_of_compChainRootFrom1_succ_succ hreach hroot_c hR_c
    have hst₀_at := getLocalState_some_iff_trStateStoredAt'.mp hst₀
    obtain ⟨R_s, j_s, hck_Rs, hR_s⟩ :
        ∃ R_s j_s, c₀.chainKey = chainKeyAt R_s j_s ∧ LocalRecvRoot tr msg.ratchetKey R_s := by
      rcases hc₀_origin with hc₀_mem | hc₀_fresh | ⟨_, _⟩
      · obtain ⟨R_s, j_s, hck_Rs, hR_s⟩ := hlink hst₀_at c₀ hc₀_mem
        rw [hc₀_rk] at hR_s; exact ⟨R_s, j_s, hck_Rs, hR_s⟩
      · exact ⟨(createChain st₀.rk msg.ratchetKey st₀.dhs).2, 0, by rw [hc₀_fresh]; rfl,
          .inl ⟨p₀, st₀, k₀, hst₀_at, rfl⟩⟩
      · omega
    rcases hcons₀ : consumeMessageKey c₀ msg.counter with _ | ⟨seed₀, c₀'⟩
    · rw [hcons₀] at hc₀_seed; cases hc₀_seed
    · rw [hcons₀] at hc₀_seed; simp only [Option.map_some, Option.some.injEq] at hc₀_seed
      subst hc₀_seed
      have hseed_s_c₀ : seed₀ =
          (kdfCk (chainKeyAt c₀.chainKey (msg.counter.toNat - c₀.index.toNat))).2 := by
        unfold consumeMessageKey at hcons₀; split_ifs at hcons₀
        injection hcons₀ with h; injection h with h; exact h.symm
      have hchain_s : chainKeyAt ck₀_s msg.counter.toNat =
          chainKeyAt R_s (j_s + (msg.counter.toNat - c₀.index.toNat)) :=
        kdfCk_snd_inj (by rw [← hseed_s, hseed_s_c₀, hck_Rs, ← CompTermAlgebra.chainKeyAt_add])
      have hck₀_s_eq := (chainKeyAt_root_inj hroot_s.isChainRoot
        (recvRoot_isChainRoot hreach hR_s) hchain_s).1
      subst hck₀_s_eq
      obtain ⟨p₂, st₂, i₂, hst₂, hck₀_s⟩ :=
        recvRoot_of_compChainRootFrom1_succ_succ hreach hroot_s hR_s
      rw [hck₀_c, hck₀_s] at hsh_ck₀
      have hdhs_eq := stored_dhs_eq_of_createChain_snd_shape_eq
        interpretation S g hInv hst₁ hst₂ hsh_ck₀
      rw [hck₀_s, hck₀_c, hrk_uniq hst₁ hst₂ hdhs_eq, hdhs_eq]

/-! ## Whisper Decrypt Branch-Mismatch Exclusions -/

/-- Extracts the model receiver chain at `ci` matching `rc` under `StateRel`. -/
theorem a2b_modelChain_of_binChain {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {s : Session (List (BitVec 8))} {ci : Nat}
    {rc : ReceiverChain} {ck : ChainKey}
    (hrel : StateRel interpretation S g st (sessionToRecordRec s))
    (hrc : s.state.receiverChains[ci]? = some rc) (hck : rc.chainKey = some ck) :
    ∃ c₀ : RecvChain, st.recv[ci]? = some c₀ ∧ c₀.index.toBitVec = ck.index ∧
      gamma interpretation S g c₀.ratchetKey = rc.senderRatchetKey.bytes.toList := by
  have h := congrArg (fun l => l[ci]?) (receiverChains_of_stateRel_tr hrel)
  simp only [List.getElem?_map, hrc, Option.map_some, sessionOf] at h
  cases hc : st.recv[ci]? with
  | none => rw [hc] at h; simp at h
  | some c₀ =>
    rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨c₀, rfl, ?_, ?_⟩
    · have hk := congrArg ChainRec.chainKey h
      simp only [recChainOfErased, eraseRecvChain, hck,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
      exact hk.1.symm
    · have hk := congrArg ChainRec.senderRatchetKey h
      simp only [recChainOfErased, eraseRecvChain, PublicKey.serialize,
        Symbolic.Swarm.CREF.TR.serializedKey, ecKey, djbType] at hk
      injection hk with _ hbytes; exact hbytes.symm

/-- Transfers an `.accept` event from a matched hardware block to a model move's visible events. -/
theorem a2b_acc_vis_of_match {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {blk : List MachineEvent} {vs : List VisEntry}
    (hmatch : List.Forall₂ (EventMatchesEntry interpretation r₀ S g) blk vs)
    (hacc : ∃ e ∈ blk, eventKind e = .accept) :
    ∃ v ∈ vs, v.kind = .accept := by
  obtain ⟨e, he, hk⟩ := hacc
  obtain ⟨v, hv, hev⟩ := Symbolic.Swarm.CREF.xpl_forall₂_mem_left hmatch e he
  exact ⟨v, hv, hev.1.symm.trans hk⟩

/-- Parametric cached-skipped-key exclusion (`m.counter < ck.index`) over any `PureTRSlots`. -/
theorem a2b_not_decrypt_of_binSkip_gen (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) {who : List Participant}
    (g : Ghost) (ms₀ pre post : List Move) (acc blk : List MachineEvent)
    (p : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool)
    (rec body : HwBytes)
    (hB : XplBlock interpretation r₀ S who g ms₀
      (pre ++ .decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped :: post) acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hno_rng : ∀ e ∈ blk, eventKind e ≠ .rng) (hacc : ∃ e ∈ blk, eventKind e = .accept)
    (hcurR : RcvCurrentRead interpretation r₀ S g (ms₀ ++ pre) body
      (.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped))
    {Z : PureTRSlots}
    (hrr : PureTRRecordStateInv interpretation r₀ S Z g (ms₀ ++ pre)
      (fun q => if q = p then some rec else none))
    (hrole : RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)))
    (g_rw : RecvWireGhost) (m : SignalMessage) (ci : Nat)
    (rc : ReceiverChain) (ck : ChainKey)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec g_rw.sess)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrc : g_rw.sess.state.receiverChains[ci]? = some rc)
    (hrc_key : rc.senderRatchetKey = m.senderRatchetKey)
    (hck : rc.chainKey = some ck) (hskip_idx : m.counter < ck.index) : False := by
  have hmatch := a2b_block_vis hB hpre hpost
  obtain ⟨st, t, msg, c, _, _, _, _, _, _, hst, hmsg, hparse, _, _,
      hfind, hidx, _, _, _, _, _, _⟩ := noRatchet_of_matched hmatch hno_rng hacc
  obtain ⟨_, hrel_sess, _, _, hnd_sess, _, _⟩ :=
    a2b_unpack_pre_state hrr (by simp) hrole hst hcurR.1 hcanon_q
  obtain ⟨c₀, hc₀, hidx_eq, hrk₀⟩ := a2b_modelChain_of_binChain hrel_sess hrc hck
  obtain ⟨_, _, _, hfld⟩ := (hcurR.2 t hmsg).2.2.2 msg hparse
  obtain ⟨_, hrk_m, _, hctr_m, _⟩ := hfld m htry
  have hfind' := hfind; unfold findRecvChain at hfind'
  have hc_rk : c.ratchetKey = msg.ratchetKey := by simpa using List.find?_some hfind'
  have hcc : c₀ = c := a2b_recvChain_eq_of_gamma hrel_sess hnd_sess.1
    (List.mem_of_getElem? hc₀) (List.mem_of_find?_eq_some hfind')
    (by rw [hrk₀, hrc_key, hc_rk, hrk_m])
  have hlt : msg.counter < c.index := by
    have hctr_eq : UInt32.ofBitVec m.counter = msg.counter := UInt32.ext hctr_m.symm
    rw [← hctr_eq, ← hcc]
    show m.counter < c₀.index.toBitVec; rw [hidx_eq]; exact hskip_idx
  exact UInt32.not_lt.mpr hidx hlt

/-- The cached-skipped-key branch excludes a no-RNG accepting `Move.decrypt`. -/
abbrev a2b_not_decrypt_of_binSkip := @a2b_not_decrypt_of_binSkip_gen

/-- An accepting `Move.decryptSkipped` emits no `.rng` event, excluding any `.rng` block. -/
theorem a2b_not_decryptSkipped_of_rng (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) {who : List Participant}
    (g : Ghost) (ms₀ pre post : List Move) (acc blk : List MachineEvent)
    (p : Participant) (stateIdx msgIdx skIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) (wrapped : Bool)
    (hB : XplBlock interpretation r₀ S who g ms₀
      (pre ++ .decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped :: post)
      acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hacc : ∃ e ∈ blk, eventKind e = .accept) (hrng : ∃ e ∈ blk, eventKind e = .rng) :
    False := by
  have hmatch := a2b_block_vis hB hpre hpost
  obtain ⟨st, t, msg, seed, rIdx, srcIdx, spqr', key, pqSalt, ptTerm, hst, hmsg, hparse,
      hver, hsk, hunused, hspqr, hpqSalt, hmac_eq, hdec, _, hfind⟩ :=
    skippedHit_of_decryptSkipped (a2b_acc_vis_of_match hmatch hacc)
  have hnext := Symbolic.Swarm.CREF.TR.RecvDec.decryptSkipped_next_eq (wrapped := wrapped)
    hst hmsg hparse hver hsk hunused hspqr hpqSalt hmac_eq hdec hfind
  have hnr := Symbolic.Swarm.CREF.TR.RecvDec.newRandoms_decSkippedTr
    (runTraceMoves r₀ (ms₀ ++ pre)) p stateIdx skIdx rIdx srcIdx st
    msg.ratchetKey seed key pqSalt ptTerm spqr' msg.counter
  rw [← hnext] at hnr
  obtain ⟨e, he, hk⟩ := hrng
  obtain ⟨v, hv, hev⟩ := Symbolic.Swarm.CREF.xpl_forall₂_mem_left hmatch e he
  have hvk : v.kind = .rng := hev.1.symm.trans hk
  rw [vis_decryptSkipped rfl, List.mem_append] at hv
  rcases hv with hv | hv
  · exact (newRandoms_eq_nil_iff_no_rng_decVis _ _ stateIdx msgIdx wrapped).mpr hnr v hv hvk
  · rw [exposures_kind_eq_leak hv] at hvk; cases hvk

/-- Seed-equality obligation between a cached skipped seed and a chain-consumed seed. -/
@[expose] def A2bSkStepSeedEq (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (acc : List MachineEvent) : Prop :=
  ∀ (p : Participant) (stateIdx : Nat) (st : TRState) (c : RecvChain) (t : DY.Bytes)
    (msg : TRSignalMsg) (skIdx rIdx_s srcIdx : Nat) (seed_s pqSalt : DY.Bytes)
    (body : HwBytes) (r : StateAndMessage) (g_rw : RecvWireGhost)
    (m : SignalMessage) (ci : Nat) (rc : ReceiverChain) (ck : ChainKey),
    ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st →
    isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true →
    StateRel interpretation S g st (sessionToRecordRec g_rw.sess) →
    st.recv[ci]? = some c →
    t ∈ recvRepresentations interpretation r₀ S g ms body →
    parseTrSignalMsg t = some msg →
    ¬ RecvCollision interpretation r₀ S g ms t →
    ((runTraceMoves r₀ ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p)
        msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩ →
    msg.mac = computeMac (trMsgKeys pqSalt seed_s).macKey st.peerIk st.myIk msg.wire →
    (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true →
    g_rw.wireBytes = wireWhisperTag :: body →
    SignalMessage.tryFrom protoSignalCodec body = .ok m →
    g_rw.sess.state.receiverChains[ci]? = some rc →
    rc.senderRatchetKey = m.senderRatchetKey → rc.chainKey = some ck →
    ck.index ≤ m.counter →
    TR.PureRecvEval.pureEvalRecvWireWithCoinsW (cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation)
        (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation) g_rw 0#256 =
        some (r.state, r.message) →
    ∀ (newPqrState : HwBytes) (pqrKey : HKDF.Salt),
    msg.version = messageVersion →
    ((sessionToRecordRec g_rw.sess).current.receiverChains.map
      ChainRec.senderRatchetKey).Nodup →
    g_rw.sess.state.pqRatchetState = gamma interpretation S g st.spqr →
    TRKeyShape interpretation S g st →
    (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey) →
    ∃ seed_c c', consumeMessageKey c msg.counter = some (seed_c, c') ∧ seed_s = seed_c

/-- The existing-chain step branch excludes an accepting `Move.decryptSkipped`. -/
theorem a2b_not_decryptSkipped_of_binStep (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) {who : List Participant}
    (g : Ghost) (ms₀ pre post : List Move) (acc blk : List MachineEvent)
    (p : Participant) (stateIdx msgIdx skIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) (wrapped : Bool) (rec body : HwBytes)
    (hB : XplBlock interpretation r₀ S who g ms₀
      (pre ++ .decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped :: post)
      acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r₀ ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next
        (runMoves pre (runTraceMoves r₀ ms₀)).1) post)
    (hacc : ∃ e ∈ blk, eventKind e = .accept)
    (hnocol : ∀ t, rcvMoveTerm (runTraceMoves r₀ (ms₀ ++ pre))
        (.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped) = some t →
      ¬ RecvCollision interpretation r₀ S g (ms₀ ++ pre) t)
    (hcurR : RcvCurrentRead interpretation r₀ S g (ms₀ ++ pre) body
      (.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped))
    (Z : PureTRSlots)
    (hrr : PureTRRecordStateInv interpretation r₀ S Z g (ms₀ ++ pre)
      (fun q => if q = p then some rec else none))
    (hrole : RoleSnapshots r₀ (runTraceMoves r₀ (ms₀ ++ pre)))
    (hat : RecvDecStepAt.RecvAtFacts interpretation r₀ S g (ms₀ ++ pre))
    (hsklin : SkippedSeedNeChainSeed r₀ (ms₀ ++ pre))
    (hres : A2bSkStepSeedEq interpretation r₀ S g (ms₀ ++ pre) acc)
    (r : StateAndMessage) (g_rw : RecvWireGhost) (m : SignalMessage) (ci : Nat)
    (rc : ReceiverChain) (ck : ChainKey)
    (hwire : g_rw.wireBytes = wireWhisperTag :: body)
    (hcanon_q : TR.Pure.slots_RecordCanonical_Q TR.Pure.slots_NonEmptyV1Q rec g_rw.sess)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrc : g_rw.sess.state.receiverChains[ci]? = some rc)
    (hrc_key : rc.senderRatchetKey = m.senderRatchetKey) (hck : rc.chainKey = some ck)
    (hstep_idx : ck.index ≤ m.counter)
    (heval : TR.PureRecvEval.pureEvalRecvWireWithCoinsW (cryptoOf' interpretation)
        (Proofs.libsignal.SR.interpW interpretation)
        (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation) g_rw 0#256 =
        some (r.state, r.message))
    (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hrecv_spqr : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey)) : False := by
  have hmatch := a2b_block_vis hB hpre hpost
  obtain ⟨st, t, msg, seed_s, rIdx_s, srcIdx, _, _, pqSalt, _, hst, hmsg, hparse, hver,
      hsk, _, _, _, hmac_eq, _, _, hfind⟩ :=
    skippedHit_of_decryptSkipped (a2b_acc_vis_of_match hmatch hacc)
  have hrep := hcurR.2 t hmsg
  obtain ⟨hp_mem, hrel_sess, _, hks₀, hnd_sess, _, hpq_sess⟩ :=
    a2b_unpack_pre_state hrr (by simp) hrole hst hcurR.1 hcanon_q
  obtain ⟨c₀, hc₀, hidx_eq, _⟩ := a2b_modelChain_of_binChain hrel_sess hrc hck
  obtain ⟨_, _, _, hfld⟩ := hrep.2.2.2 msg hparse
  obtain ⟨_, _, _, hctr_m, _⟩ := hfld m htry
  have hle : c₀.index ≤ msg.counter := by
    have hctr_eq : UInt32.ofBitVec m.counter = msg.counter := UInt32.ext hctr_m.symm
    rw [← hctr_eq]
    show c₀.index.toBitVec ≤ m.counter; rw [hidx_eq]; exact hstep_idx
  have hc₀_mem : c₀ ∈ st.recv := List.mem_of_getElem? hc₀
  obtain ⟨seed_c, c', hcons, hseq⟩ :=
    hres p stateIdx st c₀ t msg skIdx rIdx_s srcIdx seed_s pqSalt body r g_rw m ci rc ck
      hst hcurR.1 hrel_sess hc₀ hrep hparse (hnocol t hmsg) hsk hmac_eq hfind hwire htry
      hrc hrc_key hck hstep_idx heval newPqrState pqrKey hver hnd_sess.1 hpq_sess hks₀
      hrecv_spqr
  have hr := hsklin p stateIdx st c₀ msg.counter seed_c c' skIdx msg.ratchetKey
    msg.counter seed_s rIdx_s srcIdx hst hc₀_mem hcons hsk hseq
  have hlog : (runTraceMoves r₀ (ms₀ ++ pre)).EventLoggedAt
      (TREvent.SkippedKeyStored (st.sessionInfo p) msg.ratchetKey msg.counter
        seed_s c₀.rIdx srcIdx) skIdx := by
    rw [← hr, DY.Trace.EventLoggedAt_eq_1]; exact hsk
  have hlt := ((hat.fresh p stateIdx st hp_mem hst hcurR.1).1.1 c₀ hc₀_mem).2 _ _ _ _ _ hlog
  exact UInt32.not_lt.mpr hle hlt

/-! ## Byte-Equal Seed Decomposition and Shape-Equality Bridges -/

theorem a2b_memo_mem_computeMac_seed (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (salt seed ik1 ik2 w : DY.Bytes)
    {e : DY.Bytes × DY.Bytes × HwBytes} (he : e ∈ (gamma' i S g seed).memo) :
    e ∈ (gamma' i S g (computeMac (trMsgKeys salt seed).macKey ik1 ik2 w)).memo := by
  unfold DY.Libsignal.TripleRatchet.computeMac
  have h1 := memo_mem_of_hmac_left i S g (trMsgKeys salt seed).macKey
    (DY.Concat.concat ik1 (DY.Concat.concat ik2 w))
    (by dsimp only [trMsgKeys, DY.Libsignal.TripleRatchet.hkdfBlock2]
        exact memo_mem_of_hmac_left i S g _ _ (memo_mem_of_hmac_right i S g _ _ he))
  unfold gamma' at h1 ⊢
  rw [show DY.Trunc.trunc8 _ = ({ input := _ } : DY.Trunc.Trunc8.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq concretizeTrunc (concretizeAll i S g)]
  simp [concretizeTrunc, node, h1]

theorem a2b_self_memo_of_hmac (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {u k m : DY.Bytes} (hu : u = hmac k m) :
    (u, (gamma' i S g u).shape, gamma i S g u) ∈ (gamma' i S g u).memo := by
  subst hu; exact self_mem_memo_hmac i S g k m

private theorem not_mem_plaintextTerms_of_hmac {r₀ : ProtocolSetup} {ms : List Move}
    {u k m : DY.Bytes} (hu : u = hmac k m) : u ∉ plaintextTerms (runVis r₀ ms) := by
  have h := not_mem_ptAtoms_of_view_random_isNone r₀ ms []
    (fun _ h => absurd h List.not_mem_nil) u (by
      subst hu; dsimp only [hmac, DY.KdfExtract.kdfExtract, DY.KdfExtract.CanKdfExtract.kdfExtract]
      rw [DY.BytesView.view?_pack_eq_none DY.Random.Random _]; rfl)
  rwa [List.append_nil] at h

theorem a2b_consume_seed_hmac {c c' : RecvChain} {n : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c n = some (seed, c')) : ∃ k m, seed = hmac k m := by
  unfold consumeMessageKey at h; split_ifs at h
  injection h with h; injection h with h; exact ⟨_, _, h.symm⟩

theorem a2b_skippedSeed_hmac {tr : ExecTrace} (hreach : tr.Reachable reachability)
    {skIdx rIdx_s srcIdx : Nat} {s : SessionInfo} {pk seed_s : DY.Bytes} {ctr : UInt32}
    (hsk : (tr.at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored s pk ctr seed_s rIdx_s srcIdx⟩) :
    ∃ k m, seed_s = hmac k m := by
  obtain ⟨_, _, _, _, _, _, _, _, hseed_s⟩ :=
    (Symbolic.Swarm.COMPOSED.CompRatchet.compScheduleInv_reachable hreach).eventOK
      (TREvent.SkippedKeyStored s pk ctr seed_s rIdx_s srcIdx)
      ⟨skIdx, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr hsk⟩
  exact ⟨_, _, hseed_s⟩

/-- Term equality of `seed_s` and `seed_c` when `c` is the `findRecvChain` hit and both
seeds share equal bytes and equal shapes. -/
@[expose] def A2bSeedShapeEqRes (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (acc : List MachineEvent) : Prop :=
  ∀ (p : Participant) (stateIdx : Nat) (st : TRState) (c c' : RecvChain) (t : DY.Bytes)
    (msg : TRSignalMsg) (skIdx rIdx_s srcIdx : Nat) (seed_s seed_c pqSalt : DY.Bytes)
    (body : HwBytes),
    ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st →
    isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true →
    c ∈ st.recv → findRecvChain st.recv msg.ratchetKey = some c →
    t ∈ recvRepresentations interpretation r₀ S g ms body →
    parseTrSignalMsg t = some msg → msg.version = messageVersion →
    ¬ RecvCollision interpretation r₀ S g ms t →
    ((runTraceMoves r₀ ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p)
        msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩ →
    msg.mac = computeMac (trMsgKeys pqSalt seed_s).macKey st.peerIk st.myIk msg.wire →
    consumeMessageKey c msg.counter = some (seed_c, c') →
    gamma interpretation S g seed_c = gamma interpretation S g seed_s →
    (gamma' interpretation S g seed_c).shape = (gamma' interpretation S g seed_s).shape →
    seed_s = seed_c

/-- Term equality of `seed_s` and `seed_c` when `findRecvChain = none` yet `c ∈ st.recv`
has a byte-equal ratchet key. -/
@[expose] def A2bSeedRkAliasRes (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (acc : List MachineEvent) : Prop :=
  ∀ (p : Participant) (stateIdx : Nat) (st : TRState) (c c' : RecvChain) (t : DY.Bytes)
    (msg : TRSignalMsg) (skIdx rIdx_s srcIdx : Nat) (seed_s seed_c pqSalt : DY.Bytes)
    (body : HwBytes),
    ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st →
    isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true →
    c ∈ st.recv → findRecvChain st.recv msg.ratchetKey = none →
    t ∈ recvRepresentations interpretation r₀ S g ms body →
    parseTrSignalMsg t = some msg → msg.version = messageVersion →
    ¬ RecvCollision interpretation r₀ S g ms t →
    ((runTraceMoves r₀ ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p)
        msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩ →
    msg.mac = computeMac (trMsgKeys pqSalt seed_s).macKey st.peerIk st.myIk msg.wire →
    gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey →
    consumeMessageKey c msg.counter = some (seed_c, c') →
    gamma interpretation S g seed_c = gamma interpretation S g seed_s →
    seed_s = seed_c

/-- Byte-equal seeds `seed_s` and `seed_c` are term-equal given `A2bSeedShapeEqRes` and
`A2bSeedRkAliasRes`. -/
theorem a2b_seedEq_of_shapeRes
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (acc : List MachineEvent)
    (hrun : ModelRun r₀ ms)
    (hA : A2bSeedShapeEqRes interpretation r₀ S g ms acc)
    (hB : A2bSeedRkAliasRes interpretation r₀ S g ms acc)
    (p : Participant) (stateIdx : Nat) (st : TRState) (c c' : RecvChain) (t : DY.Bytes)
    (msg : TRSignalMsg) (skIdx rIdx_s srcIdx : Nat) (seed_s seed_c pqSalt : DY.Bytes)
    (body : HwBytes) (rec : RecordRec)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true)
    (hrel : StateRel interpretation S g st rec)
    (hnd : (rec.current.receiverChains.map ChainRec.senderRatchetKey).Nodup)
    (hver : msg.version = messageVersion) (hc : c ∈ st.recv)
    (hrep : t ∈ recvRepresentations interpretation r₀ S g ms body)
    (hparse : parseTrSignalMsg t = some msg)
    (hnc : ¬ RecvCollision interpretation r₀ S g ms t)
    (hsk : ((runTraceMoves r₀ ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p)
        msg.ratchetKey msg.counter seed_s rIdx_s srcIdx⟩)
    (hmac_eq : msg.mac =
      computeMac (trMsgKeys pqSalt seed_s).macKey st.peerIk st.myIk msg.wire)
    (hγrk : gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey)
    (hcons : consumeMessageKey c msg.counter = some (seed_c, c'))
    (hγ : gamma interpretation S g seed_c = gamma interpretation S g seed_s) :
    seed_s = seed_c := by
  cases hf : findRecvChain st.recv msg.ratchetKey with
  | none =>
    exact hB p stateIdx st c c' t msg skIdx rIdx_s srcIdx seed_s seed_c pqSalt body
      hst hcur hc hf hrep hparse hver hnc hsk hmac_eq hγrk hcons hγ
  | some c₀ =>
    have hf' : st.recv.find? (·.ratchetKey == msg.ratchetKey) = some c₀ := hf
    have hk₀ : c₀.ratchetKey = msg.ratchetKey := by simpa using List.find?_some hf'
    have hcc : c₀ = c := a2b_recvChain_eq_of_gamma hrel hnd
      (List.mem_of_find?_eq_some hf') hc (by rw [hk₀, hγrk])
    rw [hcc] at hf
    by_cases hsh : (gamma' interpretation S g seed_c).shape =
        (gamma' interpretation S g seed_s).shape
    · exact hA p stateIdx st c c' t msg skIdx rIdx_s srcIdx seed_s seed_c pqSalt body
        hst hcur hc hf hrep hparse hver hnc hsk hmac_eq hcons hγ hsh
    · obtain ⟨ks, ms_, hs_form⟩ := a2b_skippedSeed_hmac hrun.2.2.1.1 hsk
      obtain ⟨kc, mc, hc_form⟩ := a2b_consume_seed_hmac hcons
      have hst_avail := Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r₀ ms
        (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
      have hseed_c : recvSeed st msg = some seed_c := by
        have hf_dr : findRecvChain st.toDRState.recv msg.ratchetKey = some c := hf
        unfold recvSeed recvChainFor
        simp only [hver, hf_dr, hcons, Option.map_some, ↓reduceIte]
      exfalso; apply hnc; unfold RecvCollision; simp only [hparse]; refine Or.inl ?_
      unfold MemoCollisionOn; dsimp only
      have hs_t : (seed_s, (gamma' interpretation S g seed_s).shape,
          gamma interpretation S g seed_s) ∈ (gamma' interpretation S g t).memo := by
        rw [parseTrSignalMsg_eq_concat hparse]
        refine memo_rhs_subset_memo_concat interpretation S g _ _ ?_
        rw [hmac_eq]
        exact a2b_memo_mem_computeMac_seed interpretation S g _ _ _ _ _
          (a2b_self_memo_of_hmac interpretation S g hs_form)
      have hc_new : (seed_c, (gamma' interpretation S g seed_c).shape,
          gamma interpretation S g seed_c) ∈
          (t :: (whisperTrials interpretation r₀ S g (runTraceMoves r₀ ms) msg).flatMap
            (trialTerms (honestSalts r₀ ms) msg)).flatMap
            (fun u => (gamma' interpretation S g u).memo) :=
        List.mem_flatMap.mpr ⟨_, List.mem_cons_of_mem _
          (computeMac_mem_whisperTrialTerms hst_avail (List.mem_cons_self ..) hseed_c),
          a2b_memo_mem_computeMac_seed interpretation S g _ _ _ _ _
            (a2b_self_memo_of_hmac interpretation S g hc_form)⟩
      refine ⟨_, List.mem_flatMap.mpr ⟨t, List.mem_cons_self .., hs_t⟩,
        _, List.mem_append_right _ hc_new, fun h => hsh h.symm, Or.inl (by
          subst hs_form
          dsimp only [assumedInjective, hmac, DY.KdfExtract.kdfExtract,
            DY.KdfExtract.CanKdfExtract.kdfExtract]
          rw [DY.BytesView.view_pack (SubF := DY.KdfExtract.KdfExtract.SubF)]; simp),
        (by intro h; rw [List.append_nil] at h; exact (not_mem_plaintextTerms_of_hmac hs_form h).elim),
        (by intro h; rw [List.append_nil] at h; exact (not_mem_plaintextTerms_of_hmac hc_form h).elim),
        hγ.symm⟩

export Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
  (skippedSeedsFor A2bCrossSeedMacGuess A2bCrossSeedExcl a2b_mem_skippedSeedsFor)

/-- Shared seed-equality discharge from `A2bCrossSeedExcl`, `A2bSeedShapeEqRes`, and
`A2bSeedRkAliasRes` given unpacked existing-chain receive witnesses. -/
theorem a2b_seedEq_of_crossSeed_and_shapeRes
    {interpretation : ExternInterpretation} (hceh : ExternCryptoLawsHold interpretation)
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} (hS : S = compSemOf interpretation r₀)
    {g : Ghost} {ms : List Move} {acc : List MachineEvent}
    (hrun : ModelRun r₀ ms)
    (hX : A2bCrossSeedExcl interpretation r₀ S g ms acc)
    (hA : A2bSeedShapeEqRes interpretation r₀ S g ms acc)
    (hB : A2bSeedRkAliasRes interpretation r₀ S g ms acc)
    {p : Participant} {stateIdx skIdx rIdx_s srcIdx : Nat} {st : TRState} {c c' : RecvChain}
    {t : DY.Bytes} {msg : TRSignalMsg} {seed_s seed_c pqSalt : DY.Bytes} {body : HwBytes}
    {g_rw : RecvWireGhost} {m : SignalMessage} {remIk : IdentityKey} {ck_adv : ChainKey}
    {mkGen : MessageKeyGenerator} {newPqrState : HwBytes} {pqrKey : HKDF.Salt} {addr : Option HwBytes}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true)
    (hrel : StateRel interpretation S g st (sessionToRecordRec g_rw.sess))
    (hnd : ((sessionToRecordRec g_rw.sess).current.receiverChains.map
      ChainRec.senderRatchetKey).Nodup)
    (hver : msg.version = messageVersion) (hc_mem : c ∈ st.toDRState.recv)
    (hrep : t ∈ recvRepresentations interpretation r₀ S g ms body)
    (hparse : parseTrSignalMsg t = some msg) (hnc : ¬ RecvCollision interpretation r₀ S g ms t)
    (hsk : ((runTraceMoves r₀ ms).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo p) msg.ratchetKey msg.counter
        seed_s rIdx_s srcIdx⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed_s).macKey st.peerIk st.myIk msg.wire)
    (hfind_s : (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true)
    (hγ_c : gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey)
    (hcons : consumeMessageKey c msg.counter = some (seed_c, c'))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hpq : g_rw.sess.state.pqRatchetState = gamma interpretation S g st.spqr)
    (hks : TRKeyShape interpretation S g st)
    (hRem : g_rw.sess.state.remoteIdentity = some remIk)
    (hMkGen : mkGen = ck_adv.messageKeys (cryptoOf' interpretation).F)
    (hSeedEq : (ck_adv.messageKeys (sha256CompressFunction interpretation)).seed =
      gamma interpretation S g seed_c)
    (hCntEq : (ck_adv.messageKeys (sha256CompressFunction interpretation)).counter = m.counter)
    (hMac : m.verifyMacWithAddresses (cryptoOf' interpretation).F addr remIk
      g_rw.sess.state.localIdentity
      (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey = true)
    (hrecv_spqr : (spqrModelOf interpretation).recv
      g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey)) :
    seed_s = seed_c := by
  by_cases hγ : gamma interpretation S g seed_c = gamma interpretation S g seed_s
  · exact a2b_seedEq_of_shapeRes interpretation r₀ S g ms acc hrun hA hB p stateIdx st c c'
      t msg skIdx rIdx_s srcIdx seed_s seed_c pqSalt body _ hst hcur hrel hnd hver hc_mem
      hrep hparse hnc hsk hmac_eq hγ_c hcons hγ
  · have hst_avail := Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r₀ ms
      (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
    obtain ⟨hwire_t, hmac_t, _, _⟩ := hrep.2.2.2 msg hparse
    let k_own : DY.Bytes :=
      ({ st := st.spqr, msg := msg.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
    have hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms) st msg :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hst_avail, beq_self_eq_true _⟩)
    have hk_own_gam := (spqrRecv_step_gamma_state_and_key interpretation hceh r₀ S hS g ms
      body st g_rw t msg m newPqrState pqrKey hpq hrep hparse htry hrecv_spqr).2
    have hmkGen_eq : mkGen = ⟨gamma interpretation S g seed_c, m.counter⟩ := by
      rw [hMkGen]; change ck_adv.messageKeys (sha256CompressFunction interpretation) = _
      rcases h : ck_adv.messageKeys (sha256CompressFunction interpretation) with ⟨sd, ct⟩
      rw [h] at hSeedEq hCntEq; dsimp only at hSeedEq hCntEq; subst hSeedEq hCntEq; rfl
    obtain ⟨_, hmk_mk, _, _⟩ :=
      gamma_trMsgKeys_eq_generateKeys interpretation S g k_own seed_c m.counter pqrKey hk_own_gam
    obtain ⟨_, _, _, hloc_ser, ⟨rem0, hrem0, hrem_ser⟩, _⟩ :=
      stateRel_sessionToRecordRec_extract_TR interpretation S g st g_rw.sess hrel
    rw [hRem] at hrem0; cases Option.some.inj hrem0
    have hMacBytes : body.drop (body.length - 8) = gamma interpretation S g
        (computeMac (trMsgKeys k_own seed_c).macKey st.peerIk st.myIk msg.wire) := by
      simp only [SignalMessage.verifyMacWithAddresses, Bool.and_eq_true, SignalMessage.verifyMac,
        macLength, beq_iff_eq,
        _root_.Symbolic.Proofs.Swarm.SharedHelpers.tryFrom_serialized_eq htry] at hMac
      rw [← hMac.1]
      exact gamma_computeMac_tr interpretation S g (trMsgKeys k_own seed_c).macKey
        st.peerIk st.myIk msg.wire remIk g_rw.sess.state.localIdentity
        (mkGen.generateKeys (cryptoOf' interpretation).F pqrKey).macKey
        (by rw [hmkGen_eq]; exact hmk_mk) (hrem_ser.trans hks.peerIk_ser)
        (hloc_ser.trans hks.myIk_ser) (body.take (body.length - 8)) hwire_t.symm
    exact (hnc (hX t ⟨msg, hparse, hver, seed_s, a2b_mem_skippedSeedsFor hsk, pqSalt, st,
      hst_avail, hfind_s, hmac_eq, st, hst_avail, c, hc_mem, seed_c, c',
      hγ_c, hcons, hγ, k_own, hk_own, hMacBytes.symm.trans hmac_t.symm⟩)).elim

/-- Discharges `A2bSkStepSeedEq` from `A2bCrossSeedExcl`, `A2bSeedShapeEqRes`, and
`A2bSeedRkAliasRes`. -/
theorem a2b_skStepSeedEq_of_shapeRes
    (interpretation : ExternInterpretation) (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (hwf : ProtocolSetupWF r₀)
    (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    (g : Ghost) (ms : List Move) (acc : List MachineEvent)
    (hcompat : GhostAndSemMatchSetup interpretation r₀ S g) (hrun : ModelRun r₀ ms)
    (hat : RecvDecStepAt.RecvAtFacts interpretation r₀ S g ms)
    (hX : A2bCrossSeedExcl interpretation r₀ S g ms acc)
    (hA : A2bSeedShapeEqRes interpretation r₀ S g ms acc)
    (hB : A2bSeedRkAliasRes interpretation r₀ S g ms acc) :
    A2bSkStepSeedEq interpretation r₀ S g ms acc := by
  intro p stateIdx st c t msg skIdx rIdx_s srcIdx seed_s pqSalt body r g_rw m ci rc ck
    hst hcur hrel hc hrep hparse hnc hsk hmac_eq hfind_s hwire htry hrc hrc_key hck
    hstep_idx heval newPqrState pqrKey hver hnd hpq hks hrecv_spqr
  obtain ⟨_, remIk, ck_adv, _, _, _, mkGen, _, _, _, hRem, hFind, hNotLt,
      hJump, hAdv, hNext, hSet, hMkGen, hMac, _, _, _⟩ :=
    evalRecvWireWithCoinsW_noRatchet_inv interpretation body r g_rw m ci rc ck
      newPqrState pqrKey hwire htry hrc hrc_key hck hstep_idx
      (nodup_senderRatchetKey_of_rec hnd) hrecv_spqr heval
  have hst_avail := Symbolic.Swarm.CREF.TR.RecvHistStep2.mem_availableStates_of_at? r₀ ms
    (Symbolic.Swarm.CREF.TR.FreshSigma.at?_eq_some_of_getLocalState_some hst)
  have hRkLens := hat.lens st hst_avail
  have hCkLens := (trStateRkCkIk_of_getLocalState hrun hst).recv_ck_len
    interpretation S g hwf hcompat
  obtain ⟨_, _, c₀, _, seed_c, c', _, hc0, _, _, htheir, _, _,
      hcons₀_bv, hSeedEq, hCntEq, _, _, _, _, _⟩ :=
    stateRel_and_consumeMessageKey_of_existing_tr interpretation S g hrel
      (nodup_ratchetKey_of_stateRel_tr hrel hnd) hCkLens
      (gamma_litOf interpretation S g newPqrState) hFind hNotLt hJump hAdv hNext hSet
  have hc₀_mem := List.mem_of_getElem? hc0
  have hc_mem := List.mem_of_getElem? hc
  obtain ⟨_, hrk_m, _, hctr_m, _⟩ := (hrep.2.2.2 msg hparse).2.2.2 m htry
  have hγ_c₀ : gamma interpretation S g c₀.ratchetKey = m.senderRatchetKey.bytes.toList := by
    rw [htheir]; simp [vec32, hRkLens c₀ hc₀_mem]
  obtain ⟨c₁, hc₁, _, hγ_c₁⟩ := a2b_modelChain_of_binChain hrel hrc hck
  cases Option.some.inj (hc.symm.trans hc₁)
  cases a2b_recvChain_eq_of_gamma hrel hnd hc₀_mem hc_mem (by rw [hγ_c₀, hγ_c₁, hrc_key])
  have hcons : consumeMessageKey c msg.counter = some (seed_c, c') :=
    (show UInt32.ofBitVec m.counter = msg.counter from UInt32.ext hctr_m.symm) ▸ hcons₀_bv
  exact ⟨seed_c, c', hcons,
    a2b_seedEq_of_crossSeed_and_shapeRes hceh hS hrun hX hA hB hst hcur hrel hnd hver hc_mem
      hrep hparse hnc hsk hmac_eq hfind_s (hγ_c₀.trans hrk_m.symm) hcons htry hpq hks hRem
      hMkGen hSeedEq hCntEq hMac hrecv_spqr⟩

end Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure
