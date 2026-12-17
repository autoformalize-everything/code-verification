/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
public import Symbolic.Proofs.Refinement.Composed.Cli.OldShape -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBad -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieBExclPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.AcceptCliPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.OooPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.PromDecTiePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepNoRatchetWAtHelpersPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPure
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Opk
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2ProvBPureA
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2Pure
import Symbolic.Proofs.Swarm.CREF.RecvWire.By2SupplyA
import Symbolic.Proofs.Swarm.CREF.RecvWire.SkippedProvBPure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SlotG2Pure
import Symbolic.Proofs.Swarm.CREF.RecvWire.SpinePeelPure
import Symbolic.Proofs.Swarm.CREF.TR.Leaks
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure

/-!
# Promote Raw-Explanation Branches and `PromExplainOK` Assembly

Constructs single-trace `PromXplRawKnWitness` witnesses across all three decrypt branches
(`Skipped`, `NoRatchet`, `RatchetDH`) via `SlotG2Pure` witness cores and assembles `PromExplainOK`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure

cref_open
cref_open_tr

open DY DY.Literal DY.Libsignal
open DY.Libsignal.PQXDH (opkUsedB)
open DY.Libsignal.HwEvents (MachineEvent StateAndMessage)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli)
open DY.Libsignal.TripleRatchet (findRecvChain TRState TRSignalMsg parseTrSignalMsg
  isCurrentSnapshot skippedKeyUsedB receiverKeyUsedB)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.RngG.CliPure.R3 (RecordChainsWF3)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry TRRecvAllCollide
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep hiding StEntry TREntry
  isCurrentSnapshot_append_non_st at?_eq_none_of_le at?_append_of_lt
open Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt
open Symbolic.Swarm.CREF.TR.FreshSigma hiding TREntry StEntry
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure (rcv_byteChainReselectAt_of_c16
  rcv_skippedNotJunkSeedProvAt_of_notLowAll rcv_honestSkelUniq_of_matchedPrefix
  rcv_hPkDNR_of_reselect skipped_pk_dispatch_atK' rcv_abs_of_matchedPrefix
  skippedFreshAliasExclB_of_reach slotG2_unpack_chains slotG2_skipped_witness_core
  slotG2_noRatchet_witness_core slotG2_ratchetDH_witness_core)

/-! ## Shared branch helpers -/

private def promRwGhost (rec : HwBytes) (sess : Session HwBytes) (msg : HwBytes) :
    RecvWireGhost :=
  { who := 1, aPtr := 0, meBytes := [], stateBytes := rec, sess := sess,
    wirePtr := 0, wireBytes := wireWhisperTag :: msg, cur := 0, rest := [], tlsInit := none }

private theorem prom_rawDecrypt_2as
    {interpretation : ExternInterpretation} {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g : Ghost} {ms₁ : List Move} {acc blkTail : List MachineEvent}
    {p : Participant} {stateIdx : Nat} {st : TRState} {pqSalt t : DY.Bytes} {m : Move}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ acc)
    (hpq_kn : pqSalt.AttackerKnows (runTraceMoves r₀ ms₁))
    (ht_kn : t.AttackerKnows (runTraceMoves r₀ ms₁))
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms₁) stateIdx = true)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st)
    (hstep :
      let tr₀ := runTraceMoves r₀ ms₁
      let ms₂ := ms₁ ++ [Move.attackerSend pqSalt, Move.attackerSend t]
      runTraceMoves r₀ ms₂ =
        (tr₀.append (⟨pqSalt⟩ : Network.ExecEntryT)).append (⟨t⟩ : Network.ExecEntryT) →
      ModelRun r₀ ms₂ →
      isCurrentSnapshot (runTraceMoves r₀ ms₂) stateIdx = true →
      ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
        (runTraceMoves r₀ ms₂)).1 = some st →
      (runTraceMoves r₀ ms₂).getMessageSentAt (tr₀.length + 1) = some t →
      (∀ key : DY.Bytes,
        (((runTraceMoves r₀ ms₂).append (⟨key⟩ : Network.ExecEntryT)).at? tr₀.length :
          Option Network.ExecEntryT) = some ⟨pqSalt⟩) →
      (∀ key : DY.Bytes,
        ((((runTraceMoves r₀ ms₂).append (⟨32⟩ : DY.Random.ExecEntryT)).append
          (⟨key⟩ : Network.ExecEntryT)).at? tr₀.length : Option Network.ExecEntryT) =
          some ⟨pqSalt⟩) →
      ModelRun r₀ (ms₂ ++ [m]) ∧
      List.Forall₂ (EventMatchesEntry interpretation r₀ S g) blkTail
        (m.vis (runTraceMoves r₀ ms₂))) :
    RawDecryptMatched interpretation r₀ S g
      (ms₁ ++ ([.attackerSend pqSalt, .attackerSend t] ++ [m])) (acc ++ blkTail) := by
  let tr₀ := runTraceMoves r₀ ms₁
  let ms_a1 := ms₁ ++ [Move.attackerSend pqSalt]
  let ms_a2 := ms_a1 ++ [Move.attackerSend t]
  have hms_eq : ms₁ ++ [Move.attackerSend pqSalt, Move.attackerSend t] = ms_a2 := by
    simp [ms_a2, ms_a1, List.append_assoc]
  have htr_a1 : runTraceMoves r₀ ms_a1 = tr₀.append (⟨pqSalt⟩ : Network.ExecEntryT) := by
    rw [runTrace_snoc]; exact Symbolic.Swarm.CREF.b5_attackerSend_next _ _
  have htr_a2 : runTraceMoves r₀ ms_a2 =
      (tr₀.append (⟨pqSalt⟩ : Network.ExecEntryT)).append (⟨t⟩ : Network.ExecEntryT) := by
    rw [runTrace_snoc, htr_a1]; exact Symbolic.Swarm.CREF.b5_attackerSend_next _ _
  have hmp1 := matchedPrefix_attackerSend hmp hpq_kn
  have hmp2 := matchedPrefix_attackerSend hmp1
    (htr_a1 ▸ DY.Bytes.AttackerKnows_le t tr₀ _ (Trace.append_le tr₀ _) ht_kn)
  have hlen1 : (tr₀.append (⟨pqSalt⟩ : Network.ExecEntryT)).length = tr₀.length + 1 := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hcur2 : isCurrentSnapshot (runTraceMoves r₀ ms_a2) stateIdx = true := by
    rw [htr_a2, RecvDec.isCurrentSnapshot_append_non_st _ _ rfl,
      RecvDec.isCurrentSnapshot_append_non_st _ _ rfl]; exact hcur
  have hst2 : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms_a2)).1 = some st := by
    rw [runTrace_snoc, getLocalState_attackerSend, runTrace_snoc, getLocalState_attackerSend]
    exact hst
  have hmsg2 : (runTraceMoves r₀ ms_a2).getMessageSentAt (tr₀.length + 1) = some t := by
    rw [runTrace_snoc, htr_a1, ← hlen1]; exact getMessageSentAt_attackerSend _ t
  have hpq0 : ((runTraceMoves r₀ ms_a2).at? tr₀.length : Option Network.ExecEntryT) = some ⟨pqSalt⟩ := by
    rw [htr_a2, RecvDec.at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)]
    exact Trace.at?_append tr₀ (⟨pqSalt⟩ : Network.ExecEntryT)
  have hlen_a2 : (runTraceMoves r₀ ms_a2).length = tr₀.length + 2 := by
    rw [htr_a2]; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hpqAt1 : ∀ key : DY.Bytes,
      (((runTraceMoves r₀ ms_a2).append (⟨key⟩ : Network.ExecEntryT)).at? tr₀.length :
        Option Network.ExecEntryT) = some ⟨pqSalt⟩ := fun _ => by
    rw [RecvDec.at?_append_of_lt _ _ (by omega)]; exact hpq0
  have hpqAt2 : ∀ key : DY.Bytes,
      ((((runTraceMoves r₀ ms_a2).append (⟨32⟩ : DY.Random.ExecEntryT)).append
        (⟨key⟩ : Network.ExecEntryT)).at? tr₀.length : Option Network.ExecEntryT) =
        some ⟨pqSalt⟩ := fun _ => by
    rw [RecvDec.at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hlen_a2]; omega),
      RecvDec.at?_append_of_lt _ _ (by omega)]
    exact hpq0
  rw [← List.append_assoc]
  obtain ⟨hrun3, hforTail⟩ := hstep (hms_eq ▸ htr_a2) (hms_eq ▸ hmp2.2.1) (hms_eq ▸ hcur2)
    (hms_eq ▸ hst2) (hms_eq ▸ hmsg2) (hms_eq ▸ hpqAt1) (hms_eq ▸ hpqAt2)
  exact ⟨hmp2.1, hrun3, by rw [runVis_snoc]; exact RecvDec.forall₂_append (hms_eq ▸ hmp2.2.2.2.2.2) hforTail⟩

private theorem prom_eventMatches_recv {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {stateIdx : Nat} {t : DY.Bytes} {wire : HwBytes} {pf : PreKeyFields}
    (hpf : parsePreKeyWire wire = some pf)
    (hbk : ∃ ek ∈ sessionBaseKeys tr stateIdx, pf.baseKey.take 33 = ecKey (gamma interpretation S g ek))
    (ht_gam : gamma interpretation S g t = pf.message) :
    EventMatchesEntry interpretation r₀ S g (.recv wire)
      ⟨.recv, [t], .preKeyInner (sessionBaseKeys tr stateIdx), none⟩ :=
  ⟨rfl, t, pf, rfl, hpf, hbk, ht_gam.symm⟩

private theorem prom_eventMatches_trEntry {interpretation : ExternInterpretation}
    {r₀ : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tm : DY.Bytes} {bs : HwBytes}
    (hgam : gamma interpretation S g tm = bs) :
    EventMatchesEntry interpretation r₀ S g (.accept bs) (trEntry .accept tm) ∧
      EventMatchesEntry interpretation r₀ S g (.rng bs) (trEntry .rng tm) :=
  ⟨⟨rfl, by simp only [trEntry, trLayout, List.map, hgam]; rfl⟩,
   ⟨rfl, by simp only [trEntry, trLayout, List.map, hgam]; rfl⟩⟩

section PromBranches
variable {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {who : List Participant} {ok : Nat → Bool}
  {j : Nat} {e' : PromTurn} {mid acc : List MachineEvent}
  {rec : HwBytes} {tag : BitVec 8} {body : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields}
  {sess sess' : Session (List (BitVec 8))} {coins : BitVec 256}
  {expected : Option (List (BitVec 8))} {pt : List (BitVec 8)}
  {g : Ghost} {ms : List Move} {t' : DY.Bytes}

private theorem prom_branch_entry {b : HwBytes} (hwf : ProtocolSetupWF r)
    (hC : PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt)
    (hc : CleanBy interpretation r S who ok g ms acc) :
    let g_rw := promRwGhost rec sess pf.message
    PureTRRecordStateInv interpretation r S (pureTrSlots r) g ms
        (fun q => if q = r.bob then some rec else none) ∧
      ∃ (rec₀ : RecordRec) (st₀ : TRState) (stateIdx₀ : Nat),
        rec = recordBytes rec₀ ∧
        ((PersistentLocalState.getLocalState r.bob stateIdx₀ : Traceful TRState).run
          (runTraceMoves r ms)).1 = some st₀ ∧
        isCurrentSnapshot (runTraceMoves r ms) stateIdx₀ = true ∧
        StateRel interpretation S g st₀ rec₀ ∧
        (∀ c ∈ (sessionToRecordRec g_rw.sess).current.receiverChains,
          ∀ k ∈ c.messageKeys, ∃ pk rIdx srcIdx skIdx seed,
            (runTraceMoves r ms).EventLoggedAt
              (TREvent.SkippedKeyStored (st₀.sessionInfo r.bob) pk
                (UInt32.ofBitVec k.1) seed rIdx srcIdx) skIdx ∧
            (!skippedKeyUsedB (runTraceMoves r ms) skIdx) = true ∧
            (!receiverKeyUsedB (runTraceMoves r ms) (st₀.sessionInfo r.bob)
              seed (UInt32.ofBitVec k.1) rIdx) = true ∧
            gamma interpretation S g seed = k.2 ∧
            c.senderRatchetKey = serializedKey (gamma interpretation S g pk) ∧
            (findRecvChain st₀.toDRState.recv pk).isSome = true) ∧
        TRKeyShape interpretation S g st₀ ∧
        StateRel interpretation S g st₀ (sessionToRecordRec g_rw.sess) ∧
        RecordChainsWF3 (sessionToRecordRec g_rw.sess) ∧
        (sess.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup ∧
        g_rw.sess.state.pqRatchetState = gamma interpretation S g st₀.spqr := by
  have hss : SingleSession rec :=
    let ⟨rr₀, _, hrec_rr₀, hprev₀, _⟩ := hC.entry.pm; ⟨rr₀, hrec_rr₀, hprev₀⟩
  have hrsi : PureTRRecordStateInv interpretation r S (pureTrSlots r) g ms
      (fun q => if q = r.bob then some rec else none) :=
    (pureCRecRelH_single (hC.entry.ready.2.1.recs hc r.bob rec hC.entry.rec_lookup).2.2 hss).elim
      id fun ⟨hab, _⟩ => absurd hab.symm hwf.1
  obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, hsk_pre₀, _, hks₀, hnd₀⟩ :=
    hrsi r.bob rec (by simp only [↓reduceIte])
  let g_rw := promRwGhost rec sess pf.message
  obtain ⟨hnorm_eq, hrel₀_sess, hpq_sess, _, _, _, _⟩ :=
    pqRatchetState_eq_gamma_pending interpretation S g rec rec₀ st₀ st₀ g_rw hrecBytes₀ hrel₀
      hC.out.hcan_in rfl
  obtain ⟨hrc_rec₀, hnd₀_sess, hnodup_rc⟩ := slotG2_unpack_chains hnorm_eq hnd₀
  exact ⟨hrsi, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀,
    fun c hc_mem => hsk_pre₀ c (hrc_rec₀.symm ▸ hc_mem),
    hks₀, hrel₀_sess, hnd₀_sess, hnodup_rc, hpq_sess⟩

section RawBranchLeaves
variable (hext : ExternContractsHoldCli interpretation) (hwf : ProtocolSetupWF r)
  (hSeq : S = compSemOf interpretation r)
  (hC : PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec (tag :: body) sm pf
    sess sess' coins expected pt)
  (hc : CleanBy interpretation r S who ok g ms acc)
  (ht' : t' ∈ recvRepresentations interpretation r S g ms pf.message)
  (hncol : ¬ RecvCollision interpretation r S g ms t')
include hext hwf hSeq hC hc ht' hncol

private theorem prom_rawKn_skipped_at
    (hsel : PromDecSelSkipped sess pf.inner mid coins)
    (hAtF : TR.RecvDecStepAt.RecvAtFacts interpretation r S g ms)
    (hnors : RecvExcuseFree interpretation r S who ok g ms acc (.recv (tag :: body))
      (mid ++ [.accept pt]) pf.message t') :
    PromXplRawKnWitness interpretation r S g ms acc mid r.bob tag body pf.message pt := by
  have hmp := hc.matched
  have hch := hC.entry.ready.2.1.hist hc
  have hPkD := skipped_pk_dispatch_atK' hext hwf hc
    (rcv_skippedNotJunkSeedProvAt_of_notLowAll hmp.2.1.2.2.1.1 hch.2.1)
    (rcv_byteChainReselectAt_of_c16 interpretation r S _ _ _) hch.2.2.1
    (skippedFreshAliasExclB_of_reach (τ₁ := acc) interpretation hmp.2.1.2.2.1.1)
  have htry := parsePreKeyWire_inner_tryFrom hC.out.hpf
  let g_rw := promRwGhost rec sess pf.message
  obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, hsk_pre₀', hks₀,
    hrel₀_sess, _, hnodup_rc, hpq_sess⟩ := prom_branch_entry hwf hC hc
  obtain ⟨_, _, _, _, _, _, hBase, hBr⟩ := prom_exec_branch_out hC.out
  obtain ⟨_, hmid_nil, _, _, _, hTake, hMac⟩ := prom_br_skipped hBr hnodup_rc hsel
  subst hmid_nil
  obtain ⟨rIdx, srcIdx, skIdx, seed, t_m, msg', pqSalt, ptTerm, _, key, spqrMsgIdx, ht_m_rep,
      hpqSalt_kn, ht_m_kn, hparse', hver', hsk_at', hunused, hspqr_step, hmac', hdec', ht_m_gam,
      hpt_gam, hfind_pk⟩ :=
    slotG2_skipped_witness_core hext hwf hSeq hmp hC.entry.ready.2.1.sendsFit hAtF hPkD
      hrecBytes₀ hst₀ hrel₀ hrel₀_sess hks₀ hsk_pre₀' hC.out.hcan_in hpq_sess
      (hC.entry.sent_eq ▸ hC.entry.pqh pf hC.out.hpf) htry ht' (by rw [hC.ver]; rfl) hncol
      hnors.1 hBase.hRem hTake hMac hBase.hDec hBase.hSpqr
  have hbk := prom_baseKeyInSession_of_rbks hC.entry.pm hC.out.hpf hC.entry.rec_lookup
    (hC.entry.ready.2.1.bks hc) hmp.2.1 hst₀ hcur₀ ⟨fun _ _ _ => rfl, rfl⟩ pqSalt t_m
  have hwrap : decide (tag ≠ wireWhisperTag) = true :=
    decide_eq_true (promXpl_tag_ne_wireWhisperTag_of_parsePreKeyWire hC.out.hpf)
  refine ⟨g, stateIdx₀, spqrMsgIdx, pqSalt, t_m,
    Move.decryptSkipped r.bob stateIdx₀ ((runTraceMoves r ms).length + 1) skIdx
      (runTraceMoves r ms).length spqrMsgIdx (decide (tag ≠ wireWhisperTag)),
    ⟨fun _ _ _ => rfl, rfl⟩, ht_m_rep, hpqSalt_kn, hcur₀, Or.inr ⟨skIdx, rfl⟩, ?_⟩
  rw [hwrap]
  exact prom_rawDecrypt_2as (blkTail := [.recv (tag :: body), .accept pt])
    hmp hpqSalt_kn ht_m_kn hcur₀ hst₀ fun htr2 hrun2 hcur2 hst2 hmsg2 hpqAt1 _ => by
      let ms₂ := ms ++ [Move.attackerSend pqSalt, Move.attackerSend t_m]
      have hsk2 : ((runTraceMoves r ms₂).at? skIdx : Option RecvDec.TREntry) =
          some ⟨TREvent.SkippedKeyStored (st₀.sessionInfo r.bob) msg'.ratchetKey msg'.counter
            seed rIdx srcIdx⟩ := by
        rw [htr2, RecvDec.at?_append_non_entry _ _ rfl, RecvDec.at?_append_non_entry _ _ rfl]
        exact hsk_at'
      have hunused2 : skippedKeyUsedB (runTraceMoves r ms₂) skIdx = false := by
        rw [htr2, skippedKeyUsedB_append_non_tr_a2 _ _ rfl, skippedKeyUsedB_append_non_tr_a2 _ _ rfl]
        exact hunused
      have hnext := decryptSkipped_next_eq (wrapped := true) hst2 hmsg2 hparse' hver' hsk2 hunused2
        hspqr_step (hpqAt1 key) hmac' hdec' hfind_pk
      refine ⟨modelRun_snoc_decryptSkipped r.bob stateIdx₀ ((runTraceMoves r ms).length + 1) skIdx
        (runTraceMoves r ms).length spqrMsgIdx true hrun2 hcur2, ?_⟩
      rw [vis_decryptSkipped hnext, decVis_true, hmsg2, newRandoms_decSkippedTr,
        receivedPlaintext_decSkippedTr, exposures_decSkippedTr]
      exact List.Forall₂.cons (prom_eventMatches_recv hC.out.hpf hbk ht_m_gam)
        (List.Forall₂.cons (prom_eventMatches_trEntry hpt_gam).1 List.Forall₂.nil)

private theorem prom_rawKn_noRatchet_at
    (hsel : PromDecSelNoRatchet sess pf.inner mid coins)
    (hAtF : TR.RecvDecStepAt.RecvAtFacts interpretation r S g ms)
    (hnors : RecvExcuseFree interpretation r S who ok g ms acc (.recv (tag :: body))
      (mid ++ [.accept pt]) pf.message t') :
    PromXplRawKnWitness interpretation r S g ms acc mid r.bob tag body pf.message pt := by
  have hmp := hc.matched
  have hPkD := rcv_hPkDNR_of_reselect hext.1 hwf hc (rcv_honestSkelUniq_of_matchedPrefix hmp)
    (rcv_abs_of_matchedPrefix hmp) (rcv_byteChainReselectAt_of_c16 interpretation r S _ _ _)
  have htry := parsePreKeyWire_inner_tryFrom hC.out.hpf
  let g_rw := promRwGhost rec sess pf.message
  obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, _, hks₀,
    hrel₀_sess, hnd₀_sess, hnodup_rc, hpq_sess⟩ := prom_branch_entry hwf hC hc
  obtain ⟨_, _, _, _, _, _, hBase, hBr⟩ := prom_exec_branch_out hC.out
  obtain ⟨_, ck_adv, _, _, hmid_nil, _, hFind, hNotLt, hJump, hAdv, hNext, hSet, hMkGen, hMac⟩ :=
    prom_br_noRatchet hBr hnodup_rc hsel
  subst hmid_nil
  obtain ⟨_, _, _, t_m, msg', pqSalt, ptTerm, _, key, spqrMsgIdx, ht_m_rep, hpqSalt_kn, ht_m_kn,
      hparse', hver', hfind', hcons', hspqr_step, hmac', hdec', ht_m_gam, hpt_gam⟩ :=
    slotG2_noRatchet_witness_core hext hwf hSeq hmp hC.entry.ready.2.1.sendsFit hAtF hPkD
      hrecBytes₀ hst₀ hrel₀ hrel₀_sess hks₀ hnd₀_sess hC.out.hcan_in hpq_sess
      (hC.entry.sent_eq ▸ hC.entry.pqh pf hC.out.hpf) htry ht' (by rw [hC.ver]; rfl) hncol
      hnors.1 hBase.hRem hFind hNotLt hJump hAdv hNext hSet hMkGen hMac hBase.hDec hBase.hSpqr
  have hbk := prom_baseKeyInSession_of_rbks hC.entry.pm hC.out.hpf hC.entry.rec_lookup
    (hC.entry.ready.2.1.bks hc) hmp.2.1 hst₀ hcur₀
    (cBadSigmaFrame_refl g (runTraceMoves r ms).length) pqSalt t_m
  have hwrap : decide (tag ≠ wireWhisperTag) = true :=
    decide_eq_true (promXpl_tag_ne_wireWhisperTag_of_parsePreKeyWire hC.out.hpf)
  refine ⟨g, stateIdx₀, spqrMsgIdx, pqSalt, t_m,
    Move.decrypt r.bob stateIdx₀ ((runTraceMoves r ms).length + 1) (runTraceMoves r ms).length
      spqrMsgIdx (decide (tag ≠ wireWhisperTag)),
    cBadSigmaFrame_refl g (runTraceMoves r ms).length, ht_m_rep, hpqSalt_kn, hcur₀, Or.inl rfl, ?_⟩
  rw [hwrap]
  exact prom_rawDecrypt_2as (blkTail := [.recv (tag :: body), .accept pt])
    hmp hpqSalt_kn ht_m_kn hcur₀ hst₀ fun _ hrun2 hcur2 hst2 hmsg2 hpqAt1 _ => by
      let ms₂ := ms ++ [Move.attackerSend pqSalt, Move.attackerSend t_m]
      have hnext := decrypt_next_noRatchet_eq (wrapped := true) hst2 hmsg2 hparse' hver'
        hfind' hcons' hspqr_step (hpqAt1 key) hmac' hdec'
      have hpre : receivedPlaintext (runTraceMoves r ms₂)
          ((runTraceMoves r ms₂).append (⟨key⟩ : Network.ExecEntryT)) = none := by
        rw [receivedPlaintext_append_of_proj (Nat.le_refl _) _ rfl, receivedPlaintext_self]
      refine ⟨RecvDec.modelRun_snoc_decrypt r.bob stateIdx₀ ((runTraceMoves r ms).length + 1)
        (runTraceMoves r ms).length spqrMsgIdx true hrun2 hcur2, ?_⟩
      rw [vis_decrypt hnext, decVis_true, hmsg2, newRandoms_decNoRatchet,
        receivedPlaintext_decTailTr (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)
          hpre, exposures_decNoRatchet]
      exact List.Forall₂.cons (prom_eventMatches_recv hC.out.hpf hbk ht_m_gam)
        (List.Forall₂.cons (prom_eventMatches_trEntry hpt_gam).1 List.Forall₂.nil)

private theorem prom_rawKn_ratchetDH_at
    (hsel : PromDecSelRatchetDH sess pf.inner mid coins) :
    PromXplRawKnWitness interpretation r S g ms acc mid r.bob tag body pf.message pt := by
  have hmp := hc.matched
  have htry := parsePreKeyWire_inner_tryFrom hC.out.hpf
  let g_rw := promRwGhost rec sess pf.message
  obtain ⟨hrsi, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel₀, _, hks₀,
    hrel₀_sess, _, _, _⟩ := prom_branch_entry hwf hC hc
  obtain ⟨_, _, _, _, _, _, hBase, hBr⟩ := prom_exec_branch_out hC.out
  obtain ⟨rngBytes, ck, ck_adv, _, _, _, hmid_rng, hrng_len, _, hFind, hDh, hNotLt, hJump,
    hAdv, hNext, hSet, hMkGen, hMac⟩ := prom_br_ratchetDH hBr hsel
  subst hmid_rng
  let n2 := (runTraceMoves r ms).length + 2
  let g' : Ghost := { g with σ := updateFreshAt g.σ n2 32 rngBytes }
  obtain ⟨t_m, msg', pqSalt, ptTerm, _, key, spqrMsgIdx, _, _, hmp', ht_m_rep, _,
      hpqSalt_kn, ht_m_kn, hparse', hver', hfind', hlow', hcons_c, hspqr_step, hmac', hdec',
      ht_m_gam, hrng_gam, hpt_gam⟩ :=
    slotG2_ratchetDH_witness_core hext hwf hSeq hc.1 hC.entry.ready.2.1.sendsFit hrsi
      (rcv_abs_of_matchedPrefix hmp) hrecBytes₀ hst₀ hrel₀ hrel₀_sess hks₀ hC.out.hcan_in
      (hC.entry.sent_eq ▸ hC.entry.pqh pf hC.out.hpf) htry ht' (by rw [hC.ver]; rfl) hncol
      hrng_len hBase.hRem hFind hDh hNotLt hJump hAdv hNext hSet hMkGen hMac hBase.hDec hBase.hSpqr
  have hfr : CBadSigmaFrame g g' (runTraceMoves r ms).length :=
    ⟨fun i hi _ => ite_eq_right (by omega), rfl⟩
  have hbk := prom_baseKeyInSession_of_rbks hC.entry.pm hC.out.hpf hC.entry.rec_lookup
    (hC.entry.ready.2.1.bks hc) hmp.2.1 hst₀ hcur₀ hfr pqSalt t_m
  have hwrap : decide (tag ≠ wireWhisperTag) = true :=
    decide_eq_true (promXpl_tag_ne_wireWhisperTag_of_parsePreKeyWire hC.out.hpf)
  refine ⟨g', stateIdx₀, spqrMsgIdx, pqSalt, t_m,
    Move.decrypt r.bob stateIdx₀ ((runTraceMoves r ms).length + 1) (runTraceMoves r ms).length
      spqrMsgIdx (decide (tag ≠ wireWhisperTag)),
    hfr, ht_m_rep, hpqSalt_kn, hcur₀, Or.inl rfl, ?_⟩
  rw [hwrap]
  exact prom_rawDecrypt_2as (blkTail := [.recv (tag :: body), .rng rngBytes, .accept pt])
    hmp' hpqSalt_kn ht_m_kn hcur₀ hst₀ fun htr2 hrun2 hcur2 hst2 hmsg2 _ hpqAt2 => by
      let ms₂ := ms ++ [Move.attackerSend pqSalt, Move.attackerSend t_m]
      have hlen2 : (runTraceMoves r ms₂).length = (runTraceMoves r ms).length + 2 := by
        rw [htr2]; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hnext := decrypt_next_ratchet_eq (wrapped := true) hst2 hmsg2 hparse' hver' hfind' hlow'
        (hlen2.symm ▸ hcons_c) (hlen2.symm ▸ hspqr_step) (hpqAt2 key) (hlen2.symm ▸ hmac') hdec'
      dsimp only at hnext
      refine ⟨RecvDec.modelRun_snoc_decrypt r.bob stateIdx₀ ((runTraceMoves r ms).length + 1)
        (runTraceMoves r ms).length spqrMsgIdx true hrun2 hcur2, ?_⟩
      rw [vis_decrypt hnext, decVis_true, hmsg2, newRandoms_decRatchet,
        receivedPlaintext_decTailTr (by rw [decRatchetPreTr_length]; omega)
          (receivedPlaintext_decRatchetPreTr ..), exposures_decRatchet]
      exact List.Forall₂.cons (prom_eventMatches_recv hC.out.hpf hbk ht_m_gam)
        (List.Forall₂.cons (prom_eventMatches_trEntry (hlen2.symm ▸ hrng_gam)).2
          (List.Forall₂.cons (prom_eventMatches_trEntry hpt_gam).1 List.Forall₂.nil))

/-! ## Single-trace witness and `PromExplainOK` assembly -/

/-- Single-trace `PromXplRawKnWitness` across all three decrypt branches at a clean explanation. -/
theorem prom_rawKnWitness_at_clean
    (hnors : RecvExcuseFree interpretation r S who ok g ms acc (.recv (tag :: body))
      (mid ++ [.accept pt]) pf.message t') :
    PromXplRawKnWitness interpretation r S g ms acc mid r.bob tag body pf.message pt := by
  let ⟨hlen, hlow, hbf, hh⟩ := hC.entry.ready.2.1.hist hc
  have hAtF : TR.RecvDecStepAt.RecvAtFacts interpretation r S g ms :=
    ⟨hlen, hlow, hbf, hh, trRecvFreshAll_of_matchedPrefix interpretation hc.matched⟩
  rcases prom_decSel_cases_out hC.out fun hnil => (hnil ▸ hC).nodraw rfl with hSk | hNR | hDH
  · exact prom_rawKn_skipped_at hext hwf hSeq hC hc ht' hncol hSk hAtF hnors
  · exact prom_rawKn_noRatchet_at hext hwf hSeq hC hc ht' hncol hNR hAtF hnors
  · exact prom_rawKn_ratchetDH_at hext hwf hSeq hC hc ht' hncol hDH

end RawBranchLeaves

theorem promXpl_mid_cases_of_acceptCallBy₂ {b : HwBytes}
    (hC : PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt) :
    mid = [] ∨ ∃ d : HwBytes, mid = [.rng d] :=
  hC.hmid.elim Or.inl fun ⟨rb, h, _⟩ => Or.inr ⟨rb, h⟩

theorem promXpl_hbka_of_acceptCallBy₂
    (hC : PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec (tag :: body) sm pf
      sess sess' coins expected pt)
    (hc : CleanBy interpretation r S who ok g ms acc) :
    ∃ ek ∈ bobDoneBaseKeys (runTraceMoves r ms),
      ecKey (gamma interpretation S g ek) = pf.baseKey.take 33 := by
  obtain ⟨ek, hek, heq⟩ :=
    ((hC.entry.ready.2.1.clean g ms hc).1).2.1.2.2.1 _ (prom_baseKey_in_accepted hC.entry hC.out.hpf)
  exact ⟨ek, hek, heq.symm⟩

theorem promXpl_knownBaseKey_of_acceptCallBy₂
    (hC : PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec (tag :: body) sm pf
      sess sess' coins expected pt)
    (hc : CleanBy interpretation r S who ok g ms acc) :
    KnownBaseKey interpretation r S g ms pf :=
  let ⟨ek, hek, heq⟩ := promXpl_hbka_of_acceptCallBy₂ hC hc; ⟨ek, hek, heq.symm⟩

end PromBranches

private theorem promXpl_explains_pin_ok_end
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent}
    (hf : ExplainsMoves interpretation r S who ok g ms acc) :
    ExplainsMoves interpretation r S who
      (fun k => if k = (callStarts acc).length then true else ok k) g ms acc := by
  refine ⟨hf.1, fun i m hi => ?_⟩
  have hlt : i < ms.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
  have hcc_ms := prom_callCount_of_forall₂ hf.1.2.2.2.2.2
  by_cases hk : callCount (runVis r (ms.take i)) = (callStarts acc).length
  · refine ⟨fun ds hrej => ?_, fun _ => by simp only [hk, ↓reduceIte]⟩
    subst hrej
    have hsplit : ms = ms.take i ++ Move.reject ds :: ms.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i ms, ← List.cons_getElem_drop_succ (h := hlt)]
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hi; rw [hi]
    have htot := congrArg callCount (show runVis r ms = runVis r (ms.take i) ++
        (runMoves (Move.reject ds :: ms.drop (i + 1)) (runTraceMoves r (ms.take i))).2 by
      conv_lhs => rw [hsplit]; exact runVis_append r (ms.take i) _)
    rw [callCount_append, runMoves_cons_snd, callCount_append, hcc_ms, hk] at htot
    have h1 : 1 ≤ callCount ((Move.reject ds).vis (runTraceMoves r (ms.take i))) := by
      simp [Move.vis, callCount]
    omega
  · obtain ⟨h1, h2⟩ := hf.2 i m hi
    exact ⟨fun ds hrej => by simp only [hk, ↓reduceIte]; exact h1 ds hrej,
      fun hal => by simp only [hk, ↓reduceIte]; exact h2 hal⟩

/-- Discharges `PromExplainOK` directly from `prom_rawKnWitness_at_clean`. -/
theorem prom_explainOK_pure
    (interpretation : ExternInterpretation) {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    (hext : ExternContractsHoldCli interpretation) (hwf : ProtocolSetupWF r)
    (hSeq : S = compSemOf interpretation r) :
    PromExplainOK interpretation r S who ok := by
  intro j e' mid acc rec b sm pf sess sess' coins expected pt hC hncol
  cases b with
  | nil => cases hC.out.hpf
  | cons tag body =>
    have hwho_cs : who[(callStarts acc).length]? = some r.bob := hC.hj.symm ▸ hC.entry.who_at
    have htag := promXpl_tag_ne_wireWhisperTag_of_parsePreKeyWire hC.out.hpf
    have hmid := promXpl_mid_cases_of_acceptCallBy₂ hC
    obtain ⟨g₀, ms₀, hc₀⟩ := hC.entry.ready.1
    obtain ⟨t₀, ht₀⟩ :=
      prom_recvRepresentations_nonempty_of_parsePreKeyWire interpretation r S g₀ ms₀ hC.out.hpf
    refine ⟨?_, fun hok => ?_⟩
    · rcases cBadStep_whisper_before_c13 hc₀ ht₀ (prom_hmid_filter_head hC.hmid)
          (Or.inr ⟨pf, hC.out.hpf, rfl, promXpl_knownBaseKey_of_acceptCallBy₂ hC hc₀⟩) with
        ⟨g', ms', t', hc', ht', hnc', hEF'⟩ | hcol
      · obtain ⟨g₁, _, _, pqSalt, t_m, m, hfr, ht_m, _, _, hm, hraw⟩ :=
          prom_rawKnWitness_at_clean hext hwf hSeq hC hc' ht' hnc' hEF'
        have hc₁ := cbadG2_cleanBy_transfer hfr hc'
        have hExpl := explains_append_decrypt_step (promXpl_explains_pin_ok_end hc₁.explains)
          (cbadG2_recvRep_of_sigmaFrame hfr hc'.matched ht_m) hwho_cs (by simp only [↓reduceIte])
          hm hmid (Or.inr ⟨htag, pf, hC.out.hpf, rfl, promXpl_hbka_of_acceptCallBy₂ hC hc₁⟩) hraw
        exact ⟨g₁, ms' ++ ([.attackerSend pqSalt, .attackerSend t_m] ++ [m]), hExpl.1⟩
      · exact absurd hcol hncol
    · have hG2 : CBadG2Hyp interpretation r S who ok acc mid pt tag body pf.message := by
        intro _ g ms t' hc ht' hnc hEF
        obtain ⟨g₁, _, _, pqSalt, t_m, m, hfr, ht_m, hpq_kn, _, hm, hraw⟩ :=
          prom_rawKnWitness_at_clean hext hwf hSeq hC hc ht' hnc hEF
        have hc₁ := cbadG2_cleanBy_transfer hfr hc
        obtain ⟨g₂, hfr₂, hc₂, hbr⟩ := cBadG2_of_rawWitness hc hEF.2 hfr ht_m hpq_kn hwho_cs
          (hC.hj.symm ▸ hok) hm hmid
          (Or.inr ⟨htag, pf, hC.out.hpf, rfl, promXpl_hbka_of_acceptCallBy₂ hC hc₁⟩) hraw
        exact ⟨g₂, hfr₂.1, hc₂, hbr⟩
      have hmid_nr : ∀ e ∈ mid, ∀ x, e ≠ .recv x := by
        rcases hC.hmid with rfl | ⟨_, rfl, _⟩ <;> simp
      rcases cBadStep_whisper_c13 hc₀ ht₀ hmid_nr (prom_hmid_filter_head hC.hmid)
          (Or.inr ⟨pf, hC.out.hpf, rfl, promXpl_knownBaseKey_of_acceptCallBy₂ hC hc₀⟩) hG2 with
        ⟨g_c, ms_c, hc_c⟩ | hcol
      · exact ⟨g_c, ms_c, hc_c⟩
      · exact absurd hcol hncol

section AcceptStep
open Symbolic.Swarm.CREF.CliPure.RecvPrekeyProm
open Symbolic.Swarm.CREF.CliPure.RpkCli
open Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
variable {interpretation : ExternInterpretation} {r : ProtocolSetup}
  {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
  {j : Nat} {e' : PromTurn} {mid acc : List MachineEvent}
  {rec b : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields}
  {sess sess' : Session (List (BitVec 8))}
  {coins : BitVec 256} {expected : Option (List (BitVec 8))} {pt : List (BitVec 8)}

private theorem prom_accBlk_head (b pt : HwBytes) (mid : List MachineEvent) :
    ∀ e ∈ (promAccBlk b mid pt).head?, eventKind e = .recv ∨ eventKind e = .pt := by
  intro e he
  simp only [promAccBlk, List.head?_cons, Option.mem_def, Option.some.injEq] at he
  subst he
  exact Or.inl rfl

private theorem prom_step_unpack
    (hC : PromAcceptCall interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt)
    {g : Ghost} {ms : List Move}
    (hc : Clean interpretation r S who ok g ms (acc ++ promAccBlk b mid pt)) :
    ∃ ms₀ δ, ms = ms₀ ++ δ ∧ Clean interpretation r S who ok g ms₀ acc ∧
      XplBlock interpretation r S who g ms₀ δ acc (promAccBlk b mid pt) ∧
      OneMove (RecvStep r.bob (promAccBlk b mid pt)) (runTraceMoves r ms₀) δ := by
  have hmp := hc.matched
  obtain ⟨ms₀, δ, rfl, hpre, hmatch⟩ :=
    matchedPrefix_split hmp (prom_accBlk_head b pt mid) (matchedPrefix_prefix_reachable hmp)
  have hc₀ := clean_prefix (matchedPrefix_length_eq hpre) hc
  have hB : XplBlock interpretation r S who g ms₀ δ acc (promAccBlk b mid pt) :=
    ⟨hpre, hmp.2.1, hmatch⟩
  have htail : ∀ e ∈ (promAccBlk b mid pt).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := fun e he => by
    rcases (prom_accBlk_shape hC.hmid).tail e he with h | h <;> rw [h] <;> simp
  have htake_eq : ∀ pre m post,
      (ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length) = ms₀ ++ pre := fun pre _ _ => by
    rw [← List.append_assoc]
    exact List.take_left' (by simp)
  have hi_eq : ∀ pre (m : Move) post,
      (ms₀ ++ (pre ++ m :: post))[ms₀.length + pre.length]? = some m := fun _ _ _ => by
    rw [← List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  have hfaith : DeltaFaithful r.bob (runTraceMoves r ms₀) δ := by
    obtain ⟨pre, m, post, rfl, hpreM, ⟨_, _, hm⟩, hpost⟩ :=
      xpl_oneMove hB (prom_accBlk_head b pt mid) (List.cons_ne_nil _ _) htail
    obtain ⟨hpreV, hpreA⟩ := prom_invisible_nil pre (runTraceMoves r ms₀) hpreM
    obtain ⟨_, hpostA⟩ := prom_invisible_nil post _ hpost
    obtain ⟨v, hv, hvk, _⟩ := xpl_head_entry hm (e := .recv b) rfl
    have hrk := xpl_recvHeadKind m _ hv hvk
    have hact_eq : moveActor m = m.party? := by
      unfold RecvHeadKind at hrk
      cases m <;> first | rfl | exact False.elim hrk
    have hagree : ActorAgrees (moveActor m) (some r.bob) := by
      rw [hact_eq]
      rcases hp : m.party? with _ | p
      · exact Or.inl rfl
      · refine Or.inr (Or.inr ?_)
        have hrf' := hc.role (ms₀.length + pre.length) m p (hi_eq pre m post) hp
        rw [htake_eq, TR.runVis_append, hpreV, List.append_nil,
          matchedPrefix_callCount_eq hB.pre, hC.hj, hC.entry.who_at] at hrf'
        exact hrf'.symm
    intro a ha
    rw [visActorsFrom_append, hpreA, List.nil_append] at ha
    simp only [visActorsFrom, hpostA, List.append_nil] at ha
    rw [List.eq_of_mem_replicate ha]
    exact hagree
  refine ⟨ms₀, δ, rfl, hc₀, hB,
    prom_oneMove_recvStep (xplInv_rpk hB hfaith (prom_accBlk_shape hC.hmid))
      fun pre m post hδ hpreM hbs => ?_⟩
  subst hδ
  have hm_path : m.prekeyPath? = some false := by
    unfold BobStartBy at hbs
    split at hbs <;> first | rfl | exact False.elim hbs
  have hcc : callCount (runVis r ((ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length))) =
      (callStarts acc).length := by
    rw [htake_eq, TR.runVis_append, (prom_invisible_nil pre _ hpreM).1, List.append_nil]
    exact matchedPrefix_callCount_eq hB.pre
  have hcall : (callStarts (acc ++ promAccBlk b mid pt))[
      callCount (runVis r ((ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length)))]? =
      some (.recv b) := by
    rw [hcc, callStarts_append, prom_accBlk_callStarts hC.hmid,
      List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  obtain ⟨ek, hek, heq⟩ :=
    (hC.entry.ready.2.1.book hc₀).2.2.1 _ (prom_baseKey_in_accepted hC.entry hC.out.hpf)
  exact TR.G1.Spine.not_bobStart_of_bobDone hc.path (hi_eq pre m post) hcall hC.out.hpf
    (by rw [htake_eq, quiet_bobDoneBaseKeys (a2b_quietPre hpreM)]; exact ⟨ek, hek, heq.symm⟩) hm_path

private theorem prom_bks_rec_accept
    (hC : PromAcceptCall interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt) :
    ∀ rr, (fun q => if q = r.bob then some sm.state else e'.records q) r.bob =
        some (recordBytes rr) →
      ∃ rr₀, e'.records r.bob = some (recordBytes rr₀) ∧
        rr.current.aliceBaseKey = rr₀.current.aliceBaseKey := by
  intro rr hrr
  simp only [↓reduceIte, Option.some.injEq] at hrr
  have hrec_in := (RpkCli.recordBytes_sessionToRecordRecPending_of_canonical_Q hC.out.hcan_in).2
  have hnorm := TR.recordBytes_injective
    (hrr.symm.trans (recordBytes_of_promAcceptOut hC.out).symm)
  have halice_rr : rr.current.aliceBaseKey = sess'.aliceBaseKey := by
    simpa [TR.normPending, TR.normPendingS, sessionToRecordRecPending,
      Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending,
      Swarm.Phase0WholeFunctionBridge.sessionToSessionRec] using
      congrArg (fun x : RecordRec => x.current.aliceBaseKey) hnorm
  exact ⟨sessionToRecordRecPending sess, hrec_in ▸ hC.entry.rec_lookup,
    by rw [halice_rr, hC.out.halice]; rfl⟩

/-- Preserves `PureCRel` after an accepting promote call given `PromNewRec` and `PromHistStep`. -/
theorem prom_accept_cRel
    (hC : PromAcceptCall interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt)
    (hnew : PromNewRec interpretation r S who ok r.bob rec sm.state e'.sent acc
      (promAccBlk b mid pt))
    (hhist : PromHistStep interpretation r S who ok r.bob rec sm.state acc
      (promAccBlk b mid pt)) :
    PureCRel interpretation r S who ok
      (fun q => if q = r.bob then some sm.state else e'.records q) e'.sent e'.accepted
      (acc ++ promAccBlk b mid pt) := by
  have hrel := hC.entry.ready.2.1
  have hooo : SpqrOooBounded (pqStateOf sm.state) := by
    obtain ⟨hooo_in, hpqlen_in⟩ := ooo_of_cref_trRecordCanon_sess hC.entry.canon hC.out.hcan_in
    rw [pqStateOf_of_wireRecCanon_and_encodeRecord hC.out.hwrc hC.out.hstate]
    exact (spqrOooBounded_recvPrekey_promote (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
      (Proofs.libsignal.SR.interpW interpretation) interpretation expected pf.inner .preKey coins
      sess sess'.state pt hC.out.hexec hooo_in hpqlen_in).1
  have hbkn : PureBobKyberNone r (fun q => if q = r.bob then some sm.state else e'.records q) := by
    intro rr hrr
    simp only [↓reduceIte, Option.some.injEq] at hrr
    have ⟨_, hbs_in⟩ := RpkCli.recordBytes_sessionToRecordRecPending_of_canonical_Q hC.out.hcan_in
    have hkyb0 : sess.pendingKyberPreKey = none :=
      (sessionToRecordRecPending_pendingKyberPreKey_eq_none_iff sess).mp
        (hrel.bkn (sessionToRecordRecPending sess) (hbs_in ▸ hC.entry.rec_lookup))
    obtain ⟨_, _, _, _, _, h62, _⟩ := hC.out.hwrc
    exact pendingKyberPreKey_eq_none_of_encodeRecord_lt hC.out.hstate (by omega)
      (hC.out.hkyb.trans hkyb0) hrr
  refine ⟨cOOO_step_update hrel.oooAll hooo,
    TR.sendsFit_append hrel.sendsFit (prom_accBlk_sendsFit hC.hmid),
    fun rr hrr => let ⟨rr₀, hrr₀, heq⟩ := prom_bks_rec_accept hC rr hrr; heq ▸ hrel.bka rr₀ hrr₀,
    hbkn, fun g ms hc => ?_⟩
  obtain ⟨ms₀, δ, rfl, hc₀, hB, h1⟩ := prom_step_unpack hC hc
  obtain ⟨hrecs₀, hbook₀, hch₀, hrole₀⟩ := (hrel.clean g ms₀ hc₀).1
  obtain ⟨rr₀, _, hrec_rr₀, hprev₀, _⟩ := hC.entry.pm
  have hrr₀ :=
    pureCRecRelH_single (hrecs₀ r.bob rec hC.entry.rec_lookup).2.2 ⟨rr₀, hrec_rr₀, hprev₀⟩
  obtain ⟨hst, hrel', hns'⟩ := hnew g ms₀ δ hc hB h1 ⟨hch₀, hrole₀⟩ hrr₀ hbook₀.2.1
  have hrole' : RoleSnapshots r (runTraceMoves r (ms₀ ++ δ)) := by
    rw [TR.runTrace_append]
    exact prom_roleSnapshots_of_oneMove_recv h1 hrole₀
  refine ⟨⟨fun q b' hb => ?_, prom_book h1 hC.hmid hbook₀ hns',
    hhist g ms₀ δ hc hB h1 ⟨hch₀, hrole₀⟩ hrr₀ hrel', hrole'⟩,
    bks_oneMove (fun _ m hm => hm.2.1.elim
      (fun hrk => Or.inr (by unfold RecvKind at hrk; cases m <;> simp_all [BkMoveKind])) Or.inl)
      hB.run h1 (prom_bks_rec_accept hC) (hrel.bks hc₀)⟩
  by_cases hq : q = r.bob
  · subst hq
    simp only [↓reduceIte, Option.some.injEq] at hb
    subst hb
    exact ⟨Or.inr rfl, hst, Or.inl hrel'⟩
  · simp only [hq, ↓reduceIte] at hb
    obtain ⟨hq', hb', hrq⟩ := hrecs₀ q b' hb
    exact ⟨hq', hb', pureCRecRelH_mono (fun _ => rcv_frame_other h1 hq) hrq⟩

/-- Discharges `PromNewRecBy₂` directly from a 3-branch decrypt selection. -/
theorem prom_newRecBy₂_of_sel
    (hext : ExternContractsHoldCli interpretation) (hwf : ProtocolSetupWF r)
    (hSeq : S = compSemOf interpretation r)
    (hC : PromAcceptCallBy₂ interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt)
    (hsel : PromDecSelSkipped sess pf.inner mid coins ∨
      PromDecSelNoRatchet sess pf.inner mid coins ∨
      PromDecSelRatchetDH sess pf.inner mid coins) :
    PromNewRecBy₂ interpretation r S who ok r.bob rec sm.state e'.sent acc
      (promAccBlk b mid pt) := by
  intro g ms₀ δ hc hB h1 hch₀ hrr₀ hns₀
  obtain ⟨pre, m, post, rfl, hpre, hstep, hpost⟩ := h1
  have hc₀ := clean_prefix (matchedPrefix_length_eq hB.pre) hc
  have hq := a2b_quietPre hpre
  have hRk := a2b_hrkAlias r S g ms₀ pre m post acc (promAccBlk b mid pt) hB hpre hch₀
    (trRecvFreshAll_of_matchedPrefix interpretation hc₀.matched)
  obtain ⟨hfresh, _, hX, hA, hRk⟩ :=
    prom_tieResid_at_clean interpretation hc.matched hc₀.matched hB hRk
  obtain ⟨hrsi, hns'⟩ := prom_rcvDecTie_at hext.1 hwf hSeq hC hsel g ms₀ pre m post hB hpre
    (hstep.2.2 (prom_accBlk_has_accept b mid pt)) hpost hch₀
    (fun _ ht =>
      prom_not_recvCollision_of_not_dirtyAt₂ interpretation hC.out.hpf hc hB hpre hC.hmid ht)
    (prom_currentRead_of_not_dirtyAt₂ interpretation hC.out.hpf hc hB hpre hpost hC.hmid)
    (quiet_pureCRecRel hq hrr₀) (quiet_trNsBound hq hns₀) hfresh hX hA hRk
  have hq' := a2b_quietPost hpost
  exact ⟨(prom_sm_recordBytes hC.out).2, quiet_pureCRecRel hq' (Or.inl hrsi),
    quiet_trNsBound hq' hns'⟩

theorem prom_opkUnused_of_cOpkRelC
    (hC : PromAcceptCall interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt) :
    COpkRelC interpretation r S who ok e'.opkUsed (acc ++ promAccBlk b mid pt) := by
  intro hw hu g ms hc
  obtain ⟨ms₀, δ, rfl, hc₀, _, pre, m, post, rfl, hpre, hm, hpost⟩ := prom_step_unpack hC hc
  let pk := setupPublic r 8
  rw [runTrace_append, b5_runMoves_append_fst, runMoves_cons_fst,
    rpk_opkUsedB_movesFrom_quiet r.bob pk _ post (movesFrom_mono (fun _ _ h => h.2) _ _ hpost)]
  have hm_eq : opkUsedB (m.next (runMoves pre (runTraceMoves r ms₀)).1) r.bob pk =
      opkUsedB (runMoves pre (runTraceMoves r ms₀)).1 r.bob pk :=
    hm.2.1.elim
      (fun hrk => opkUsedB_next_of_not_bobStart _ r.bob pk m
        (fun _ _ _ _ _ _ _ _ h => by subst h; exact hrk))
      (fun hq => rpk_opkUsedB_quiet hq r.bob pk)
  rw [hm_eq,
    rpk_opkUsedB_movesFrom_quiet r.bob pk _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)]
  exact hC.entry.ready.2.2 hw hu g ms₀ hc₀

/-- Advances `CReadyPure` across an accepting, non-colliding `.preKey` promote call. -/
theorem slot_rpk_prom_accept_pure (interpretation : ExternInterpretation)
    (hext : ExternContractsHoldCli interpretation)
    (r : ProtocolSetup) (hwf : ProtocolSetupWF r) (S : OpaqueSymbolSemantics)
    (_hS : SemReady interpretation r S) (hSeq : S = compSemOf interpretation r)
    (hC : PromAcceptCall interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt)
    (hcol : ¬ CollisionAt interpretation r S who ok (acc ++ promAccBlk b mid pt)) :
    (∃ g ms, MatchedPrefix interpretation r S who g ms (acc ++ promAccBlk b mid pt)) ∧
    (ok j = true → CReadyPure interpretation r S who ok
        (fun q => if q = r.bob then some sm.state else e'.records q)
        e'.sent e'.accepted e'.opkUsed (acc ++ promAccBlk b mid pt)) :=
  let ⟨hmp_ex, hclean_ex⟩ :=
    prom_explainOK_pure interpretation hext hwf hSeq j e' mid acc rec b sm pf sess sess'
      coins expected pt hC hcol
  ⟨hmp_ex, fun hok_j => ⟨hclean_ex hok_j,
    prom_accept_cRel hC
      (prom_newRecBy₂_of_sel hext hwf hSeq hC
        (prom_decSel_cases_out hC.out fun hnil => (hnil ▸ hC).nodraw rfl))
      (prom_cHist_step hext hwf hC),
    prom_opkUnused_of_cOpkRelC hC⟩⟩

end AcceptStep

end Symbolic.Swarm.CREF.CliPure
