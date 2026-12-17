/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.ProofHubsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Bytes.Basic
import DY.EquationalTheory.Literal
import DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.Basic
import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionSM
import LibsignalBinary.Specifications.LibsignalE2E.PqxdhCorrectModel
import LibsignalBinary.Specifications.SignalSession.PqDir
import Symbolic.Proofs.Refinement.Composed.Cli.Model
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ModelV2SlotsBase
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot
import Symbolic.Proofs.Refinement.Composed.Cli.Transfer
import Symbolic.Specifications.Model.EquationalTheory.X25519
import Symbolic.Proofs.Swarm.CREF.Cli.ModelRel
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDefs -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateRecord
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateRecordAux
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRecordInj
import Symbolic.Proofs.Swarm.CREF.Cli.TopSlots
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA
import Symbolic.Proofs.Swarm.CREF.Initiate.EntryPure
import Symbolic.Proofs.Swarm.CREF.Initiate.EntryPureA
import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure
import Symbolic.Proofs.Swarm.CREF.Initiate.PostBridgePure
import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix
import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
import Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.PendingPreKey
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import Symbolic.Proofs.Swarm.UA.SlotRpkPromAux
import Symbolic.Proofs.Swarm.UA.XlateSteps

/-!
# Session Initiation Slot Refinement under Break and Invert Events

Proves `slot_init_uaM {mode : UAMode} : UASlotInitSpecM mode` and its classical instantiation
`slot_init_ua : UASlotInitSpec`, advancing `PqTurnSim1A` and `UAInvM` across Alice's
`session_initiate` CLI call.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.SlotInit

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace Traceful ExecTraceTypes)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent CliEvent)
open _root_.DY.Libsignal.Composed
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.PQXDH (PQXDHEvent PQXDHState BundleHandles)
open _root_.DY.Libsignal.TripleRatchet (TREvent TRState x25519LowOrder)
open CryptoVerification.E2E (PEParams initiateTapeLen)
open CryptoVerification.SignalSession (bundleDir)
open Symbolic.Swarm.CREF (compSemOf RoleStE initiateFullDrawLengths entropyBytes CBadSigmaFrame
  IniOkBin setupTrace_at?_4 setupTrace_at?_6 setupTrace_at?_14 setupTrace_at?_15 setupTrace_at?_20
  setupTrace_at?_21 setupTrace_at?_25 setupPublic_4 setupPublic_5 setupPublic_6 setupPublic_7
  setupPublic_8 baseAttackerKnows_of_at?_net compat_of_sigma_eq_lt bundleCore_of_honestBundle
  x25519LowOrder_x25519Variant_opkPub gamma_x25519Variant_opkPub slice_9_33_eq_ecKey
  ini_forall₂_initiate_rng_34 aliceStartTrOfOut aliceStart_next_cases bundleMatches_honest
  rng_vis_aliceStart_35 kemEncapCtBytes iniAliceStartTr iniAliceOut getMessageSentAt_of_netMsgAt
  getMessageSentAt_of_at? ini_NetE NetOpt Runs.aliceStart exposures_iniAliceStartTr
  newRandoms_iniAliceStartTr eventIdx_isAliceDone_iniAliceStartTr at?_append_self
  gamma_setupPublic_8 compHwLit attackerKnows_compHwLit gamma_compHwLit aliceInitiatedSessionV1
  aliceInitiatedStateV1 TR.gamma_kemEncap_fst TR.gamma_dhPk TR.FreshSigma.updateFreshAt
  TR.FreshSigma.traceEntriesLt_of_reachable)
open Symbolic.Swarm.CREF.XplSteps (xat?_le_some xat?_le_eq)
open Symbolic.Swarm.CREF.TR (setupTrace_eq setupTr1 setupTr2 setupTr3 setupTr4 setupTr5
  at?_append_eq_of_proj)
open Symbolic.Swarm.COMPOSED.CompTrace (TRStEntry PQXDHStEntry aliceOut RndE NetE
  pqxdhStoredAt_append_other trStateStoredAt_append_same bind_bobHandshake_at)
open Symbolic.Swarm.CREF.CliPure (IniPure.iniP_alice_st_idx_eq_4
  IniPure.AliceInitiatedV1PostPure IniPure.aliceInitiatedV1_bytes_pure)
open Symbolic.Swarm.CREF.Cli (interpOfParams externContractsHoldCli_interpOfParams
  Slots.initiateDrawsOfCoins Slots.initiateDrawsOfCoins_lengths Slots.initiateDrawsOfCoins_nonempty
  Slots.initiateDrawsOfCoins_flatten Slots.recordCanonical_Q_inj)
open Symbolic.Swarm.Coinsplit.Lift (CliLiveAtCli)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (matchesEventsAtM_nil matchesEventsAtM_rec
  envMatchesM_cls envMatchesM_to_full explainsM_iff collisionAtCliM_append
  explainsM_snoc_rejected)
open Symbolic.Proofs.Swarm.UA.Defs (flatEvents callsOf AlicePendingKeysOn
  AliceRecordPendingInSession UASlotInitSpec failedSend UAMode MatchesEventsAtM MatchesEventsM
  ExplainsM ReadCollisionCliM UASlotInitSpecM)
open Symbolic.Proofs.Swarm.UA.Base (runTrace_append failedSend_runEventOf modelRunWF_of_append
  activeBundleIds_snoc_init_ok)
open Symbolic.Proofs.Swarm.UA.PendingPreKey (handshakeSessionValid_reachable modelRunWF_reachable
  matchesEventsAtM_forall_steps aliceStart_ok_eq_iniAliceStartTr
  alicePendingKeysOn_iniAliceStartTr alicePendingKeysOn_of_matchesEventsM
  aliceRecordPendingInSession_of_no_record)
open Symbolic.Proofs.Swarm.UA.SlotInitTransfer (runSteps_le runSteps_reachable stepsWF_append_iff
  stepsStateFaithful_append_noLoad matchesEventsM_snoc_run1 matchesEventsM_snoc_run_inv
  gamma_randTerm_eq matchesEventsM_visStampsLt ghostWF_transfer matchesEventsM_transfer
  not_readCollisionCliM_snoc_noDecrypt)
open Symbolic.Proofs.Swarm.UA.SlotRpkPromAux (schedFits_nonSend_call
  not_readCollisionCliM_snoc_rejected)
open Symbolic.Proofs.Swarm.UA.BI.Step (stepIn_next stepIn_ok next_network)
open Symbolic.Proofs.Swarm.UA.XlateSteps (eventMatchesEntry_of_bytesMatchEntry
  bytesMatchEntry_of_eventMatchesEntry run_bind_pure_snd)
open Symbolic.Proofs.Swarm.Compress.CompPres (NonSetupTRPres)

/-! ## Non-Setup Step Preservation of `AliceOnlyInitiator` -/

private theorem matchesEventsM_nonSetup {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (hme : MatchesEventsAtM mode interp r S g initIds tr ss evs vis) :
    ∀ s ∈ ss, s.cls ≠ .setup ∧ ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx :=
  matchesEventsAtM_forall_steps (Q := fun _ => True)
    (fun _ h => ⟨by rw [h]; decide, by rintro _ _ rfl; cases h⟩)
    (fun _ _ _ _ _ hrm _ => ⟨by rw [hrm.1]; decide, by rintro _ _ rfl; cases hrm.1⟩)
    (fun _ _ ev _ hem => ⟨by rw [envMatchesM_cls hem]; decide, by
      rintro p skIdx rfl; have hf := envMatchesM_to_full hem
      cases ev with
      | leak _ _ => exact hf.2.1
      | breakDH | breakKEM => cases hf.1
      | invertDH _ _ | invertKEM _ _ => obtain ⟨_, h, _⟩ := hf; cases h
      | registerCorrupt _ _ => exact hf.elim⟩)
    hme (fun _ _ => trivial)

private def AliceOnlyInitiator (alice : Participant) (tr : ExecTrace) : Prop :=
  (∀ (st : TRState) (i : Nat), (tr.at? i : Option RoleStE) = some ⟨⟨alice, st⟩⟩ →
    st.initiator = true) ∧
  (∀ (st : PQXDHState) (i : Nat), (tr.at? i : Option PQXDHStEntry) = some ⟨⟨alice, st⟩⟩ → i = 4)

private theorem roleSt_append_other {E : Type} [ExecTraceTypes.Has E]
    {alice : Participant} {tr : ExecTrace} (e : E)
    (hnone : (_root_.DY.TraceEntryHas.proj (_root_.DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option RoleStE) = none)
    (h : ∀ (st : TRState) (i : Nat), (tr.at? i : Option RoleStE) = some ⟨⟨alice, st⟩⟩ →
      st.initiator = true) :
    ∀ (st : TRState) (i : Nat), ((tr.append e).at? i : Option RoleStE) = some ⟨⟨alice, st⟩⟩ →
      st.initiator = true := fun st i hat => by
  by_cases hi : i < tr.length
  · rw [xat?_le_eq (_root_.DY.Trace.append_le tr e) hi] at hat; exact h st i hat
  · by_cases hi' : i < (tr.append e).length
    · have heq : i = tr.length := by
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hi'; omega
      subst heq; rw [at?_append_eq_of_proj tr e rfl _ hnone] at hat; cases hat
    · simp only [_root_.DY.Trace.at?, show ¬ i < (tr.append e).length by omega, dite_false] at hat
      cases hat

private theorem aliceOnlyInitiator_append_non_st {E : Type} [ExecTraceTypes.Has E]
    {alice : Participant} {tr : ExecTrace} (e : E)
    (hnone1 : (_root_.DY.TraceEntryHas.proj (_root_.DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option RoleStE) = none)
    (hnone2 : (_root_.DY.TraceEntryHas.proj (_root_.DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option PQXDHStEntry) = none)
    (h : AliceOnlyInitiator alice tr) : AliceOnlyInitiator alice (tr.append e) :=
  ⟨roleSt_append_other e hnone1 h.1, fun st i hat => h.2 st i (pqxdhStoredAt_append_other hnone2 hat)⟩

private theorem aliceOnlyInitiator_append_st {alice p : Participant} {st₀ : TRState}
    {tr : ExecTrace} (hp : p = alice → st₀.initiator = true) (h : AliceOnlyInitiator alice tr) :
    AliceOnlyInitiator alice (tr.append (⟨⟨p, st₀⟩⟩ : RoleStE)) := by
  refine ⟨fun st i hat => ?_,
    fun st i hat => h.2 st i (pqxdhStoredAt_append_other (e := (⟨⟨p, st₀⟩⟩ : RoleStE)) rfl hat)⟩
  rcases trStateStoredAt_append_same hat with ⟨_, hat₀⟩ | ⟨_, rfl, rfl⟩
  · exact h.1 st i hat₀
  · exact hp rfl

private theorem bobStart_alice_next_eq {r : ProtocolSetup} (hne : r.alice ≠ r.bob) {tr : ExecTrace}
    (hle : setupTrace r ≤ tr) (hpq : AliceOnlyInitiator r.alice tr)
    (a : Participant) (kh : _root_.DY.Libsignal.PQXDH.BobKeyHandles) (regIdxA : Nat)
    (mh : _root_.DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    (Step.bobStart r.alice a kh regIdxA mh pqIdx spqrMsgIdx).next tr = tr := by
  dsimp only [Step.next, Step.toInput]
  refine (stepIn_next _ _ tr).trans ?_
  dsimp only [_root_.DY.Libsignal.Composed.bobStart.reachability]
  sym_zeta_simp [_root_.DY.Libsignal.Composed.bobStart_eq_inline]
  exact bind_bobHandshake_at (Inv := fun tr' => tr' = tr) r.alice a kh regIdxA mh.ek mh.ct tr rfl
    fun _ _ _ _ _ _ _ _ _ _ _ hstSpk _ _ _ _ _ _ _ => by
      rw [hpq.2 _ kh.spk hstSpk] at hstSpk
      exact nomatch hstSpk.symm.trans (xat?_le_some hle (setupTrace_at?_4 r hne))

private theorem aliceOnlyInitiator_nonSetupTR (alice : Participant) :
    NonSetupTRPres (AliceOnlyInitiator alice) (fun p s => p = alice → s.initiator = true) :=
  NonSetupTRPres.mk'
    (fun m h => aliceOnlyInitiator_append_non_st (NetE m) rfl rfl h)
    (fun n h => aliceOnlyInitiator_append_non_st (RndE n) rfl rfl h)
    (fun ev h => aliceOnlyInitiator_append_non_st
      (⟨ev⟩ : _root_.DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl rfl h)
    (fun ev h => aliceOnlyInitiator_append_non_st
      (⟨ev⟩ : _root_.DY.ProtocolEvent.ExecEntryT TREvent) rfl rfl h)
    (fun ev h => aliceOnlyInitiator_append_non_st
      (⟨ev⟩ : _root_.DY.ProtocolEvent.ExecEntryT ComposedEvent) rfl rfl h)
    (fun _ _ hq h => aliceOnlyInitiator_append_st hq h)
    (fun i _ st h hat hp => by subst hp; exact h.1 st i hat)

private theorem aliceOnlyInitiator_setupTrace (r : ProtocolSetup) (hne : r.alice ≠ r.bob) :
    AliceOnlyInitiator r.alice (setupTrace r) := by
  refine ⟨?_, fun _ _ hat => IniPure.iniP_alice_st_idx_eq_4 hne (ms := []) (by simp) hat⟩
  rw [setupTrace_eq r hne]
  cases r.withOpk <;> (try unfold setupTr5) <;> unfold setupTr4 setupTr3 setupTr2 setupTr1 <;>
    repeat (refine roleSt_append_other _ rfl ?_)
  all_goals intro _ i hat; simp only [_root_.DY.Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte] at hat; cases hat

private theorem aliceOnlyInitiator_runTrace {r : ProtocolSetup} (hne : r.alice ≠ r.bob)
    {ss : List Step} (hss : ∀ x ∈ ss, x.cls ≠ .setup ∧ ∀ p skIdx, x ≠ .registerCorruptIdentity p skIdx) :
    AliceOnlyInitiator r.alice (runTrace r ss) := by
  induction ss using List.reverseRecOn with
  | nil => exact aliceOnlyInitiator_setupTrace r hne
  | append_singleton ss₀ s ih =>
    rw [Base.runTrace_append]
    change AliceOnlyInitiator r.alice (s.next (runTrace r ss₀))
    have hpre := ih (fun x hx => hss x (List.mem_append_left _ hx))
    have hs := hss s (List.mem_append_right _ (List.mem_singleton_self _))
    let h := aliceOnlyInitiator_nonSetupTR r.alice
    cases s with
    | registerIdentity _ | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _ =>
      exact (hs.1 rfl).elim
    | registerCorruptIdentity p i => exact (hs.2 p i rfl).elim
    | aliceStart a b i regB bh => exact h.aliceStart a b i regB bh (fun _ hi _ => hi) _ hpre
    | bobStart b a kh regA mh pqIdx spqrIdx =>
      by_cases hb : b = r.alice
      · subst hb
        rw [bobStart_alice_next_eq hne (tr := runTrace r ss₀) (runSteps_le ss₀ (setupTrace r)) hpre]
        exact hpre
      · exact h.bobStart b a kh regA mh pqIdx spqrIdx (fun _ _ hba => absurd hba hb) _ hpre
    | network m => exact h.sendMessage m _ hpre
    | messageEncrypt me st c p => exact h.messageEncrypt me st c p _ hpre
    | messageEncryptAbort me st => exact h.messageEncryptAbort me st _ hpre
    | messageDecrypt me st m p q => exact h.messageDecrypt me st m p q _ hpre
    | messageDecryptSkipped me st m e p q => exact h.messageDecryptSkipped me st m e p q _ hpre
    | exposeKey me st k => exact h.exposeKey me st k _ hpre
    | exposeSpqr me st => exact h.exposeSpqr me st _ hpre
    | exposeSkipped e => exact h.exposeSkipped e _ hpre
    | compromiseIK p i => exact h.compromiseIK p i _ hpre
    | compromiseSPK b i => exact h.compromiseSPK b i _ hpre
    | compromisePQSPK b i => exact h.compromisePQSPK b i _ hpre
    | compromiseOPK b i => exact h.compromiseOPK b i _ hpre
    | breakDH => exact h.breakDH _ hpre
    | breakKEM => exact h.breakKEM _ hpre
    | invertDH p => exact h.invertDH p _ hpre
    | invertKEM p => exact h.invertKEM p _ hpre

/-! ## Exit-0 Existential Explanation -/

private theorem compat_of_sigma_eq_lt_le {interp' : ExternInterpretation} {r : ProtocolSetup}
    (hNe : r.alice ≠ r.bob) {tr : ExecTrace} (hle : setupTrace r ≤ tr)
    {S : OpaqueSymbolSemantics} {g₀ g' : Ghost} (hC₀ : GhostAndSemMatchSetup interp' r S g₀)
    (haddr : g'.addr = g₀.addr) (hσ : ∀ i j, i < tr.length → g'.σ i j = g₀.σ i j) :
    GhostAndSemMatchSetup interp' r S g' :=
  compat_of_sigma_eq_lt hNe [] hC₀ haddr fun i j hi =>
    hσ i j (Nat.lt_of_lt_of_le hi (_root_.DY.Trace.length_le _ _ hle))

private theorem received_setupHandles_opt (r : ProtocolSetup) {tr : ExecTrace}
    (hle : setupTrace r ≤ tr) (hNe : r.alice ≠ r.bob) {oi : Option Nat} {ot : Option _root_.DY.Bytes}
    (ho : match oi, ot with
      | none, none => True
      | some j, some t => tr.getMessageSentAt j = some t
      | _, _ => False) :
    received tr ([14, 15, 20, 21] ++ oi.toList) =
      [setupPublic r 4, setupPublic r 5, setupPublic r 6, setupPublic r 7] ++ ot.toList := by
  have h14 := getMessageSentAt_of_at? (xat?_le_some hle (setupTrace_at?_14 r hNe))
  have h15 := getMessageSentAt_of_at? (xat?_le_some hle (setupTrace_at?_15 r hNe))
  have h20 := getMessageSentAt_of_at? (xat?_le_some hle (setupTrace_at?_20 r hNe))
  have h21 := getMessageSentAt_of_at? (xat?_le_some hle (setupTrace_at?_21 r hNe))
  cases oi <;> cases ot <;> try cases ho
  · simp [received, h14, h15, h20, h21]
  · simp [received, h14, h15, h20, h21, ho]

private abbrev initDrs (ts : Nat) : List VisEntry :=
  rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
    [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }]

private theorem not_x25519LowOrder_dhPk (sk : _root_.DY.Bytes) :
    x25519LowOrder (DY.DiffieHellman.dhPk sk) = false := by
  simp only [x25519LowOrder, _root_.DY.X25519.normalizeX25519Key, DY.DiffieHellman.dhPk,
    _root_.DY.Literal.CanMkLiteral.bytesToLiteral]
  rw [DY.BytesView.view?_pack_eq_none _ _]; dsimp only
  rw [DY.BytesView.view?_pack_eq_none _ _]

private theorem aliceStart_ok_and_stepView {r : ProtocolSetup} {tr : ExecTrace}
    (hle : setupTrace r ≤ tr) (hNe : r.alice ≠ r.bob) {oi : Option Nat} {opk : Option _root_.DY.Bytes}
    (hopk : NetOpt tr oi opk)
    (hlow : (opk.all fun o => !x25519LowOrder o) = true) (wrapped : Bool) :
    let bh : BundleHandles := { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := oi }
    let s := Step.aliceStart r.alice r.bob 4 6 bh
    s.ok tr = true ∧
      stepView s tr wrapped =
        (⟨.recv, received tr ([14, 15, 20, 21] ++ oi.toList), .bundle, none⟩ : VisEntry) ::
          initDrs tr.length := by
  intro bh s
  have h14 := setupPublic_4 r hNe ▸ xat?_le_some hle (setupTrace_at?_14 r hNe)
  have h15 := setupPublic_5 r hNe ▸ xat?_le_some hle (setupTrace_at?_15 r hNe)
  have h20 := setupPublic_6 r hNe ▸ xat?_le_some hle (setupTrace_at?_20 r hNe)
  have h21 := setupPublic_7 r hNe ▸ xat?_le_some hle (setupTrace_at?_21 r hNe)
  have hruns := Runs.aliceStart (h := bh)
    (xat?_le_some hle (setupTrace_at?_4 r hNe)) (xat?_le_some hle (setupTrace_at?_6 r hNe))
    h14 h15 h20 h21 (DY.Signature.verify_sign _ _ _) (DY.Signature.verify_sign _ _ _) hopk
    (not_x25519LowOrder_dhPk _) hlow
  have hok : s.ok tr = true := by
    unfold Step.ok; dsimp only [s, Step.toInput]
    refine (stepIn_ok _ _ tr).trans ?_
    dsimp only [_root_.DY.Libsignal.Composed.aliceStart.reachability]; rw [hruns.1]; rfl
  refine ⟨hok, ?_⟩
  unfold stepView; simp only [hok, ↓reduceIte]
  have hnext : s.next tr = iniAliceStartTr tr r.alice r.bob
      (iniAliceOut tr (randTerm 0 32) (DY.DiffieHellman.dhPk (randTerm 5 32))
        (DY.DiffieHellman.dhPk (randTerm 10 32)) (DY.PQKem.kemPk (randTerm 16 64)) opk) :=
    (stepIn_next _ _ tr).trans hruns.2
  rw [hnext, exposures_iniAliceStartTr, List.append_nil]; unfold aliceVis
  rw [newRandoms_iniAliceStartTr, eventIdx_isAliceDone_iniAliceStartTr]; rfl

private abbrev OpkChoiceConcl (interp' : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g₀ : Ghost) (tr₀ : ExecTrace) (bundle : HwBytes) : Prop :=
  ∃ (pre : List Step) (oi : Option Nat) (opk : Option _root_.DY.Bytes),
    (pre = [] ∨ ∃ t, pre = [.network t] ∧ t.AttackerKnows tr₀) ∧
    NetOpt (runSteps pre tr₀) oi opk ∧
    (opk.all fun o => !x25519LowOrder o) = true ∧
    ∀ g' : Ghost, g'.addr = g₀.addr →
      (∀ i j, i < (runSteps pre tr₀).length → g'.σ i j = g₀.σ i j) →
      PreKeyBundleLayoutMatches interp' S g' bundle
        (received (runSteps pre tr₀) ([14, 15, 20, 21] ++ oi.toList))

private theorem opkChoice_steps {interp' : ExternInterpretation}
    (hext' : ExternContractsHoldCli interp') {r : ProtocolSetup} (hwf : ProtocolSetupWF r)
    {S : OpaqueSymbolSemantics} {g₀ : Ghost} (hC₀ : GhostAndSemMatchSetup interp' r S g₀)
    {tr₀ : ExecTrace} (hle₀ : setupTrace r ≤ tr₀) {bundle : HwBytes} {ds : List HwBytes}
    (hhon : HonestBundle interp' r bundle) (hok : IniOkBin bundle ds) :
    OpkChoiceConcl interp' S g₀ tr₀ bundle := by
  have hNe : r.alice ≠ r.bob := hwf.1
  rcases hok.opk with h0 | ⟨h1, hb9, hlowLit⟩
  · refine ⟨[], none, none, Or.inl rfl, trivial, rfl, fun g' haddr hσ => ?_⟩
    have hC' := compat_of_sigma_eq_lt_le hNe hle₀ hC₀ haddr hσ
    rw [runSteps, received_setupHandles_opt r hle₀ hNe (ot := none) trivial]
    simp only [Option.toList_none, List.append_nil]
    exact ⟨bundleCore_of_honestBundle interp' r hNe _ g' hC' bundle hhon hok.bundle_len, h0⟩
  · obtain ⟨hslice, hlen32⟩ := slice_9_33_eq_ecKey hok.bundle_len hb9
    let opkBytes := slice bundle 10 32
    have mkNet : ∀ (opkTerm : _root_.DY.Bytes), opkTerm.AttackerKnows tr₀ →
        (!x25519LowOrder opkTerm) = true →
        (∀ g', GhostAndSemMatchSetup interp' r S g' → gamma interp' S g' opkTerm = opkBytes) →
        OpkChoiceConcl interp' S g₀ tr₀ bundle := by
      intro opkTerm hkn hlo hγ
      have hnet : runSteps [.network opkTerm] tr₀ = tr₀.append (ini_NetE opkTerm) := next_network opkTerm tr₀
      have hle_pre : setupTrace r ≤ runSteps [.network opkTerm] tr₀ :=
        _root_.DY.Trace.le_trans _ _ _ hle₀ (runSteps_le [.network opkTerm] tr₀)
      have hat_self : (runSteps [.network opkTerm] tr₀).at? tr₀.length = some (ini_NetE opkTerm) := by
        rw [hnet]; exact at?_append_self tr₀ (ini_NetE opkTerm)
      refine ⟨[.network opkTerm], some tr₀.length, some opkTerm, Or.inr ⟨opkTerm, rfl, hkn⟩,
        hat_self, hlo, fun g' haddr hσ => ?_⟩
      have hC' := compat_of_sigma_eq_lt_le hNe hle_pre hC₀ haddr hσ
      rw [received_setupHandles_opt r hle_pre hNe (ot := some opkTerm) (getMessageSentAt_of_at? hat_self)]
      exact ⟨bundleCore_of_honestBundle interp' r hNe _ g' hC' bundle hhon hok.bundle_len,
        h1, by rw [hγ g' hC']; exact hslice⟩
    by_cases hHonU : r.withOpk = true ∧
        x25519UCoord opkBytes = x25519UCoord (pubBytes interp' (secretBytes r 6))
    · rcases hHonU with ⟨hWith, huOf⟩
      by_cases hBytes : opkBytes = pubBytes interp' (secretBytes r 6)
      · refine ⟨[], some 25, some (setupPublic r 8), Or.inl rfl,
          xat?_le_some hle₀ (setupTrace_at?_25 r hNe hWith),
          by simp only [Option.all, setupPublic_8 r hNe hWith, not_x25519LowOrder_dhPk]; rfl,
          fun g' haddr hσ => ?_⟩
        have hC' := compat_of_sigma_eq_lt_le hNe hle₀ hC₀ haddr hσ
        rw [runSteps, received_setupHandles_opt r hle₀ hNe (ot := some (setupPublic r 8))
          (getMessageSentAt_of_at? (xat?_le_some hle₀ (setupTrace_at?_25 r hNe hWith)))]
        exact ⟨bundleCore_of_honestBundle interp' r hNe _ g' hC' bundle hhon hok.bundle_len, h1, by
          rw [gamma_setupPublic_8 interp' r hNe hWith _ g' hC', ← hBytes]; exact hslice⟩
      · let opkTerm := DY.X25519.x25519Variant (setupPublic r 8)
          (_root_.DY.Libsignal.Refinement.keyVariation opkBytes)
        exact mkNet opkTerm
          (DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge opkTerm tr₀
            ⟨setupPublic r 8, _root_.DY.Libsignal.Refinement.keyVariation opkBytes, 0,
              by simp [opkTerm, DY.X25519.x25519Variant, DY.X25519.x25519TorsionVariant],
              DY.Bytes.AttackerKnows.prove_from_base (setupPublic r 8) tr₀
                (baseAttackerKnows_of_at?_net (xat?_le_some hle₀ (setupTrace_at?_25 r hNe hWith)))⟩)
          (by simp [opkTerm, x25519LowOrder_x25519Variant_opkPub r hNe hWith])
          (fun g' hC' => gamma_x25519Variant_opkPub hext'.1 hext'.2.1 hwf hWith _ g' hC' hlen32 huOf)
    · exact mkNet (compHwLit opkBytes) (attackerKnows_compHwLit opkBytes tr₀)
        (by dsimp only [compHwLit]; rw [hlowLit]; rfl) (fun _ _ => gamma_compHwLit _ _ _ _)

private theorem initDrs_mem {ts : Nat} {w : VisEntry} (hw : w ∈ initDrs ts) :
    w = rngEntry (randTerm ts 32) ∨
    (∃ i, w = { kind := .rng, terms := [randTerm (ts + 1) 32], layout := .kyberCoin i, anchor := none }) ∨
    w = { rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) } := by
  simp only [initDrs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false] at hw
  rcases hw with rfl | hkc | rfl
  · exact Or.inl rfl
  · unfold kyberCoinEntries at hkc; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hkc; exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr rfl)

private theorem initDraws_layouts (ts : Nat) :
    (∀ w ∈ initDrs ts, w.layout ≠ .preKeySend) ∧
    (∀ w ∈ initDrs ts, ∀ eks, w.layout ≠ .preKeyInner eks) :=
  ⟨fun _ hw => by rcases initDrs_mem hw with rfl | ⟨_, rfl⟩ | rfl <;> exact nofun,
   fun _ hw _ => by rcases initDrs_mem hw with rfl | ⟨_, rfl⟩ | rfl <;> exact nofun⟩

private theorem forall₂_rng_iff {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ps : List HwBytes} {ws : List VisEntry}
    (hws : ∀ w ∈ ws, w.layout ≠ .preKeySend)
    (hws2 : ∀ w ∈ ws, ∀ eks, w.layout ≠ .preKeyInner eks) :
    List.Forall₂ (fun p w => BytesMatchEntry interp r S g .rng p w) ps ws ↔
      List.Forall₂ (EventMatchesEntry interp r S g) (ps.map MachineEvent.rng) ws := by
  rw [List.forall₂_map_left_iff]
  constructor <;> (intro hf; induction hf with
    | nil => exact .nil
    | @cons _ w _ _ h _ ih =>
      exact .cons (by first
          | exact eventMatchesEntry_of_bytesMatchEntry h
          | exact bytesMatchEntry_of_eventMatchesEntry (hws w (List.mem_cons_self ..))
              (fun eks hl => absurd hl (hws2 w (List.mem_cons_self ..) eks)) h)
        (ih (fun u hu => hws u (List.mem_cons_of_mem _ hu))
            (fun u hu => hws2 u (List.mem_cons_of_mem _ hu))))

private theorem ghostWF_init_draws {g' : Ghost} {vis₀ : List VisEntry} (hg₀ : GhostWF g' vis₀)
    {ts : Nat} {ds : List HwBytes} (hds : ds.map List.length = initiateFullDrawLengths)
    (hσ0 : g'.σ ts 32 = ds.getD 0 []) (hσ1 : g'.σ (ts + 1) 32 = entropyBytes ds)
    (hσ2 : g'.σ (ts + 2) 32 = ds.getD 33 []) (inp : VisEntry) (hinp : inp.kind = .recv) :
    GhostWF g' (vis₀ ++ (inp :: initDrs ts)) := by
  have hd_len : ∀ k, k = 0 ∨ k = 33 → (ds.getD k []).length = 32 := by
    intro k hk; have h := congrArg (fun l : List Nat => l[k]?) hds
    rw [List.getElem?_map] at h; rw [List.getD_eq_getElem?_getD]
    rcases hk' : ds[k]? with _ | dk <;> rcases hk with rfl | rfl <;>
      (simp [hk', initiateFullDrawLengths] at h ⊢; try exact h)
  refine ⟨fun v hv hk i n _ hmem => ?_, hg₀.2.1, fun v hv hk => ?_⟩
  · rcases List.mem_append.mp hv with hv₀ | hv₁
    · exact hg₀.1 v hv₀ hk i n ‹_› hmem
    · rcases List.mem_cons.mp hv₁ with rfl | hv_drs
      · rw [hinp] at hk; cases hk
      · rcases initDrs_mem hv_drs with rfl | ⟨_, rfl⟩ | rfl <;>
          (simp only [rngEntry, List.mem_singleton] at hmem
           obtain ⟨rfl, rfl⟩ := Leaves.IC13_Stage1Kyber.randTerm_inj hmem)
        · rw [hσ0, hd_len 0 (.inl rfl)]
        · rw [hσ1, Symbolic.Swarm.CREF.length_entropyBytes ds]
        · rw [hσ2, hd_len 33 (.inr rfl)]
  · rcases List.mem_append.mp hv with hv₀ | hv₁
    · exact hg₀.2.2 v hv₀ hk
    · rcases List.mem_cons.mp hv₁ with rfl | hv_drs
      · rw [hinp] at hk; cases hk
      · rcases initDrs_mem hv_drs with rfl | ⟨_, rfl⟩ | rfl <;> cases hk

private theorem explainsM_init_exit0 {mode : UAMode} {interp' : ExternInterpretation}
    (hext' : ExternContractsHoldCli interp') {r : ProtocolSetup} (hr : ProtocolSetupWF r)
    {g₀ : Ghost} {ss₀ : List Step} {vis₀ : List VisEntry} {evs_pre : List CliEvent}
    (hex₀ : ExplainsM mode interp' r (compSemOf interp' r) g₀ ss₀ vis₀ evs_pre)
    (hnrc₀ : ¬ ReadCollisionCliM mode interp' r (compSemOf interp' r) g₀ ss₀ evs_pre)
    {ev : RunEvent} {blob : HwBytes}
    (hev_party : ev.party = r.alice) (hev_cmd : ev.cmd = .init (peerOf r r.alice) bundleDir)
    (hev_in : ev.input = blob) (hev_exit : ev.exit = some (0, []))
    (hcoins : ev.coins.length = initiateTapeLen) (hhon : HonestBundle interp' r blob)
    (hbin : IniOkBin blob (Slots.initiateDrawsOfCoins ev.coins)) :
    let S := compSemOf interp' r
    ∃ g' ss' vis', ExplainsM mode interp' r S g' ss' vis' (evs_pre ++ [.run ev]) ∧
      ¬ ReadCollisionCliM mode interp' r S g' ss' (evs_pre ++ [.run ev]) := by
  intro S
  have hex₀ := (explainsM_iff (m := mode)).mp hex₀
  let ds := Slots.initiateDrawsOfCoins ev.coins
  have hle₀ : setupTrace r ≤ runTrace r ss₀ := runSteps_le ss₀ (setupTrace r)
  obtain ⟨pre, oi, opk, hpre_shape, hopk, hlow, hBM⟩ :=
    opkChoice_steps hext' hr hex₀.1 hle₀ hhon hbin
  have hpre_inv : ∀ x ∈ pre, x.cls = .invisible := by
    rcases hpre_shape with rfl | ⟨_, rfl, _⟩ <;> simp [Step.cls]
  let tr := runSteps pre (runTrace r ss₀)
  have hle_tr : setupTrace r ≤ tr := _root_.DY.Trace.le_trans _ _ _ hle₀ (runSteps_le pre _)
  let ts := tr.length
  let g₁ : Ghost := { g₀ with σ := TR.FreshSigma.updateFreshAt g₀.σ ts 32 (ds.getD 0 []) }
  let g₂ : Ghost := { g₁ with σ := TR.FreshSigma.updateFreshAt g₁.σ (ts + 1) 32 (entropyBytes ds) }
  let g' : Ghost := { g₂ with σ := TR.FreshSigma.updateFreshAt g₂.σ (ts + 2) 32 (ds.getD 33 []) }
  have hσ_lt : ∀ i j, i < ts → g'.σ i j = g₀.σ i j := fun i j hi => by
    dsimp only [g', g₂, g₁, TR.FreshSigma.updateFreshAt]; split_ifs <;> first | rfl | omega
  have hσ0 : g'.σ ts 32 = ds.getD 0 [] := by simp [g', g₂, g₁, TR.FreshSigma.updateFreshAt]
  have hσ1 : g'.σ (ts + 1) 32 = entropyBytes ds := by simp [g', g₂, TR.FreshSigma.updateFreshAt]
  have hσ2 : g'.σ (ts + 2) 32 = ds.getD 33 [] := by simp [g', TR.FreshSigma.updateFreshAt]
  have hlen₀_le_ts : (runTrace r ss₀).length ≤ ts := _root_.DY.Trace.length_le _ _ (runSteps_le pre _)
  have hfr : CBadSigmaFrame g₀ g' ts := ⟨fun i hi n => hσ_lt i n hi, rfl⟩
  have hReach_setup := hex₀.2.2.1.2.1
  have hwf₀ := hex₀.2.2.1.2.2.1
  have hvis₀_lt := matchesEventsM_visStampsLt hex₀.2.2.2 hReach_setup hwf₀ hlen₀_le_ts
    (TR.FreshSigma.traceEntriesLt_of_reachable interp' S g₀ ts (runSteps_reachable ss₀ hReach_setup hwf₀) hlen₀_le_ts)
  have hgwf₀' := ghostWF_transfer hfr hvis₀_lt hex₀.2.1
  have hme₀' := matchesEventsM_transfer hfr hex₀.2.2.2 hReach_setup hwf₀ hlen₀_le_ts
  have hC' := compat_of_sigma_eq_lt_le hr.1 hle_tr hex₀.1 (g' := g') rfl hσ_lt
  let bh : BundleHandles := { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := oi }
  let s := Step.aliceStart r.alice r.bob 4 6 bh
  obtain ⟨hs_ok, hs_view⟩ := aliceStart_ok_and_stepView hle_tr hr.1 hopk hlow (runWrapped ev)
  let inp : VisEntry := ⟨.recv, received tr ([14, 15, 20, 21] ++ oi.toList), .bundle, none⟩
  have hfor_rng : List.Forall₂ (fun p w => BytesMatchEntry interp' r S g' .rng p w) ds (initDrs ts) :=
    (forall₂_rng_iff (initDraws_layouts ts).1 (initDraws_layouts ts).2).mpr
      (ini_forall₂_initiate_rng_34 interp' r S g' ts ds hbin.lens hσ0 hσ1 hσ2)
  have hrm : RunMatches interp' r S g' (runSteps pre (runTrace r ss₀)) s ev (inp :: initDrs ts)
      (activeBundleIds evs_pre) :=
    ⟨rfl, by simp [s, Step.party?, hev_party], by simp [s, hev_cmd, Step.FitsCmd],
      by simp [s, Step.MatchesSetupPeer], hs_ok, ⟨[], hev_exit⟩, hs_view.symm, inp, initDrs ts, [],
      congrArg (inp :: ·) (List.append_nil _).symm,
      by simp only [inputKind, hev_cmd, hev_in, BytesMatchEntry, inp]; exact ⟨trivial, hBM g' rfl hσ_lt⟩,
      ⟨ds, Slots.initiateDrawsOfCoins_nonempty hcoins,
        by rw [Slots.initiateDrawsOfCoins_flatten hcoins], hfor_rng⟩,
      by unfold OutputsMatch; rw [hev_exit, hev_cmd]; rfl, trivial, fun _ _ => trivial⟩
  have hwf_pre : StepsWF pre (runTrace r ss₀) := by
    rcases hpre_shape with rfl | ⟨_, rfl, hkn⟩; trivial; exact ⟨hkn, trivial, trivial⟩
  have hwf_all : StepsWF (ss₀ ++ pre ++ [s]) (setupTrace r) := by
    rw [List.append_assoc, stepsWF_append_iff]; refine ⟨hwf₀, ?_⟩
    rw [stepsWF_append_iff]; exact ⟨hwf_pre, trivial, trivial, trivial⟩
  have hmem_pre_s : ∀ x ∈ pre ++ [s], (∃ t, x = .network t) ∨ x = s := fun x hx => by
    rcases List.mem_append.mp hx with hx_pre | hx_s
    · rcases hpre_shape with rfl | ⟨t, rfl, _⟩; · cases hx_pre
      · exact Or.inl ⟨t, List.mem_singleton.mp hx_pre⟩
    · exact Or.inr (List.mem_singleton.mp hx_s)
  have hsf_all : StepsStateFaithful r (ss₀ ++ pre ++ [s]) := by
    rw [List.append_assoc]; refine stepsStateFaithful_append_noLoad hex₀.2.2.1.2.2.2 fun x hx => ?_
    rcases hmem_pre_s x hx with ⟨_, rfl⟩ | rfl <;> rfl
  have hnrc' : ¬ ReadCollisionCliM mode interp' r S g' (ss₀ ++ pre ++ [s]) (evs_pre ++ [.run ev]) := by
    rw [List.append_assoc]
    refine not_readCollisionCliM_snoc_noDecrypt hfr hex₀.2.2.1 hlen₀_le_ts (fun x hx => ?_)
      (fun _ _ hc => by rw [hev_cmd] at hc; cases hc) hnrc₀
    rcases hmem_pre_s x hx with ⟨_, rfl⟩ | rfl <;> rfl
  exact ⟨g', ss₀ ++ pre ++ [s], vis₀ ++ (inp :: initDrs ts),
    (explainsM_iff (m := mode)).mpr ⟨hC', ghostWF_init_draws hgwf₀' hbin.lens hσ0 hσ1 hσ2 inp rfl,
      ⟨hex₀.2.2.1.1, hReach_setup, hwf_all, hsf_all⟩, matchesEventsM_snoc_run1 hme₀' hpre_inv hrm⟩,
    hnrc'⟩

/-! ## Pending Session Invariant on Exit-0 `init` -/

private theorem eq_of_map_length_eq_and_flatten_eq :
    ∀ {l₁ l₂ : List HwBytes},
      l₁.map List.length = l₂.map List.length → l₁.flatten = l₂.flatten → l₁ = l₂
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, hlen, hflat => by
    simp only [List.map_cons, List.cons.injEq] at hlen; simp only [List.flatten_cons] at hflat
    obtain ⟨hxy, hxs⟩ := List.append_inj hflat hlen.1
    exact congrArg₂ List.cons hxy (eq_of_map_length_eq_and_flatten_eq hlen.2 hxs)

private def initDrawExpectedLen (w : VisEntry) : Nat :=
  match w.layout with | .kyberCoin _ => 4 | _ => 32

private theorem draws_eq_ds_of_drawsMatch {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {vis₁ : List VisEntry} {inp : VisEntry} {ts : Nat}
    {pieces : List HwBytes} {coins : HwBytes} (hcoins : coins.length = initiateTapeLen)
    (hgwf : GhostWF g (vis₁ ++ (inp :: initDrs ts)))
    (hpref : pieces.flatten <+: coins)
    (hfor : List.Forall₂ (fun p w => BytesMatchEntry interp' r S g .rng p w) pieces (initDrs ts)) :
    pieces = Slots.initiateDrawsOfCoins coins := by
  have hσ0_len : (g.σ ts 32).length = 32 :=
    hgwf.1 _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rfl ts 32 (by decide) (List.mem_singleton_self _)
  have hσ2_len : (g.σ (ts + 2) 32).length = 32 :=
    hgwf.1 _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))))
      rfl (ts + 2) 32 (by decide) (List.mem_singleton_self _)
  have hfor_len : ∀ {ps : List HwBytes} {ws : List VisEntry}, (∀ w ∈ ws, w ∈ initDrs ts) →
      List.Forall₂ (fun p w => BytesMatchEntry interp' r S g .rng p w) ps ws →
      ps.map List.length = ws.map initDrawExpectedLen := by
    intro ps ws hsub hf
    induction hf with
    | nil => rfl
    | @cons p w _ _ hbm _ ih =>
      refine congrArg₂ List.cons ?_ (ih fun u hu => hsub u (List.mem_cons_of_mem _ hu))
      rcases initDrs_mem (hsub w (List.mem_cons_self ..)) with rfl | ⟨_, rfl⟩ | rfl
      · rcases hbm with ⟨_, hlay⟩
        simp only [rngEntry, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlay
        rw [← hlay, gamma_randTerm_eq interp' S g ts 32 (by decide), hσ0_len]; rfl
      · exact hbm.2.1
      · rcases hbm with ⟨_, hlay⟩
        simp only [rngEntry, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlay
        rw [← hlay, gamma_randTerm_eq interp' S g (ts + 2) 32 (by decide), hσ2_len]; rfl
  have hlen_ds : pieces.map List.length = (Slots.initiateDrawsOfCoins coins).map List.length := by
    rw [hfor_len (fun _ hw => hw) hfor,
      show (initDrs ts).map initDrawExpectedLen = initiateFullDrawLengths from rfl,
      (Slots.initiateDrawsOfCoins_lengths hcoins).symm]
  obtain ⟨rest, hrest⟩ : pieces.flatten <+: (Slots.initiateDrawsOfCoins coins).flatten := by
    rwa [Slots.initiateDrawsOfCoins_flatten hcoins]
  have hrest_len : rest.length = 0 := by
    have h1 := congrArg List.length hrest
    rw [List.length_append, List.length_flatten, List.length_flatten, hlen_ds] at h1; omega
  rw [List.eq_nil_of_length_eq_zero hrest_len, List.append_nil] at hrest
  exact eq_of_map_length_eq_and_flatten_eq hlen_ds hrest

private theorem aliceRecordPending_init_exit0M {mode : UAMode} {interp' : ExternInterpretation}
    (hext' : ExternContractsHoldCli interp') {r : ProtocolSetup} (hr : ProtocolSetupWF r)
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs_pre : List CliEvent}
    {ev : RunEvent} {blob recState : HwBytes} {records : Participant → Option HwBytes}
    (hex : ExplainsM mode interp' r (compSemOf interp' r) g ss vis (evs_pre ++ [.run ev]))
    (hev_party : ev.party = r.alice) (hev_cmd : ev.cmd = .init (peerOf r r.alice) bundleDir)
    (hev_in : ev.input = blob) (hev_exit : ev.exit = some (0, []))
    (hcoins : ev.coins.length = initiateTapeLen) (hhon : HonestBundle interp' r blob)
    (hbin : IniOkBin blob (Slots.initiateDrawsOfCoins ev.coins))
    (hV1 : IniPure.AliceInitiatedV1PostPure interp' r blob (Slots.initiateDrawsOfCoins ev.coins) recState)
    (hleak : records r.alice = some recState) :
    AliceRecordPendingInSession interp' r (compSemOf interp' r) g (runTrace r ss) records
      (activeBundleIds (evs_pre ++ [.run ev])) := by
  have hex := (explainsM_iff (m := mode)).mp hex
  let S := compSemOf interp' r
  let ds := Slots.initiateDrawsOfCoins ev.coins
  obtain ⟨ss₁, pre, s, post, vis₁, v, rfl, rfl, hm₁, hpre_inv, hrm, hpost_inv⟩ :=
    matchesEventsM_snoc_run_inv (fun hrej => hrej [] hev_exit) evs_pre hex.2.2.2
  obtain ⟨_, hparty, hfits, hpeer, hs_ok, _, hv_eq, inp, drs, outs,
    hv_split, hbm_in, hdm, hom, _, _⟩ := hrm
  cases s with
  | aliceStart a b idStateIdx regIdxB bh =>
  simp only [Step.party?, hev_party, Option.some.injEq] at hparty; subst hparty
  simp only [Step.MatchesSetupPeer] at hpeer; subst hpeer
  simp only [OutputsMatch, hev_exit, hev_cmd] at hom; subst hom
  rw [List.append_nil] at hv_split; subst hv_split
  let tr := runSteps pre (runSteps ss₁ (setupTrace r))
  obtain ⟨_, _, _, _, _, _, hnext_ini⟩ := aliceStart_ok_eq_iniAliceStartTr hs_ok
  have hnext_mv : (Step.aliceStart r.alice r.bob idStateIdx regIdxB bh).next tr =
      (Move.aliceStart r.alice r.bob idStateIdx regIdxB bh 35).next tr :=
    (stepIn_next _ _ tr).trans (run_bind_pure_snd _ tr).symm
  have hlen_next : ((Move.aliceStart r.alice r.bob idStateIdx regIdxB bh 35).next tr).length =
      tr.length + 9 := by
    rw [← hnext_mv, hnext_ini, Symbolic.Swarm.CREF.length_iniAliceStartTr]
  rcases aliceStart_next_cases r.alice r.bob idStateIdx regIdxB bh 35 tr with hmv_id | hmv_rnd |
    ⟨ikA, ikB, _, spk, spkSig, pqpk, pqpkSig, opk, _, _, _, hspk_msg, hspkSig_msg, hpq_msg,
      hpqSig_msg, hopkH, hnext_ok⟩
  · rw [hmv_id] at hlen_next; omega
  · rw [hmv_rnd] at hlen_next
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hlen_next; omega
  · let o := aliceOut tr ikA ikB spk pqpk opk
    have hs_next : (Step.aliceStart r.alice r.bob idStateIdx regIdxB bh).next tr =
        iniAliceStartTr tr r.alice r.bob o := by rw [hnext_mv, hnext_ok]; rfl
    let inp₀ : VisEntry :=
      ⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩
    have hview_eq : stepView (Step.aliceStart r.alice r.bob idStateIdx regIdxB bh) tr (runWrapped ev) =
        inp₀ :: initDrs tr.length := by
      have hs_ok' : (Step.aliceStart r.alice r.bob idStateIdx regIdxB bh).ok tr = true := hs_ok
      unfold stepView; simp only [hs_ok', ↓reduceIte]
      rw [hs_next, exposures_iniAliceStartTr, List.append_nil]; unfold aliceVis
      rw [newRandoms_iniAliceStartTr, eventIdx_isAliceDone_iniAliceStartTr]; rfl
    obtain ⟨rfl, rfl⟩ := List.cons.inj (hv_eq.trans hview_eq)
    obtain ⟨pieces, _, hpref, hfor⟩ := hdm
    have hpieces_eq : pieces = ds := draws_eq_ds_of_drawsMatch hcoins hex.2.1 hpref hfor; subst hpieces_eq
    have hfor_ev := (forall₂_rng_iff (initDraws_layouts tr.length).1 (initDraws_layouts tr.length).2).mp hfor
    obtain ⟨hγ_ek, hγ_e, _⟩ := rng_vis_aliceStart_35 hbin.lens hfor_ev
    have hrec_eq : received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
        [spk, spkSig, pqpk, pqpkSig] ++ opk.toList := by
      rcases hopkH with ⟨hbh_none, rfl⟩ | ⟨_, _, hbh_some, rfl, hu_msg⟩
      · simp [received, hbh_none, getMessageSentAt_of_netMsgAt hspk_msg,
          getMessageSentAt_of_netMsgAt hspkSig_msg, getMessageSentAt_of_netMsgAt hpq_msg,
          getMessageSentAt_of_netMsgAt hpqSig_msg]
      · simp [received, hbh_some, getMessageSentAt_of_netMsgAt hspk_msg,
          getMessageSentAt_of_netMsgAt hspkSig_msg, getMessageSentAt_of_netMsgAt hpq_msg,
          getMessageSentAt_of_netMsgAt hpqSig_msg, getMessageSentAt_of_netMsgAt hu_msg]
    simp only [inputKind, hev_cmd, hev_in, BytesMatchEntry, inp₀] at hbm_in
    have hγ_pqpk := (bundleMatches_honest (hrec_eq ▸ hbm_in.2) hhon).2.1
    have ho_ek_bytes : ecKey (gamma interp' S g o.ek) = ecKey (pubBytes interp' (ds.getD 0 [])) := by
      change ecKey (gamma interp' S g (DY.DiffieHellman.dhPk (randTerm tr.length 32))) = _
      rw [TR.gamma_dhPk, hγ_ek]; rfl
    have ho_ct_bytes : kyberKey (gamma interp' S g o.ct) =
        kyberKey (kemEncapCtBytes interp' (r.opaqueBytes (setupPublic r 6)) (entropyBytes ds)) := by
      change kyberKey (gamma interp' S g (DY.PQKem.kemEncap pqpk (randTerm (tr.length + 1) 32)).1) = _
      rw [TR.gamma_kemEncap_fst, hγ_pqpk, hγ_e]; rfl
    have htr_eq : tr = runTrace r (ss₁ ++ pre) := (Base.runTrace_append r ss₁ pre).symm
    have hReach_tr : tr.Reachable reachability := by
      rw [htr_eq]
      exact modelRunWF_reachable (modelRunWF_of_append (by simpa [List.append_assoc] using hex.2.2.1))
    have hall_ns : ∀ x ∈ ss₁ ++ pre,
        x.cls ≠ .setup ∧ ∀ p skIdx, x ≠ .registerCorruptIdentity p skIdx := fun x hx =>
      (List.mem_append.mp hx).elim (matchesEventsM_nonSetup hm₁ x) (fun h =>
        ⟨by rw [hpre_inv x h]; decide, fun _ _ he => by have := hpre_inv x h; rw [he] at this; cases this⟩)
    have hrole_tr : ∀ (i : Nat) (st : TRState), (tr.at? i : Option TRStEntry) = some ⟨⟨r.alice, st⟩⟩ →
        st.initiator = true := fun i st hat =>
      (aliceOnlyInitiator_runTrace hr.1 hall_ns).1 st i (htr_eq ▸ hat)
    have hap_mid : AlicePendingKeysOn interp' S g r.alice
        (runTrace r (ss₁ ++ pre ++ [Step.aliceStart r.alice r.bob idStateIdx regIdxB bh]))
        (ecKey (gamma interp' S g o.ek)) (kyberKey (gamma interp' S g o.ct)) := by
      rw [Base.runTrace_append, ← htr_eq, show runSteps [Step.aliceStart r.alice r.bob idStateIdx regIdxB bh] tr =
        iniAliceStartTr tr r.alice r.bob o from hs_next]
      exact alicePendingKeysOn_iniAliceStartTr o (handshakeSessionValid_reachable hReach_tr) hrole_tr
    have hap_end := alicePendingKeysOn_of_matchesEventsM (m := mode) (initIds := none) hr hex.2.2.1
      (matchesEventsAtM_nil hpost_inv) (fun _ h => nomatch h) hap_mid
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcanon₀, _, _, _, _, _, hbaseKey, _, _, _, _, _, _,
      _, hbids⟩ := IniPure.aliceInitiatedV1_bytes_pure interp' hext'.1 r blob ds recState hV1
    have habi : activeBundleIds (evs_pre ++ [.run ev]) = some (bundlePreKeyIds blob) :=
      hev_in ▸ activeBundleIds_snoc_init_ok hev_cmd hev_exit
    intro rec sess hrec hcan
    rw [hleak, Option.some.injEq] at hrec; subst hrec
    have hsess_eq := Slots.recordCanonical_Q_inj hcanon₀ hcan; subst hsess_eq
    refine ⟨fun items kpk hp hk => ?_, fun hp_none => by
      simp [aliceInitiatedSessionV1, aliceInitiatedStateV1] at hp_none⟩
    simp only [aliceInitiatedSessionV1, aliceInitiatedStateV1, Option.some.injEq] at hp hk
    subst hp hk; dsimp only
    exact ⟨by rw [habi, ← hbids], by rw [hbaseKey, ← ho_ek_bytes, ← ho_ct_bytes]; exact hap_end⟩
  | _ => simp [Step.FitsCmd, hev_cmd] at hfits

/-! ## Cut-Polymorphic `init` Slot Refinement -/

section L07Cli

open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3 (PqTurnSim1A toCliCallNone
  pqTurnSim1A_nonBob_after regularFileList_of_bundleFilesFlat isScrubbedPath_of_bundleFilesFlat)
open CryptoVerification.E2E (initiateState encodeRecordUnderExtras)
open CryptoVerification.SignalSession (Inputs PqParty encodeDir partyAddress pqInitInputs pqInputs
  coinsFile stdioPaths PublicBundle publicBundleOf pqInitModel pqxdhExpectedOutcome filesOf)
open Symbolic.Swarm.CREF (exposures_aliceStartTrOfOut eventIdx_isAliceDone_aliceStartTrOfOut
  newRandoms_aliceStartTrOfOut XplBlock xpl_oneMove xplStep_ini actorIn_of_vis_ne_nil
  vis_ne_nil_of_forall₂ vis_attackerSend_nil XplSteps.xpl_aliceVis_take_anchor
  TR.runTrace_append Sanitize.sanitizeMoves)
open Symbolic.Swarm.CREF.CliPure (coinSplit_callStarts_eq
  IniPure.ini_aliceVis_length_le_35 IniPure.ini_deltaFaithful_of_explains
  IniPure.ini_getElem?_append_middle IniPure.ini_take_append_middle IniPure.ini_invisible_nil
  IniPure.ini_clean_reject IniPure.ini_clean_initOk IniPure.initiateDrawsOfCoins_lengths
  IniPure.ini_ok_pure_step IniSndPure.XplQuiet.quietExt_of_noSessionEffect)
open Symbolic.Swarm.CREF.Cli (Xof RegularFileList regularFile_root regularFileList_encodeDir
  regularFileList_bundle_files isScrubbedPath_bundle_files filesOf_append_of_regular
  pqDirInv_update_alice aliceInitPartyInv_of_pqPartyInv scrub_filesOf_pqInputs_reject
  scrub_filesOf_pqInputs_accept pqPartyInv_of_pqInitModel peerOf_eq_addrE_other
  slotsModelAgree_iff modelAgree_interpOfParams pubBytes_interpOfParams
  Slots.bundleEOfPublic Slots.publicBundleOf_bundleEOfPublic Slots.wfPq_after_initiateState
  Slots.initiateState_ok_post Slots.coinSplit_init_ok Slots.initiateDrawsOfCoins_length)
open Symbolic.Swarm.Coinsplit.S1 (NoAdjRng coinSplit_pair_rng_inv noAdjRng_append_pair_rng)
open Symbolic.Swarm.Coinsplit.Lift (explainsCli_toClean L02.outcomeFaithfulCli_of_goodExit0Cut)
open Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase (exit1_cliLiveAtCli
  explainsCli_clean_split_recv)

private theorem forall2_map_snoc_inv {α β γ : Type} {R : β → γ → Prop} {f : α → β} :
    ∀ {xs : List α} {ys : List γ} {y : γ}, List.Forall₂ R (xs.map f) (ys ++ [y]) →
      ∃ xs' x, xs = xs' ++ [x] ∧ List.Forall₂ R (xs'.map f) ys ∧ R (f x) y
  | [], [], _, h => nomatch h
  | [], _ :: _, _, h => nomatch h
  | [x], [], _, .cons hr .nil => ⟨[], x, rfl, .nil, hr⟩
  | _ :: _ :: _, [], _, .cons _ h => nomatch h
  | x :: _, _ :: _, _, .cons hr hrest =>
    let ⟨xs', x', h1, h2, h3⟩ := forall2_map_snoc_inv hrest
    ⟨x :: xs', x', congrArg (x :: ·) h1, .cons hr h2, h3⟩

private theorem map_length_of_forall2_kyberCoin {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ent : _root_.DY.Bytes} :
    ∀ {ps : List HwBytes} {ks : List Nat},
      List.Forall₂ (EventMatchesEntry interp r S g) (ps.map MachineEvent.rng)
        (ks.map fun j => ⟨.rng, [ent], .kyberCoin j, none⟩) →
      ps.map List.length = List.replicate ks.length 4
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hm hr => congrArg₂ List.cons hm.2.1 (map_length_of_forall2_kyberCoin hr)

private theorem forall2_rng_kind {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ {pieces : List HwBytes} {vs : List VisEntry},
      List.Forall₂ (EventMatchesEntry interp r S g) (pieces.map MachineEvent.rng) vs →
      ∀ v ∈ vs, v.kind = .rng
  | [], _, .nil => fun _ hv => nomatch hv
  | _ :: _, _ :: _, .cons hm hr => fun _ hv =>
    (List.mem_cons.mp hv).elim (· ▸ hm.1.symm) (forall2_rng_kind hr _)

private theorem init_cut_eq_of_aliceDone {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {a b : Participant}
    {idIdx regIdx : Nat} {h : _root_.DY.Libsignal.PQXDH.BundleHandles} {shown : Nat}
    {blob coins : HwBytes} {blk_hw : List MachineEvent} (hcoins : coins.length = 192)
    (hrng : ∀ (v : VisEntry) (t : _root_.DY.Bytes),
      v ∈ (Move.aliceStart a b idIdx regIdx h shown).vis tr →
      v.kind = .rng → v.layout = .single → v.terms = [t] → (gamma interp S g t).length = 32)
    (hanc : (Move.aliceStart a b idIdx regIdx h shown).LogsSessionCompletion tr)
    (hdone : (eventIdx isAliceDone tr ((Move.aliceStart a b idIdx regIdx h shown).next tr)).isSome = true)
    (hcs : CoinSplit [.recv blob, .rng coins] blk_hw)
    (hmatch : List.Forall₂ (EventMatchesEntry interp r S g) blk_hw
      ((Move.aliceStart a b idIdx regIdx h shown).vis tr)) :
    blk_hw = .recv blob :: (Slots.initiateDrawsOfCoins coins).map MachineEvent.rng := by
  let ma : Move := .aliceStart a b idIdx regIdx h shown
  obtain ⟨pieces, _, hpre, rfl⟩ := coinSplit_pair_rng_inv (by simp [eventKind]) hcs
  obtain ⟨o, htr'⟩ : ∃ o, ma.next tr = aliceStartTrOfOut tr a b o := by
    rcases aliceStart_next_cases a b idIdx regIdx h shown tr with
      h0 | h1 | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ho⟩
    · rw [h0] at hdone; simp [eventIdx, newIndices] at hdone
    · rw [h1] at hdone
      have hat : ((tr.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32)).at? tr.length :
          Option (_root_.DY.ProtocolEvent.ExecEntryT _root_.DY.Libsignal.PQXDH.PQXDHEvent)) = none := by
        simp only [DY.Trace.at?, DY.Trace.append_eq_1, DY.Trace.at_eq_2]; split <;> rfl
      have hlen1 : (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32)).length = tr.length + 1 := by
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      unfold eventIdx newIndices at hdone
      rw [hlen1, Nat.add_sub_cancel_left] at hdone; simp [DY.Trace.getEventAt_eq_1, hat] at hdone
    · exact ⟨_, ho⟩
  have hexp : exposures tr (ma.next tr) = [] := htr' ▸ exposures_aliceStartTrOfOut tr a b o
  obtain ⟨v_anc, hv_anc, hva⟩ := hanc.2 (tr.length + 5) (htr' ▸ eventIdx_isAliceDone_aliceStartTrOfOut tr a b o)
  have hlen35 := XplSteps.xpl_aliceVis_take_anchor
    (by dsimp only [Move.vis] at hv_anc; rwa [hexp, List.append_nil] at hv_anc) (by rw [hva]; simp)
  have hshown : 35 ≤ shown := by rw [List.length_take] at hlen35; omega
  have hvis_eq : ma.vis tr =
      (⟨.recv, received tr ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList), .bundle, none⟩ : VisEntry) ::
        (rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
    dsimp only [Move.vis, ma]
    rw [hexp, List.append_nil, List.take_of_length_le
      (Nat.le_trans (IniPure.ini_aliceVis_length_le_35 tr (ma.next tr) h) hshown)]
    unfold aliceVis; rw [htr', newRandoms_aliceStartTrOfOut, eventIdx_isAliceDone_aliceStartTrOfOut]; rfl
  have hlen0 := hrng (rngEntry (randTerm tr.length 32)) (randTerm tr.length 32)
    (by rw [hvis_eq]; simp) rfl rfl rfl
  have hlen33 := hrng { rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }
    (randTerm (tr.length + 2) 32) (by rw [hvis_eq]; simp) rfl rfl rfl
  rw [hvis_eq] at hmatch; cases hmatch with | cons _ hmatch_rng =>
  rw [List.cons_append] at hmatch_rng
  rcases pieces with _ | ⟨p0, ps⟩; · cases hmatch_rng
  cases hmatch_rng with | cons hm0 hm_rest =>
  obtain ⟨ps_mid, p33, rfl, hm_kc, hm33⟩ := forall2_map_snoc_inv hm_rest
  have hp0_len : p0.length = 32 := by rw [← (by simpa [rngEntry, eventBytes] using hm0.2 : _ = p0), hlen0]
  have hp33_len : p33.length = 32 := by rw [← (by simpa [rngEntry, eventBytes] using hm33.2 : _ = p33), hlen33]
  have hlen_eq : (p0 :: (ps_mid ++ [p33])).map List.length =
      (Slots.initiateDrawsOfCoins coins).map List.length := by
    rw [Slots.initiateDrawsOfCoins_lengths hcoins]
    simp [hp0_len, hp33_len, initiateFullDrawLengths,
      show ps_mid.map List.length = List.replicate 32 4 by
        unfold kyberCoinEntries at hm_kc; simpa using map_length_of_forall2_kyberCoin hm_kc]
  have hflat_len : (p0 :: (ps_mid ++ [p33])).flatten.length = coins.length := by
    rw [List.length_flatten, hlen_eq, ← List.length_flatten, Slots.initiateDrawsOfCoins_flatten hcoins]
  obtain ⟨rest, hrest⟩ := hpre
  have hrest_nil : rest = [] := List.eq_nil_of_length_eq_zero (by
    have hl := congrArg List.length hrest; rw [List.length_append, hflat_len] at hl; omega)
  subst hrest_nil; rw [List.append_nil] at hrest
  rw [eq_of_map_length_eq_and_flatten_eq hlen_eq (hrest.trans (Slots.initiateDrawsOfCoins_flatten hcoins).symm)]

private theorem init_exit0_cut_eq {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {who : List Participant} {ok : Nat → Bool}
    {σ_pre τ'_pre blk' : List MachineEvent} {blob coins : HwBytes} {ms'_pre δ : List Move}
    (hcoins : coins.length = 192) (hcs_blk : CoinSplit [.recv blob, .rng coins] blk')
    (hB_blk : XplBlock interp r S who g ms'_pre δ τ'_pre blk')
    (hex' : ExplainsCli interp r S who ok (σ_pre ++ [.recv blob, .rng coins]) (τ'_pre ++ blk')
      g (ms'_pre ++ δ))
    (hnrc' : ¬ ReadCollision interp r S g (ms'_pre ++ δ) (τ'_pre ++ blk'))
    (hwho_pre : who[(callStarts τ'_pre).length]? = some r.alice)
    (hok_pre : ok (callStarts τ'_pre).length = true) :
    blk' = .recv blob :: (Slots.initiateDrawsOfCoins coins).map MachineEvent.rng := by
  obtain ⟨pieces, _, _, rfl⟩ := coinSplit_pair_rng_inv (by simp [eventKind]) hcs_blk
  obtain ⟨pre, m, post, rfl, hpre, ⟨hs, ha, hvis_m⟩, _⟩ := xpl_oneMove hB_blk
    (fun e he => by simp at he; subst he; exact Or.inl rfl) (List.cons_ne_nil _ _)
    (fun e he => by simp only [List.tail_cons, List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; simp [eventKind])
  have hdf := IniPure.ini_deltaFaithful_of_explains hB_blk (explainsCli_toClean hex' hnrc').1 hwho_pre
  have hstep_m := xplStep_ini hs ha hvis_m
    ⟨⟨blob, rfl⟩, fun e he => by simp only [List.tail_cons, List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; rfl⟩
    (actorIn_of_vis_ne_nil hdf (vis_ne_nil_of_forall₂ hvis_m (List.cons_ne_nil _ _)))
  let tr_m := runTraceMoves r (ms'_pre ++ pre)
  rw [(TR.runTrace_append r ms'_pre pre).symm] at ha hvis_m hstep_m
  let idx := ms'_pre.length + pre.length
  have hidx := IniPure.ini_getElem?_append_middle ms'_pre pre post m
  have htake := IniPure.ini_take_append_middle ms'_pre pre post m
  have hcc : callCount (runVis r ((ms'_pre ++ (pre ++ m :: post)).take idx)) = (callStarts τ'_pre).length := by
    rw [htake, Symbolic.Swarm.CREF.runVis_append, IniPure.ini_invisible_nil pre _ hpre, List.append_nil]
    exact Symbolic.Swarm.CREF.callCount_eq_callStarts_length hB_blk.pre.2.2.2.2.2
  have hvis_blk := hvis_m
  cases hm_vis : m.vis tr_m with
  | nil => rw [hm_vis] at hvis_blk; cases hvis_blk
  | cons v₀ vs_tl =>
    rw [hm_vis] at hvis_blk; cases hvis_blk with | cons hm_recv hm_rng =>
    have hv₀_kind : v₀.kind = .recv := hm_recv.1.symm
    have hany_recv : (m.vis tr_m).any (fun v => v.kind == .recv) = true := by rw [hm_vis]; simp [hv₀_kind]
    have hany_out : (m.vis tr_m).any (fun v => v.kind == .send || v.kind == .accept) = false := by
      rw [hm_vis]; apply List.any_eq_false.mpr; intro v hv
      rcases List.mem_cons.mp hv with rfl | hmem
      · simp [hv₀_kind]
      · simp [forall2_rng_kind hm_rng v hmem]
    have hout_step := hex'.2.2.1.2 idx m hidx; rw [hcc, htake] at hout_step
    have hdone : (eventIdx isAliceDone tr_m (m.next tr_m)).isSome = true := by
      rcases hout_step (by rw [hm_vis]; simp [hv₀_kind]) hok_pre with hout_true | hdone
      · rw [hany_out] at hout_true; cases hout_true
      · exact hdone
    rcases hstep_m.2 with hini | hnse
    · cases m with
      | aliceStart _ _ _ _ _ _ =>
        have hrng_step := hex'.2.2.2 idx _ hidx; rw [htake] at hrng_step
        exact init_cut_eq_of_aliceDone hcoins (hrng_step hany_recv) ha hdone hcs_blk hvis_m
      | reject draws =>
        have hf := (hex'.2.2.1.1 idx (.reject draws) hidx).1 draws rfl; rw [hcc, hok_pre] at hf; cases hf
      | attackerSend _ => rw [vis_attackerSend_nil] at hm_vis; cases hm_vis
      | _ => cases hini
    · have hq := IniSndPure.XplQuiet.quietExt_of_noSessionEffect hnse
      have hnone := Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.eventIdx_eq_none_of_nonSessionPQExt
        (p := isAliceDone) hq.1 (fun i h1 h2 => (hq.2 i h1 h2).2.1) ⟨rfl, rfl⟩
      rw [hnone] at hdone; cases hdone

private theorem inputsEquiv_pqInitInputsF {c : CliCall} {P : PEParams} {st : PqParty}
    {tape : List.Vector (BitVec 8) initiateTapeLen} {i : Inputs}
    (hi : InputsFor c (filesOf (encodeDir P st)) i) (hflat : BundleFilesFlat c.bundle)
    (hcmd : c.cmd = .init (partyAddress st.party.other) bundleDir)
    (hstdin : c.stdin = []) (htape : c.coins = tape.toList) :
    InputsEquiv i (pqInitInputsF P st c.bundle tape) := by
  obtain ⟨hargv, hdirs, his, hfiles, _⟩ := hi
  refine ⟨by rw [hargv, hcmd]; rfl, by rw [hdirs, hcmd]; rfl, by rw [his, hstdin]; rfl, fun p => ?_⟩
  by_cases hp : p ∈ stdioPaths
  · rw [filesOf_eq_none_of_mem_stdioPaths _ hp, filesOf_eq_none_of_mem_stdioPaths _ hp]
  · rw [hfiles p hp]; unfold pqInitInputsF pqInputs; rw [← htape]
    have hextra_reg : RegularFileList c.extra := (regularFileList_of_bundleFilesFlat hflat).append
      (regularFile_root (by decide) (by decide) (by decide) (by decide))
    change _ = filesOf (encodeDir P st ++ c.bundle ++ [(coinsFile, c.coins)]) p
    rw [show encodeDir P st ++ c.bundle ++ [(coinsFile, c.coins)] = encodeDir P st ++ c.extra by
        simp [CliCall.extra, List.append_assoc],
      filesOf_append_of_regular (regularFileList_encodeDir P st) hextra_reg p]

private def SlotInitWitness (interp' : ExternInterpretation) (r : ProtocolSetup)
    (t_clean t_clean' : CliTurn) (c : CliCall) (code : Nat) (out : HwBytes) : Prop :=
  (code = 1 ∧ out = [] ∧ t_clean' = t_clean ∧ t_clean.records r r.alice = none) ∨
  (code = 0 ∧ out = [] ∧ ∃ (pb : PublicBundle) (recState : HwBytes),
      let ds := Slots.initiateDrawsOfCoins c.coins
      parseBundleFiles (filesOf c.bundle) = some pb ∧
      HonestBundle interp' r (bundleBlob pb) ∧
      IniOkBin (bundleBlob pb) ds ∧
      IniPure.AliceInitiatedV1PostPure interp' r (bundleBlob pb) ds recState ∧
      t_clean'.leakRecords r r.alice = some recState)

private theorem slot_init_cli_ua
    (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup)
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P) (hr : ProtocolSetupWF r)
    {t t_clean : CliTurn} {c : CliCall} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    {accepted : List HwBytes} {σ_pre : List MachineEvent}
    (hsim : PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted) (halice : c.party = r.alice)
    (hcmd : c.cmd = .init (peerOf r r.alice) bundleDir) (hstdin : c.stdin = [])
    (hcoins : c.coins.length = initiateTapeLen) (hrec_none : t.records r r.alice = none)
    (hflat : BundleFilesFlat c.bundle) (hhon_files : HonestBundleFiles interp r c.bundle)
    (hin : InputsFor c (t.dirs c.party) i)
    (hRel : PqModelRel interp P i (some (.exited code out files))) :
    let interp' := interpOfParams interp P
    let S := compSemOf interp' r
    let blk_cli := cliEntryEvents c ++ cliExitEvents c code out
    ∃ (t_clean' : CliTurn) (accepted' : List HwBytes),
      PqTurnSim1A interp' P r (CliTurn.after t r c code out files) t_clean' accepted' ∧
      SlotInitWitness interp' r t_clean t_clean' c code out ∧
      ∀ (who : List Participant) (ok : Nat → Bool), who[(callStarts σ_pre).length]? = some c.party →
        CliLiveAtCli interp' r S who ok t_clean accepted σ_pre →
        ok (callStarts σ_pre).length = decide (code = 0) →
        CliLiveAtCli interp' r S who ok t_clean' accepted' (σ_pre ++ blk_cli) := by
  let interp' := interpOfParams interp P; let S := compSemOf interp' r
  have hext' := externContractsHoldCli_interpOfParams P hext
  have hagree' := (slotsModelAgree_iff interp' P).mpr ((modelAgree_interpOfParams interp P).mpr hagree)
  have hp_ne : c.party ≠ r.bob := halice ▸ hr.1
  have hd_alice := hsim.dirs_other r.alice hr.1
  have hrec_clean_none : t_clean.records r r.alice = none := by
    simpa [CliTurn.records, hd_alice] using hrec_none
  have hexit1 : ∀ (files' : DirectorySnapshot) (blob : HwBytes),
      scrub files' = t_clean.dirs r.alice →
      cliEntryEvents c ++ cliExitEvents c 1 [] = [.recv blob, .rng c.coins] →
      ∃ t_clean' accepted', PqTurnSim1A interp' P r (CliTurn.after t r c 1 [] files') t_clean' accepted' ∧
        SlotInitWitness interp' r t_clean t_clean' c 1 [] ∧
        ∀ who ok, who[(callStarts σ_pre).length]? = some c.party →
          CliLiveAtCli interp' r S who ok t_clean accepted σ_pre →
          ok (callStarts σ_pre).length = decide ((1 : Nat) = 0) →
          CliLiveAtCli interp' r S who ok t_clean' accepted'
            (σ_pre ++ (cliEntryEvents c ++ cliExitEvents c 1 [])) := by
    intro files' blob hscr hent; let c1 := toCliCallNone c
    have hafter_clean : t_clean.after r c1 1 [] files' = t_clean := by
      cases t_clean; dsimp only [CliTurn.after]; congr 1
      · funext q; by_cases hqa : q = c1.party
        · subst hqa; simpa [c1, toCliCallNone, halice] using hscr
        · simp [hqa]
      · simp [c1, toCliCallNone, hcmd]
      · simp
    have hsim' := pqTurnSim1A_nonBob_after (c1 := c1) hsim hp_ne rfl rfl rfl (hafter_clean.symm ▸ hsim.dirInv)
    rw [hafter_clean] at hsim'
    exact ⟨t_clean, accepted, hsim', Or.inl ⟨rfl, rfl, rfl, hrec_clean_none⟩,
      fun _ _ _ hlive hok => exit1_cliLiveAtCli hr hlive hent (Or.inl ⟨blob, rfl⟩) (by simpa using hok)
        rfl rfl rfl fun _ g₀ ms₀ hex₀ hnrc₀ _ hok₀ =>
          ⟨g₀, Sanitize.sanitizeMoves (setupTrace r) ms₀, [.reject []], Or.inr rfl, fun _ _ _ => rfl,
            by simpa using IniPure.ini_clean_reject blob [] (explainsCli_toClean hex₀ hnrc₀) hok₀⟩⟩
  obtain ⟨stA, hA⟩ := hsim.dirInv.1
  obtain ⟨hsess_none, hdA⟩ := (aliceInitPartyInv_of_pqPartyInv hext' hr hA).toAliceDirState_of_records_none
    hagree' hext'.1 hr hrec_clean_none
  let tape : List.Vector (BitVec 8) initiateTapeLen := ⟨c.coins, hcoins⟩
  have heq_f := inputsEquiv_pqInitInputsF (tape := tape)
    (by rwa [halice, ← hd_alice, hA.dir_eq] at hin) hflat
    (by rw [hcmd, peerOf_eq_addrE_other, ← hA.party_eq]) hstdin rfl
  have hp := PqModelRel.exited_iff.mp hRel
  have hb_reg := regularFileList_of_bundleFilesFlat hflat
  have hb_scr := isScrubbedPath_of_bundleFilesFlat hflat
  have hscr_rej : scrub (filesOf (pqInitInputsF P stA c.bundle tape).files) = t_clean.dirs r.alice := by
    rw [hA.dir_eq]; exact scrub_filesOf_pqInputs_reject P stA _ c.bundle _ [] hb_reg hb_scr
  cases hpb : parseBundleFiles (filesOf c.bundle) with
  | none =>
    have hobs := hp.initReject stA c.bundle tape hdA.wf hsess_none hflat hpb heq_f
    injection hobs with hcode hout hfiles; subst hcode hout hfiles
    exact hexit1 _ [] hscr_rej (by simp [cliEntryEvents, cliExitEvents, hcmd, hpb])
  | some pb =>
    have hbt := ParD3.bundleTyped_of_parseBundleFiles hpb
    let bE := Slots.bundleEOfPublic pb; have hb_eq := Slots.publicBundleOf_bundleEOfPublic hbt
    have hhon_b' : HonestBundle interp' r (bundleBlob pb) := by
      simpa only [HonestBundle, show interp' = interpOfParams interp P from rfl,
        pubBytes_interpOfParams] using hhon_files pb hpb
    let X := Xof interp' P
    have hscr_ag := hp.initFiles X stA c.bundle bE tape hdA.wf hsess_none hflat (hb_eq.symm ▸ hpb) heq_f
    unfold pqInitModel at hscr_ag
    cases htrust : stA.trusts ⟨⟨bE.idPub⟩⟩
    · simp only [htrust, Bool.not_false, ↓reduceIte, pqxdhExpectedOutcome, ScrubAgree] at hscr_ag
      rcases hscr_ag with ⟨rfl, rfl, hag⟩
      exact hexit1 _ (bundleBlob pb) ((funext hag).trans hscr_rej) (by simp [cliEntryEvents, cliExitEvents, hcmd, hpb])
    · simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hscr_ag
      rcases hinit : initiateState X P stA.party stA.me bE tape with _ | ⟨x, g⟩
      · simp only [hinit, pqxdhExpectedOutcome, ScrubAgree] at hscr_ag
        rcases hscr_ag with ⟨rfl, rfl, hag⟩
        exact hexit1 _ (bundleBlob pb) ((funext hag).trans hscr_rej) (by simp [cliEntryEvents, cliExitEvents, hcmd, hpb])
      · let st' : PqParty := { stA with peerId := some ⟨⟨bE.idPub⟩⟩, session := some (x, g) }
        simp only [hinit, pqxdhExpectedOutcome, ScrubAgree] at hscr_ag; rcases hscr_ag with ⟨rfl, rfl, hag⟩
        let c1 : CliCall :=
          { party := r.alice, cmd := c.cmd, bundle := (publicBundleOf bE).files bundleDir,
            stdin := [], coins := c.coins }
        obtain ⟨hal', _, _, hwf'⟩ := Slots.wfPq_after_initiateState hagree' hext'.1 hr hdA.alice hdA.wf htrust hinit
        obtain ⟨hd', hdirs_other, hsent, hbobOff, hopk, hleakRec⟩ :=
          hdA.after_exit0 hagree' hext'.1 hr hsess_none (c := c1) rfl hcmd bE tape hal' hwf' x g rfl
        let files1 := filesOf ((pqInitInputs P stA bE tape).files ++ encodeDir P st')
        obtain ⟨_, _, hsub⟩ := pqPartyInv_of_pqInitModel hA
          (show pqInitModel X P stA bE tape = some (some (st', [])) by simp [pqInitModel, htrust, hinit, st'])
        have hsim' := pqTurnSim1A_nonBob_after (c1 := c1) hsim hp_ne halice.symm rfl
          ((funext hag).trans ((scrub_filesOf_pqInputs_accept P stA st' _ c.bundle _ [] hb_reg hb_scr hsub).trans
            (scrub_filesOf_pqInputs_accept P stA st' _ _ _ []
              (regularFileList_bundle_files _) (isScrubbedPath_bundle_files _) hsub).symm))
          (pqDirInv_update_alice hext' hr hsim.dirInv hdirs_other hbobOff hd')
        let recState := encodeRecordUnderExtras (fun _ => x) g; let ds := Slots.initiateDrawsOfCoins c.coins
        let blk_hw : List MachineEvent := .recv (bundleBlob pb) :: ds.map MachineEvent.rng
        have hent_eq : cliEntryEvents c ++ cliExitEvents c 0 [] = [.recv (bundleBlob pb), .rng c.coins] := by
          simp [cliEntryEvents, cliExitEvents, hcmd, hpb]
        obtain ⟨_, _, hout_pureE⟩ := Slots.initiateState_ok_post hext' hagree' hr hdA.alice hdA.wf
          (hb_eq.symm ▸ ⟨hbt, hhon_b'⟩) tape hinit
        rw [hb_eq] at hout_pureE; obtain ⟨_, _, hhon, hbin, hV1⟩ := hout_pureE
        refine ⟨t_clean.after r c1 0 [] files1, accepted, hsim',
          Or.inr ⟨rfl, rfl, pb, recState, hpb, hhon, hbin, hV1, by simpa using congrFun hleakRec r.alice⟩,
          fun who ok hwho hlive hok => ?_⟩
        obtain ⟨τ_acc, g₀, ms₀, hex₀, hnrc₀⟩ := hlive.witness
        have hwho_acc : who[(callStarts τ_acc).length]? = some r.alice := by
          rw [coinSplit_callStarts_eq hex₀.1, ← halice]; exact hwho
        have hok_acc : ok (callStarts τ_acc).length = true := by
          rw [coinSplit_callStarts_eq hex₀.1]; simpa using hok
        obtain ⟨ms_opk_cl, bh_cl, g_cl, -, -, hσ_lt, hc_cl⟩ :=
          IniPure.ini_clean_initOk interp' hext' r hr who ok g₀ ms₀ τ_acc (bundleBlob pb) ds
            (explainsCli_toClean hex₀ hnrc₀) hwho_acc hok_acc hhon hbin
        have hc_cl' : Clean interp' r S who ok g_cl (Sanitize.sanitizeMoves (setupTrace r) ms₀ ++
              (ms_opk_cl ++ [.aliceStart r.alice r.bob 4 6 bh_cl 35]))
            (τ_acc ++ blk_hw) := by simpa only [List.append_assoc] using hc_cl
        have hds_lens := IniPure.initiateDrawsOfCoins_lengths hcoins
        have ⟨hex_out, hnrc_out⟩ := L02.outcomeFaithfulCli_of_goodExit0Cut hex₀
          (hent_eq.symm ▸ Slots.coinSplit_init_ok (bundleBlob pb) hcoins)
          (.callInit34 (Slots.initiateDrawsOfCoins_length c.coins)
            (by rw [← List.getElem?_map, hds_lens]; decide)
            (by rw [← List.getElem?_map, hds_lens]; decide) hok_acc)
          (Or.inr rfl) (fun ts hts sz => hσ_lt ts sz hts) hc_cl'
        refine ⟨by change NoAdjRng (σ_pre ++ (cliEntryEvents c ++ cliExitEvents c 0 []))
                   rw [hent_eq]; exact noAdjRng_append_pair_rng hlive.noAdjRng (by simp [eventKind]),
          ⟨τ_acc ++ blk_hw, g_cl, _, hex_out, hnrc_out⟩, fun τ' ⟨g', ms', hex', hnrc'⟩ => ?_⟩
        have hex'_ent : ExplainsCli interp' r S who ok (σ_pre ++ [.recv (bundleBlob pb), .rng c.coins])
            τ' g' ms' := by simpa only [hent_eq] using hex'
        obtain ⟨τ'_pre, τ₂, ms'_pre, δ, rfl, rfl, hcs_pre, hcs₂, hex'_pre, hcl'_pre, _, hB_blk⟩ :=
          explainsCli_clean_split_recv hex'_ent hnrc'
        obtain ⟨hrel_pre, hopk_pre⟩ := hlive.cutRel τ'_pre ⟨g', ms'_pre, hex'_pre, hcl'_pre.2⟩
        have hwho_pre : who[(callStarts τ'_pre).length]? = some r.alice := by
          rw [coinSplit_callStarts_eq hcs_pre, ← halice]; exact hwho
        have hok_pre : ok (callStarts τ'_pre).length = true := by
          rw [coinSplit_callStarts_eq hcs_pre]; simpa using hok
        rw [init_exit0_cut_eq hcoins (.keep (fun _ h => by cases h) hcs₂) hB_blk hex'_ent hnrc'
          hwho_pre hok_pre]
        obtain ⟨_, _, hcont⟩ := IniPure.ini_ok_pure_step interp' hext' r hr S rfl who ok
          (t_clean.leakRecords r) t_clean.sent accepted (t_clean.opkUsed r) τ'_pre (bundleBlob pb) ds
          recState ⟨g', ms'_pre, hcl'_pre⟩ hrel_pre hopk_pre hwho_pre hhon hbin hV1
        obtain ⟨_, hrel', hopk'⟩ := hcont hok_pre
        exact ⟨by rw [hleakRec, hsent]; exact hrel', by rw [hopk]; exact hopk'⟩

end L07Cli

/-! ## Initiation Slot Specification -/

/-- Parametric preservation of `PqTurnSim1A` and `UAInvM` across an `init` CLI call. -/
theorem slot_init_uaM {mode : UAMode} : UASlotInitSpecM mode := by
  intro interp P r hext hagree hr t t_clean c inp code out files accepted evs_pre
    hsim halice hcmd hstdin hcoins hrec_none hflat hhon_files hin hRel
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  let ev := runEventOf c (some (code, out))
  have hext' : ExternContractsHoldCli interp' := externContractsHoldCli_interpOfParams P hext
  obtain ⟨t_clean', accepted', hsim', hwit, hcont⟩ :=
    slot_init_cli_ua interp P r hext hagree hr (σ_pre := flatEvents evs_pre)
      hsim halice hcmd hstdin hcoins hrec_none hflat hhon_files hin hRel
  refine ⟨t_clean', accepted', hsim', fun who ok hsched hinv => ?_⟩
  rcases hinv with hcol | ⟨hlive₀, _, ⟨g₀, ss₀, vis₀, hex₀_e, hnrc₀⟩⟩
  · exact Or.inl (collisionAtCliM_append _ hcol)
  · right
    have hfs : failedSend ev = false := Bool.eq_false_iff.mpr fun h => by
      obtain ⟨⟨_, hsend⟩, _⟩ := (failedSend_runEventOf c code out).mp h
      rw [hcmd] at hsend; cases hsend
    obtain ⟨_, hwho_k, hok_k, hflat_eq⟩ := schedFits_nonSend_call hfs hsched
    have hlive' : CliLiveAtCli interp' r S who ok t_clean' accepted'
        (flatEvents (evs_pre ++ [.run ev])) := by
      rw [hflat_eq]; exact hcont who ok hwho_k hlive₀ hok_k
    rcases hwit with ⟨rfl, rfl, rfl, hrec_clean⟩ |
      ⟨rfl, rfl, pb, recState, hparse_pb, hhon_pb, hbin_pb, hV1_pb, hleak_pb⟩
    · have hrej : RunRejected ev := fun _ hout' => by simp [ev, runEventOf] at hout'
      exact ⟨hlive', fun _ _ _ _ _ => aliceRecordPendingInSession_of_no_record
          (by unfold CliTurn.leakRecords; simp [hr.1, hrec_clean]),
        g₀, ss₀, vis₀, explainsM_snoc_rejected hrej hex₀_e,
        not_readCollisionCliM_snoc_rejected hrej hnrc₀⟩
    · have hev_in : ev.input = bundleBlob pb := by simp [ev, runEventOf, runInput, hcmd, hparse_pb]
      exact ⟨hlive', fun _ _ _ hex_post _ =>
          aliceRecordPending_init_exit0M hext' hr hex_post halice hcmd hev_in rfl hcoins
            hhon_pb hbin_pb hV1_pb hleak_pb,
        explainsM_init_exit0 hext' hr hex₀_e hnrc₀ halice hcmd hev_in rfl hcoins hhon_pb hbin_pb⟩

/-- Preserves `PqTurnSim1A` and `UAInv` across an `init` CLI call. -/
theorem slot_init_ua : UASlotInitSpec :=
  slot_init_uaM (mode := .classical)

end Symbolic.Proofs.Swarm.UA.SlotInit
