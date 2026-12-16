/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.DyWP.TraceWP -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.CREF.CBadG2.MacGuess
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReach
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead

/-!
# Ghost-Prefix Frame, `VisStampsLt`, & Collision-Free Snoc Algebra (`DyWP.GhostFrame`)

Unifies the ghost-agreement, stamp-bounding, invisible-step framing, and collision-preservation
machinery shared across `SlotInit`, `SlotSend`, `RecvPrekeyN`, `SlotRecvW`, and `SlotRecvProm`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.DyWP.GhostFrame

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (ExecTrace ExecTraceTypes TraceEntryHas)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement (
  ConcretizedTerm Ghost OpaqueSymbolSemantics Step StepsWF VisEntry VisEventKind VisKnown allFuns
  concretizeAll concretizeRandom concretizeTrWire encSendEntry gamma gamma' lastSent
  mem_stepView_cases newRandoms pqExposureAt randTerm receivedPlaintext runSteps stepView
  trExposureAt
)
open DY.Libsignal.Composed.Refinement.Keygen (
  BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg DrawsMatchKeygen EnvMatchesKeygen
  ExplainsKeygen KeygenBoot KeygenSetup KyberMismatchOnKeygen MacTagForgeryOrCollisionKg
  MatchesEventsAtKeygen MatchesEventsKeygen MemoCollisionOnKeygen ModelRunWFN OutputsMatchKeygen
  PathFaithfulAtKg PreKeyBundleLayoutMatchesKg PreKeyRecvMatchesKeygen PreKeyRepKg
  ReadCollisionKeygen ReadsFaithfullyKeygen RecvCollisionOnKeygen RunMatchesKeygen
  SendMatchesKeygen StepReadsCollisionOnKeygen availableStatesKeygen bobDoneBaseKeysKg
  bobDoneLrBaseKeysKg honestKeysOfKg honestSaltsOfKeygen invertEntryKg nextBobBaseKeyKg
  ownKeysKeygen prefixTermsKeygen preKeyRepresentationsOnKeygen recvRepresentationsOnKg runTraceN
  setupTraceN storedSecretsKg storedStatesN whisperTrialsKeygen
)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.TripleRatchet (TRSignalMsg TRState parseTrSignalMsg trMsgKeys)
open Symbolic.Proofs.DyWP.TraceWP (envMatches_cls_and_nc runSteps_reachable)
open Symbolic.Proofs.Keygen.SlotEnv (
  TrStE matchesEventsAtKeygen_append modelRunWFN_reachable runSteps_append runSteps_le stepIn_next
  stepIn_preCond_of step_le_next stepsWF_append_iff
)
open Symbolic.Swarm.CREF (
  cbadG2_getMessageSentAt_le cbadG2_stampsLt_getMessageSentAt_of_entries
  cbadG2_stampsLt_saltTerms cbadG2_stampsLt_skippedLogged_of_entries
  cbadG2_stampsLt_skippedSeeds g2s_inv_of_reachable g2s_stampsLt_serialize_pq
  g2s_stampsLt_serialize_tr g2s_tel_of_le stampsLt_wire_of_computeMac
)
open Symbolic.Swarm.CREF.TR (StateRel TRKeyShape serializedKey sessionOf)
open Symbolic.Swarm.CREF.TR.FreshSigma (
  ChainStampsLt MemoRel MemoStampsLt PQEvEntry StampsLt StateStampsLt TRSignalMsgStampsLt
  TraceEntriesLt VisStampsLt gConcat0_pp2 gDhPk_pp2 gDh_pp2 gKdf0_pp2 gKemEncap_pp2 gKemPk_pp2
  gKemRej_pp2 gKemSS_pp2 gSign_pp2 gSpqrChainKey_pp2 gSpqrInit_pp2 gSpqrRecvKey_pp2
  gSpqrRecvState_pp2 gSpqrSendKey_pp2 gSpqrSendMsg_pp2 gSpqrSendState_pp2 gSym0_pp2 gTrunc0_pp2
  gVariant0_pp2 gVk_pp2 layoutKeys memoStampsLt_of_mem stampsLt_computeMac stampsLt_consumeMessageKey
  stampsLt_createChain stampsLt_kemEncap_pack stampsLt_of_mem_newRandoms
  stampsLt_of_mem_sessionBaseKeys stampsLt_of_receivedPlaintext stampsLt_parseTrSignalMsg
  stampsLt_spqrRecvKey_pack stampsLt_trMsgKeys stampsLt_zeroKey traceEntriesLt_at?_pqev
  traceEntriesLt_at?_pqst traceEntriesLt_at?_st traceEntriesLt_knows traceEntriesLt_of_reachable
  visStampsLt_of_mem_aliceDraws visStampsLt_of_mem_encDraws visStampsLt_of_terms
)
open Symbolic.Swarm.CREF.TR.RecvDec (TREntry at?_append_non_entry at?_eq_none_of_le)

/-! ## 1. `GammaAgreeLt` & `addr`/`σ` Prefix-Agreement Bridge -/

/-- Ghosts `g` and `g'` agree on `gamma'` for every symbolic term stamped below `ts`. -/
@[expose] def GammaAgreeLt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g g' : Ghost) (ts : Nat) : Prop :=
  ∀ t : DY.Bytes, StampsLt interp S g ts t → gamma' interp S g' t = gamma' interp S g t

theorem gammaAgreeLt_gamma {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) {t : DY.Bytes}
    (ht : StampsLt interp S g ts t) :
    gamma interp S g' t = gamma interp S g t :=
  congrArg ConcretizedTerm.bytes (hga t ht)

private theorem visStampsLt_of_gammaAgreeLt {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) {v : VisEntry}
    (hv : VisStampsLt interp S g ts v) : VisStampsLt interp S g' ts v :=
  ⟨fun t ht => by unfold StampsLt; rw [hga t (hv.1 t ht)]; exact hv.1 t ht,
   fun ek hek => by unfold StampsLt; rw [hga ek (hv.2 ek hek)]; exact hv.2 ek hek⟩

private theorem allFuns_partialProof2_agree (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g g₁ : Ghost) (ts : Nat)
    (haddr : ∀ w, StampsLt interp S g ts w → g₁.addr w = g.addr w)
    (hσ : ∀ i n, i < ts → g₁.σ i n = g.σ i n) (id : Fin 12) :
    DY.Bytes.PartialProof2 (allFuns interp S g id) (allFuns interp S g₁ id)
      (DY.Bytes.rec (concretizeAll interp S g)) (DY.Bytes.rec (concretizeAll interp S g₁))
      (MemoRel ts) := by
  let rec1 := DY.Bytes.rec (concretizeAll interp S g)
  let rec2 := DY.Bytes.rec (concretizeAll interp S g₁)
  match id with
  | ⟨0, _⟩ =>
    dsimp only [allFuns, DY.Libsignal.Composed.SubF.internal]
    intro x _ h; dsimp only [concretizeRandom, MemoRel] at h ⊢
    split
    · rfl
    · next hsz =>
      simp only [hsz, ↓reduceIte] at h
      rw [hσ x.timestamp x.size (h x.pack x.pack (g.σ x.timestamp x.size) x List.mem_cons_self (DY.BytesView.view_pack x))]
  | ⟨1, _⟩ => exact DY.Bytes.PartialProof2.combine fun ⟨0, _⟩ _ _ _ => rfl
  | ⟨2, _⟩ => exact DY.Bytes.PartialProof2.combine fun ⟨0, _⟩ => gConcat0_pp2 ts rec1 rec2
  | ⟨3, _⟩ => exact DY.Bytes.PartialProof2.combine fun
    | ⟨0, _⟩ => gDhPk_pp2 interp ts rec1 rec2
    | ⟨1, _⟩ => gDh_pp2 interp ts rec1 rec2
  | ⟨4, _⟩ => exact DY.Bytes.PartialProof2.combine fun ⟨0, _⟩ => gKdf0_pp2 interp ts rec1 rec2
  | ⟨5, _⟩ => exact DY.Bytes.PartialProof2.combine fun ⟨0, _⟩ => gSym0_pp2 interp ts rec1 rec2
  | ⟨6, _⟩ => exact DY.Bytes.PartialProof2.combine fun ⟨0, _⟩ => gTrunc0_pp2 ts rec1 rec2
  | ⟨7, _⟩ => exact DY.Bytes.PartialProof2.combine fun ⟨0, _⟩ => gVariant0_pp2 ts rec1 rec2
  | ⟨8, _⟩ => exact DY.Bytes.PartialProof2.combine fun
    | ⟨0, _⟩ => gKemPk_pp2 S ts rec1 rec2
    | ⟨1, _⟩ => gKemEncap_pp2 interp ts rec1 rec2
    | ⟨2, _⟩ => gKemSS_pp2 interp S ts rec1 rec2
    | ⟨3, _⟩ => gKemRej_pp2 S ts rec1 rec2
  | ⟨9, _⟩ => exact DY.Bytes.PartialProof2.combine fun
    | ⟨0, _⟩ => gVk_pp2 S ts rec1 rec2
    | ⟨1, _⟩ => gSign_pp2 S ts rec1 rec2
  | ⟨10, _⟩ => exact DY.Bytes.PartialProof2.combine fun
    | ⟨0, _⟩ => gSpqrInit_pp2 S ts rec1 rec2
    | ⟨1, _⟩ => gSpqrSendState_pp2 S ts rec1 rec2
    | ⟨2, _⟩ => gSpqrSendKey_pp2 S ts rec1 rec2
    | ⟨3, _⟩ => gSpqrSendMsg_pp2 S ts rec1 rec2
    | ⟨4, _⟩ => gSpqrRecvState_pp2 S ts rec1 rec2
    | ⟨5, _⟩ => gSpqrRecvKey_pp2 S ts rec1 rec2
    | ⟨6, _⟩ => gSpqrChainKey_pp2 S ts rec1 rec2
  | ⟨11, _⟩ =>
    dsimp only [allFuns]; apply DY.Bytes.PartialProof2.combine; intro ⟨0, _⟩
    exact (fun x ih h => by
      have had : g₁.addr x.pack = g.addr x.pack := haddr x.pack (by
        unfold StampsLt gamma'
        rw [DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interp S g)]; exact h)
      rcases x with ⟨_, rk, _, _, ct, pq, _⟩
      dsimp only [concretizeTrWire, MemoRel] at h had ⊢
      have hrk : rec2 rk = rec1 rk := ih rk (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) (memoStampsLt_of_mem h (by simp))
      have hct : rec2 ct = rec1 ct := ih ct (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) (memoStampsLt_of_mem h (by simp))
      have hpq : rec2 pq = rec1 pq := ih pq (by simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) (memoStampsLt_of_mem h (by simp))
      rw [hrk, hct, hpq, had] :
      DY.Bytes.PartialProof2 (concretizeTrWire g) (concretizeTrWire g₁) rec1 rec2 (MemoRel ts))

theorem gammaAgreeLt_of_stampsLt_addr_sigma (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) {g g₁ : Ghost} {ts : Nat}
    (haddr : ∀ w, StampsLt interp S g ts w → g₁.addr w = g.addr w)
    (hσ : ∀ i n, i < ts → g₁.σ i n = g.σ i n) :
    GammaAgreeLt interp S g g₁ ts := fun b hb => by
  have hpf : DY.Bytes.Proof2 (concretizeAll interp S g) (concretizeAll interp S g₁) (MemoRel ts) :=
    DY.Bytes.PartialProof2.combine (allFuns_partialProof2_agree interp S g g₁ ts haddr hσ)
  exact hpf.prove b hb

theorem gammaAgreeLt_of_addr_sigma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    {g g₁ : Ghost} {ts : Nat} (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i) :
    GammaAgreeLt interp S g g₁ ts :=
  gammaAgreeLt_of_stampsLt_addr_sigma interp S (fun _ _ => congrFun haddr _)
    (fun i n hi => congrFun (hσ i hi) n)

theorem gammaAgreeLt_rev_of_addr_sigma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    {g g₁ : Ghost} {ts : Nat} (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i) :
    GammaAgreeLt interp S g₁ g ts :=
  gammaAgreeLt_of_addr_sigma interp S haddr.symm fun i hi => (hσ i hi).symm

theorem lt_of_stampsLt_randTerm {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts rts n : Nat} (hn : n ≠ 0)
    (hst : StampsLt interp S g ts (randTerm rts n)) : rts < ts := by
  unfold StampsLt gamma' randTerm at hst
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)] at hst
  dsimp only [concretizeRandom, DY.Libsignal.Composed.Refinement.node, MemoStampsLt] at hst
  split at hst
  · exact absurd ‹_› hn
  · exact hst _ _ _ ⟨rts, n⟩ (List.mem_singleton_self _)
      (DY.BytesView.view_pack ({ timestamp := rts, size := n } : DY.Random.Random DY.Bytes))

/-! ## 2. `VisStampsLt` for `stepView`, `invertEntryKg`, & `MatchesEventsAtKeygen` -/

theorem stepView_known {s : Step} {tr : ExecTrace} {wrapped : Bool}
    (hReach : tr.Reachable reachability) {v : VisEntry} (hv : v ∈ stepView s tr wrapped) :
    VisKnown (s.next tr) v :=
  DY.Libsignal.Composed.Refinement.stepView_known hReach hv

theorem visStampsLt_of_stepView {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {s : Step} {tr T : ExecTrace} {wrapped : Bool}
    (hReach : tr.Reachable reachability) (hle : s.next tr ≤ T)
    (hlen : T.length ≤ ts) (htr : TraceEntriesLt interp S g ts T)
    {v : VisEntry} (hv : v ∈ stepView s tr wrapped) :
    VisStampsLt interp S g ts v := by
  have hlen' : (s.next tr).length ≤ ts := Nat.le_trans (DY.Trace.length_le _ _ hle) hlen
  have hvk : VisKnown T v := (stepView_known hReach hv).mono hle
  have hobsT : (v.kind = .send ∨ v.kind = .recv ∨ v.kind = .leak) →
      ∀ t ∈ v.terms, StampsLt interp S g ts t :=
    fun hk t ht => traceEntriesLt_knows htr (hvk hk t ht)
  have hobs : (v.kind = .send ∨ v.kind = .recv ∨ v.kind = .leak) →
      layoutKeys v.layout = [] → VisStampsLt interp S g ts v :=
    fun hk hl => visStampsLt_of_terms hl (hobsT hk)
  have hrng : v ∈ (newRandoms tr (s.next tr)).map (fun p => DY.Libsignal.Composed.Refinement.rngEntry p.1) →
      VisStampsLt interp S g ts v := fun h => by
    obtain ⟨_, hr, rfl⟩ := List.mem_map.mp h
    exact visStampsLt_of_terms rfl fun _ hx => (List.mem_singleton.mp hx) ▸ stampsLt_of_mem_newRandoms hlen' hr
  have hpt : ∀ anc, v ∈ ((receivedPlaintext tr (s.next tr)).map fun pt =>
        ({ kind := .accept, terms := [pt], layout := .single, anchor := anc } : VisEntry)).toList →
      VisStampsLt interp S g ts v := fun _ h => by
    rcases hp : receivedPlaintext tr (s.next tr) with _ | _ <;> rw [hp] at h
    · cases h
    · cases List.mem_singleton.mp h
      exact visStampsLt_of_terms rfl fun _ hx => (List.mem_singleton.mp hx) ▸ stampsLt_of_receivedPlaintext hle htr hp
  rcases mem_stepView_cases hv with hown' | hexp
  · cases s with
    | aliceStart _ _ _ _ _ =>
      rcases List.mem_cons.mp hown' with rfl | hown'
      · exact hobs (.inr (.inl rfl)) rfl
      · exact visStampsLt_of_mem_aliceDraws _ _ (fun _ ht =>
          let ⟨_, hp, e⟩ := List.mem_map.mp ht; e ▸ stampsLt_of_mem_newRandoms hlen' hp) hown'
    | bobStart _ _ _ _ _ _ _ =>
      rcases List.mem_cons.mp hown' with rfl | hown'
      · exact hobs (.inr (.inl rfl)) rfl
      · exact (List.mem_append.mp hown').elim hrng (hpt _)
    | messageEncrypt _ _ _ _ =>
      rcases List.mem_append.mp hown' with hdr | hsend
      · exact visStampsLt_of_mem_encDraws _ (fun _ hp => stampsLt_of_mem_newRandoms hlen' hp) hdr
      · unfold encSendEntry at hsend
        split at hsend <;> [(split at hsend <;> first | (cases List.mem_singleton.mp hsend; exact hobs (.inl rfl) rfl) | cases hsend); cases hsend]
    | messageEncryptAbort _ _ =>
      exact visStampsLt_of_mem_encDraws _ (fun _ hp => stampsLt_of_mem_newRandoms hlen' hp) hown'
    | messageDecrypt _ _ msgIdx _ _ | messageDecryptSkipped _ _ msgIdx _ _ _ =>
      rcases List.mem_append.mp hown' with hown' | hown'
      · rcases List.mem_append.mp hown' with hown' | hown'
        · rcases hm : tr.getMessageSentAt msgIdx with _ | _ <;> rw [hm] at hown'
          · cases hown'
          · cases List.mem_singleton.mp hown'
            refine ⟨hobsT (.inr (.inl rfl)), fun _ hek => ?_⟩
            cases wrapped
            · cases hek
            · exact stampsLt_of_mem_sessionBaseKeys (DY.Trace.le_trans _ _ _ (step_le_next _ tr) hle) htr hek
        · exact hrng hown'
      · exact hpt _ hown'
    | _ => cases hown'
  · rcases List.mem_append.mp hexp with hexp | hexp <;> obtain ⟨_, _, hj⟩ := List.mem_filterMap.mp hexp
    · unfold pqExposureAt at hj; split at hj <;> (try cases hj) <;> exact hobs (.inr (.inr rfl)) rfl
    · unfold trExposureAt at hj; split at hj <;> (try cases hj) <;> exact hobs (.inr (.inr rfl)) rfl

theorem visStampsLt_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {T : ExecTrace}
    (hlen : T.length ≤ ts) (htr : TraceEntriesLt interp S g ts T)
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEventKg} {vis : List VisEntry}
    (hReach : tr.Reachable reachability) (hwf : StepsWF ss tr) (hle_T : runSteps ss tr ≤ T)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    ∀ v ∈ vis, VisStampsLt interp S g ts v := by
  induction hm with
  | nil _ => intro _ hv; exact nomatch hv
  | @run1 _ _ tr pre s ss' _ _ _ _ _ hrm _ ih =>
    intro u hu; rw [stepsWF_append_iff] at hwf
    obtain ⟨hwf_pre, hpre_s, _, hwf_ss'⟩ := hwf
    have hR := runSteps_reachable pre hReach hwf_pre
    have hle_rest : runSteps ss' (s.next (runSteps pre tr)) ≤ T := by
      simpa only [runSteps_append, runSteps] using hle_T
    rcases List.mem_append.mp hu with hu_v | hu_vs
    · rw [hrm.2.2.2.2.2.2.1] at hu_v
      exact visStampsLt_of_stepView hR (DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle_rest) hlen htr hu_v
    · exact ih (.Step s.toInput hpre_s hR) hwf_ss' hle_rest u hu_vs
  | @run0 _ _ _ pre _ _ _ _ _ _ _ ih =>
    intro u hu; rw [stepsWF_append_iff] at hwf
    exact ih (runSteps_reachable pre hReach hwf.1) hwf.2 (by simpa only [runSteps_append] using hle_T) u hu
  | @env _ _ tr pre s ss' ev _ _ _ _ hem _ ih =>
    intro u hu; rw [stepsWF_append_iff] at hwf
    obtain ⟨hwf_pre, hpre_s, _, hwf_ss'⟩ := hwf
    have hR := runSteps_reachable pre hReach hwf_pre
    have hle_rest : runSteps ss' (s.next (runSteps pre tr)) ≤ T := by
      simpa only [runSteps_append, runSteps] using hle_T
    rcases List.mem_append.mp hu with hu_v | hu_vs
    · have hle_s : s.next (runSteps pre tr) ≤ T := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hle_rest
      cases ev with
      | leak _ _ => obtain ⟨_, _, _, hv_eq, _⟩ := hem; rw [hv_eq] at hu_v; exact visStampsLt_of_stepView hR hle_s hlen htr hu_v
      | breakDH | breakKEM => obtain ⟨_, hv_eq⟩ := hem; rw [hv_eq] at hu_v; cases hu_v
      | invertDH _ _ | invertKEM _ _ =>
        obtain ⟨_, _, _, _, hv_eq, _⟩ := hem; rw [hv_eq] at hu_v; unfold invertEntryKg at hu_v
        rcases hls : lastSent (runSteps pre tr) (s.next (runSteps pre tr)) with _ | _ <;> rw [hls] at hu_v
        · cases hu_v
        · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hu_v; subst hu_v
          exact visStampsLt_of_terms rfl fun _ ht =>
            (List.mem_singleton.mp ht) ▸ traceEntriesLt_knows htr
              (DY.Bytes.AttackerKnows_le _ _ _ hle_s (DY.Libsignal.Composed.Refinement.lastSent_known hls))
      | registerCorrupt _ _ => exact False.elim hem
    · exact ih (.Step s.toInput hpre_s hR) hwf_ss' hle_rest u hu_vs
  | clear _ ih => exact ih hReach hwf hle_T

/-! ## 3. Universal `GammaAgreeLt` Congruences -/

private theorem preKeyRecvMatchesKeygen_congr {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {b : HwBytes} {terms : List DY.Bytes} (hv : ∀ t ∈ terms, StampsLt interp S g ts t) :
    PreKeyRecvMatchesKeygen interp ks S g' b terms ↔ PreKeyRecvMatchesKeygen interp ks S g b terms := by
  match terms with
  | [ek, ct, msg] =>
    simp only [PreKeyRecvMatchesKeygen, gammaAgreeLt_gamma hga (hv ek (by simp)),
      gammaAgreeLt_gamma hga (hv ct (by simp)), gammaAgreeLt_gamma hga (hv msg (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

private theorem bytesMatchEntryKeygen_congr_of_visStampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {k : VisEventKind} {b : HwBytes} {v : VisEntry} {initIds : Option BundlePreKeyIdsKg}
    (hv : VisStampsLt interp S g ts v) :
    BytesMatchEntryKeygen interp kemKeyGen ks S g' k b v initIds ↔
      BytesMatchEntryKeygen interp kemKeyGen ks S g k b v initIds := by
  have hv1 := hv.1; have hkeys := hv.2
  unfold BytesMatchEntryKeygen; apply and_congr_right; intro _; dsimp only
  cases hl : v.layout with
  | single => rw [List.map_congr_left fun t ht => gammaAgreeLt_gamma hga (hv1 t ht)]
  | whisper | leakRecord =>
    exact exists_congr fun t => and_congr_right fun ht => by rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | leakPq pq =>
    cases pq <;>
      exact exists_congr fun t => and_congr_right fun ht => by rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | kyberCoin _ =>
    exact and_congr_right fun _ => exists_congr fun t => and_congr_right fun ht => by
      rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
  | bundle =>
    match htm : v.terms with
    | [spk, spkSig, pqpk, pqpkSig] =>
      simp only [PreKeyBundleLayoutMatchesKg, DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg,
        gammaAgreeLt_gamma hga (hv1 spk (by simp [htm])), gammaAgreeLt_gamma hga (hv1 spkSig (by simp [htm])),
        gammaAgreeLt_gamma hga (hv1 pqpk (by simp [htm])), gammaAgreeLt_gamma hga (hv1 pqpkSig (by simp [htm]))]
    | [spk, spkSig, pqpk, pqpkSig, opk] =>
      simp only [PreKeyBundleLayoutMatchesKg, DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg,
        gammaAgreeLt_gamma hga (hv1 spk (by simp [htm])), gammaAgreeLt_gamma hga (hv1 spkSig (by simp [htm])),
        gammaAgreeLt_gamma hga (hv1 pqpk (by simp [htm])), gammaAgreeLt_gamma hga (hv1 pqpkSig (by simp [htm])),
        gammaAgreeLt_gamma hga (hv1 opk (by simp [htm]))]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
  | preKeySend =>
    match htm : v.terms with
    | [ek, ct, msg] =>
      simp only [SendMatchesKeygen, gammaAgreeLt_gamma hga (hv1 ek (by simp [htm])),
        gammaAgreeLt_gamma hga (hv1 ct (by simp [htm])), gammaAgreeLt_gamma hga (hv1 msg (by simp [htm]))]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
  | preKeyRecv =>
    match htm : v.terms with
    | [ek, ct, msg] => exact and_congr_left fun _ => preKeyRecvMatchesKeygen_congr hga (htm ▸ hv1)
    | [ek, ct, msg, opk] =>
      refine and_congr (preKeyRecvMatchesKeygen_congr hga fun t ht =>
        hv1 t (by rw [htm]; simp at ht; rcases ht with rfl | rfl | rfl <;> simp)) ?_
      simp only [gammaAgreeLt_gamma hga (hv1 opk (by simp [htm]))]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl
  | preKeyInner eks =>
    rw [hl] at hkeys
    refine exists_congr fun t => exists_congr fun _ => and_congr_right fun ht =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [gammaAgreeLt_gamma hga (hv1 t (by simp [ht]))]
    exact and_congr_left fun _ => exists_congr fun ek => and_congr_right fun hek => by
      rw [gammaAgreeLt_gamma hga (hkeys ek hek)]
  | fresh _ | unconstrained => rfl

theorem recvRepresentationsOnKg_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : TraceEntriesLt interp S g ts tr) {b : HwBytes} {t : DY.Bytes} :
    t ∈ recvRepresentationsOnKg interp S g' tr b ↔ t ∈ recvRepresentationsOnKg interp S g tr b := by
  refine and_congr_right fun hkn => ?_
  have ht_lt := traceEntriesLt_knows htr hkn
  rw [gammaAgreeLt_gamma hga ht_lt]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun msg => imp_congr_right fun hparse => ?_
  obtain ⟨hw, hm, hrk, hct, hpq⟩ := stampsLt_parseTrSignalMsg ht_lt hparse
  unfold DY.Libsignal.Composed.Refinement.Keygen.FaithfulWireMacAndKg
  rw [gammaAgreeLt_gamma hga hw, gammaAgreeLt_gamma hga hm]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => imp_congr_right fun _ => by
      unfold DY.Libsignal.Composed.Refinement.Keygen.FaithfulDecodedSignalMsgKg
      rw [gammaAgreeLt_gamma hga hct, gammaAgreeLt_gamma hga hrk, gammaAgreeLt_gamma hga hpq]

theorem preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace} (htr : TraceEntriesLt interp S g ts tr)
    {b : HwBytes} {x : PreKeyRepKg} :
    x ∈ preKeyRepresentationsOnKeygen interp ks S g' tr b ↔
      x ∈ preKeyRepresentationsOnKeygen interp ks S g tr b := by
  refine and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun h3 => ?_
  have hek := traceEntriesLt_knows htr h1
  have hct := traceEntriesLt_knows htr h2
  have hmsg := traceEntriesLt_knows htr h3
  have hv_list : ∀ u ∈ [x.ek, x.ct, x.msg], StampsLt interp S g ts u := fun u hu => by
    simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
  refine and_congr (preKeyRecvMatchesKeygen_congr hga hv_list)
    (exists_congr fun _ => and_congr_right fun _ => exists_congr fun msg => and_congr_right fun hparse => ?_)
  obtain ⟨hw, hm, hrk, hct', hpq⟩ := stampsLt_parseTrSignalMsg hmsg hparse
  unfold DY.Libsignal.Composed.Refinement.Keygen.FaithfulSignalMsgFieldsKg
    DY.Libsignal.Composed.Refinement.Keygen.FaithfulWireMacAndKg
    DY.Libsignal.Composed.Refinement.Keygen.FaithfulDecodedSignalMsgKg
  rw [gammaAgreeLt_gamma hga hw, gammaAgreeLt_gamma hga hm,
    gammaAgreeLt_gamma hga hct', gammaAgreeLt_gamma hga hrk, gammaAgreeLt_gamma hga hpq]

theorem stampsLt_bobDoneBaseKeysKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) {ek : DY.Bytes} (hek : ek ∈ bobDoneBaseKeysKg tr) :
    StampsLt interp S g ts ek := by
  obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hek; simp only [DY.Trace.getEventAt_eq_1] at hfm
  rcases hat : (tr.at? j : Option PQEvEntry) with _ | ⟨⟨ev⟩⟩ <;> rw [hat] at hfm
  · cases hfm
  · cases ev <;> simp at hfm; subst hfm; exact traceEntriesLt_at?_pqev htr hat

theorem stampsLt_bobDoneLrBaseKeysKg {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) {ek : DY.Bytes} (hek : ek ∈ bobDoneLrBaseKeysKg tr) :
    StampsLt interp S g ts ek := by
  obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hek; simp only [DY.Trace.getEventAt_eq_1] at hfm
  rcases hat : (tr.at? j : Option PQEvEntry) with _ | ⟨⟨ev⟩⟩ <;> rw [hat] at hfm
  · cases hfm
  · cases ev <;> simp at hfm; rcases hfm with ⟨_, rfl⟩; exact traceEntriesLt_at?_pqev htr hat

private theorem runMatchesKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : TraceEntriesLt interp S g ts tr)
    {s : Step} {ev : RunEvent} {vis : List VisEntry}
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v) :
    RunMatchesKeygen interp kemKeyGen ks S g' tr s ev vis initIds bobBk ↔
      RunMatchesKeygen interp kemKeyGen ks S g tr s ev vis initIds bobBk := by
  unfold RunMatchesKeygen
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun inp => exists_congr fun drs =>
    exists_congr fun outs => and_congr_right fun hveq => ?_
  refine and_congr (bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis inp (by simp [hveq])))
    (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · unfold DrawsMatchKeygen
    refine exists_congr fun pieces => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hfa : ∀ (ps : List HwBytes) (vs : List VisEntry), (∀ v ∈ vs, VisStampsLt interp S g ts v) →
        (List.Forall₂ (fun p v => BytesMatchEntryKeygen interp kemKeyGen ks S g' .rng p v) ps vs ↔
          List.Forall₂ (fun p v => BytesMatchEntryKeygen interp kemKeyGen ks S g .rng p v) ps vs) := by
      intro ps; induction ps with
      | nil => intro vs _; cases vs <;> simp
      | cons _ _ ih =>
        intro vs hvs; cases vs with
        | nil => simp
        | cons v vs =>
          simp only [List.forall₂_cons]
          exact and_congr (bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvs v List.mem_cons_self))
            (ih vs fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    exact hfa pieces drs fun v hv => hvis v (by simp [hveq, hv])
  · unfold OutputsMatchKeygen
    rcases ev.exit with _ | ⟨_ | _, _⟩
    · rfl
    · cases ev.cmd <;> try rfl
      all_goals exact exists_congr fun v => and_congr_right fun h =>
        bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [hveq, h]))
    · rfl
  · unfold ReadsFaithfullyKeygen
    cases inp.layout with
    | whisper =>
      rcases inp.terms with _ | ⟨_, _ | _⟩ <;> try rfl
      cases ev.input <;> [rfl; exact recvRepresentationsOnKg_congr_of_traceEntriesLt hga htr]
    | preKeyInner _ =>
      rcases inp.terms with _ | ⟨_, _ | _⟩ <;> try rfl
      exact forall_congr' fun _ => imp_congr_right fun _ => recvRepresentationsOnKg_congr_of_traceEntriesLt hga htr
    | preKeyRecv =>
      rcases inp.terms with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> try rfl
      exact preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt hga htr
    | _ => rfl
  · unfold PathFaithfulAtKg
    refine forall_congr' fun p => imp_congr_right fun _ => ?_
    cases s <;> dsimp only <;> try rfl
    · refine and_congr_right fun _ => and_congr_left fun _ => ?_
      unfold DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg
      cases p.kyberPreKeyId with
      | none => rfl
      | some _ =>
        dsimp only; split_ifs
        · exact forall_congr' fun _ => imp_congr_right fun hek => by
            rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneLrBaseKeysKg htr hek)]
        · rfl
    all_goals exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun hek =>
      (by rw [gammaAgreeLt_gamma hga (stampsLt_bobDoneBaseKeysKg htr hek)])

private theorem envMatchesKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {tr : ExecTrace} (htr : TraceEntriesLt interp S g ts tr)
    {s : Step} {ev : EnvEvent} {vis : List VisEntry}
    (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v) :
    EnvMatchesKeygen interp kemKeyGen ks S g' tr s ev vis ↔
      EnvMatchesKeygen interp kemKeyGen ks S g tr s ev vis := by
  unfold EnvMatchesKeygen
  cases ev with
  | leak _ _ =>
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => exists_congr fun v => and_congr_right fun h =>
        bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [h]))
  | breakDH | breakKEM | registerCorrupt _ _ => rfl
  | invertDH _ _ | invertKEM _ _ =>
    refine exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hmap : (tr.getMessageSentAt h).map (gamma interp S g') =
        (tr.getMessageSentAt h).map (gamma interp S g) := by
      cases hg_at : tr.getMessageSentAt h with
      | none => rfl
      | some _ =>
        exact congrArg some (gammaAgreeLt_gamma hga (cbadG2_stampsLt_getMessageSentAt_of_entries htr hg_at))
    rw [hmap]
    exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun v =>
      and_congr_right fun hv => bytesMatchEntryKeygen_congr_of_visStampsLt hga (hvis v (by simp [hv]))

theorem matchesEventsAtKeygen_congr_of_stampsLt {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
      {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      TraceEntriesLt interp S g ts (runSteps ss tr) →
      (∀ v ∈ vis, VisStampsLt interp S g ts v) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      MatchesEventsAtKeygen interp kemKeyGen ks S g' initIds bobBk tr ss evs vis
  | _, _, _, _, _, _, _, _, .nil hinv => .nil hinv
  | _, _, tr, _, _, _, htr_end, hvis, .run1 hpre hrm hrest => by
    rename_i pre s ss' _ _ _ _
    have hle : runSteps pre tr ≤ runSteps (pre ++ s :: ss') tr := by
      rw [runSteps_append]; exact DY.Trace.le_trans _ _ _ (step_le_next s _) (runSteps_le ss' _)
    exact .run1 hpre ((runMatchesKeygen_congr_of_stampsLt hga (g2s_tel_of_le hle htr_end) fun x hx =>
        hvis x (List.mem_append_left _ hx)).mpr hrm)
      (matchesEventsAtKeygen_congr_of_stampsLt hga (by simpa only [runSteps_append, runSteps] using htr_end)
        (fun x hx => hvis x (List.mem_append_right _ hx)) hrest)
  | _, _, _, _, _, _, htr_end, hvis, .run0 hpre hrej hrest =>
    .run0 hpre hrej (matchesEventsAtKeygen_congr_of_stampsLt hga (by simpa only [runSteps_append] using htr_end) hvis hrest)
  | _, _, tr, _, _, _, htr_end, hvis, .env hpre hem hrest => by
    rename_i pre s ss' _ _ _ _
    have hle : runSteps pre tr ≤ runSteps (pre ++ s :: ss') tr := by
      rw [runSteps_append]; exact DY.Trace.le_trans _ _ _ (step_le_next s _) (runSteps_le ss' _)
    exact .env hpre ((envMatchesKeygen_congr_of_stampsLt hga (g2s_tel_of_le hle htr_end) fun x hx =>
        hvis x (List.mem_append_left _ hx)).mpr hem)
      (matchesEventsAtKeygen_congr_of_stampsLt hga (by simpa only [runSteps_append, runSteps] using htr_end)
        (fun x hx => hvis x (List.mem_append_right _ hx)) hrest)
  | _, _, _, _, _, _, htr_end, hvis, .clear hrest =>
    .clear (matchesEventsAtKeygen_congr_of_stampsLt hga htr_end hvis hrest)

theorem stateRel_congr_of_gammaAgree {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {st : TRState} {rec : DY.Libsignal.Rust.RecordRec}
    (hst : StateStampsLt interp S g ts st) (hrel : StateRel interp S g st rec) :
    StateRel interp S g' st rec := by
  refine ⟨hrel.1, hrel.2.trans ?_⟩
  unfold sessionOf
  have hrc :
      st.recv.map (fun c => ({
        senderRatchetKey := serializedKey (gamma interp S g c.ratchetKey)
        senderRatchetKeyPrivate := []
        chainKey := some (c.index.toBitVec, gamma interp S g c.chainKey)
        messageKeys := [] } : DY.Libsignal.Rust.ChainRec)) =
      st.recv.map (fun c => ({
        senderRatchetKey := serializedKey (gamma interp S g' c.ratchetKey)
        senderRatchetKeyPrivate := []
        chainKey := some (c.index.toBitVec, gamma interp S g' c.chainKey)
        messageKeys := [] } : DY.Libsignal.Rust.ChainRec)) :=
    List.map_congr_left fun c hc => by
      obtain ⟨hrk, hck⟩ := hst.2.2.2.2.2.2 c hc
      rw [gammaAgreeLt_gamma hga hrk, gammaAgreeLt_gamma hga hck]
  simp only [gammaAgreeLt_gamma hga hst.1, gammaAgreeLt_gamma hga hst.2.1,
    gammaAgreeLt_gamma hga hst.2.2.1, gammaAgreeLt_gamma hga hst.2.2.2.1,
    gammaAgreeLt_gamma hga hst.2.2.2.2.1, gammaAgreeLt_gamma hga hst.2.2.2.2.2.1, hrc]

theorem trKeyShape_congr_of_gammaAgree {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts) {st : TRState}
    (hst : StateStampsLt interp S g ts st) (hks : TRKeyShape interp S g st) :
    TRKeyShape interp S g' st where
  dhs_len := by rw [gammaAgreeLt_gamma hga hst.2.2.2.1]; exact hks.dhs_len
  cks_len := by rw [gammaAgreeLt_gamma hga hst.2.2.2.2.1]; exact hks.cks_len
  myIk_ser := by rw [gammaAgreeLt_gamma hga hst.1]; exact hks.myIk_ser
  peerIk_ser := by rw [gammaAgreeLt_gamma hga hst.2.1]; exact hks.peerIk_ser

/-! ### `ReadCollisionKeygen` & `ExplainsKeygen` Congruence -/

private theorem stampsLt_honestKeysOfKg : ∀ (ss : List Step) (tr : ExecTrace) (u : DY.Bytes),
    u ∈ honestKeysOfKg tr ss → ∃ k, (runSteps ss tr).getMessageSentAt k = some u
  | [], _, _, hu => by simp [honestKeysOfKg] at hu
  | s :: ss, tr, u, hu => by
    rcases List.mem_append.mp hu with hu | hu
    · cases s with
      | messageEncrypt _ _ _ _ =>
        unfold Step.publishedSpqrKey? at hu; dsimp only at hu; split_ifs at hu
        · cases hu
        · exact ⟨DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx tr,
            cbadG2_getMessageSentAt_le (runSteps_le ss _) (Option.mem_toList.mp hu)⟩
      | _ => simp [Step.publishedSpqrKey?] at hu
    · exact stampsLt_honestKeysOfKg ss (s.next tr) u hu

theorem stampsLt_honestSaltsOfKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {ss : List Step}
    (htr : TraceEntriesLt interp S g ts (runTraceN ks ss)) :
    ∀ s ∈ honestSaltsOfKeygen ks ss, StampsLt interp S g ts s := fun s hs => by
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stampsLt_zeroKey interp S g ts
  · obtain ⟨_, hk⟩ := stampsLt_honestKeysOfKg ss (setupTraceN ks) s hs
    exact cbadG2_stampsLt_getMessageSentAt_of_entries htr hk

theorem stateStampsLt_availableStatesKeygen {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {ks : KeygenSetup} {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) {st : TRState} (hst : st ∈ availableStatesKeygen ks tr) :
    StateStampsLt interp S g ts st := by
  obtain ⟨_, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨_, _, he⟩ := List.mem_filterMap.mp hls; simp only [DY.ExecTrace.getLocalStateAt, Option.map_eq_some_iff] at he
  obtain ⟨_, hat, rfl⟩ := he; exact traceEntriesLt_at?_st htr hat

private theorem stampsLt_whisperTrialsKeygen {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) {msg : TRSignalMsg}
    (hmsg : TRSignalMsgStampsLt interp S g ts msg) :
    ∀ ctx ∈ whisperTrialsKeygen interp ks S g tr msg,
      StampsLt interp S g ts ctx.peerIk ∧ StampsLt interp S g ts ctx.myIk ∧
      (∀ u ∈ ctx.extra, StampsLt interp S g ts u) ∧
      (∀ k ∈ ctx.ownSalts, StampsLt interp S g ts k) ∧
      (∀ seed, ctx.seed? = some seed → StampsLt interp S g ts seed) := by
  intro ctx hctx; unfold whisperTrialsKeygen at hctx; split_ifs at hctx
  · obtain ⟨st, hst_mem, hctx_st⟩ := List.mem_flatMap.mp hctx
    have hst := stateStampsLt_availableStatesKeygen htr hst_mem
    have hown : ∀ k ∈ ownKeysKeygen ks tr st msg, StampsLt interp S g ts k := fun _ hk => by
      obtain ⟨_, hs', rfl⟩ := List.mem_map.mp hk
      exact (stampsLt_spqrRecvKey_pack interp S g ts _).mpr
        ⟨(stateStampsLt_availableStatesKeygen htr (List.mem_filter.mp hs').1).2.2.2.2.2.1, hmsg.2.2.2.2⟩
    rcases List.mem_append.mp hctx_st with hchain | hskip
    · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hchain
      have hc_lt : ChainStampsLt interp S g ts c := by
        rcases List.mem_append.mp hc_mem with hc1 | hc2
        · exact hst.2.2.2.2.2.2 c (List.mem_filter.mp hc1).1
        · rcases hfr : DY.Libsignal.TripleRatchet.findRecvChain st.recv msg.ratchetKey with _ | _ <;> simp only [hfr] at hc2
          · rcases hhs : DY.Libsignal.TripleRatchet.recvHalfStep st.toDRState msg.ratchetKey with _ | _ <;> simp only [hhs] at hc2
            · cases hc2
            · cases List.mem_singleton.mp hc2
              unfold DY.Libsignal.TripleRatchet.recvHalfStep at hhs; split at hhs
              · cases hhs
              · cases Option.some.inj hhs
                exact ⟨hmsg.2.2.1, (stampsLt_createChain hst.2.2.1 hmsg.2.2.1 hst.2.2.2.1).2⟩
          · cases hc2
      rcases hcm : DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
      · exact ⟨hst.2.1, hst.1, fun _ hu => (List.mem_singleton.mp hu) ▸ hc_lt.2,
          (fun _ h => by cases h), (fun _ h => by cases h)⟩
      · obtain ⟨hseed, hc'⟩ := stampsLt_consumeMessageKey hc_lt hcm
        refine ⟨hst.2.1, hst.1, fun u hu => ?_, hown, (fun _ hs => by cases Option.some.inj hs; exact hseed)⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with (rfl | rfl) | hsk
        · exact hc_lt.2
        · exact hc'.2
        · exact cbadG2_stampsLt_skippedSeeds hc_lt u hsk
    · obtain ⟨i, hi_mem, hfm⟩ := List.mem_filterMap.mp hskip
      rcases hge : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with _ | ev <;> rw [hge] at hfm
      · cases hfm
      · cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          dsimp only at hfm
          have hsk := (cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n seed rIdx src (List.mem_range.mp hi_mem) hge).1
          split_ifs at hfm <;> cases Option.some.inj hfm
          · exact ⟨hst.2.1, hst.1, (fun _ h => by cases h), hown, (fun _ hs => by cases Option.some.inj hs; exact hsk)⟩
          · exact ⟨hst.2.1, hst.1, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ hs => by cases Option.some.inj hs; exact hsk)⟩
        | _ => cases hfm
  · cases hctx

private theorem whisperTrialsKeygen_eq_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace}
    (htr : TraceEntriesLt interp S g ts tr) {msg : TRSignalMsg}
    (hmsg : TRSignalMsgStampsLt interp S g ts msg) :
    whisperTrialsKeygen interp ks S g' tr msg = whisperTrialsKeygen interp ks S g tr msg := by
  unfold whisperTrialsKeygen; split_ifs
  · refine List.flatMap_congr fun st hst_mem => ?_
    have hst := stateStampsLt_availableStatesKeygen htr hst_mem
    refine congrArg₂ (· ++ ·) (congrArg (List.map _) (congrArg (· ++ _) (List.filter_congr fun c hc => ?_)))
      (List.filterMap_congr fun i hi => ?_)
    · simp only [gammaAgreeLt_gamma hga (hst.2.2.2.2.2.2 c hc).1, gammaAgreeLt_gamma hga hmsg.2.2.1]
    · cases hge : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | none => rfl
      | some ev =>
        cases ev with
        | SkippedKeyStored s pk n seed rIdx src =>
          have hpk := (cbadG2_stampsLt_skippedLogged_of_entries htr i s pk n seed rIdx src (List.mem_range.mp hi) hge).2
          simp only [gammaAgreeLt_gamma hga hpk, gammaAgreeLt_gamma hga hmsg.2.2.1]
        | _ => rfl
  · rfl

private theorem memoCollisionOnKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {known : DY.Bytes → Prop}
    {tr : ExecTrace} {vis : List VisEntry} {newTerms newPts : List DY.Bytes}
    (hreach : tr.Reachable reachability) (hlen : tr.length ≤ ts)
    (htr : TraceEntriesLt interp S g ts tr) (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v)
    (hnew : ∀ t ∈ newTerms, StampsLt interp S g ts t) :
    MemoCollisionOnKeygen interp ks S g' known tr vis newTerms newPts ↔
      MemoCollisionOnKeygen interp ks S g known tr vis newTerms newPts := by
  have hhs := g2s_inv_of_reachable interp S g hreach ts hlen htr
  have horig := Symbolic.Swarm.COMPOSED.CompRatchet.compSessionOriginInv_reachable hreach
  have hpre : ∀ t ∈ prefixTermsKeygen ks tr vis, StampsLt interp S g ts t := fun t ht => by
    unfold prefixTermsKeygen DY.Libsignal.Composed.Refinement.Keygen.principalTermsKeygen
      DY.Libsignal.Composed.Refinement.Keygen.plaintextTermsKg at ht
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map] at ht
    rcases ht with ((⟨v, ⟨hv, _⟩, ht⟩ | ⟨_, hls, rfl⟩) | hsec) | ⟨v, ⟨hv, _⟩, ht⟩
    · exact (hvis v hv).1 t ht
    · obtain ⟨_, _, hfm⟩ := List.mem_filterMap.mp hls
      simp only [DY.ExecTrace.getLocalStateAt, Option.map_eq_some_iff] at hfm
      obtain ⟨e, hat, rfl⟩ := hfm
      obtain ⟨_, _, ⟨doneIdx, _, hev, _⟩, _⟩ := horig.storedOK e.st.participant e.st.state _ hat
      exact g2s_stampsLt_serialize_tr interp S g e.st (traceEntriesLt_at?_st htr hat) (hhs _ doneIdx hev)
    · obtain ⟨_, _, hfm⟩ := List.mem_filterMap.mp hsec
      simp only [DY.ExecTrace.getLocalStateAt, Option.map_eq_some_iff] at hfm
      obtain ⟨_, ⟨e, hat, rfl⟩, rfl⟩ := hfm
      exact g2s_stampsLt_serialize_pq interp S g e.st (traceEntriesLt_at?_pqst htr hat)
    · exact (hvis v hv).1 t ht
  have hm : ∀ L : List DY.Bytes, (∀ t ∈ L, StampsLt interp S g ts t) →
      L.flatMap (fun t => (gamma' interp S g' t).memo) = L.flatMap (fun t => (gamma' interp S g t).memo) :=
    fun _ hL => List.flatMap_congr fun a ha => by rw [hga a (hL a ha)]
  unfold MemoCollisionOnKeygen; simp only [hm _ hnew, hm _ hpre]

theorem recvCollisionOnKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) {tr : ExecTrace} {vis : List VisEntry}
    {salts : List DY.Bytes} {t : DY.Bytes}
    (hreach : tr.Reachable reachability) (hlen : tr.length ≤ ts)
    (htr : TraceEntriesLt interp S g ts tr) (hvis : ∀ v ∈ vis, VisStampsLt interp S g ts v)
    (hsalts : ∀ s ∈ salts, StampsLt interp S g ts s) (ht_lt : StampsLt interp S g ts t) :
    RecvCollisionOnKeygen interp ks S g' tr vis salts t ↔
      RecvCollisionOnKeygen interp ks S g tr vis salts t := by
  unfold RecvCollisionOnKeygen
  cases hp : parseTrSignalMsg t with
  | none =>
    exact memoCollisionOnKeygen_congr_of_gammaAgree hga hreach hlen htr hvis
      fun _ hu => (List.mem_singleton.mp hu) ▸ ht_lt
  | some msg =>
    dsimp only
    have hmsg := stampsLt_parseTrSignalMsg ht_lt hp
    have hwt := stampsLt_whisperTrialsKeygen (ks := ks) htr hmsg
    rw [whisperTrialsKeygen_eq_of_gammaAgree hga htr hmsg]
    refine or_congr (memoCollisionOnKeygen_congr_of_gammaAgree hga hreach hlen htr hvis fun u hu => ?_) ?_
    · rcases List.mem_cons.mp hu with rfl | hu_flat
      · exact ht_lt
      · obtain ⟨ctx, hctx, hu_ctx⟩ := List.mem_flatMap.mp hu_flat
        obtain ⟨hpeer, hmy, hextra, _, hseed⟩ := hwt ctx hctx
        rcases List.mem_append.mp hu_ctx with he | hs
        · exact hextra u he
        · rcases hsd : ctx.seed? with _ | seed <;> rw [hsd] at hs
          · cases hs
          · obtain ⟨salt, hsalt, hu_salt⟩ := List.mem_flatMap.mp hs
            exact cbadG2_stampsLt_saltTerms hpeer hmy hmsg (hseed seed hsd) (hsalts salt hsalt) u hu_salt
    · have hmk_eq : ∀ ctx ∈ whisperTrialsKeygen interp ks S g tr msg,
          ∀ seed, ctx.seed? = some seed → ∀ s ∈ ctx.ownSalts ++ salts,
            let mk := trMsgKeys s seed
            gamma interp S g' mk.cipherKey = gamma interp S g mk.cipherKey ∧
            gamma interp S g' mk.macKey = gamma interp S g mk.macKey ∧
            gamma interp S g' mk.iv = gamma interp S g mk.iv ∧
            gamma interp S g' (DY.Libsignal.TripleRatchet.computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) =
              gamma interp S g (DY.Libsignal.TripleRatchet.computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) := by
        intro ctx hctx seed hseed s hs
        have htr_c := hwt ctx hctx
        have hs_lt : StampsLt interp S g ts s := (List.mem_append.mp hs).elim (htr_c.2.2.2.1 s) (hsalts s)
        obtain ⟨hc, hm, hi⟩ := stampsLt_trMsgKeys hs_lt (htr_c.2.2.2.2 seed hseed)
        exact ⟨gammaAgreeLt_gamma hga hc, gammaAgreeLt_gamma hga hm, gammaAgreeLt_gamma hga hi,
          gammaAgreeLt_gamma hga (stampsLt_computeMac hm htr_c.1 htr_c.2.1 hmsg.1)⟩
      unfold MacTagForgeryOrCollisionKg DY.Libsignal.Composed.Refinement.Keygen.UnknownSeedMacGuessKg
        DY.Libsignal.Composed.Refinement.Keygen.TruncatedMacSeedCollisionKg
      refine or_congr ?_ ?_
      · refine exists_congr fun ctx => and_congr_right fun hctx => exists_congr fun seed =>
          and_congr_right fun hseed => exists_congr fun k => and_congr_right fun hk => ?_
        have hmk := hmk_eq ctx hctx seed hseed k (List.mem_append_left _ hk); dsimp only
        rw [hmk.2.2.2, gammaAgreeLt_gamma hga hmsg.2.1, hmk.1, hmk.2.1, hmk.2.2.1]
        refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun salt => imp_congr_right fun hsalt => ?_
        have hs := hmk_eq ctx hctx seed hseed salt (List.mem_append_right _ hsalt)
        rw [hs.1, hs.2.1, hs.2.2.1]
      · refine exists_congr fun ctx => and_congr_right fun hctx => exists_congr fun seed =>
          and_congr_right fun hseed => exists_congr fun k => and_congr_right fun hk => ?_
        have hmk := hmk_eq ctx hctx seed hseed k (List.mem_append_left _ hk); dsimp only
        rw [hmk.2.2.2, gammaAgreeLt_gamma hga hmsg.2.1]
        refine and_congr_right fun _ => exists_congr fun ctx₀ => and_congr_right fun hctx₀ =>
          exists_congr fun seed₀ => and_congr_right fun hseed₀ => ?_
        rw [gammaAgreeLt_gamma hga ((hwt ctx hctx).2.2.2.2 seed hseed),
            gammaAgreeLt_gamma hga ((hwt ctx₀ hctx₀).2.2.2.2 seed₀ hseed₀)]
        refine and_congr_right fun _ => or_congr
          (exists_congr fun s₀ => and_congr_right fun hs₀ => by rw [(hmk_eq ctx₀ hctx₀ seed₀ hseed₀ s₀ hs₀).2.2.2])
          (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun w =>
            and_congr_right fun hterm => by
              rw [gammaAgreeLt_gamma hga (stampsLt_wire_of_computeMac (hterm ▸ hmsg.2.1)), gammaAgreeLt_gamma hga hmsg.1])

theorem kyberMismatchOnKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat} (hga : GammaAgreeLt interp S g g' ts)
    {p : DY.Libsignal.PQXDH.Refinement.PreKeyFields} {x : PreKeyRepKg}
    (hct_lt : StampsLt interp S g ts x.ct) :
    KyberMismatchOnKeygen interp kemKeyGen ks S g' p x ↔
      KyberMismatchOnKeygen interp kemKeyGen ks S g p x := by
  unfold KyberMismatchOnKeygen
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun eTerm => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hct_eq => ?_
  rw [gammaAgreeLt_gamma hga ((stampsLt_kemEncap_pack interp S g ts ⟨_, eTerm⟩).mp (hct_eq ▸ hct_lt)).2]

theorem readCollisionKeygen_congr_of_gammaAgree {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {ts : Nat}
    (hga : GammaAgreeLt interp S g g' ts) (hga_rev : GammaAgreeLt interp S g' g ts)
    {ss : List Step} {evs : List CliEventKg} (hmw : ModelRunWFN ks ss)
    (hlen : (runTraceN ks ss).length ≤ ts)
    (htr : TraceEntriesLt interp S g ts (runTraceN ks ss))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss evs := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁', hcol'⟩
  have hwf_all := hmw.2.2.1; rw [hss, stepsWF_append_iff] at hwf_all
  have hreach1 := runSteps_reachable ss₁ hmw.2.1 hwf_all.1
  have hle_tr1 : runTraceN ks ss₁ ≤ runTraceN ks ss := by rw [hss]; unfold runTraceN; rw [runSteps_append]; exact runSteps_le _ _
  have hlen1 : (runTraceN ks ss₁).length ≤ ts := Nat.le_trans (DY.Trace.length_le _ _ hle_tr1) hlen
  have htr1 := g2s_tel_of_le hle_tr1 htr
  have htr1' := traceEntriesLt_of_reachable interp S g' ts hreach1 hlen1
  have hvis1' := visStampsLt_of_matchesEventsAtKeygen hlen1 htr1' hmw.2.1 hwf_all.1 (DY.Trace.le_refl _) hm₁'
  have hcol : StepReadsCollisionOnKeygen interp kemKeyGen ks S g (runTraceN ks ss₁) vis₁
      (honestSaltsOfKeygen ks ss₁) ev.input m := by
    cases m with
    | bobStart _ _ _ _ _ _ _ =>
      obtain ⟨p, ek, ct, msg, hpw, hek, hct, hmsg, hkm⟩ := hcol'
      exact ⟨p, ek, ct, msg, hpw, hek, hct, hmsg,
        (kyberMismatchOnKeygen_congr_of_gammaAgree hga (cbadG2_stampsLt_getMessageSentAt_of_entries htr1 hct)).mp hkm⟩
    | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
      obtain ⟨b, t, hrb, hsent, hrc'⟩ := hcol'
      exact ⟨b, t, hrb, hsent,
        (recvCollisionOnKeygen_congr_of_gammaAgree hga hreach1 hlen1 htr1
          (fun v hv => visStampsLt_of_gammaAgreeLt hga_rev (hvis1' v hv))
          (stampsLt_honestSaltsOfKeygen htr1) (cbadG2_stampsLt_getMessageSentAt_of_entries htr1 hsent)).mp hrc'⟩
    | _ => exact False.elim hcol'
  exact hnrc ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit,
    matchesEventsAtKeygen_congr_of_stampsLt hga_rev htr1' hvis1' hm₁', hcol⟩

theorem explainsKeygen_of_agree_stampsLt
    {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs : List CliEventKg} {ts : Nat}
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs)
    (hlen : (runTraceN ks ss).length ≤ ts)
    (haddr : g₁.addr = g.addr) (hσ : ∀ i, i < ts → g₁.σ i = g.σ i) :
    ExplainsKeygen interp kemKeyGen ks kb S g₁ ss vis evs := by
  have htr := traceEntriesLt_of_reachable interp S g ts (modelRunWFN_reachable hE.2.2.2.1) hlen
  have hvis_lt := visStampsLt_of_matchesEventsAtKeygen hlen htr hE.2.2.2.1.2.1 hE.2.2.2.1.2.2.1
    (DY.Trace.le_refl _) hE.2.2.2.2
  refine ⟨hE.1, ⟨fun p hp => ?_, hE.2.1.2⟩, ⟨fun v hv hkind rts n hn hr => ?_,
      fun t => haddr ▸ hE.2.2.1.2.1 t, fun v hv hk => haddr ▸ hE.2.2.1.2.2 v hv hk⟩,
    hE.2.2.2.1, matchesEventsAtKeygen_congr_of_stampsLt (gammaAgreeLt_of_addr_sigma interp S haddr hσ) htr hvis_lt hE.2.2.2.2⟩
  · obtain ⟨j, hj_mem, hj⟩ := List.mem_filterMap.mp hp
    have hj_lt : j < (setupTraceN ks).length := by simpa [DY.Trace.length_eq_1] using List.mem_range'_1.mp hj_mem
    rcases hat : ((setupTraceN ks).at? j : Option DY.Random.ExecEntryT) with _ | _ <;> rw [hat] at hj
    · cases hj
    · cases Option.some.inj hj
      rw [hσ j (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj_lt (DY.Trace.length_le _ _ (runSteps_le ss _))) hlen)]
      exact hE.2.1.1 _ hp
  · rw [hσ rts (lt_of_stampsLt_randTerm hn ((hvis_lt v hv).1 (randTerm rts n) hr))]
    exact hE.2.2.1.1 v hv hkind rts n hn hr

/-! ## 4. Network-Prefix, Invisible-Step Framing, & Unified `snoc_run1` -/

@[dylean_trace_simps]
theorem step_network_next (tr : ExecTrace) (x : DY.Bytes) :
    (Step.network x).next tr = tr.append (⟨x⟩ : DY.Network.ExecEntryT) := by
  unfold Step.next Step.toInput; rw [stepIn_next DY.Network.reachability x tr]
  simp only [DY.Network.reachability, DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]

theorem stepsWF_map_network : ∀ (ext : List DY.Bytes) (tr : ExecTrace),
    (∀ x ∈ ext, x.AttackerKnows tr) → StepsWF (ext.map .network) tr
  | [], _, _ => trivial
  | x :: xs, tr, hkn =>
    ⟨stepIn_preCond_of DY.Network.reachability x tr (hkn x List.mem_cons_self), trivial,
     stepsWF_map_network xs _ fun y hy => by
       rw [step_network_next]
       exact DY.Bytes.AttackerKnows_le y tr _ (DY.Trace.append_le tr _) (hkn y (List.mem_cons_of_mem _ hy))⟩

private theorem attackerKnows_runSteps_map_network_iff :
    ∀ (ext : List DY.Bytes) (tr : ExecTrace), (∀ x ∈ ext, x.AttackerKnows tr) →
      ∀ t : DY.Bytes, t.AttackerKnows (runSteps (ext.map .network) tr) ↔ t.AttackerKnows tr
  | [], _, _, _ => Iff.rfl
  | x :: xs, tr, hkn, t => by
    have hx := hkn x List.mem_cons_self
    have h1 : ∀ u : DY.Bytes, u.AttackerKnows (tr.append (⟨x⟩ : DY.Network.ExecEntryT)) ↔ u.AttackerKnows tr := fun u =>
      ⟨fun hu => DY.Bytes.AttackerKnows.is_least_fixpoint (·.AttackerKnows tr) u _
        (fun w hw => DY.Bytes.AttackerKnows.prove DY.AttackerKnowledge.attackerKnowledge w tr hw)
        (fun w hb => by
          simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, DY.SubAttackerKnowledge.fromPred] at hb
          exact ((Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_net tr x w).mp hb).elim
            (· ▸ hx) (DY.Bytes.AttackerKnows.prove_from_base w tr)) hu,
       DY.Bytes.AttackerKnows_le u tr _ (DY.Trace.append_le tr _)⟩
    simp only [List.map_cons, runSteps, step_network_next]
    exact (attackerKnows_runSteps_map_network_iff xs _ (fun y hy => (h1 y).mpr (hkn y (List.mem_cons_of_mem _ hy))) t).trans (h1 t)

theorem filterMap_range_eq_of_suffix_none {α : Type} {n m : Nat} {f g : Nat → Option α}
    (hle : n ≤ m) (hlo : ∀ i, i < n → f i = g i) (hhi : ∀ i, n ≤ i → i < m → f i = none) :
    (List.range m).filterMap f = (List.range n).filterMap g := by
  rw [show m = n + (m - n) by omega, List.range_add, List.filterMap_append,
    List.filterMap_congr fun i hi => hlo i (List.mem_range.mp hi)]
  have h2 : ((List.range (m - n)).map (n + ·)).filterMap f = [] :=
    List.filterMap_eq_nil_iff.mpr fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact hhi (n + k) (Nat.le_add_right n k) (by have := List.mem_range.mp hk; omega)
  rw [h2, List.append_nil]

theorem at?_non_net_runSteps_map_network {E : Type} [ExecTraceTypes.Has E]
    (hne : ∀ (e : DY.Network.ExecEntryT),
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = none) :
    ∀ (ext : List DY.Bytes) (tr : ExecTrace) (i : Nat),
      ((runSteps (ext.map .network) tr).at? i : Option E) = (tr.at? i : Option E)
  | [], _, _ => rfl
  | x :: xs, tr, i => by
    simp only [List.map_cons, runSteps]; rw [at?_non_net_runSteps_map_network hne xs, step_network_next]
    exact at?_append_non_entry tr (⟨x⟩ : DY.Network.ExecEntryT) (hne ⟨x⟩) i

theorem recvCollisionOnKeygen_append_networks_iff {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {vis : List VisEntry} {salts ext : List DY.Bytes} {t : DY.Bytes}
    (hext : ∀ x ∈ ext, x.AttackerKnows tr) :
    RecvCollisionOnKeygen interp ks S g (runSteps (ext.map .network) tr) vis salts t ↔
      RecvCollisionOnKeygen interp ks S g tr vis salts t := by
  let tr₂ := runSteps (ext.map .network) tr
  have hlen : tr.length ≤ tr₂.length := DY.Trace.length_le _ _ (runSteps_le _ tr)
  have hst_at : ∀ i, (tr₂.at? i : Option TrStE) = (tr.at? i : Option TrStE) :=
    at?_non_net_runSteps_map_network (fun _ => rfl) ext tr
  have hpq_at : ∀ i, (tr₂.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry) =
      (tr.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry) :=
    at?_non_net_runSteps_map_network (fun _ => rfl) ext tr
  have htr_at : ∀ i, (tr₂.at? i : Option TREntry) = (tr.at? i : Option TREntry) :=
    at?_non_net_runSteps_map_network (fun _ => rfl) ext tr
  have hstored : storedStatesN ks tr₂ = storedStatesN ks tr := by
    unfold storedStatesN DY.Libsignal.Composed.Refinement.newIndices
    have hhi : ∀ i, tr.length ≤ i → tr₂.getLocalStateAt TRState i = none := fun i hge => by
      simp only [DY.ExecTrace.getLocalStateAt, hst_at i, at?_eq_none_of_le tr hge]; rfl
    by_cases hbase : (setupTraceN ks).length ≤ tr.length
    · rw [show tr₂.length - (setupTraceN ks).length = (tr.length - (setupTraceN ks).length) + (tr₂.length - tr.length) by omega,
        ← List.range'_append, List.filterMap_append, Nat.one_mul,
        List.filterMap_congr (g := tr.getLocalStateAt TRState) fun i _ => by simp only [DY.ExecTrace.getLocalStateAt, hst_at i],
        List.filterMap_eq_nil_iff.mpr fun i hi => hhi i (by have := List.mem_range'_1.mp hi; omega), List.append_nil]
    · rw [show tr.length - (setupTraceN ks).length = 0 by omega, List.range'_zero, List.filterMap_nil,
        List.filterMap_eq_nil_iff]
      exact fun i hi => hhi i (by have := List.mem_range'_1.mp hi; omega)
  have hsec : storedSecretsKg tr₂ = storedSecretsKg tr :=
    filterMap_range_eq_of_suffix_none hlen (fun i _ => by simp only [DY.ExecTrace.getLocalStateAt, hpq_at i])
      (fun i hge _ => by simp only [DY.ExecTrace.getLocalStateAt, hpq_at i, at?_eq_none_of_le tr hge]; rfl)
  have havail : availableStatesKeygen ks tr₂ = availableStatesKeygen ks tr := by unfold availableStatesKeygen; rw [hstored]
  have hpre : prefixTermsKeygen ks tr₂ vis = prefixTermsKeygen ks tr vis := by
    unfold prefixTermsKeygen DY.Libsignal.Composed.Refinement.Keygen.principalTermsKeygen; rw [hstored, hsec]
  have hkn : (fun u : DY.Bytes => u.AttackerKnows tr₂) = (fun u : DY.Bytes => u.AttackerKnows tr) :=
    funext fun u => propext (attackerKnows_runSteps_map_network_iff ext tr hext u)
  have hwt : ∀ msg, whisperTrialsKeygen interp ks S g tr₂ msg = whisperTrialsKeygen interp ks S g tr msg := fun msg => by
    unfold whisperTrialsKeygen; split
    · rw [havail]; apply List.flatMap_congr; intro st _
      simp only [ownKeysKeygen, havail]; congr 1
      exact filterMap_range_eq_of_suffix_none hlen
        (fun i _ => by simp only [DY.Trace.getEventAt_eq_1, htr_at i])
        (fun i hge _ => by simp only [DY.Trace.getEventAt_eq_1, htr_at i, at?_eq_none_of_le tr hge])
    · rfl
  unfold RecvCollisionOnKeygen
  cases parseTrSignalMsg t with
  | none => unfold MemoCollisionOnKeygen; rw [hpre, hkn]
  | some msg => dsimp only; rw [hwt msg, hkn]; unfold MemoCollisionOnKeygen; rw [hpre]

abbrev nextBundleIdsOfEventKg := Symbolic.Proofs.Keygen.SlotEnv.nextBundleIdsOfEventKg

abbrev finalInitIdsKg := Symbolic.Proofs.Keygen.SlotEnv.finalInitIdsKgFrom

theorem matchesEventsAtKeygen_snoc_run1 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pre : List Step} {s : Step} {ev : RunEvent} {v : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hrm : RunMatchesKeygen interp kemKeyGen ks S g (runSteps pre (runSteps ss tr)) s ev v
      (finalInitIdsKg initIds evs) (evs.foldl (nextBobBaseKeyKg ks) bobBk)) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ (pre ++ [s]))
      (evs ++ [.run ev]) (vis ++ v) :=
  Symbolic.Proofs.Keygen.SlotEnv.matchesEventsAtKeygen_snoc_run1 hpre hm hrm

theorem matchesEventsAtKeygen_append_invisible {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tail : List Step} (htail : ∀ x ∈ tail, x.cls = .invisible)
    {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ tail) evs vis := by
  simpa only [List.append_nil] using matchesEventsAtKeygen_append hm (.nil htail)

private def visibleStepsKg (ss : List Step) : List Step := ss.filter fun s => decide (s.cls ≠ .invisible)

private def activeEvsKg : List CliEventKg → List CliEventKg
  | [] => []
  | .run ev :: rest => match ev.exit with | some (0, _) => .run ev :: activeEvsKg rest | _ => activeEvsKg rest
  | .env ev :: rest => .env ev :: activeEvsKg rest
  | .clear _ :: rest => activeEvsKg rest

private theorem activeEvsKg_append (evs₁ evs₂ : List CliEventKg) :
    activeEvsKg (evs₁ ++ evs₂) = activeEvsKg evs₁ ++ activeEvsKg evs₂ := by
  induction evs₁ with
  | nil => rfl
  | cons e _ ih => cases e with
    | run ev => rcases hex : ev.exit with _ | ⟨_ | _, _⟩ <;> simp [activeEvsKg, hex, ih]
    | env _ | clear _ => simp [activeEvsKg, ih]

private def visOfStepsKg (tr : ExecTrace) : List Step → List CliEventKg → List VisEntry
  | [], _ => []
  | s :: ss, aevs =>
    if s.cls = .invisible then visOfStepsKg (s.next tr) ss aevs
    else match aevs with
      | .run ev :: rest =>
        stepView s tr (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev) ++ visOfStepsKg (s.next tr) ss rest
      | .env ev :: rest =>
        (match ev with
         | .leak _ _ => stepView s tr false
         | .invertDH _ _ => invertEntryKg s tr .leakRecord
         | .invertKEM _ _ => invertEntryKg s tr (.leakPq true)
         | _ => []) ++ visOfStepsKg (s.next tr) ss rest
      | _ => []

private theorem visOfStepsKg_append_inv (tr : ExecTrace) :
    ∀ (pre ss : List Step) (aevs : List CliEventKg), (∀ x ∈ pre, x.cls = .invisible) →
      visOfStepsKg tr (pre ++ ss) aevs = visOfStepsKg (runSteps pre tr) ss aevs
  | [], _, _, _ => rfl
  | x :: pre, ss, aevs, h => by
    simp only [List.cons_append, visOfStepsKg, h x List.mem_cons_self, ↓reduceIte, runSteps]
    exact visOfStepsKg_append_inv (x.next tr) pre ss aevs fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem visibleStepsKg_eq_nil_of_inv {l : List Step} (h : ∀ x ∈ l, x.cls = .invisible) :
    l.filter (fun s => decide (s.cls ≠ .invisible)) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx => by simp [h x hx]

private theorem visibleStepsKg_length_of_matchesEventsAtKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    (visibleStepsKg ss).length = (activeEvsKg evs).length := by
  induction hm with
  | nil hinv => unfold visibleStepsKg; rw [visibleStepsKg_eq_nil_of_inv hinv]; rfl
  | run1 hpre hrm _ ih =>
    obtain ⟨_, hex⟩ := hrm.2.2.2.2.2.1; unfold visibleStepsKg at ih ⊢
    rw [List.filter_append, visibleStepsKg_eq_nil_of_inv hpre, List.nil_append,
      List.filter_cons_of_pos (by simp [hrm.1]), List.length_cons, ih]; simp [activeEvsKg, hex]
  | @run0 _ _ _ _ _ ev _ _ hpre hrej _ ih =>
    unfold visibleStepsKg at ih ⊢
    rw [List.filter_append, visibleStepsKg_eq_nil_of_inv hpre, List.nil_append, ih]
    rcases hex : ev.exit with _ | ⟨_ | _, out⟩ <;>
      [simp [activeEvsKg, hex]; exact False.elim (hrej out hex); simp [activeEvsKg, hex]]
  | env hpre hem _ ih =>
    unfold visibleStepsKg at ih ⊢
    rw [List.filter_append, visibleStepsKg_eq_nil_of_inv hpre, List.nil_append,
      List.filter_cons_of_pos (by simp [(envMatches_cls_and_nc hem).1]), List.length_cons, ih]; rfl
  | clear _ ih => exact ih

private theorem matchesEventsAtKeygen_vis_eq {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    vis = visOfStepsKg tr ss (activeEvsKg evs) := by
  induction hm with
  | @nil _ _ tr₀ ss₀ hinv =>
    have h := visOfStepsKg_append_inv tr₀ ss₀ [] [] hinv; rw [List.append_nil] at h; exact h.symm
  | run1 hpre hrm _ ih =>
    rw [visOfStepsKg_append_inv _ _ _ _ hpre]
    obtain ⟨_, hex⟩ := hrm.2.2.2.2.2.1
    simp only [activeEvsKg, hex, visOfStepsKg, hrm.1, reduceCtorEq, ↓reduceIte, hrm.2.2.2.2.2.2.1, ih]
  | @run0 _ _ _ _ _ ev _ _ hpre hrej _ ih =>
    rw [visOfStepsKg_append_inv _ _ _ _ hpre]
    rcases hex : ev.exit with _ | ⟨_ | _, out⟩ <;>
      [simpa [activeEvsKg, hex] using ih; exact False.elim (hrej out hex); simpa [activeEvsKg, hex] using ih]
  | @env _ _ _ _ _ _ ev _ _ _ hpre hem _ ih =>
    rw [visOfStepsKg_append_inv _ _ _ _ hpre]
    simp only [activeEvsKg, visOfStepsKg, (envMatches_cls_and_nc hem).1, reduceCtorEq, ↓reduceIte, ih]
    cases ev with
    | leak _ _ => rw [hem.2.2.2.1]
    | breakDH | breakKEM => rw [hem.2]
    | invertDH _ _ | invertKEM _ _ => obtain ⟨_, _, _, _, hv, _⟩ := hem; rw [hv]
    | registerCorrupt _ _ => exact False.elim hem
  | clear _ ih => exact ih

/-- Universal collision-preservation snoc lemma for ANY visible step `m` after invisible prefix `pre`. -/
theorem not_readCollisionKeygen_snoc_run1 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss pre : List Step} {evs₁ : List CliEventKg} {vis : List VisEntry}
    {ev : RunEvent} {m : Step}
    (hm_evs : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs₁ vis)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs₁)
    (hpre : ∀ x ∈ pre, x.cls = .invisible) (hm_vis : m.cls ≠ .invisible)
    (hno_step : ¬ StepReadsCollisionOnKeygen interp kemKeyGen ks S g (runTraceN ks (ss ++ pre))
      vis (honestSaltsOfKeygen ks ss) ev.input m) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss ++ pre ++ [m]) (evs₁ ++ [.run ev]) := by
  intro ⟨evs₁', ev', evs₂', ss₁', ss₂', m', vis₁', out', hevs_eq, hss_eq, hcmd', hex', hm₁', hstep⟩
  have hm'_vis : m'.cls ≠ .invisible := by cases m' <;> first | exact False.elim hstep | simp [Step.cls]
  have hvis_ss := visibleStepsKg_length_of_matchesEventsAtKeygen hm_evs
  have hvis_ss₁' := visibleStepsKg_length_of_matchesEventsAtKeygen hm₁'
  cases hrev : evs₂'.reverse with
  | nil =>
    cases List.reverse_eq_nil_iff.mp hrev
    have hsnoc : evs₁ ++ [.run ev] = evs₁' ++ [.run ev'] := by simpa using hevs_eq
    have := List.append_inj_left' hsnoc rfl; subst this
    have : ev' = ev := (CliEventKg.run.inj (List.cons.inj (List.append_inj_right' hsnoc rfl)).1).symm
    subst this
    have hss₂'_vis0 : (visibleStepsKg ss₂').length = 0 := by
      have hl : (visibleStepsKg (ss ++ pre ++ [m])).length = (visibleStepsKg ss).length + 1 := by
        unfold visibleStepsKg
        rw [List.filter_append, List.filter_append, visibleStepsKg_eq_nil_of_inv hpre,
          List.filter_cons_of_pos (by simp [hm_vis]), List.filter_nil]; simp
      have hr : (visibleStepsKg (ss₁' ++ m' :: ss₂')).length =
          (visibleStepsKg ss₁').length + 1 + (visibleStepsKg ss₂').length := by
        unfold visibleStepsKg
        rw [List.filter_append, List.filter_cons_of_pos (by simp [hm'_vis])]; simp; omega
      have := congrArg (fun l => (visibleStepsKg l).length) hss_eq
      rw [hl, hr, hvis_ss₁', hvis_ss] at this; omega
    have hss₂'_nil : ss₂' = [] := by
      rcases hss₂_rev : ss₂'.reverse with _ | ⟨last, rest⟩
      · exact List.reverse_eq_nil_iff.mp hss₂_rev
      · have hs : ss₂' = rest.reverse ++ [last] := by simpa using congrArg List.reverse hss₂_rev
        have h1 : (ss ++ pre) ++ [m] = (ss₁' ++ m' :: rest.reverse) ++ [last] := by
          simpa [hs, List.append_assoc] using hss_eq
        have hlast : last = m := (List.cons.inj (List.append_inj_right' h1 rfl)).1.symm; subst hlast
        have hmem : last ∈ visibleStepsKg ss₂' := List.mem_filter.mpr ⟨by simp [hs], by simp [hm_vis]⟩
        rw [List.eq_nil_of_length_eq_zero hss₂'_vis0] at hmem; cases hmem
    subst hss₂'_nil
    have hss_snoc : (ss ++ pre) ++ [m] = ss₁' ++ [m'] := by simpa [List.append_assoc] using hss_eq
    have := List.append_inj_left' hss_snoc rfl; subst this
    have : m' = m := (List.cons.inj (List.append_inj_right' hss_snoc rfl)).1.symm; subst this
    have hsalts : honestSaltsOfKeygen ks (ss ++ pre) = honestSaltsOfKeygen ks ss := by
      let rec happ : ∀ a b tr, honestKeysOfKg tr (a ++ b) =
          honestKeysOfKg tr a ++ honestKeysOfKg (runSteps a tr) b
        | [], _, _ => rfl
        | _ :: a, b, tr => by simp only [List.cons_append, honestKeysOfKg, runSteps, happ a b, List.append_assoc]
      let rec hinv : ∀ l tr, (∀ x ∈ l, x.cls = .invisible) → honestKeysOfKg tr l = []
        | [], _, _ => rfl
        | s :: l, tr, hl => by
          have hs := hl s List.mem_cons_self
          have hpub : s.publishedSpqrKey? tr = none := by cases s <;> first | rfl | (simp [Step.cls] at hs)
          simp [honestKeysOfKg, hpub, hinv l (s.next tr) fun x hx => hl x (List.mem_cons_of_mem _ hx)]
      unfold honestSaltsOfKeygen; rw [happ, hinv pre _ hpre, List.append_nil]
    rw [(matchesEventsAtKeygen_vis_eq hm₁').trans
      (matchesEventsAtKeygen_vis_eq (matchesEventsAtKeygen_append_invisible hpre hm_evs)).symm, hsalts] at hstep
    exact hno_step hstep
  | cons last rest =>
    have hevs₂'_snoc : evs₂' = rest.reverse ++ [last] := by simpa using congrArg List.reverse hrev
    have hevs₁_split : evs₁ = evs₁' ++ .run ev' :: rest.reverse :=
      List.append_inj_left' (by simpa [hevs₂'_snoc, List.append_assoc] using hevs_eq :
        evs₁ ++ [.run ev] = (evs₁' ++ .run ev' :: rest.reverse) ++ [last]) rfl
    have hvis_lt : (visibleStepsKg ss₁').length + 1 ≤ (visibleStepsKg ss).length := by
      rw [hvis_ss₁', hvis_ss, hevs₁_split, activeEvsKg_append]
      simp only [activeEvsKg, hex', List.length_append, List.length_cons]; omega
    have hlen_lt : ss₁'.length < ss.length := by
      by_contra hge
      have ht := congrArg (List.take ss.length) hss_eq
      rw [List.append_assoc, List.take_left, List.take_append_of_le_length (Nat.le_of_not_lt hge)] at ht
      have : (visibleStepsKg ss).length ≤ (visibleStepsKg ss₁').length := by
        conv_rhs => rw [← List.take_append_drop ss.length ss₁', ← ht]
        unfold visibleStepsKg; rw [List.filter_append, List.length_append]; omega
      omega
    have hss_take : ss.take ss₁'.length = ss₁' := by
      have ht := congrArg (List.take ss₁'.length) hss_eq
      rwa [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hlen_lt), List.take_left] at ht
    have hss_elem : ss[ss₁'.length]'hlen_lt = m' := by
      have he : (ss ++ (pre ++ [m]))[ss₁'.length]'(by simp; omega) =
          (ss₁' ++ m' :: ss₂')[ss₁'.length]'(by simp) := by
        simp [show ss ++ (pre ++ [m]) = ss₁' ++ m' :: ss₂' by simpa [List.append_assoc] using hss_eq]
      rw [List.getElem_append_left hlen_lt, List.getElem_append_right (Nat.le_refl _)] at he; simpa using he
    have hss_split : ss = ss₁' ++ m' :: ss.drop (ss₁'.length + 1) := by
      conv_lhs => rw [← List.take_append_drop ss₁'.length ss, hss_take,
        List.drop_eq_getElem_cons hlen_lt, hss_elem]
    exact hnrc ⟨evs₁', ev', rest.reverse, ss₁', ss.drop (ss₁'.length + 1), m', vis₁', out',
      hevs₁_split, hss_split, hcmd', hex', hm₁', hstep⟩

end Symbolic.Proofs.DyWP.GhostFrame
