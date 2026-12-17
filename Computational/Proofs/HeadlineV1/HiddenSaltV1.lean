/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.HiddenSaltV1Defs -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.CouplingV1 -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.SteerCoupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.CorrSend
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliver
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Sync
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Eager
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Eager
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Honest
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Amb
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.HelpersC
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Honest
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Inject
import LibsignalBinary.UntrustedSpecs.SpqrV1.Init
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
import Computational.Proofs.HeadlineV1.SignedRefineC -- shake: keep
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.StateInv -- shake: keep
import Computational.Proofs.SpqrV1Sync.TopLog
import VCVio.ProgramLogic.Unary.HoareTriple
import Computational.Proofs.CryptoGames.Ratchet.LibsignalWireRoundTrip
import Computational.Proofs.CryptoGames.SM.LibsignalCorrNoInj
import Computational.Specifications.Session.ACD19.Ratchet.LibsignalSim
import Computational.Proofs.CryptoGames.Ratchet.LibsignalSMInstanceProofDefs
import Computational.Proofs.SpqrV1Sync.SendTotal -- shake: keep
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePRNG
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10Aux
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.Fig8ExcessCosts
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import ToMathlib.Control.StateT
import VCVio.CryptoFoundations.SecExp
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.SimSemantics.Append
import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Hidden-salt glue for the V1 headline

**Checked by Lean.** Proves the `DeliverForge` coupling, `KemFailFind` tracking reduction, and
evicted-wire spurious-key invariants behind `HiddenSaltBoundHolds` (`hiddenSaltTerm ≤
hiddenSaltBound`).
-/

public section

set_option autoImplicit true
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoVerification.LibsignalSession.HeadlineV1

open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.SpqrV1Sync.SendTotal (Encaps1Total spqrV1Send_msg_len_lt
  spqrV1SessionB_sendCorrectQ)
open CryptoVerification.E2E (partyIdentityKey paramsIdsWithSpqr)
open CryptoVerification.LibsignalProtoCodec
open CryptoGames CryptoGames.LibsignalSM CryptoGames.LibsignalSM.Inst
open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.SM.Engine CryptoGames.SM.Thm1 CryptoGames.SM.Construction.DeliverForge
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst
open CryptoGames.Ratchet.LibsignalSim CryptoGames.Ratchet.LibsignalSimC
open CryptoGames.LibsignalSM.Proofs
open HMAC HKDF CBC LibsignalAead AEADScheme MACScheme WireAEAD FSAEAD

variable {Pt PQ : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited PQ]

/-! ## `fig8ToDFImpl` and `deliverForgeHook` coupling -/

section KemFailSimCoupling

open CryptoGames.LibsignalSM.Proofs.Refinement
open CryptoGames.LibsignalSM.Proofs.Correctness
open CryptoVerification.LibsignalSession

section CorrSimInvCX

open CryptoGames.LibsignalSM.Proofs.Refinement

private theorem party_eq_or_other (Q R : Party) : Q = R ∨ Q.other = R := by
  cases Q <;> cases R <;> simp

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
private theorem stepKemFailSend_cand_some_of_some (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (r : BitVec 512)
    (p : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 32)
    (hcand : tr.cand = some p) :
    (stepKemFailSend F K tr Q r).cand = some p := by
  rw [stepKemFailSend_cand_eq, hcand]

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
private theorem stepKemFailSend_cand_valid (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (r : BitVec 512)
    (hvalid : KemCandValid K tr) :
    KemCandValid K (stepKemFailSend F K tr Q r) := by
  intro p hp
  rw [stepKemFailSend_cand_eq] at hp
  rcases htc : tr.cand with _ | p₀
  · rw [htc] at hp
    dsimp only at hp
    split at hp
    · rcases hc : tr.c with _ | s | ⟨_, _⟩ <;> rw [hc] at hp <;> try cases hp
      rcases hst : tr.st Q with _ | _ | _ | hr | _ | _ | _ | _ <;> rw [hst] at hp <;> try cases hp
      dsimp only at hp
      split at hp
      · rename_i hfail
        injection hp with hpeq
        exact hpeq ▸ hfail
      · cases hp
    · cases hp
  · rw [htc] at hp
    injection hp with hpeq
    exact hpeq ▸ hvalid p₀ htc

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
private theorem stepKemFailDeliver_cand_valid (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (j : ℕ)
    (hvalid : KemCandValid K tr) :
    KemCandValid K (stepKemFailDeliver F K tr Q j) :=
  fun p hp => hvalid p (stepKemFailDeliver_cand_eq F K tr Q j ▸ hp)

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem kemCandValid_of_cand_eq {F : ShaCompress} {K : MlKem}
    {tr tr' : KemFailTrackState F} (h : tr'.cand = tr.cand) (hv : KemCandValid K tr) :
    KemCandValid K tr' :=
  fun p hp => hv p (h ▸ hp)

omit [SampleableType Pt] in
theorem kemFailSendStep_cand_valid {PQ : Type} [Inhabited PQ]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (gh : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool)
    (tr : KemFailTrackState P.C.F)
    (z : Option (List (BitVec 8)) ×
      (LibsignalToModularSchemeSimState PQ Pt ℓ ×
        (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) ×
        KemFailTrackState P.C.F))
    (hz : z ∈ support ((kemFailSendStep P K ℓ Dh encPt encT decT idOf lam qep Q m₀ chal r).run
      (sC, gh, tr))) :
    (KemCandValid K tr → KemCandValid K z.2.2.2) ∧
    (∀ p, tr.cand = some p → z.2.2.2.cand = some p) := by
  unfold kemFailSendStep at hz
  rw [stateT_run_get_bind_prod3] at hz
  split at hz
  rcases Prod.mk.inj ‹(sC, gh, tr) = _› with ⟨rfl, hgh_tr⟩
  rcases Prod.mk.inj hgh_tr with ⟨rfl, rfl⟩
  split at hz
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨id, fun _ h => h⟩
  · rcases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨id, fun _ h => h⟩
    · simp only [hep] at hz
      split at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨id, fun _ h => h⟩
      · cases r with
        | none =>
          rw [StateT.run_bind, MonadAttach.mem_support_bind] at hz
          rcases hz with ⟨⟨rq, _⟩, _, hz⟩
          rw [StateT.run_bind, StateT.run_pure, pure_bind] at hz
          rcases hmk : mkPub P sC.base Q rq
            (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32
            (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
          · simp only [hmk, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hz
            subst hz
            exact ⟨stepKemFailSend_cand_valid P.C.F K tr Q rq, stepKemFailSend_cand_some_of_some P.C.F K tr Q rq⟩
          · simp only [hmk] at hz
            rw [StateT.run_bind, StateT.run_monadLift, MonadAttach.mem_support_bind] at hz
            rcases hz with ⟨⟨⟨res, _⟩, _⟩, _, hz⟩
            cases res <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hz <;> subst hz <;>
              exact ⟨stepKemFailSend_cand_valid P.C.F K tr Q rq, stepKemFailSend_cand_some_of_some P.C.F K tr Q rq⟩
        | some rq =>
          rw [StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
          rcases hz with ⟨⟨_, _⟩, _, hz⟩
          rcases hmk : mkPub P sC.base Q rq
            (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32
            (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
          · simp only [hmk, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hz
            subst hz
            exact ⟨stepKemFailSend_cand_valid P.C.F K tr Q rq, stepKemFailSend_cand_some_of_some P.C.F K tr Q rq⟩
          · simp only [hmk] at hz
            rw [StateT.run_bind, StateT.run_monadLift, MonadAttach.mem_support_bind] at hz
            rcases hz with ⟨⟨⟨res, _⟩, _⟩, _, hz⟩
            cases res <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
              Set.mem_singleton_iff] at hz <;> subst hz <;>
              exact ⟨stepKemFailSend_cand_valid P.C.F K tr Q rq, stepKemFailSend_cand_some_of_some P.C.F K tr Q rq⟩

omit [SampleableType Pt] in
theorem kemFailSimImpl_cand_valid {PQ : Type} [Inhabited PQ]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (q_sm : (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (gh : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool)
    (tr : KemFailTrackState P.C.F)
    (z : (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))).Range q_sm ×
      (LibsignalToModularSchemeSimState PQ Pt ℓ ×
        (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) ×
        KemFailTrackState P.C.F))
    (hz : z ∈ support ((kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep q_sm).run
      (sC, gh, tr))) :
    (KemCandValid K tr → KemCandValid K z.2.2.2) ∧
    (∀ p, tr.cand = some p → z.2.2.2.cand = some p) := by
  rcases q_sm with n | ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · change z ∈ support ((StateT.lift (OracleSpec.query (spec := unifSpec) n) : KemFailSimM PQ Pt P.C.F ℓ _).run (sC,
      gh, tr)) at hz
    simp only [StateT.run_lift, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact ⟨id, fun _ h => h⟩
  · exact kemFailSendStep_cand_valid P K ℓ Dh encPt encT decT idOf lam qep Q m₀ none r sC gh tr z hz
  · exact kemFailSendStep_cand_valid P K ℓ Dh encPt encT decT idOf lam qep Q m₀ (some m₁) r sC gh tr z hz
  · change z ∈ support ((do
      let ⟨sC, _, _⟩ ← get
      let j? := sC.base.honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
      let res ← runProbeStep P ℓ Dh encPt encT decT idOf lam qep
        (LibsignalSimC.guardC (LibsignalSimC.simRecvC P encT decT qep
          (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
          (lFS P.C P.codec ℓ encT idOf 25000)
          (probeHook (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (qep + 1)) Q w true))
      match res, j? with
      | some (.accepted _ _ _), some j => modify fun ⟨sC', gh', tr⟩ => (sC', gh', stepKemFailDeliver P.C.F K tr Q j)
      | _, _ => pure ()
      return res : KemFailSimM PQ Pt P.C.F ℓ _).run (sC, gh, tr)) at hz
    rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, runProbeStep_run,
      MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨_, hz₀, hz⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz₀
    rcases hz₀ with ⟨⟨⟨res, sC'⟩, gh'⟩, _, rfl⟩
    rcases res with _ | (_ | ⟨t, i, pm⟩)
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨id, fun _ h => h⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨id, fun _ h => h⟩
    · rcases hfind : List.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 ==
        Q.other) sC.base.honest.reverse with _ | j
      · simp only [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨id, fun _ h => h⟩
      · simp only [hfind, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨stepKemFailDeliver_cand_valid P.C.F K tr Q j, fun p hp => by rw [stepKemFailDeliver_cand_eq, hp]⟩
  · change z ∈ support ((runProbeStep P ℓ Dh encPt encT decT idOf lam qep _).run (sC, gh, tr)) at hz
    rw [runProbeStep_run] at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact ⟨id, fun _ h => h⟩
  · change z ∈ support ((runProbeStep P ℓ Dh encPt encT decT idOf lam qep _).run (sC, gh, tr)) at hz
    rw [runProbeStep_run] at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact ⟨id, fun _ h => h⟩

omit [SampleableType Pt] in
theorem simulateQ_kemFailSimImpl_cand_valid {PQ α : Type} [Inhabited PQ]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (oa : OracleComp (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))) α) :
    ∀ (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
      (gh : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool)
      (tr : KemFailTrackState P.C.F)
      (z : α × (LibsignalToModularSchemeSimState PQ Pt ℓ ×
        (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) ×
        KemFailTrackState P.C.F)),
      z ∈ support ((simulateQ (kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep) oa).run (sC, gh, tr)) →
      (KemCandValid K tr → KemCandValid K z.2.2.2) ∧ (∀ p, tr.cand = some p → z.2.2.2.cand = some p) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro sC gh tr z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨id, fun _ h => h⟩
  | query_bind q_sm r ih =>
    intro sC gh tr z hz
    rw [simulateQ_query_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨⟨u, sC₁, gh₁, tr₁⟩, h₁, h₂⟩
    obtain ⟨hv₁, hs₁⟩ := kemFailSimImpl_cand_valid P K ℓ Dh encPt encT decT idOf lam qep q_sm sC gh tr (u, sC₁,
      gh₁, tr₁) h₁
    obtain ⟨hv₂, hs₂⟩ := ih u sC₁ gh₁ tr₁ z h₂
    exact ⟨fun hv => hv₂ (hv₁ hv), fun p hp => hs₂ p (hs₁ p hp)⟩

omit [SampleableType Pt] in
theorem simulateQ_kemFailSimImpl_proj_eq_simulateQ_simImplC {PQ α : Type} [Inhabited PQ]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (oa : OracleComp (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))) α) :
    ∀ (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
      (gh : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool)
      (tr : KemFailTrackState P.C.F),
      ((simulateQ (kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep) oa).run (sC, gh, tr) >>=
        fun z => pure ((z.1, z.2.1), z.2.2.1)) =
      (((simulateQ (LibsignalSimC.simImplC P encT decT qep
          (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (lFS P.C P.codec ℓ encT idOf 25000)
          (probeHook (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (qep + 1)) Dh) oa).run sC).run gh) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _
    rfl
  | query_bind q_sm r ih =>
    intro sC gh tr
    simp only [simulateQ_query_bind, StateT.run_bind, bind_assoc]
    have hstep : (StateT.run (liftM (kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep
      (OracleSpec.query q_sm).input)) (sC, gh, tr) >>= fun z => pure ((z.1, z.2.1), z.2.2.1)) =
        StateT.run (StateT.run (liftM (LibsignalSimC.simImplC P encT decT qep
          (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (lFS P.C P.codec ℓ encT idOf 25000)
          (probeHook (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (qep +
          1)) Dh (OracleSpec.query q_sm).input)) sC) gh :=
      kemFailSimImpl_proj_eq_simImplC P K ℓ Dh encPt encT decT idOf lam qep q_sm sC gh tr
    rw [← hstep, bind_assoc]
    apply probComp_bind_congr
    intro ⟨u, sC₁, gh₁, tr₁⟩
    rw [pure_bind]
    exact ih u sC₁ gh₁ tr₁

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ] in
theorem kemCandValid_initKemFailTrack (F : ShaCompress) (K : MlKem) (k : BitVec 256) :
    KemCandValid K (initKemFailTrack F k) := fun _ h => by cases h

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ] in
theorem honestFail_getD_of_kemCandValid {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackState F) (hv : KemCandValid K tr) (hsome : tr.cand.isSome = true) :
    let p := tr.cand.getD (List.Vector.replicate 64 0, List.Vector.replicate 32 0)
    K.honestExchangeFails p.1 p.2 = true := by
  rcases h : tr.cand with _ | p <;> [simp [h] at hsome; exact hv p h]

omit [SampleableType Pt] in
/-- `hiddenSaltGame` has the same distribution as projecting the probe flag from `kemFailSimImpl`. -/
theorem hiddenSaltGame_eq_kemFailSimImpl_proj {PQ : Type} [Inhabited PQ]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (A : LibsignalSM.LibAdv PQ (BitVec 512) ℓ) :
    hiddenSaltGame P ℓ Dh encPt encT decT idOf lam qep A = (do
      let b ← $ᵗ Bool
      let k ← $ᵗ (BitVec 256 × BitVec 256)
      let pqrKey ← $ᵗ BitVec 256
      let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      let sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
      let gh₀ := (SM.initState fig k b, false)
      let tr₀ := initKemFailTrack P.C.F pqrKey
      let z ← (simulateQ (kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep) A).run (sC₀, gh₀, tr₀)
      return z.2.2.1.2) := by
  unfold hiddenSaltGame LibsignalSimC.simRunCWith
  apply probComp_bind_congr
  intro b
  apply probComp_bind_congr
  intro k
  dsimp only
  rw [StateT.run_bind, bind_assoc, probeHook_lift_liftM_run, bind_assoc]
  apply probComp_bind_congr
  intro pqrKey
  rw [pure_bind]
  dsimp only
  rw [StateT.run'_eq, StateT.run_map, map_eq_bind_pure_comp,
    ← simulateQ_kemFailSimImpl_proj_eq_simulateQ_simImplC P K ℓ Dh encPt encT decT idOf lam qep A
      (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey))
      (SM.initState (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) k b, false)
      (initKemFailTrack P.C.F pqrKey)]
  simp only [Function.comp_apply, bind_assoc, pure_bind]

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem evalDist_pure_bool_mono {b₁ b₂ : Bool} (h : b₁ = true → b₂ = true) :
    𝒟[(pure b₁ : ProbComp Bool)] {true} ≤ 𝒟[(pure b₂ : ProbComp Bool)] {true} := by
  cases hb₁ : b₁ <;> [simp; rw [h hb₁]]

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem evalDist_pure_bool_le_add {b₁ b₂ b₃ : Bool}
    (h : b₁ = true → b₂ = true ∨ b₃ = true) :
    𝒟[(pure b₁ : ProbComp Bool)] {true} ≤ 𝒟[(pure b₂ : ProbComp Bool)] {true} +
      𝒟[(pure b₃ : ProbComp Bool)] {true} := by
  cases hb₁ : b₁ <;> [simp; (rcases h hb₁ with rfl | rfl <;> [exact le_self_add; exact le_add_self])]

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem evalDist_bind_mono_bool_of_support {α : Type} (p : ProbComp α)
    (f g : α → ProbComp Bool) (h : ∀ a ∈ support p, 𝒟[f a] {true} ≤ 𝒟[g a] {true}) :
    𝒟[p >>= f] {true} ≤ 𝒟[p >>= g] {true} := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind]
    exact h a (by simp)
  | query_bind t k ih =>
    simp only [bind_assoc]
    rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    exact MeasureTheory.lintegral_mono fun u => ih u fun a ha => h a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)

omit [SampleableType Pt] in
/-- Bounds the probability that `kemFailSimImpl` records a candidate by `K.kemFailFindAdvantage`. -/
theorem evalDist_kemFailSimImpl_cand_isSome_le_kemFailFindAdvantage
    {PQ : Type} [Inhabited PQ]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (A : LibsignalSM.LibAdv PQ (BitVec 512) ℓ) :
    𝒟[do
      let b ← $ᵗ Bool
      let k ← $ᵗ (BitVec 256 × BitVec 256)
      let pqrKey ← $ᵗ BitVec 256
      let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      let sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
      let gh₀ := (SM.initState fig k b, false)
      let tr₀ := initKemFailTrack P.C.F pqrKey
      let z ← (simulateQ (kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep) A).run (sC₀, gh₀, tr₀)
      return z.2.2.2.cand.isSome] {true} ≤
    K.kemFailFindAdvantage (redKemFailHiddenSalt P K ℓ Dh encPt encT decT idOf lam qep A) := by
  unfold MlKem.kemFailFindAdvantage MlKem.kemFailFindGame redKemFailHiddenSalt
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_mono_bool_of_support _ _ _ fun b _ => evalDist_bind_mono_bool_of_support _ _ _ fun k _ =>
    evalDist_bind_mono_bool_of_support _ _ _ fun pqrKey _ => evalDist_bind_mono_bool_of_support _ _ _ fun z hz =>
      evalDist_pure_bool_mono fun hsome =>
        honestFail_getD_of_kemCandValid K z.2.2.2
          ((simulateQ_kemFailSimImpl_cand_valid P K ℓ Dh encPt encT decT idOf lam qep A _ _ _ z hz).1
          (kemCandValid_initKemFailTrack P.C.F K pqrKey)) hsome

omit [SampleableType Pt] in
/-- Splits `hiddenSaltTerm` into the candidate-free probe probability plus `K.kemFailFindAdvantage`. -/
theorem hiddenSaltTerm_le_cand_none_add_kemFailFindAdvantage
    {PQ : Type} [Inhabited PQ]
    (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (A : LibsignalSM.LibAdv PQ (BitVec 512) ℓ) :
    hiddenSaltTerm P ℓ Dh encPt encT decT idOf lam qep A ≤
      𝒟[do
        let b ← $ᵗ Bool
        let k ← $ᵗ (BitVec 256 × BitVec 256)
        let pqrKey ← $ᵗ BitVec 256
        let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
        let sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init
          .b2a pqrKey)
        let gh₀ := (SM.initState fig k b, false)
        let tr₀ := initKemFailTrack P.C.F pqrKey
        let z ← (simulateQ (kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep) A).run (sC₀, gh₀, tr₀)
        return (z.2.2.1.2 && !z.2.2.2.cand.isSome)] {true} +
      K.kemFailFindAdvantage (redKemFailHiddenSalt P K ℓ Dh encPt encT decT idOf lam qep A) := by
  unfold hiddenSaltTerm
  rw [hiddenSaltGame_eq_kemFailSimImpl_proj P K ℓ Dh encPt encT decT idOf lam qep A]
  refine (evalDist_bind_le_add_bool_of_support _ _ _ _ fun b _ =>
    evalDist_bind_le_add_bool_of_support _ _ _ _ fun k _ =>
    evalDist_bind_le_add_bool_of_support _ _ _ _ fun pqrKey _ =>
    evalDist_bind_le_add_bool_of_support _ _ _ _ fun z _ =>
    evalDist_pure_bool_le_add
      fun hfl => by cases z.2.2.2.cand.isSome <;> [exact Or.inl (by simp [hfl]); exact Or.inr rfl]).trans
    (add_le_add le_rfl
      (evalDist_kemFailSimImpl_cand_isSome_le_kemFailFindAdvantage P K ℓ Dh encPt encT decT idOf lam qep A))

omit [DecidableEq Pt] [SampleableType Pt] in
theorem simInvC_toLazy {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    {P : Params PQ PQC} {Inv : PQ → Prop} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {qep q r : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (h : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp) :
    SimInvCLazy P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp :=
  { h with
    hspur := fun Q => let ⟨rk, T, h1, h2, _⟩ := h.hspur Q; ⟨rk, T, h1, h2⟩
    hhon := fun wc hwc => let ⟨h1, _, h3, h4⟩ := h.hhon wc hwc
      ⟨h1, by cases hS : Party.senderOf wc.2.1.1 <;> [exact Nat.le_trans (hS ▸ h4) (Nat.le_max_left _ _); exact Nat.le_trans (hS ▸ h4) (Nat.le_max_right _ _)], h3, h4⟩
    hcoll := fun t₁ t₂ h₁ h₂ hdh =>
      have hle : ∀ R, s.mir.epoch R ≤ maxActiveEp s.mir R := fun R => by
        dsimp [maxActiveEp]
        split <;> omega
      h.hcoll t₁ t₂ (Nat.le_trans h₁ (max_le_max (hle .A) (hle .B))) (Nat.le_trans h₂ (max_le_max (hle .A)
        (hle .B))) hdh }

omit [DecidableEq Pt] [SampleableType Pt] in
theorem simInvCX_toLazy {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    {P : Params PQ PQC} {Inv : ℕ → PQ → Prop} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {lam : Pt} {qep q r : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {sC : LibsignalToModularSchemeSimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (h : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp) :
    SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp :=
  ⟨simInvC_toLazy h.hsim, h.huniq, h.hkept, h.hidx, h.hsync⟩

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem exists_validEvictAccWitness {P : Params (List (BitVec 8)) (BitVec 512)} {K : MlKem}
    {InvPQ : ℕ → List (BitVec 8) → Prop}
    (hInv_top : ∀ n pq, InvPQ n pq → CryptoVerification.SpqrV1Sync.SendTotal.TopState P.C.F K pq)
    {ℓ qep q r : ℕ} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey}
    {x₀ : BitVec 256} {s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8))}
    {s : SimState (List (BitVec 8)) Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hhist : Proofs.Refinement.SpqrHistoryInv P K s)
    (hsim : SimInvCLazy P (InvB InvPQ q r) ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) : ∃ w_acc, ValidEvictAccWitness P K s Q w_acc := by
  by_cases hact : 1 ≤ Proofs.Refinement.evictAccEpoch s.mir Q
  · obtain ⟨w_acc_wire, c_acc, h_acc, body_acc, pq_acc, pq_acc', salt_acc, w_acc, h1, h2, h3, h4, h5, h6, h7⟩ :=
      hhist.hchain_acc Q _ (mem_chains_evictAccEpoch_of_simInvCLazy hsim Q hact) hact
    exact ⟨w_acc, fun _ => ⟨w_acc_wire, c_acc, h_acc, body_acc, pq_acc, pq_acc', salt_acc, h1, h2, h3, h4, h5, h6, h7⟩⟩
  · obtain ⟨n, _, hI⟩ := hsim.hpqInv Q
    obtain ⟨w_top, _⟩ := hInv_top n _ hI
    exact ⟨w_top, fun hge => absurd hge hact⟩

omit [DecidableEq Pt] [SampleableType Pt] in
theorem EvictedSpurHistSimInv.toLazy
    {P : Params (List (BitVec 8)) (BitVec 512)} {K : MlKem}
    {InvPQ : ℕ → List (BitVec 8) → Prop}
    (hInv_top : ∀ n pq, InvPQ n pq → CryptoVerification.SpqrV1Sync.SendTotal.TopState P.C.F K pq)
    {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {qep q r w_rem : ℕ}
    {sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ}
    {g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    (h : EvictedSpurHistSimInv P K InvPQ ℓ Dh encPt encT idOf lam qep q r w_rem sC g) :
    EvictedSpurHistSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r w_rem sC g := by
  rcases h.2 with ⟨x₀, s_R, ec, winBefore, epExp, hsimCX, hno_spur⟩
  have hlazy := simInvCX_toLazy hsimCX
  refine ⟨h.1, x₀, s_R, ec, winBefore, epExp, hlazy, fun Q => ?_⟩
  rcases hlazy.hsim.hspur Q with ⟨rk, T, ht, hf⟩
  obtain ⟨w_acc, hw⟩ := exists_validEvictAccWitness hInv_top h.1.hhist hlazy.hsim Q
  exact ⟨w_acc, rk, T, hw, ⟨fun h => ⟨(ht h).1, (ht h).2.1, (ht h).2.2.1⟩, hf⟩, hno_spur Q w_acc rk T⟩

/-- Forbidden DH point list for a fresh epoch-coin draw up to epoch frontier `M`. -/
@[expose] def sendCoinCollPts (Dh : DHFun (BitVec 256) Pt) (epExp : ℕ → BitVec 256) (M : ℕ) : List Pt :=
  Dh.dh 0 Dh.base :: (List.range (M + 1)).map (fun t => Dh.dh (epExp t) Dh.base)

/-- Tests whether `Dh.dh rc Dh.base` collides with `sendCoinCollPts`. -/
@[expose] def sendCoinCollBad (Dh : DHFun (BitVec 256) Pt) (epExp : ℕ → BitVec 256) (M : ℕ)
    (rc : BitVec 256) : Bool :=
  decide (Dh.dh rc Dh.base ∈ sendCoinCollPts Dh epExp M)

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem sendCoinCollPts_length (Dh : DHFun (BitVec 256) Pt) (epExp : ℕ → BitVec 256) (M : ℕ) :
    (sendCoinCollPts Dh epExp M).length = M + 2 := by simp [sendCoinCollPts]

omit [Zero Pt] [SampleableType Pt] in
theorem sendCoinCollBad_eq_false_imp (Dh : DHFun (BitVec 256) Pt) (epExp : ℕ → BitVec 256) (M : ℕ)
    {rc : BitVec 256} (h : sendCoinCollBad Dh epExp M rc = false) :
    rc ≠ 0 ∧ ∀ t ≤ M, Dh.dh rc Dh.base ≠ Dh.dh (epExp t) Dh.base := by
  have hnot := of_decide_eq_false h
  exact ⟨fun h0 => hnot (h0 ▸ List.mem_cons_self),
    fun t ht hdh => hnot (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), hdh.symm⟩))⟩

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem honestEntryInvC_congr_epExp {PQ PQC : Type}
    {P : Params PQ PQC} {Inv : PQ → Prop} {Dh : DHFun (BitVec 256) Pt}
    {encT : Pt → PublicKey} {epExp₁ epExp₂ : ℕ → BitVec 256} {wc : List (BitVec 8) × Fig8C Pt}
    (h : HonestEntryInvC P Inv Dh encT epExp₁ wc) (heq : epExp₂ wc.2.1.1 = epExp₁ wc.2.1.1) :
    HonestEntryInvC P Inv Dh encT epExp₂ wc := by
      unfold HonestEntryInvC at h ⊢
      dsimp only at h ⊢
      rwa [heq]

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem snapSync_congr_epExp {PQ : Type}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encT : Pt → PublicKey}
    {K rk epExp₁ epExp₂ : ℕ → BitVec 256} {tFront : ℕ} {snap : Party × ℕ × GhostState PQ}
    (h : SnapSync C Dh encT K rk epExp₁ tFront snap) (heq : ∀ t ≤ tFront, epExp₂ t = epExp₁ t) :
    SnapSync C Dh encT K rk epExp₂ tFront snap := by
  rcases h with ⟨h1, h2, h3, ⟨j, hj, h4⟩, h5, h6⟩
  exact ⟨h1, h2, h3, ⟨j, hj, by rwa [heq snap.2.1 h2]⟩,
    fun rc_ch hrc =>
      let ⟨ep, hep, hsrk, hck, hmk⟩ := h5 rc_ch hrc; ⟨ep, hep, by rwa [heq ep (Nat.le_trans hep h2)], hck, hmk⟩,
    fun hge2 => let ⟨rc_last, hlast, hsrk⟩ := h6 hge2; ⟨rc_last, hlast, by rwa [heq (snap.2.1 - 1) (by omega)]⟩⟩

omit [DecidableEq Pt] [SampleableType Pt] in
theorem epochSync_congr_epExp {PQ PQC : Type} {ℓ : ℕ}
    {P : Params PQ PQC} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {honest : List (List (BitVec 8) × Fig8C Pt)}
    {sent : List (Fig8C Pt × FSAEAD.RatchetSenderState (BitVec 256))}
    {snaps : List (Party × ℕ × GhostState PQ)}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {epExp₁ epExp₂ : ℕ → BitVec 256}
    (h : EpochSync P Dh encPt encT idOf honest sent snaps s_fig8 epExp₁)
    (heq : ∀ t ≤ max (s_fig8.st .A).tcur (s_fig8.st .B).tcur, epExp₂ t = epExp₁ t) :
    EpochSync P Dh encPt encT idOf honest sent snaps s_fig8 epExp₂ := fun hwin => by
  rcases h hwin with ⟨K, rk, hsync⟩
  exact ⟨K, rk, { hsync with
    hγ_exp := fun R hR => by
      rw [heq (s_fig8.st R).tcur (by cases R <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _])]
      exact hsync.hγ_exp R hR
    hStep := fun e he => by
      rw [heq e (by omega), heq (e + 1) (by omega)]
      exact hsync.hStep e he
    hsnaps := fun snap hsnap => snapSync_congr_epExp (hsync.hsnaps snap hsnap) heq }⟩

omit [DecidableEq Pt] [SampleableType Pt] in
theorem inWin_true_epoch_other_eq {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    {P : Params PQ PQC} {Inv : PQ → Prop} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {qep q r : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : SimInvCLazy P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    {Q : Party} (hinw : inReceiveOnlyEpoch s.mir Q = true) (hnoBob : SM.noBobSendInEpoch0 s.mir Q = true) :
    s.mir.epoch Q.other = s.mir.epoch Q ∧ inReceiveOnlyEpoch s.mir Q.other = false ∧
    max (s.mir.epoch .A) (s.mir.epoch .B) = s.mir.epoch Q := by
  have hle1 := (hinv.hep_adj Q).1 hinw
  have hle2 : s.mir.epoch Q.other ≤ s.mir.epoch Q + 1 := by
    simpa [Party.other_other] using (hinv.hep_adj Q.other).2
  rcases c7_sendsIn_succ_of_inWin_true s.mir Q hinw with ⟨_, hsends_succ⟩
  have hne_succ : s.mir.epoch Q.other ≠ s.mir.epoch Q + 1 := fun heq => by
    have hle_back :=
      (hinv.hep_adj Q.other).1 (by simp [inReceiveOnlyEpoch, heq, c7_sendsIn_other_false_of_sendsIn hsends_succ])
    rw [Party.other_other] at hle_back
    omega
  have hep_eq : s.mir.epoch Q.other = s.mir.epoch Q := by omega
  refine ⟨hep_eq, ?_, by cases Q <;> simp [Party.other] at hep_eq <;> omega⟩
  unfold inReceiveOnlyEpoch at hinw ⊢
  rw [hep_eq]
  revert hinw hnoBob
  cases Q <;> simp [Party.other, Party.sendsIn, SM.noBobSendInEpoch0]
  omega

omit [DecidableEq Pt] [SampleableType Pt] in
theorem simInvCXLazy_recoin_inWin {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    {P : Params PQ PQC} {Inv : ℕ → PQ → Prop} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {lam : Pt} {qep q r : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {sC : LibsignalToModularSchemeSimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {Q : Party} (hinw : inReceiveOnlyEpoch sC.base.mir Q = true) (hnoBob : SM.noBobSendInEpoch0 sC.base.mir Q = true)
    {rc : BitVec 256} (_hrc0 : rc ≠ 0)
    (hrc_coll : ∀ t ≤ max (sC.base.mir.epoch .A) (sC.base.mir.epoch .B), Dh.dh rc Dh.base ≠ Dh.dh (epExp t) Dh.base) :
    let epExp' := Function.update epExp (sC.base.mir.epoch Q + 1) rc
    let ec_rc := Function.update ec Q rc
    let ghost_rc := expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) sC.base Q (s_fig8.st Q) rc
    let s_R_rc := { s_R with st := Function.update s_R.st Q ghost_rc }
    SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R_rc sC s_fig8 ec_rc winBefore epExp' ∧
    (∀ R rk_base T_base, ValidSpurBase P ℓ Dh encPt sC.base s_fig8 epExp R rk_base T_base →
      ValidSpurBase P ℓ Dh encPt sC.base s_fig8 epExp' R rk_base T_base) ∧
    (∀ t₁ t₂, t₁ ≤ sC.base.mir.epoch Q + 1 → t₂ ≤ sC.base.mir.epoch Q + 1 →
      Dh.dh (epExp' t₁) Dh.base = Dh.dh (epExp' t₂) Dh.base → t₁ = t₂) := by
  intro epExp' ec_rc ghost_rc s_R_rc
  have hsim := hinv.hsim
  obtain ⟨hep_other, hinw_other, hmax_eq⟩ := inWin_true_epoch_other_eq hsim hinw hnoBob
  have hepExp'_eq : ∀ t ≤ sC.base.mir.epoch Q, epExp' t = epExp t := fun t ht =>
    Function.update_of_ne (a := t) (a' := sC.base.mir.epoch Q + 1) (by omega) rc epExp
  have hepExp'_succ : epExp' (sC.base.mir.epoch Q + 1) = rc := Function.update_self (sC.base.mir.epoch Q + 1) rc epExp
  have hR_le : ∀ R, sC.base.mir.epoch R ≤ sC.base.mir.epoch Q := fun R => by
    rcases party_eq_or_other Q R with rfl | rfl <;> omega
  have hcoll' : ∀ t₁ t₂, t₁ ≤ sC.base.mir.epoch Q + 1 → t₂ ≤ sC.base.mir.epoch Q + 1 →
      Dh.dh (epExp' t₁) Dh.base = Dh.dh (epExp' t₂) Dh.base → t₁ = t₂ := fun t₁ t₂ ht₁ ht₂ hdh => by
    by_cases h1 : t₁ = sC.base.mir.epoch Q + 1 <;> by_cases h2 : t₂ = sC.base.mir.epoch Q + 1
    · omega
    · rw [h1, hepExp'_succ, hepExp'_eq t₂ (by omega)] at hdh
      exact False.elim (hrc_coll t₂ (by omega) hdh)
    · rw [h2, hepExp'_succ, hepExp'_eq t₁ (by omega)] at hdh
      exact False.elim (hrc_coll t₁ (by omega) hdh.symm)
    · rw [hepExp'_eq t₁ (by omega), hepExp'_eq t₂ (by omega)] at hdh
      exact hsim.hcoll t₁ t₂ (by omega) (by omega) hdh
  have hbase_trans : ∀ R rk_base T_base, ValidSpurBase P ℓ Dh encPt sC.base s_fig8 epExp R rk_base T_base →
      ValidSpurBase P ℓ Dh encPt sC.base s_fig8 epExp' R rk_base T_base := fun R _ _ hb =>
    ⟨hb.1, by rw [hepExp'_eq (sC.base.mir.epoch R) (hR_le R)]; exact hb.2⟩
  refine ⟨⟨{ hsim with
    hmeta := { hsim.hmeta with hb := hsim.hmeta.hb }
    hec := fun R hR => by
      dsimp [ec_rc]
      rcases party_eq_or_other Q R with rfl | rfl
      · rw [hinw] at hR
        cases hR
      · rw [Function.update_of_ne (Party.other_ne Q)]
        exact hsim.hec Q.other hR
    hst_R := fun R => by
      dsimp [s_R_rc, ghost_rc, ec_rc]
      by_cases hRQ : R = Q
      · subst hRQ
        simp [Function.update_self]
      · simp [Function.update_of_ne hRQ, hsim.hst_R R]
    hepExp0 := by
      rw [hepExp'_eq 0 (Nat.zero_le _)]
      exact hsim.hepExp0
    hspur := fun R => by
      rcases hsim.hspur R with ⟨rk, T, ht, hf⟩
      have hb := hbase_trans R rk T ⟨fun h => ⟨(ht h).1, (ht h).2.1, (ht h).2.2.1⟩, hf⟩
      refine ⟨rk, T, fun hR => ?_, hb.2⟩
      rcases party_eq_or_other Q R with rfl | rfl
      · exact ⟨(hb.1 hR).1, (hb.1 hR).2.1, (hb.1 hR).2.2, by dsimp [ec_rc]; rw [hepExp'_succ, Function.update_self]⟩
      · rw [hinw_other] at hR
        cases hR
    hchains_sync := fun R g_ch hg => by
      rcases hsim.hchains_sync R g_ch hg with ⟨hgep, hgsend, hgkey, v, hvR, hsync⟩
      rw [hepExp'_eq g_ch.epoch (Nat.le_trans hgep (hR_le R))]
      exact ⟨hgep, hgsend, hgkey, v, hvR, hsync⟩
    hhon := fun wc hwc => let ⟨h1, h2, h3, h4⟩ := hsim.hhon wc hwc
      ⟨honestEntryInvC_congr_epExp h1 (hepExp'_eq wc.2.1.1 (by omega)), h2, h3, h4⟩
    hcoll := fun t₁ t₂ ht₁ ht₂ hdh => hcoll' t₁ t₂ (by omega) (by omega) hdh },
    hinv.huniq, hinv.hkept, hinv.hidx,
    epochSync_congr_epExp hinv.hsync fun t ht =>
      hepExp'_eq t (by rw [hsim.htcur .A, hsim.htcur .B, hmax_eq] at ht; exact ht)⟩,
    hbase_trans, hcoll'⟩

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem evictedSpurCandList_congr_epExp {PQC : Type}
    (P : Params (List (BitVec 8)) PQC) {epExp₁ epExp₂ : ℕ → BitVec 256}
    (w_acc : CryptoVerification.SpqrV1Sync.SendTotal.TopWitness P.C.F)
    (honest : List (List (BitVec 8) × Fig8C Pt))
    (heq : ∀ wc ∈ honest, epExp₂ wc.2.1.1 = epExp₁ wc.2.1.1) :
    Proofs.Refinement.evictedSpurCandList P epExp₂ w_acc honest =
      Proofs.Refinement.evictedSpurCandList P epExp₁ w_acc honest :=
  List.filterMap_congr fun wc hwc => by rw [heq wc hwc]

set_option maxHeartbeats 800000 in
private theorem c7_simSendStep_preserves_simInvCLazy_at_ec
    (P : Params (List (BitVec 8)) (BitVec 512)) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (_decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (lam : Pt) (qep q r : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32) (hr : 0 < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (bad : Bool)
    (s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (rq : BitVec 512) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (s : SimState (List (BitVec 8)) Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCLazy P (InvB Inv q r) ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hnoBob_mir : SM.noBobSendInEpoch0 s.mir Q = true)
    (hep_mir : s.mir.epMgmt 3 qep Q bad = some s₁)
    (hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true)
    (hcoll_next : ∀ t₁ t₂, t₁ ≤ max (s₁.epoch .A) (s₁.epoch .B) → t₂ ≤ max (s₁.epoch .A) (s₁.epoch .B) →
      Dh.dh (epExp t₁) Dh.base = Dh.dh (epExp t₂) Dh.base → t₁ = t₂) :
    let fR := chal.elim
      (transmitPure (libsignalSessionScheme P ℓ encPt lam).sendPart 3 qep Q m₀ rq bad s_R)
      (fun m₁ => challPure (libsignalSessionScheme P ℓ encPt lam).sendPart 3 qep SM.Config.h1 Q m₀ m₁ rq bad s_R)
    let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq (ec Q) (s, s_fig8)
    let ec' := if inReceiveOnlyEpoch s.mir Q then Function.update ec Q 0 else ec
    SimInvCLazy P (InvB Inv q (r - 1)) ℓ Dh encPt encT qep q (r - 1) x₀ fR.2 res.2.1 res.2.2 ec' winBefore epExp ∧
    (∀ R rk_b T_b, ValidSpurBase P ℓ Dh encPt s s_fig8 epExp R rk_b T_b →
      ValidSpurBase P ℓ Dh encPt res.2.1 res.2.2 epExp R rk_b T_b) ∧
    (PosUniq s → HonestIdxLe s → PosUniq res.2.1 ∧ HonestIdxLe res.2.1) ∧
    (∀ (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ), sC.base = s →
      KeptInv P Dh encPt encT idOf lam sC s_fig8 →
      EpochSync P Dh encPt encT idOf sC.base.honest sC.sent sC.snaps s_fig8 epExp →
      let sC' := cxSend P Dh encPt encT idOf lam Q sC res.2.1 res.1
      KeptInv P Dh encPt encT idOf lam sC' res.2.2 ∧
      EpochSync P Dh encPt encT idOf sC'.base.honest sC'.sent sC'.snaps res.2.2 epExp) := by
  intro fR res ec'
  rcases hinv.hmeta.epMgmt_some Q qep bad hep_mir with ⟨s_R₁, s_fig8₁, hep_R, hep_fig8, hst_R₁, hst_fig8₁, hmeta₁⟩
  set pn := if s₁.epoch Q ≠ s.mir.epoch Q then BitVec.ofNat 32 (s.mir.idx Q - 1) else s.pn Q
  rcases Option.isSome_iff_exists.mp (spqrCLocal_total hS hr (s.pq Q) rq (hinv.hpqInv Q)) with ⟨⟨pq', salt,
    pqMsg⟩, hspqr⟩
  have hnp := spqrCLocal_noSendPanic hS hr (s.pq Q) rq (hinv.hpqInv Q)
  have hpq'_inv : InvB Inv q (r - 1) pq' := InvB.send hS hr (hinv.hpqInv Q) hspqr
  set addrs := if Q == Party.A && s.unackA then P.addrAB else none
  set pub : LibsignalMsgPublicPart := ⟨pn, pqMsg, effectiveHkdfSalt32 salt, addrs⟩
  have hmk : LibsignalSim.mkPub (P := P) s Q rq pn = some (pq', pub) := by
    simp [LibsignalSim.mkPub, hspqr, pub, addrs]
  have hpub_pq : RoundTrip.SentPq P pub.pqmsg := Or.inr ⟨_, _, _, _, hspqr⟩
  have hpub_addr : RoundTrip.SentAddrs P pub.addrs := by
    change RoundTrip.SentAddrs P (if (Q == Party.A && s.unackA) = true then P.addrAB else none)
    split <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl]
  set m_enc : Plain ℓ := chal.elim m₀ (fun m₁ => if s_R.b then m₁ else m₀)
  set sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  set out_fig8 := sm.send (s_fig8.st Q) (pub, m_enc) (ec Q)
  set st_fig8' := out_fig8.1; set c := out_fig8.2; set w := LibsignalSim.toWire c
  set out_R := P.send (s_R.st Q) m_enc.toList rq; set st_R' := out_R.1; set w_R := out_R.2
  set rec_R : SM.Record (Plain ℓ) (List (BitVec 8)) := ⟨⟨Q, s_R₁.epoch Q, s_R₁.idx Q + 1⟩, m_enc, w_R⟩
  set rec_mir : SM.Record (Plain ℓ) (List (BitVec 8)) := ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, w⟩
  set rec_fig8 : SM.Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨Q, s_fig8₁.epoch Q,
    s_fig8₁.idx Q + 1⟩, (pub, m_enc), c⟩
  set s_R' := s_R₁.record 3 Q st_R' rec_R chal.isSome
  set s_fig8' := s_fig8₁.record 3 Q st_fig8' rec_fig8 chal.isSome
  set s' : SimState (List (BitVec 8)) Pt ℓ :=
    { s with mir := s₁.record 3 Q () rec_mir chal.isSome, pq := Function.update s.pq Q pq', pn := Function.update s.pn Q pn, honest := (w, c) :: s.honest }
  have hfR_eq : fR = (some w_R, s_R') := by
    dsimp only [fR, s_R', rec_R, w_R, st_R', out_R, m_enc]
    rcases hchal : chal with _ | m₁
    · unfold transmitPure
      rw [hep_R]
      dsimp only [Option.elim, Option.isSome]
      rw [hst_R₁]
      rfl
    · have hcond_R : (!s_R₁.safeCh 3 Q || !(SM.Config.h1 (Msg := Plain ℓ)).challAllowedIn (s_R₁.epoch Q)) = false := by
        rw [hmeta₁.safeCh_R 3 Q, hsafeCh (by simp [hchal])]
        rfl
      dsimp only [Option.elim, Option.isSome]
      unfold challPure
      rw [hep_R]
      dsimp only
      rw [hcond_R, ite_eq_right Bool.false_ne_true, hst_R₁]
      rfl
  have hres_eq : res = (some w, (s', s_fig8')) := by
    unfold res simSendStep
    dsimp only
    rw [show LibsignalSim.mkPub (P := P) s Q rq _ = some (pq', pub) from hmk]
    rcases hchal : chal with _ | m₁
    · unfold transmitPure
      rw [hep_fig8]
      dsimp only [Option.elim, Option.isSome]
      rw [hst_fig8₁]
      simp only [hchal, Option.elim, Option.isSome, s', s_fig8', rec_mir, rec_fig8, w, c, st_fig8', out_fig8, m_enc]
      rfl
    · have hcond_f : (!s_fig8₁.safeCh 3 Q || !(SM.Config.h1 (Msg := LibsignalMsgPublicPart ×
        Plain ℓ)).challAllowedIn (s_fig8₁.epoch Q)) = false := by
        rw [hmeta₁.safeCh_fig8 3 Q, hsafeCh (by simp [hchal])]
        rfl
      have hmb : (if s_fig8.b = true then (pub, m₁) else (pub, m₀)) = (pub, if s_R.b = true then m₁ else m₀) := by
        rw [← hinv.hmeta.hb]
        cases s_R.b <;> rfl
      have hz_eq : challPure sm 3 (qep + 1) SM.Config.h1 Q (pub, m₀) (pub, m₁) (ec Q) bad s_fig8 = (some c,
        s_fig8') := by
        unfold challPure
        rw [hep_fig8]
        dsimp only
        rw [hcond_f, ite_eq_right Bool.false_ne_true, hst_fig8₁]
        change (let m := if s_fig8.b = true then (pub, m₁) else (pub, m₀); let out := sm.send (s_fig8.st Q) m (ec Q); (some out.2, s_fig8₁.record 3 Q out.1 ⟨⟨Q, s_fig8₁.epoch Q, s_fig8₁.idx Q + 1⟩, m, out.2⟩ true)) = _
        rw [hmb]
        simp only [hchal, Option.elim, Option.isSome, s_fig8', rec_fig8, c, st_fig8', out_fig8, m_enc]
      dsimp only [Option.elim, Option.isSome]
      rw [hz_eq]
      dsimp only
      simp only [hchal, Option.isSome, s', rec_mir, w]
      rfl
  set spkKey := encT (Dh.dh x₀ Dh.base)
  have hs'_ep : s'.mir.epoch = s₁.epoch := rfl
  have hs'_idx_Q : s'.mir.idx Q = s₁.idx Q + 1 := by simp [s', rec_mir, SM.GameState.record]
  have hcore :
      w_R = w ∧ st_R' = toGhost P (resolveSim spkKey s') Q st_fig8' ∧
      inReceiveOnlyEpoch s'.mir Q = false ∧ inReceiveOnlyEpoch s'.mir Q.other = inReceiveOnlyEpoch s.mir Q.other ∧
      Q.sendsIn (s₁.epoch Q) = true ∧ 1 ≤ s₁.epoch Q ∧ s₁.epoch Q ≤ qep ∧
      s₁.epoch Q.other = s.mir.epoch Q.other ∧ s₁.idx Q.other = s.mir.idx Q.other ∧
      (s₁.epoch Q = s.mir.epoch Q ∧ s₁.idx Q = s.mir.idx Q ∨ s₁.epoch Q = s.mir.epoch Q + 1 ∧ s₁.idx Q = 0) ∧
      s'.mir.idx Q + (r - 1) ≤ q ∧ (∀ R, s.mir.epoch R ≤ s'.mir.epoch R) ∧
      (∀ R, (inReceiveOnlyEpoch s'.mir R = true → s'.mir.epoch R ≤ s'.mir.epoch R.other) ∧ s'.mir.epoch R ≤
        s'.mir.epoch R.other + 1) ∧
      st_fig8'.id = Q ∧ st_fig8'.tcur = s₁.epoch Q ∧ st_fig8'.vR = (s_fig8.st Q).vR ∧
      c.1 = (s₁.epoch Q, some (Dh.dh (epExp (s₁.epoch Q)) Dh.base)) ∧ c.2.1 = s₁.idx Q + 1 ∧
      HonestEntryInvC P (InvB Inv q (r - 1)) Dh encT epExp (w, c) ∧
      ChainsEpochInvA (s'.mir.epoch .A) (s.chains .A) ∧
      (s.chains .A).map (·.epoch) = epListA (s'.mir.epoch .A / 2) ∧
      (s.chains .B).map (·.epoch) = epListB ((s'.mir.epoch .B + 1) / 2) ∧
      (∃ rk_base T_base,
        (inReceiveOnlyEpoch s'.mir Q = true → st_fig8'.root = rk_base ∧ st_fig8'.γ = .pub T_base ∧ T_base ≠ 0 ∧
          epExp (s'.mir.epoch Q + 1) = ec' Q) ∧
        (inReceiveOnlyEpoch s'.mir Q = false → st_fig8'.γ = .exp (epExp (s'.mir.epoch Q)) ∧
          (0 < s'.mir.epoch Q → st_fig8'.root =
            (rootKdf P.C.F rk_base (encPt (Dh.dh (epExp (s'.mir.epoch Q)) T_base))).1 ∧
            st_fig8'.curCkaMsg = some (Dh.dh (epExp (s'.mir.epoch Q)) Dh.base)) ∧
          ∃ vS, st_fig8'.vS = some vS ∧ vS.lastIndex = s'.mir.idx Q)) ∧
      (∀ rk_b T_b, ValidSpurBase P ℓ Dh encPt s s_fig8 epExp Q rk_b T_b →
        (inReceiveOnlyEpoch s'.mir Q = true → st_fig8'.root = rk_b ∧ st_fig8'.γ = .pub T_b ∧ T_b ≠ 0) ∧
        (inReceiveOnlyEpoch s'.mir Q = false → st_fig8'.γ = .exp (epExp (s'.mir.epoch Q)) ∧
          (0 < s'.mir.epoch Q → st_fig8'.root = (rootKdf P.C.F rk_b (encPt (Dh.dh (epExp (s'.mir.epoch Q)) T_b))).1 ∧
            st_fig8'.curCkaMsg = some (Dh.dh (epExp (s'.mir.epoch Q)) Dh.base)) ∧
          ∃ vS, st_fig8'.vS = some vS ∧ vS.lastIndex = s'.mir.idx Q)) := by
    cases hinw : inReceiveOnlyEpoch s.mir Q with
    | false =>
      rcases c7_sendsIn_of_inWin_false s.mir Q hnoBob_mir hinw with ⟨hsends, ht_ge1⟩
      rcases c7_epMgmt_of_sendsIn_succ_false s.mir 3 qep Q bad
        (sendsIn_succ_of_sendsIn Q (s.mir.epoch Q) hsends) hep_mir with ⟨rfl, hep_le_qep⟩
      have hpn_eq : pn = s.pn Q := ite_eq_right (not_not.mpr rfl)
      have hpn_upd : Function.update s.pn Q pn = s.pn := by
        rw [hpn_eq]
        exact Function.update_eq_self Q s.pn
      rcases hinv.hspur Q with ⟨rk_base, T_base, _, hinw_f⟩
      rcases hinw_f hinw with ⟨hγ, hpos_ep, v, hvS, hv_last⟩
      rcases hpos_ep (by omega) with ⟨hroot, hTcur⟩
      have hidx_Q := hinv.hidx_le Q
      rcases c7_lFig8_send_step_not_inWinC P (InvB Inv q (r - 1)) Dh encPt encT idOf lam hrt epExp Q (s_fig8.st Q)
        (s.mir.epoch Q)
        (hinv.hst_id Q) (hinv.htcur Q) ht_ge1 hsends hγ hTcur v hvS (by omega) pub m_enc (ec Q) s.unackA rfl hspqr with
        ⟨hid', hroot', htcur', hγ', hTcur', hvR', ⟨v', hvS', hv'_last⟩, hc1, hc2, hhon_wc⟩
      have hT_pub : ((s_fig8.st Q).curCkaMsg.map encT).getD dummyKey =
        (KeyPair.generate P.C (epExp (s.mir.epoch Q))).publicKey := by
        rw [hTcur, Option.map_some, Option.getD_some, keyPair_generate_publicKey hX]
      have hsend_ghost := send_toGhost_eq P Dh encPt encT idOf lam hid (resolveSim spkKey s) Q (s_fig8.st Q)
        (hinv.hst_id Q) (hinv.htcur Q).symm (epExp (s.mir.epoch Q)) hγ v hvS (by omega) hT_pub
        (by rw [hinv.htcur Q]; exact hsends) m_enc rq pq' salt pqMsg hspqr hnp s'.mir (hinv.htcur Q).symm ((w,
          c) :: s.honest) (ec Q)
      rw [← show s_R.st Q =
        toGhost P (resolveSim spkKey s) Q
        (s_fig8.st Q) by rw [hinv.hst_R Q, expectedGhost_of_inWin_false _ _ _ _ _ _ _ _ hinw]] at hsend_ghost
      dsimp only at hsend_ghost
      rw [show (⟨(resolveSim spkKey s).pn Q, pqMsg, effectiveHkdfSalt32 salt,
        if Q == Party.A && (resolveSim spkKey s).unackA then P.addrAB else none⟩ : LibsignalMsgPublicPart) =
        pub by simp [pub, hpn_eq, resolveSim_pn, resolveSim_unackA, addrs],
          show { (resolveSim spkKey s) with mir := s'.mir, pq := Function.update (resolveSim spkKey s).pq Q pq', honest := (w, c) :: s.honest } = resolveSim spkKey s' by simp [s', resolveSim, hpn_upd]] at hsend_ghost
      have hinw'_eq : ∀ R, inReceiveOnlyEpoch s'.mir R = inReceiveOnlyEpoch s.mir R := fun R => by
        dsimp [inReceiveOnlyEpoch]
        rw [hs'_ep]
      refine ⟨congrArg Prod.snd hsend_ghost, congrArg Prod.fst hsend_ghost, by rw [hinw'_eq Q, hinw], hinw'_eq Q.other,
        hsends, ht_ge1, hep_le_qep, rfl, rfl, Or.inl ⟨rfl, rfl⟩, by rw [hs'_idx_Q]; omega, fun _ => le_rfl, hinv.hep_adj,
        hid', htcur', hvR', hc1, by rw [hc2, hv_last], hhon_wc, hinv.hchainsA, hinv.hchainsA_ep, hinv.hchainsB_ep,
        ⟨rk_base, T_base, fun h => (by rw [hinw'_eq Q, hinw] at h; cases h), fun _ => (by rw [hs'_ep, hs'_idx_Q]; exact ⟨hγ', fun _ => ⟨by rw [hroot', hroot], hTcur'⟩, v', hvS', by rw [hv'_last, hv_last]⟩)⟩,
        fun rk_b T_b hb => let ⟨_, hpos_b, _⟩ := hb.2 hinw; ⟨fun h => (by rw [hinw'_eq Q, hinw] at h; cases h), fun _ => (by rw [hs'_ep, hs'_idx_Q]; exact ⟨hγ', fun hp => ⟨by rw [hroot', (hpos_b hp).1], hTcur'⟩, v', hvS', by rw [hv'_last, hv_last]⟩)⟩⟩
    | true =>
      rcases c7_sendsIn_succ_of_inWin_true s.mir Q hinw with ⟨hrecv, hsends_succ⟩
      rcases c7_epMgmt_of_sendsIn_succ_true s.mir 3 qep Q bad hsends_succ hep_mir with ⟨hs₁_ep, hs₁_idx, _, _,
        _, _, hep_le_qep⟩
      have hs₁_ep_Q : s₁.epoch Q = s.mir.epoch Q + 1 := by rw [hs₁_ep, Function.update_self]
      have hs₁_ep_other : s₁.epoch Q.other = s.mir.epoch Q.other := by
        rw [hs₁_ep, Function.update_of_ne (Party.other_ne Q)]
      have hs₁_idx_Q : s₁.idx Q = 0 := by rw [hs₁_idx, Function.update_self]
      have hs₁_idx_other : s₁.idx Q.other = s.mir.idx Q.other := by
        rw [hs₁_idx, Function.update_of_ne (Party.other_ne Q)]
      have hpn_eq : pn = BitVec.ofNat 32 (s.mir.idx Q - 1) := ite_eq_left (by omega)
      rcases hinv.hspur Q with ⟨rk_base, T_base, hinw_t, _⟩
      rcases hinw_t hinw with ⟨hroot, hγ, hT_ne0, hepExp_ec⟩
      have hsends_s₁ : Q.sendsIn (s₁.epoch Q) = true := hs₁_ep_Q ▸ hsends_succ
      rcases c7_lFig8_send_step_inWinC P (InvB Inv q (r - 1)) Dh encPt encT idOf lam hrt epExp Q (s_fig8.st Q)
        (s₁.epoch Q) T_base
        (hinv.hst_id Q) (by rw [hinv.htcur Q, hs₁_ep_Q]) (by omega) hsends_s₁ hγ pub m_enc (ec Q)
          (by rw [hs₁_ep_Q, hepExp_ec]) s.unackA rfl hspqr with
        ⟨hid', hroot', htcur', hγ', hTcur', hvR', ⟨v', hvS', hv'_last⟩, hc1, hc2, hhon_wc⟩
      have hsend_ghost :=
        send_withEager_toGhost_eq P Dh encPt encT idOf lam hX hid (resolveSim spkKey s) Q (s_fig8.st Q)
        (hinv.hst_id Q) (hinv.htcur Q).symm T_base hγ
          (by rw [hinv.htcur Q]; exact hrecv) pn m_enc rq pq' salt pqMsg hspqr hnp
        s'.mir (by rw [hs'_ep, hs₁_ep_Q, hinv.htcur Q]) ((w, c) :: s.honest) (ec Q)
      dsimp only at hsend_ghost
      rw [← show s_R.st Q =
        withEager (toGhost P (resolveSim spkKey s) Q (s_fig8.st Q))
        ((rootPRNG P.C.F encPt).up (s_fig8.st Q).root (Dh.dh (ec Q) T_base)).1
              (some ⟨KeyPair.generate P.C (ec Q),
                ⟨((rootPRNG P.C.F encPt).up (s_fig8.st Q).root (Dh.dh (ec Q) T_base)).2, 0⟩⟩) pn by
            rw [hinv.hst_R Q, expectedGhost_of_inWin_true _ _ _ _ _ _ _ _ T_base hinw hγ, hpn_eq],
          show (⟨pn, pqMsg, effectiveHkdfSalt32 salt,
            if Q == Party.A && (resolveSim spkKey
            s).unackA then P.addrAB else none⟩ : LibsignalMsgPublicPart) = pub by simp [pub, resolveSim_unackA, addrs],
          show { (resolveSim spkKey s) with mir := s'.mir, pq := Function.update (resolveSim spkKey s).pq Q pq', pn := Function.update (resolveSim spkKey s).pn Q pn, honest := (w, c) :: s.honest } = resolveSim spkKey s' by simp [s', resolveSim]] at hsend_ghost
      have hinw'_Q : inReceiveOnlyEpoch s'.mir Q = false := by
        dsimp [inReceiveOnlyEpoch]
        rw [hs'_ep, hsends_s₁]
        rfl
      have hinw'_other : inReceiveOnlyEpoch s'.mir Q.other = inReceiveOnlyEpoch s.mir Q.other := by
        dsimp [inReceiveOnlyEpoch]
        rw [hs'_ep, hs₁_ep_other]
      have hep_Q_le_other := (hinv.hep_adj Q).1 hinw
      refine ⟨congrArg Prod.snd hsend_ghost, congrArg Prod.fst hsend_ghost, hinw'_Q, hinw'_other,
        hsends_s₁, by omega, by rw [hs₁_ep_Q]; exact hep_le_qep,
        hs₁_ep_other, hs₁_idx_other, Or.inr ⟨hs₁_ep_Q, hs₁_idx_Q⟩, by have := hinv.hidx_le Q; rw [hs'_idx_Q, hs₁_idx_Q]; omega,
        fun R => by
          rw [hs'_ep]
          by_cases hRQ : R = Q <;> [subst hRQ; rw [hs₁_ep, Function.update_of_ne hRQ]]
          omega,
        fun R => by
          rcases party_eq_or_other Q R with rfl | rfl
          · exact ⟨fun h => (by rw [hinw'_Q] at h; cases h), by rw [hs'_ep, hs₁_ep_Q, hs₁_ep_other]; omega⟩
          · have hadj_O := (hinv.hep_adj Q.other).2
            rw [Party.other_other] at hadj_O
            rw [hs'_ep, Party.other_other, hs₁_ep_other, hs₁_ep_Q]
            exact ⟨fun _ => hadj_O, by omega⟩,
        hid', htcur', hvR', hc1, by rw [hc2, hs₁_idx_Q], hhon_wc,
        by rw [hs'_ep]; cases Q <;> [exact hs₁_ep_Q ▸ chainsEpochInvA_send_step hinv.hchainsA hsends_succ; exact (show s₁.epoch .A = s.mir.epoch .A from hs₁_ep_other) ▸ hinv.hchainsA],
        by rw [hs'_ep]; cases Q
           · have hmod : (s.mir.epoch .A + 1) % 2 = 1 := by simpa [Party.sendsIn] using hsends_succ
             rw [hs₁_ep_Q, show (s.mir.epoch .A + 1) / 2 = s.mir.epoch .A / 2 by omega]
             exact hinv.hchainsA_ep
           · exact (show s₁.epoch .A = s.mir.epoch .A from hs₁_ep_other) ▸ hinv.hchainsA_ep,
        by rw [hs'_ep]; cases Q
           · exact (show s₁.epoch .B = s.mir.epoch .B from hs₁_ep_other) ▸ hinv.hchainsB_ep
           · have hmod : (s.mir.epoch .B + 1) % 2 = 0 := by simpa [Party.sendsIn] using hsends_succ
             rw [hs₁_ep_Q, show (s.mir.epoch .B + 1 + 1) / 2 = (s.mir.epoch .B + 1) / 2 by omega]
             exact hinv.hchainsB_ep,
        ⟨rk_base, T_base, fun h => (by rw [hinw'_Q] at h; cases h), fun _ => (by rw [hs'_ep, hs'_idx_Q]; exact ⟨hγ', fun _ => ⟨by rw [hroot', hroot], hTcur'⟩, v', hvS', by rw [hv'_last, hs₁_idx_Q]⟩)⟩,
        fun rk_b T_b hb => by
          rcases hb.1 hinw with ⟨hrk_b, hγ_b, _⟩
          rw [hγ] at hγ_b
          injection hγ_b with hTb
          subst hTb
          exact ⟨fun h => (by rw [hinw'_Q] at h; cases h), fun _ => (by rw [hs'_ep, hs'_idx_Q]; exact ⟨hγ', fun _ => ⟨by rw [hroot', hrk_b], hTcur'⟩, v', hvS', by rw [hv'_last, hs₁_idx_Q]⟩)⟩⟩
  rcases hcore with ⟨hw_R_eq, hst_R'_eq, hinw'_Q, hinw'_other, hsends_s₁, ht_ge1, hep_le_qep, hs₁_ep_other,
    hs₁_idx_other,
    hs₁_cases, hidx_Q_bound, hep_mono, hep_adj', hid', htcur', hvR', hc1, hc2, hhon_wc, hchainsA', hchainsA_ep',
      hchainsB_ep', hspur'_Q, hbase'_Q⟩
  rw [congrArg Prod.snd hfR_eq, congrArg (fun x => x.2.1) hres_eq, congrArg (fun x => x.2.2) hres_eq,
    congrArg Prod.fst hres_eq]
  have hc1_ep : c.1.1 = s₁.epoch Q := congrArg Prod.fst hc1
  have hsender_Q : Party.senderOf c.1.1 = Q := hc1_ep ▸ senderOf_eq_of_sendsIn hsends_s₁
  have hst_R'_self : s_R'.st Q = st_R' := by simp [s_R', SM.GameState.record]
  have hst_R'_other : s_R'.st Q.other = s_R.st Q.other := by
    change Function.update s_R₁.st Q st_R' Q.other = _
    rw [Function.update_of_ne (Party.other_ne Q), hst_R₁]
  have hst_f'_self : s_fig8'.st Q = st_fig8' := by simp [s_fig8', SM.GameState.record]
  have hst_f'_other : s_fig8'.st Q.other = s_fig8.st Q.other := by
    change Function.update s_fig8₁.st Q st_fig8' Q.other = _
    rw [Function.update_of_ne (Party.other_ne Q), hst_fig8₁]
  have hidx'_other : s'.mir.idx Q.other = s.mir.idx Q.other := by
    change Function.update s₁.idx Q (s₁.idx Q + 1) Q.other = _
    rw [Function.update_of_ne (Party.other_ne Q), hs₁_idx_other]
  have hec'_other : ec' Q.other = ec Q.other := by
    dsimp [ec']
    split <;> simp [Function.update_of_ne (Party.other_ne Q)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      { hmeta := by
          have hrec_R_eq : rec_R = ⟨⟨Q, s_R₁.epoch Q, s_R₁.idx Q + 1⟩, m_enc, w⟩ := by
            simp [rec_R, hw_R_eq]
          have hs'_eq : s' = { mir := s₁.record 3 Q () rec_mir chal.isSome, pq := Function.update s.pq Q pq', pn := Function.update s.pn Q pn, unackA := s.unackA, honest := (w, c) :: s.honest, chains := s.chains, amb := s.amb, stopped := false } := by
            simp [s', hinv.hmeta.hstop]
          change SameMeta (s_R₁.record 3 Q st_R' rec_R chal.isSome) s' (s_fig8₁.record 3 Q st_fig8' ⟨⟨Q,
            s_fig8₁.epoch Q, s_fig8₁.idx Q + 1⟩, (pub, m_enc), c⟩ chal.isSome)
          rw [hrec_R_eq, hs'_eq]
          exact hmeta₁.record_preserves Q st_R' st_fig8' m_enc m₀ (pub,
            m_enc) c chal.isSome (Function.update s.pq Q pq') (Function.update s.pn Q pn) s.unackA ((w,
            c) :: s.honest) s.chains s.amb
        hcomp := comp_healedBy_false_record s₁ 3 Q () rec_mir chal.isSome rfl (comp_healedBy_false_epMgmt
          hinv.hcomp hep_mir)
        hec := by
          dsimp only [ec']
          cases hinw : inReceiveOnlyEpoch s.mir Q
          · rw [ite_eq_right Bool.false_ne_true]
            intro R hR
            rcases party_eq_or_other Q R with rfl | rfl
            · rw [hinw'_Q] at hR
              exact hinv.hec Q (hinw ▸ hR)
            · rw [hinw'_other] at hR
              exact hinv.hec Q.other hR
          · rw [ite_eq_left rfl]
            exact (updateAllEagerCoins_send_inWin Q s.mir s'.mir ec hinw hinw'_Q hinw'_other hinv.hec).2
        hwinBefore := hinv.hwinBefore
        hamb := by
          have := hinv.hamb
          dsimp [s']
          omega
        hamb_strict := by
          rintro (hA | hB)
          · by_cases hpos : 0 < s.mir.epoch .A ∨ 0 < s.mir.epoch .B
            · have := hinv.hamb_strict hpos
              dsimp [s']
              omega
            · have hQA : Q = .A := by cases Q <;> [rfl; (change 0 < s₁.epoch .A at hA; change s₁.epoch .A = s.mir.epoch .A at hs₁_ep_other; rw [hs₁_ep_other] at hA; omega)]
              subst hQA
              have := hinv.hamb
              dsimp [s']
              omega
          · have := hinv.hamb
            dsimp [s']
            omega
        hidx_le := fun R => by
          rcases party_eq_or_other Q R with rfl | rfl <;> [exact hidx_Q_bound; (rw [hidx'_other]; have := hinv.hidx_le Q.other; omega)]
        hhon_len := by
          change (s.honest.length + 1) + (r - 1) ≤ q
          have := hinv.hhon_len
          omega
        hep_le := fun R => by
          change s₁.epoch R ≤ qep
          rcases party_eq_or_other Q R with rfl | rfl <;> [exact hep_le_qep; exact hs₁_ep_other ▸ hinv.hep_le Q.other]
        hep_adj := hep_adj'
        hst_R := fun R => by
          rcases party_eq_or_other Q R with rfl | rfl
          · rw [hst_R'_self, hst_f'_self, expectedGhost_of_inWin_false _ _ _ _ _ _ _ _ hinw'_Q, hst_R'_eq]
          · rw [hst_R'_other, hst_f'_other, hec'_other, hinv.hst_R Q.other]
            exact (c7_expectedGhost_congr P Dh encPt spkKey s' s Q.other (s_fig8.st Q.other) (ec Q.other)
              (Function.update_of_ne (Party.other_ne Q) pn s.pn) rfl (fun _ =>
                rfl) (Function.update_of_ne (Party.other_ne Q) pq' s.pq) hs₁_ep_other hidx'_other).symm
        hst_id := fun R => by
          rcases party_eq_or_other Q R with rfl | rfl <;> [rw [hst_f'_self, hid']; rw [hst_f'_other, hinv.hst_id Q.other]]
        htcur := fun R => by
          rcases party_eq_or_other Q R with rfl | rfl <;> [(rw [hst_f'_self, htcur', hs'_ep]); (rw [hst_f'_other, hs'_ep, hs₁_ep_other]; exact hinv.htcur Q.other)]
        hepExp0 := hinv.hepExp0
        hspur := fun R => by
          rcases party_eq_or_other Q R with rfl | rfl
          · rw [hst_f'_self]
            exact hspur'_Q
          · rcases hinv.hspur Q.other with ⟨rk, T, ht, hf⟩
            exact ⟨rk, T, by rw [hinw'_other, hst_f'_other, hs'_ep, hs₁_ep_other, hec'_other]; exact ht,
              by rw [hinw'_other, hst_f'_other, hs'_ep, hs₁_ep_other, hidx'_other]; exact hf⟩
        hchainsA := hchainsA', hchainsA_ep := hchainsA_ep', hchainsB_ep := hchainsB_ep', hchainsB_none := hinv.hchainsB_none
        hchains_sync := fun R g hg => by
          rcases hinv.hchains_sync R g hg with ⟨hgep, hgsend, hgkey, v, hvR, hsync⟩
          have hvR_eq : (s_fig8'.st R).vR = (s_fig8.st R).vR := by
            rcases party_eq_or_other Q R with rfl | rfl <;> [rw [hst_f'_self, hvR']; rw [hst_f'_other]]
          exact ⟨Nat.le_trans hgep (hep_mono R), hgsend, hgkey, v, hvR_eq ▸ hvR, hsync⟩
        hhon := fun wc hwc => by
          rcases List.mem_cons.mp hwc with rfl | hwc
          · exact ⟨hhon_wc, by rw [hc1_ep, hs'_ep]; cases Q <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _],
              by rw [hsender_Q, hc1_ep]; exact hsends_s₁, by rw [hsender_Q, hc1_ep]; exact le_rfl⟩
          · rcases hinv.hhon wc hwc with ⟨h1, h2, h3, h4⟩
            exact ⟨h1, Nat.le_trans h2 (max_le_max (hep_mono .A) (hep_mono .B)), h3,
              Nat.le_trans h4 (hep_mono (Party.senderOf wc.2.1.1))⟩
        htrans_hon := fun rec_f hrec => by
          have htr : s_fig8₁.trans = s_fig8.trans := by
            unfold SM.GameState.epMgmt at hep_fig8
            split_ifs at hep_fig8 <;> cases hep_fig8 <;> rfl
          change rec_f ∈ rec_fig8 :: s_fig8₁.trans at hrec
          rw [htr] at hrec
          rcases List.mem_cons.mp hrec with rfl | hrec
          · exact ⟨List.mem_cons_self,
              hsender_Q.symm, by change s_fig8₁.epoch Q = c.1.1; rw [hmeta₁.hepoch_fig8, hc1_ep], by change s_fig8₁.idx Q + 1 = c.2.1; rw [hmeta₁.hidx_fig8, hc2]⟩
          · rcases hinv.htrans_hon rec_f hrec with ⟨h1, h2, h3, h4⟩
            exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4⟩
        hcoll := fun t₁ t₂ h₁ h₂ hdh => hcoll_next t₁ t₂ (hs'_ep ▸ h₁) (hs'_ep ▸ h₂) hdh
        hcorrB0 := by
          dsimp only [s']
          exact hcorrB0_epMgmt_record hep_mir hinv.hcorrB0
        hpqInv := fun R => by change InvB Inv q (r - 1) (Function.update s.pq Q pq' R); by_cases hRQ : R = Q <;> [(subst hRQ; rw [Function.update_self]; exact hpq'_inv); (rw [Function.update_of_ne hRQ]; exact InvB.mono (Nat.sub_le r 1) (hinv.hpqInv R))] }
  · intro R rk_b T_b hb
    rcases party_eq_or_other Q R with rfl | rfl
    · unfold ValidSpurBase
      rw [hst_f'_self]
      exact hbase'_Q rk_b T_b hb
    · unfold ValidSpurBase at hb ⊢
      rw [hinw'_other, hst_f'_other, hs'_ep, hs₁_ep_other, hidx'_other]
      exact hb
  · intro huniq hidx
    have hold_bound : ∀ wc ∈ s.honest, wc.2.1.1 = s₁.epoch Q → wc.2.2.1 ≤ s₁.idx Q := fun wc hwc heq_ep => by
      have hsend_wc : Party.senderOf wc.2.1.1 = Q := by rw [heq_ep, ← hc1_ep, hsender_Q]
      have hle_old := (hinv.hhon wc hwc).2.2.2
      rw [hsend_wc, heq_ep] at hle_old
      rcases hs₁_cases with ⟨hep_eq, hidx_eq⟩ | ⟨hep_succ, _⟩
      · rw [hidx_eq]
        have h := hidx wc hwc (by rw [hsend_wc, heq_ep, hep_eq])
        rwa [hsend_wc] at h
      · omega
    refine ⟨fun wc₁ h₁ wc₂ h₂ ht hi => ?_, fun wc hwc ht => ?_⟩
    · rcases List.mem_cons.mp h₁ with rfl | h₁ <;> rcases List.mem_cons.mp h₂ with rfl | h₂
      · rfl
      · exfalso
        have := hold_bound wc₂ h₂ (by rw [← ht, hc1_ep])
        dsimp only at hi
        rw [hc2] at hi
        omega
      · exfalso
        have := hold_bound wc₁ h₁ (by rw [ht, hc1_ep])
        dsimp only at hi
        rw [hc2] at hi
        omega
      · exact huniq wc₁ h₁ wc₂ h₂ ht hi
    · rcases List.mem_cons.mp hwc with rfl | hwc
      · dsimp only
        rw [hsender_Q, hs'_idx_Q, hc2]
      · rcases party_eq_or_other Q (Party.senderOf wc.2.1.1) with hS | hS
        · rw [← hS] at ht ⊢
          have := hold_bound wc hwc ht
          rw [hs'_idx_Q]
          omega
        · rw [← hS] at ht ⊢
          rw [hs'_ep, hs₁_ep_other] at ht
          rw [hidx'_other]
          exact hS ▸ hidx wc hwc (by rwa [← hS])
  · intro sC hsC hkept hsync
    set sC' := cxSend P Dh encPt encT idOf lam Q sC s' (some w)
    have hst_f' : s_fig8'.st =
      Function.update s_fig8.st Q ((lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).send (s_fig8.st Q) (pub,
      m_enc) (ec Q)).1 :=
      funext fun R => by
        rcases party_eq_or_other Q
          R with rfl | rfl <;> [simpa using hst_f'_self; simpa [Function.update_of_ne (Party.other_ne Q)] using hst_f'_other]
    have hhonEp : ∀ wc ∈ s.honest, wc.2.1.1 ≤ (s_fig8.st (Party.senderOf wc.2.1.1)).tcur := fun wc hwc => by
      rw [hinv.htcur]
      exact (hinv.hhon wc hwc).2.2.2
    refine ⟨keptInv_send hkept Q (hinv.hst_id Q) (pub, m_enc) (ec Q) hst_f' rfl, ?_⟩
    have hrc : (s_fig8.st Q).id.sendsIn ((s_fig8.st Q).tcur + 1) = true → epExp ((s_fig8.st Q).tcur + 1) =
      ec Q := fun hsn => by
      rw [hinv.hst_id Q, hinv.htcur Q] at hsn
      rw [hinv.htcur Q]
      have hinw : inReceiveOnlyEpoch s.mir Q = true := by
        unfold inReceiveOnlyEpoch
        cases hs : Q.sendsIn (s.mir.epoch Q) <;> [rfl; (rw [sendsIn_succ_of_sendsIn Q _ hs] at hsn; cases hsn)]
      exact ((hinv.hspur Q).choose_spec.choose_spec.1 hinw).2.2.2
    rw [hsC] at hsync
    refine epochSync_send P Dh hDh encPt encT idOf lam hD hrt s.honest ((w,
      c) :: s.honest) sC.sent sC'.sent s_fig8 s_fig8'
      hsync hkept.hvR hinv.hst_id hhonEp Q (pub, m_enc) (ec Q) hrc hst_f' (fun _ => hinv.hmeta.hwin_fig8)
      (fun wc hwc => (List.mem_cons.mp hwc).elim (fun h => Or.inr (congrArg Prod.snd h)) Or.inl) (fun e he =>
        ?_) hpub_pq hpub_addr
    dsimp only [sC', cxSend, s', List.head?_cons] at he
    rcases hkf : (sC.kept Q).full with _ | st₀
    · rw [hkf] at he
      exact Or.inl he
    · rw [hkf] at he
      dsimp only at he
      have hst0 := hkept.hfull Q st₀ hkf
      subst hst0
      by_cases hsn : (s_fig8.st Q).id.sendsIn ((s_fig8.st Q).tcur + 1) = true
      · rw [hsn, ite_eq_left rfl] at he
        exact Or.inl he
      · have hsnf := Bool.eq_false_iff.mpr hsn
        rw [hsnf, ite_eq_right Bool.false_ne_true] at he
        rcases hvS : (s_fig8.st Q).vS with _ | v
        · rw [hvS] at he
          exact Or.inl he
        · rw [hvS] at he
          exact (List.mem_cons.mp he).elim (fun h => Or.inr ⟨hsnf, congrArg Prod.fst h,
            congrArg Option.some (congrArg Prod.snd h).symm⟩) Or.inl

private theorem simSendStep_expand_of_sameMeta
    (P : Params (List (BitVec 8)) (BitVec 512)) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (hr : 0 < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (bad : Bool)
    (s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (rq : BitVec 512) (c_cka : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (s : SimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hmeta : SameMeta s_R s g) (hep : s.mir.epMgmt 3 qep Q bad = some s₁)
    (hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true) (hpq : InvB Inv q r (s.pq Q)) :
    let pn := if s₁.epoch Q ≠ s.mir.epoch Q then BitVec.ofNat 32 (s.mir.idx Q - 1) else s.pn Q
    ∃ pq' salt pqMsg s_fig8₁,
      P.spqr.send (s.pq Q) rq = some (pq', salt, pqMsg) ∧
      let pub : LibsignalMsgPublicPart := ⟨pn, pqMsg, effectiveHkdfSalt32 salt,
        if Q == Party.A && s.unackA then P.addrAB else none⟩
      LibsignalSim.mkPub (P := P) s Q rq pn = some (pq', pub) ∧
      g.epMgmt 3 (qep + 1) Q bad = some s_fig8₁ ∧ s_fig8₁.st = g.st ∧
      let out := (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).send (g.st Q) (pub,
        chal.elim m₀ (fun m₁ => if s_R.b then m₁ else m₀)) c_cka
      chal.elim (transmitPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) Q (pub, m₀) c_cka bad g)
        (fun m₁ => challPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 Q (pub,
          m₀) (pub, m₁) c_cka bad g) =
        (some out.2, s_fig8₁.record 3 Q out.1 ⟨⟨Q, s_fig8₁.epoch Q, s_fig8₁.idx Q + 1⟩, (pub,
          chal.elim m₀ (fun m₁ => if s_R.b then m₁ else m₀)), out.2⟩ chal.isSome) ∧
      simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq c_cka (s, g) =
        (some (toWire out.2),
          ({ s with mir := s₁.record 3 Q () ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, toWire out.2⟩ chal.isSome,
                    pq := Function.update s.pq Q pq', pn := Function.update s.pn Q pn, honest := (toWire out.2,
                      out.2) :: s.honest },
           (chal.elim (transmitPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) Q (pub,
             m₀) c_cka bad g)
             (fun m₁ => challPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 Q (pub,
               m₀) (pub, m₁) c_cka bad g)).2)) := by
  intro pn
  obtain ⟨pq', salt, pqMsg, hspqr_send, hmk⟩ := mkPub_eq_some_of_spqrCLocal hS hr s Q rq pn hpq
  set pub : LibsignalMsgPublicPart := ⟨pn, pqMsg, effectiveHkdfSalt32 salt,
    if Q == Party.A && s.unackA then P.addrAB else none⟩
  obtain ⟨s_fig8₁, hep_f8, hst_f8,
    hf8_eq⟩ := f8_send_eq_some_of_sameMeta P ℓ Dh encPt encT idOf lam qep Q pub m₀ chal c_cka bad s₁ s_R s g
    hmeta hep hsafeCh
  exact ⟨pq', salt, pqMsg, s_fig8₁, hspqr_send, hmk, hep_f8, hst_f8, hf8_eq,
    simSendStep_eq_of_mkPub_some P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq c_cka s g pq' pub _ hmk
      (congrArg Prod.fst hf8_eq)⟩

theorem simSendStep_inWin_preserves_simInvCXLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (lam : Pt) (qep q r' r : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32) (hr : r' < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (bad : Bool)
    (s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (rq : BitVec 512) (c_cka : BitVec 256) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hinw : inReceiveOnlyEpoch sC.base.mir Q = true) (hnoBob : SM.noBobSendInEpoch0 sC.base.mir Q = true)
    (hep : sC.base.mir.epMgmt 3 qep Q bad = some s₁) (hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true)
    (hrc0 : c_cka ≠ 0)
    (hrc_coll : ∀ t ≤ max (sC.base.mir.epoch .A) (sC.base.mir.epoch .B),
      Dh.dh c_cka Dh.base ≠ Dh.dh (epExp t) Dh.base) :
    let epExp' := Function.update epExp (sC.base.mir.epoch Q + 1) c_cka
    let ec_rc := Function.update ec Q c_cka
    let ghost_rc := expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) sC.base Q (s_fig8.st Q) c_cka
    let s_R_rc := { s_R with st := Function.update s_R.st Q ghost_rc }
    let fR := chal.elim (transmitPure (libsignalSessionScheme P ℓ encPt lam).sendPart 3 qep Q m₀ rq bad s_R_rc)
      (fun m₁ => challPure (libsignalSessionScheme P ℓ encPt lam).sendPart 3 qep SM.Config.h1 Q m₀ m₁ rq bad s_R_rc)
    let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq c_cka (sC.base, s_fig8)
    let ec' := if inReceiveOnlyEpoch sC.base.mir Q then Function.update ec_rc Q 0 else ec_rc
    let sC' := cxSend P Dh encPt encT idOf lam Q sC res.2.1 res.1
    SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ fR.2 sC' res.2.2 ec' winBefore epExp' ∧
    (∀ R rk_b T_b, ValidSpurBase P ℓ Dh encPt sC.base s_fig8 epExp R rk_b T_b →
      ValidSpurBase P ℓ Dh encPt sC'.base res.2.2 epExp' R rk_b T_b) := by
  intro epExp' ec_rc ghost_rc s_R_rc fR res ec' sC'
  obtain ⟨hinv_rc, hbase_rc, hcoll_rc⟩ := simInvCXLazy_recoin_inWin hinv hinw hnoBob hrc0 hrc_coll
  rcases c7_sendsIn_succ_of_inWin_true sC.base.mir Q hinw with ⟨_, hsends_succ⟩
  rcases c7_epMgmt_of_sendsIn_succ_true sC.base.mir 3 qep Q bad hsends_succ hep with ⟨hs₁_ep, _, _, _, _, _, _⟩
  obtain ⟨hep_other, _, _⟩ := inWin_true_epoch_other_eq hinv.hsim hinw hnoBob
  have hmax_s₁ : max (s₁.epoch .A) (s₁.epoch .B) ≤ sC.base.mir.epoch Q + 1 := by
    rw [hs₁_ep]
    cases Q <;> simp [Party.other, Function.update] at hep_other ⊢ <;> omega
  have hpres := c7_simSendStep_preserves_simInvCLazy_at_ec P Inv ℓ Dh hDh encPt encT decT idOf hX hD hrt hid
    lam qep q r hS hq32 (Nat.zero_lt_of_lt hr)
    Q m₀ chal bad s₁ rq x₀ s_R_rc sC.base s_fig8 ec_rc winBefore epExp' hinv_rc.hsim hnoBob hep hsafeCh
    (fun t₁ t₂ ht₁ ht₂ hdh => hcoll_rc t₁ t₂ (Nat.le_trans ht₁ hmax_s₁) (Nat.le_trans ht₂ hmax_s₁) hdh)
  dsimp only [ec_rc] at hpres
  rw [Function.update_self Q c_cka ec] at hpres
  have hbase : sC'.base = res.2.1 := c7_cxSend_base P Dh encPt encT idOf lam Q sC res.2.1 res.1
  rcases hpres.2.2.1 hinv_rc.huniq hinv_rc.hidx with ⟨huniq', hidx'⟩
  rcases hpres.2.2.2 sC rfl hinv_rc.hkept hinv_rc.hsync with ⟨hkept', hsync'⟩
  exact ⟨simInvCXLazy_mono_r ⟨hbase ▸ hpres.1, hbase ▸ huniq', hkept', hbase ▸ hidx', hsync'⟩ (Nat.le_sub_one_of_lt hr),
    fun R rk_b T_b hb => hbase.symm ▸ hpres.2.1 R rk_b T_b (hbase_rc R rk_b T_b hb)⟩

theorem simSendStep_new_epoch_preserves_evictedSpurSimInvLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem)
    (hspqr_eq : P.spqr = spqrV1SessionUniformCoins P.C.F K)
    (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (lam : Pt) (qep q r' r : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32) (hr : r' < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (bad : Bool)
    (s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (rq : BitVec 512) (c_cka : BitVec 256) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC g ec winBefore epExp)
    (hspur_lazy : ∀ R, ∃ w_acc rk_base T_base, ValidEvictAccWitness P K sC.base R w_acc ∧
      ValidSpurBase P ℓ Dh encPt sC.base g epExp R rk_base T_base ∧
      (inReceiveOnlyEpoch sC.base.mir R = false → spurBadList P encPt Dh R rk_base T_base
        (Proofs.Refinement.evictedSpurCandList P epExp w_acc (Proofs.Refinement.honestBeforeEpoch sC.base.honest
          (Proofs.Refinement.evictAccEpoch sC.base.mir R)))
        (epExp (sC.base.mir.epoch R)) = false))
    (hinw : inReceiveOnlyEpoch sC.base.mir Q = true) (hnoBob : SM.noBobSendInEpoch0 sC.base.mir Q = true)
    (hep : sC.base.mir.epMgmt 3 qep Q bad = some s₁) (hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true)
    (w_acc_Q : CryptoVerification.SpqrV1Sync.SendTotal.TopWitness P.C.F) (rk_base_Q : Ratchet.RootKey) (T_base_Q : Pt)
    (hw_acc_Q : ValidEvictAccWitness P K sC.base Q w_acc_Q)
      (hbase_Q : ValidSpurBase P ℓ Dh encPt sC.base g epExp Q rk_base_Q T_base_Q)
    (hno_coll : sendCoinCollBad Dh epExp (max (sC.base.mir.epoch .A) (sC.base.mir.epoch .B)) c_cka = false)
    (hno_spur_new : spurBadList P encPt Dh Q rk_base_Q T_base_Q
      (Proofs.Refinement.evictedSpurCandList P epExp w_acc_Q (Proofs.Refinement.honestBeforeEpoch sC.base.honest
        (Proofs.Refinement.evictAccEpoch sC.base.mir Q)))
      c_cka = false) :
    let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq c_cka (sC.base, g)
    let sC' := cxSend P Dh encPt encT idOf lam Q sC res.2.1 res.1
    EvictedSpurSimInvLazy P K Inv ℓ Dh encPt encT idOf lam qep q r' sC' res.2.2 := by
  intro res sC'
  obtain ⟨hrc0, hrc_coll⟩ :=
    sendCoinCollBad_eq_false_imp Dh epExp (max (sC.base.mir.epoch .A) (sC.base.mir.epoch .B)) hno_coll
  obtain ⟨hcx, hbase_pres⟩ :=
    simSendStep_inWin_preserves_simInvCXLazy P Inv ℓ Dh hDh encPt encT decT idOf hX hD hrt hid lam qep q r' r
    hS hq32 hr Q m₀ chal bad s₁ rq c_cka x₀ s_R sC g ec winBefore epExp hinv hinw hnoBob hep hsafeCh hrc0 hrc_coll
  set epExp' := Function.update epExp (sC.base.mir.epoch Q + 1) c_cka
  have hres_win : { res.2.2 with win := false } = res.2.2 := by
    have hw := hcx.hsim.hmeta.hwin_fig8
    revert hw
    cases res.2.2
    simp_all
  rcases c7_sendsIn_succ_of_inWin_true sC.base.mir Q hinw with ⟨_, hsends_succ⟩
  rcases c7_epMgmt_of_sendsIn_succ_true sC.base.mir 3 qep Q bad hsends_succ hep with ⟨hs₁_ep, _, _, _, _, _, _⟩
  obtain ⟨pq', salt, pqMsg, _, hspqr_send, _, _, _, _, hsim_eq⟩ :=
    simSendStep_expand_of_sameMeta P Inv ℓ Dh encPt encT idOf lam qep q r hS
      (Nat.zero_lt_of_lt hr) Q m₀ chal bad s₁ rq c_cka s_R sC.base g hinv.hsim.hmeta hep hsafeCh (hinv.hsim.hpqInv Q)
  have hbase : sC'.base = res.2.1 := c7_cxSend_base P Dh encPt encT idOf lam Q sC res.2.1 res.1
  have hres_2_1 : res.2.1 = _ := congrArg (·.2.1) hsim_eq
  rcases hbase_Q.1 hinw with ⟨_, hγ, _⟩
  obtain ⟨_, hc_aead⟩ :=
    lFig8_send_eq_lAead_inWin P ℓ Dh encPt encT idOf lam Q (g.st Q) (sC.base.mir.epoch Q +
    1) T_base_Q (hinv.hsim.hst_id Q) (congrArg (· + 1) (hinv.hsim.htcur Q)) hsends_succ hγ _ (chal.elim m₀ (fun m₁ =>
    if s_R.b then m₁ else m₀)) c_cka
  set c_new := ((lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).send (g.st Q)
    (⟨if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q, pqMsg,
    effectiveHkdfSalt32 salt, if Q ==
    Party.A && sC.base.unackA then P.addrAB else none⟩, chal.elim m₀ (fun m₁ => if s_R.b then m₁ else m₀)) c_cka).2
  have hhon' : sC'.base.honest = (LibsignalSim.toWire c_new, c_new) :: sC.base.honest := by
    rw [hbase, hres_2_1]
  have hpq' : sC'.base.pq = Function.update sC.base.pq Q pq' := by rw [hbase, hres_2_1]
  have hep' : sC'.base.mir.epoch = Function.update sC.base.mir.epoch Q (sC.base.mir.epoch Q + 1) := by
    rw [hbase, hres_2_1]
    exact hs₁_ep
  have hinwQ' : inReceiveOnlyEpoch sC'.base.mir Q = false := by
    unfold inReceiveOnlyEpoch
    rw [hep', Function.update_self, hsends_succ]
    rfl
  obtain ⟨hep_other, _, hmax_eq⟩ := inWin_true_epoch_other_eq hinv.hsim hinw hnoBob
  have hev_hon := evictAccEpoch_and_honestBeforeEpoch_new_epoch_send hinw hinwQ' hep' hhon' (congrArg (·.1.1) hc_aead)
    (by omega)
  have hreach_step : ∀ R, Corr.SpqrReachFrom (spqrV1SessionUniformCoins P.C.F K) (sC.base.pq R) (sC'.base.pq R) :=
    fun R => by
    rw [hpq']
    by_cases hRQ : R = Q <;>
      [(subst hRQ; rw [Function.update_self]; exact .send (.refl _) (hspqr_eq ▸ hspqr_send)); (rw [Function.update_of_ne hRQ]; exact .refl _)]
  have hw_acc_pres : ∀ R w_a, ValidEvictAccWitness P K sC.base R w_a → ValidEvictAccWitness P K sC'.base R w_a :=
    fun R w_a hw_a hge => by
    rw [(hev_hon R).1] at hge ⊢
    obtain ⟨w1, c1, h1, b1, p1, p2, s1, hmem, h2, h3, h4, h5, h6, h7⟩ := hw_a hge
    exact ⟨w1, c1, h1, b1, p1, p2, s1, hhon'.symm ▸ List.mem_cons_of_mem _ hmem, h2, h3, h4, h5, h6,
      Proofs.Refinement.spqrReachFrom_trans h7 (hreach_step R)⟩
  have hcand_eq : ∀ R w_a,
    Proofs.Refinement.evictedSpurCandList P epExp' w_a
    (Proofs.Refinement.honestBeforeEpoch sC.base.honest (Proofs.Refinement.evictAccEpoch sC.base.mir R)) =
      Proofs.Refinement.evictedSpurCandList P epExp w_a
        (Proofs.Refinement.honestBeforeEpoch sC.base.honest (Proofs.Refinement.evictAccEpoch sC.base.mir R)) :=
        fun R w_a =>
    evictedSpurCandList_congr_epExp P w_a _ fun wc hwc =>
      Function.update_of_ne (a := wc.2.1.1) (a' := sC.base.mir.epoch Q +
      1) (by have := (hinv.hsim.hhon wc (List.mem_filter.mp hwc).1).2.1; omega) c_cka epExp
  rw [← hres_win] at hcx hbase_pres
  refine ⟨x₀, _, _, winBefore, epExp', hcx, fun R => ?_⟩
  rcases party_eq_or_other Q R with rfl | rfl
  · refine ⟨w_acc_Q, rk_base_Q, T_base_Q, hw_acc_pres Q w_acc_Q hw_acc_Q, hbase_pres Q rk_base_Q T_base_Q hbase_Q,
      fun _ => ?_⟩
    dsimp only [epExp']
    rw [(hev_hon Q).2, hcand_eq Q w_acc_Q, hep', Function.update_self, Function.update_self]
    exact hno_spur_new
  · obtain ⟨w_acc_R, rk_b_R, T_b_R, hw_R, hb_R, hno_R⟩ := hspur_lazy Q.other
    refine ⟨w_acc_R, rk_b_R, T_b_R, hw_acc_pres Q.other w_acc_R hw_R, hbase_pres Q.other rk_b_R T_b_R hb_R,
      fun hinwR' => ?_⟩
    have hinwR : inReceiveOnlyEpoch sC.base.mir Q.other = false := by
      unfold inReceiveOnlyEpoch at hinwR' ⊢
      rwa [hep', Function.update_of_ne (Party.other_ne Q)] at hinwR'
    dsimp only [epExp']
    rw [(hev_hon Q.other).2, hcand_eq Q.other w_acc_R, hep', Function.update_of_ne (Party.other_ne Q),
      Function.update_of_ne (a := sC.base.mir.epoch Q.other) (a' := sC.base.mir.epoch Q + 1) (by omega)]
    exact hno_R hinwR

theorem kemFailSendStep_some_run_eq_bind_simSendStep
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (hr : 0 < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (rq : BitVec 512)
    (s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8)))
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (tr : KemFailTrackState P.C.F)
    (hg1 : (sC.base.stopped || sC.base.mir.win || !SM.noBobSendInEpoch0 sC.base.mir Q) = false)
    (hep : sC.base.mir.epMgmt 3 qep Q true = some s₁) (hg3 : (chal.isSome && !s₁.safeCh 3 Q) = false)
    (hg_win : g.win = false) (hmeta : SameMeta s_R sC.base g) (hpq : InvB Inv q r (sC.base.pq Q)) :
    (kemFailSendStep P K ℓ Dh encPt encT decT idOf lam qep Q m₀ chal (some rq)).run (sC, (g, false), tr) =
    (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_cka =>
      let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal true s₁ rq c_cka (sC.base, g)
      pure (res.1, (cxSend P Dh encPt encT idOf lam Q sC res.2.1 res.1, (res.2.2, false), stepKemFailSend P.C.F K tr Q rq))) := by
  have hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true := fun hch => by
    revert hg3
    rw [hch]
    cases s₁.safeCh 3 Q <;> simp
  unfold kemFailSendStep
  rw [stateT_run_get_bind_prod3]
  simp only [Option.isSome_some, hg1, Bool.false_eq_true, ↓reduceIte, hep, hg3, StateT.run_bind,
    StateT.run_monadLift, MonadLiftT.monadLift, map_eq_bind_pure_comp, Function.comp_apply, pure_bind, bind_assoc]
  refine bind_congr fun c_cka => ?_
  obtain ⟨pq', salt, pqMsg, _, _, hmk, _, _, hf8_eq, hsim_eq⟩ :=
    simSendStep_expand_of_sameMeta P Inv ℓ Dh encPt encT idOf lam qep q r hS hr Q m₀ chal true s₁ rq c_cka s_R
      sC.base g hmeta hep hsafeCh hpq
  rw [hmk]
  cases chal with
  | none =>
    simp only [Option.elim] at hf8_eq hsim_eq ⊢
    rw [probeHook_lift_transmitQuery_run]
    simp only [hg_win, Bool.false_eq_true, ↓reduceIte, SM.samIfNec, StateT.run_monadLift, MonadLiftT.monadLift,
      StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, hf8_eq, hsim_eq]
    rfl
  | some m₁ =>
    simp only [Option.elim] at hf8_eq hsim_eq ⊢
    rw [probeHook_lift_challQuery_run]
    simp only [hg_win, Bool.false_eq_true, ↓reduceIte, SM.samIfNec, StateT.run_monadLift, MonadLiftT.monadLift,
      StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, hf8_eq, hsim_eq]
    rfl

theorem kemFailSendStep_none_run_eq_bind_simSendStep
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (hr : 0 < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ))
    (s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8)))
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (tr : KemFailTrackState P.C.F)
    (hg1 : (sC.base.stopped || sC.base.mir.win || !SM.noBobSendInEpoch0 sC.base.mir Q) = false)
    (hep : sC.base.mir.epMgmt 3 qep Q false = some s₁) (hg3 : (chal.isSome && !s₁.safeCh 3 Q) = false)
    (hg_win : g.win = false) (hmeta : SameMeta s_R sC.base g) (hpq : InvB Inv q r (sC.base.pq Q)) :
    (kemFailSendStep P K ℓ Dh encPt encT decT idOf lam qep Q m₀ chal none).run (sC, (g, false), tr) =
    (($ᵗ BitVec 512 : ProbComp (BitVec 512)) >>= fun rq => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_cka =>
      let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal false s₁ rq c_cka (sC.base, g)
      pure (res.1, (cxSend P Dh encPt encT idOf lam Q sC res.2.1 res.1, (res.2.2, false), stepKemFailSend P.C.F K tr Q rq))) := by
  have hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true := fun hch => by
    revert hg3
    rw [hch]
    cases s₁.safeCh 3 Q <;> simp
  unfold kemFailSendStep
  rw [stateT_run_get_bind_prod3]
  simp only [Option.isSome_none, hg1, Bool.false_eq_true, ↓reduceIte, hep, hg3, StateT.run_bind,
    StateT.run_monadLift, MonadLiftT.monadLift, pure_bind, bind_assoc]
  refine bind_congr fun rq => ?_
  obtain ⟨pq', salt, pqMsg, _, hmk⟩ := mkPub_eq_some_of_spqrCLocal hS hr sC.base Q rq _ hpq
  rw [hmk]
  cases chal with
  | none =>
    dsimp only
    rw [probeHook_lift_transmitQuery_run]
    simp only [hg_win, Bool.false_eq_true, ↓reduceIte, SM.samIfNec, StateT.run_bind, StateT.run_monadLift,
      MonadLiftT.monadLift, bind_assoc, pure_bind]
    refine bind_congr fun c_cka => ?_
    obtain ⟨_, _, _,
      hf8_eq⟩ := f8_send_eq_some_of_sameMeta P ℓ Dh encPt encT idOf lam qep Q _ m₀ none c_cka false s₁ s_R
      sC.base g hmeta hep hsafeCh
    have hsim_eq := simSendStep_eq_of_mkPub_some P ℓ Dh encPt encT idOf lam qep Q m₀ none false s₁ rq c_cka
      sC.base g pq' _ _ hmk (congrArg Prod.fst hf8_eq)
    simp only [Option.elim] at hf8_eq hsim_eq ⊢
    simp only [hf8_eq, hsim_eq, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
    rfl
  | some m₁ =>
    dsimp only
    rw [probeHook_lift_challQuery_run]
    simp only [hg_win, Bool.false_eq_true, ↓reduceIte, SM.samIfNec, StateT.run_bind, StateT.run_monadLift,
      MonadLiftT.monadLift, bind_assoc, pure_bind]
    refine bind_congr fun c_cka => ?_
    obtain ⟨_, _, _,
      hf8_eq⟩ := f8_send_eq_some_of_sameMeta P ℓ Dh encPt encT idOf lam qep Q _ m₀
      (some m₁) c_cka false s₁ s_R sC.base g hmeta hep hsafeCh
    have hsim_eq := simSendStep_eq_of_mkPub_some P ℓ Dh encPt encT idOf lam qep Q m₀
      (some m₁) false s₁ rq c_cka sC.base g pq' _ _ hmk (congrArg Prod.fst hf8_eq)
    simp only [Option.elim] at hf8_eq hsim_eq ⊢
    simp only [hf8_eq, hsim_eq, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
    rfl

/-- On a new sending epoch, `kemFailSendStep` preserves `EvictedSpurHistSimInvLazy` outside
`spurBadList` and `sendCoinCollBad`. -/
theorem kemFailSendStep_new_epoch_preserves_evictedSpurHistSimInvLazy_of_good_coin
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem)
    (hspqr_eq : P.spqr = spqrV1SessionUniformCoins P.C.F K)
    (Inv : ℕ → List (BitVec 8) → Prop)
    (hInv_top : ∀ n pq, Inv n pq → CryptoVerification.SpqrV1Sync.SendTotal.TopState P.C.F K pq)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (lam : Pt) (qep q r' r w_rem : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32) (hr : r' < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r_coin : Option (BitVec 512))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (tr : KemFailTrackState P.C.F)
    (hInv : EvictedSpurHistSimInvLazy P K Inv ℓ Dh encPt encT idOf lam qep q r w_rem sC g)
    (hinw : inReceiveOnlyEpoch sC.base.mir Q = true) :
    (∀ z ∈ support ((kemFailSendStep P K ℓ Dh encPt encT decT idOf lam qep Q m₀ chal r_coin).run (sC, (g, false), tr)),
      z.1 = none ∧ z.2.1 = sC ∧ z.2.2.1 = (g,
        false) ∧ EvictedSpurHistSimInvLazy P K Inv ℓ Dh encPt encT idOf lam qep q r' w_rem z.2.1 z.2.2.1.1) ∨
    (0 < w_rem ∧ ∃ (s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (rk_base : Ratchet.RootKey) (T_base : Pt)
        (L : List (List (BitVec 8) × Salt × BitVec 256)) (epExp : ℕ → BitVec 256),
        g.win = false ∧ (sC.base.stopped || sC.base.mir.win || !SM.noBobSendInEpoch0 sC.base.mir Q) = false ∧
        sC.base.mir.epMgmt 3 qep Q r_coin.isSome = some s₁ ∧ (chal.isSome && !s₁.safeCh 3 Q) = false ∧
        L.length ≤ q ∧ max (sC.base.mir.epoch .A) (sC.base.mir.epoch .B) ≤ qep ∧
        ∀ rq c_cka, (spurBadList P encPt Dh Q rk_base T_base L c_cka || sendCoinCollBad Dh epExp (max
          (sC.base.mir.epoch .A) (sC.base.mir.epoch .B)) c_cka) = false →
          let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal r_coin.isSome s₁ rq c_cka (sC.base, g)
          let sC' := cxSend P Dh encPt encT idOf lam Q sC res.2.1 res.1
          EvictedSpurHistSimInvLazy P K Inv ℓ Dh encPt encT idOf lam qep q r' (w_rem - 1) sC' res.2.2) := by
  obtain ⟨x₀, s_R, ec, winBefore, epExp, hinv, hspur_lazy⟩ := hInv.2
  have hmono := evictedSpurHistSimInvLazy_mono_r hInv (Nat.le_of_lt hr)
  by_cases hg_win : g.win = true
  · exact Or.inl fun z hz =>
      let ⟨h1, h2, h3⟩ :=
      kemFailSendStep_of_fig8_win P K ℓ Dh encPt encT decT idOf lam qep Q m₀ chal r_coin sC g tr hg_win z hz; ⟨h1,
      h2, h3, h2.symm ▸ (congrArg Prod.fst h3).symm ▸ hmono⟩
  have hg_win_f := Bool.eq_false_iff.mpr hg_win
  have hg_clear : { g with win := false } = g := by
    cases g
    simp_all
  rw [hg_clear] at hinv hspur_lazy
  by_cases hg1 : (sC.base.stopped || sC.base.mir.win || !SM.noBobSendInEpoch0 sC.base.mir Q) = true
  · exact Or.inl fun z hz => by
      rw [kemFailSendStep_run_of_guard_fail P K ℓ Dh encPt encT decT idOf lam qep Q m₀ chal r_coin sC (g,
        false) tr (Or.inl hg1), support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, rfl, rfl, hmono⟩
  have hg1_f := Bool.eq_false_iff.mpr hg1
  have hnoBob : SM.noBobSendInEpoch0 sC.base.mir Q = true := by
    revert hg1_f
    cases sC.base.stopped <;> cases sC.base.mir.win <;> cases SM.noBobSendInEpoch0 sC.base.mir Q <;> simp
  rcases hep : sC.base.mir.epMgmt 3 qep Q r_coin.isSome with _ | s₁
  · exact Or.inl fun z hz => by
      rw [kemFailSendStep_run_of_guard_fail P K ℓ Dh encPt encT decT idOf lam qep Q m₀ chal r_coin sC (g,
        false) tr (Or.inr (Or.inl hep)), support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, rfl, rfl, hmono⟩
  · by_cases hg3 : (chal.isSome && !s₁.safeCh 3 Q) = true
    · exact Or.inl fun z hz => by
        rw [kemFailSendStep_run_of_guard_fail P K ℓ Dh encPt encT decT idOf lam qep Q m₀ chal r_coin sC (g,
          false) tr (Or.inr (Or.inr ⟨s₁, hep, hg3⟩)), support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨rfl, rfl, rfl, hmono⟩
    have hg3_f := Bool.eq_false_iff.mpr hg3
    have hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true := fun hch => by
      revert hg3_f
      rw [hch]
      cases s₁.safeCh 3 Q <;> simp
    obtain ⟨w_acc_Q, rk_base_Q, T_base_Q, hw_acc_Q, hbase_Q, _⟩ := hspur_lazy Q
    set L := Proofs.Refinement.evictedSpurCandList P epExp w_acc_Q
      (Proofs.Refinement.honestBeforeEpoch sC.base.honest (Proofs.Refinement.evictAccEpoch sC.base.mir Q))
    have hL_len : L.length ≤ q := by
      have := Proofs.Refinement.evictedSpurCandList_length_le P epExp w_acc_Q
        (Proofs.Refinement.honestBeforeEpoch sC.base.honest (Proofs.Refinement.evictAccEpoch sC.base.mir Q))
      have := List.length_filter_le (fun wc : List (BitVec 8) × Fig8C Pt => decide (wc.2.1.1 <
        Proofs.Refinement.evictAccEpoch sC.base.mir Q)) sC.base.honest
      have := hinv.hsim.hhon_len
      dsimp only [L, Proofs.Refinement.honestBeforeEpoch] at *
      omega
    rcases c7_sendsIn_succ_of_inWin_true sC.base.mir Q hinw with ⟨_, hsends_succ⟩
    rcases c7_epMgmt_of_sendsIn_succ_true sC.base.mir 3 qep Q r_coin.isSome hsends_succ hep with ⟨hs₁_ep, _,
      _, _, _, _, hep_le_qep⟩
    have hw_pos : 0 < w_rem :=
      lt_of_lt_of_le
      (remSendEpochs_new_send_epoch qep sC.base.mir s₁ Q hsends_succ hep_le_qep
      (hinv.hsim.hep_le Q.other) hs₁_ep).1 hInv.1.hw_rem
    refine Or.inr ⟨hw_pos, s₁, rk_base_Q, T_base_Q, L, epExp, hg_win_f, hg1_f, rfl, hg3_f, hL_len,
      max_le (hinv.hsim.hep_le .A) (hinv.hsim.hep_le .B), fun rq c_cka hgood => ?_⟩
    rcases Bool.or_eq_false_iff.mp hgood with ⟨hno_spur_new, hno_coll⟩
    obtain ⟨pq', salt, pqMsg, _, hspqr_send, _, _, _, _, hsim_eq⟩ :=
      simSendStep_expand_of_sameMeta P Inv ℓ Dh encPt encT idOf lam qep q r hS
        (Nat.zero_lt_of_lt hr) Q m₀ chal r_coin.isSome s₁ rq c_cka s_R sC.base g hinv.hsim.hmeta hep hsafeCh
        (hinv.hsim.hpqInv Q)
    set res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal r_coin.isSome s₁ rq c_cka (sC.base, g)
    set sC' := cxSend P Dh encPt encT idOf lam Q sC res.2.1 res.1
    have hbase : sC'.base = res.2.1 := c7_cxSend_base P Dh encPt encT idOf lam Q sC res.2.1 res.1
    have hres_2_1 : res.2.1 = _ := congrArg (·.2.1) hsim_eq
    rcases hbase_Q.1 hinw with ⟨_, hγ, _⟩
    obtain ⟨seed, hc_aead⟩ :=
      lFig8_send_eq_lAead_inWin P ℓ Dh encPt encT idOf lam Q (g.st Q) (sC.base.mir.epoch Q +
      1) T_base_Q (hinv.hsim.hst_id Q) (congrArg (· + 1) (hinv.hsim.htcur Q)) hsends_succ hγ _ (chal.elim m₀ (fun m₁ =>
      if s_R.b then m₁ else m₀)) c_cka
    rcases hinv.hsim.hpqInv Q with ⟨n_pq, _, hI_pq⟩
    rcases hInv_top n_pq (sC.base.pq Q) hI_pq with ⟨w_top, hw_top⟩
    have hsender : Party.senderOf (sC.base.mir.epoch Q + 1) = Q := by
      cases Q <;> simp [Party.sendsIn, Party.senderOf] at hsends_succ ⊢ <;> omega
    have hnew := evictedSpurHistGameInv_send_new_epoch hspqr_eq hInv.1 hsender hspqr_send (by rw [hbase, hres_2_1])
      (by rw [hbase, hres_2_1, ← hc_aead])
      (fun R t' ht' => by rwa [hbase, hres_2_1] at ht') hw_top
      (lAead_enc_parse_pqRatchet P ℓ encT idOf hrt Q sC.base.unackA (sC.base.pq Q) pq' rq salt seed 1
        (sC.base.mir.epoch Q + 1) (Dh.dh c_cka Dh.base) _ (chal.elim m₀ (fun m₁ =>
        if s_R.b then m₁ else m₀)) rfl hspqr_send)
      (fun w₀ c₀ hmem hsender₀ => Nat.le_succ_of_le (hsender₀ ▸ (hinv.hsim.hhon (w₀, c₀) hmem).2.2.2))
      hsends_succ hep_le_qep (hinv.hsim.hep_le Q.other) (by rw [hbase, hres_2_1]; exact hs₁_ep)
    exact ⟨hnew.2, simSendStep_new_epoch_preserves_evictedSpurSimInvLazy P K hspqr_eq Inv ℓ Dh hDh encPt encT
      decT idOf hX hD hrt hid lam qep q r' r hS hq32 hr Q m₀ chal r_coin.isSome s₁ rq c_cka x₀ s_R sC g ec
      winBefore epExp hinv hspur_lazy hinw hnoBob hep hsafeCh w_acc_Q rk_base_Q T_base_Q hw_acc_Q hbase_Q
      hno_coll hno_spur_new⟩

omit [DecidableEq Pt] [SampleableType Pt] in
theorem lFig8_receive_knownChain_accept {PQ PQC : Type}
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Q : Party) (st : Fig8St Pt) (epQ : ℕ) (g : GhostChain) (v : RatchetReceiverState (BitVec 256) (BitVec 256))
    (hst_id : st.id = Q) (htcur : st.tcur = epQ) (hg_ep_le : g.epoch ≤ epQ) (hrecv : Q.sendsIn g.epoch = false)
    (hvR : st.vR g.epoch = some v) (hsync : ChainSync g v) (ctr : BitVec 32) (hrej : g.rejects (ctr.toNat + 1) = false)
    (T? : Option Pt) (pay : LibsignalCiphertextWithSalt32)
    {st' : Fig8St Pt} {t' i' : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hrec : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive st ((g.epoch, T?), (ctr.toNat + 1,
      pay)) = some (st', t', i', pm)) :
    t' = g.epoch ∧ i' = ctr.toNat + 1 ∧ ∃ v', st' = { st with vR := Function.update st.vR g.epoch (some v') } ∧
      ChainSync (g.accept (ctr.toNat + 1)) v' := by
  let r_dummy : RatchetState :=
    { rootKey := 0, senderChain := none, receiverChains := [⟨dummyKey, none, []⟩], previousCounter := 0, maxForwardJumps := 25000 }
  rcases exec_consumeMessageKey_accepts P.C.F r_dummy 0 dummyKey ctr .whisper rfl rfl hsync hrej with ⟨key, v',
    _, hsync', hfs⟩
  unfold lFig8 SM.Construction.scheme SM.Construction.receive lFS at hrec
  dsimp only at hrec
  have hcond1 : (st.id.sendsIn g.epoch || decide (st.tcur + 1 < g.epoch)) = false := by
    rw [hst_id, hrecv, htcur]
    simp only [Bool.false_or, decide_eq_false_iff_not]
    omega
  simp only [hcond1, show g.epoch ≠ st.tcur + 1 by omega, Bool.false_eq_true, ↓reduceIte, hvR] at hrec
  rw [hfs ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)) (g.epoch, T?) pay] at hrec
  cases hdec : ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).dec key (ctr.toNat + 1,
    (g.epoch, T?)) pay with
  | none => simp [hdec] at hrec
  | some pm₀ =>
    simp only [hdec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
    rcases hrec with ⟨hst', ht', hi', _⟩
    exact ⟨ht'.symm, hi'.symm, v', hst'.symm, hsync'⟩

omit [DecidableEq Pt] [SampleableType Pt] in
theorem lFig8_receive_newChain_accept {PQ PQC : Type}
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Q : Party) (st : Fig8St Pt) (epQ : ℕ) (x_prev : BitVec 256) (srk : PublicKey)
    (hst_id : st.id = Q) (htcur : st.tcur = epQ) (hrecv : Q.sendsIn (epQ + 1) = false) (hγ : st.γ = .exp x_prev)
    (ctr : BitVec 32) (hrej : (GhostChain.mk (some srk) (epQ + 1) 0 []).rejects (ctr.toNat + 1) = false)
    (T : Pt) (pay : LibsignalCiphertextWithSalt32)
    {st' : Fig8St Pt} {t' i' : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hrec : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive st ((epQ + 1, some T), (ctr.toNat + 1,
      pay)) = some (st', t', i', pm)) :
    let p₁ := (rootPRNG P.C.F encPt).up st.root (Dh.dh x_prev T)
    let g_init : GhostChain := ⟨some srk, epQ + 1, 0, []⟩
    t' = epQ + 1 ∧ i' = ctr.toNat + 1 ∧ ∃ v', st' =
      { st with root := p₁.1, vR := Function.update st.vR (epQ + 1) (some v'), γ := .pub T, tcur := epQ + 1 } ∧
      ChainSync (g_init.accept (ctr.toNat + 1)) v' := by
  intro p₁ g_init
  let r_dummy : RatchetState :=
    { rootKey := 0, senderChain := none, receiverChains := [⟨dummyKey, none, []⟩], previousCounter := 0, maxForwardJumps := 25000 }
  let v_init : RatchetReceiverState (BitVec 256) (BitVec 256) := ⟨p₁.2, 0, []⟩
  rcases exec_consumeMessageKey_accepts P.C.F r_dummy 0 dummyKey ctr .whisper rfl rfl (ChainSync.init (some srk) (epQ +
    1) p₁.2) hrej with ⟨key, v', _, hsync', hfs⟩
  unfold lFig8 SM.Construction.scheme SM.Construction.receive lFS dhScheme at hrec
  dsimp only at hrec
  rw [show (st.id.sendsIn (epQ + 1) || decide (st.tcur + 1 < epQ + 1)) = false by rw [hst_id, hrecv, htcur]; simp, htcur] at hrec
  have hv_init_eq : (FSAEAD.fromAEADPRG ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec))
    (lChainPRG P.C.F) 25000).initReceiver ((rootPRNG P.C.F encPt).up st.root (Dh.dh x_prev T)).2 = v_init := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, hγ, hv_init_eq, Function.update_self] at hrec
  rw [hfs ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)) (epQ + 1, some T) pay] at hrec
  cases hdec : ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).dec key (ctr.toNat + 1,
    (epQ + 1, some T)) pay with
  | none => simp [hdec] at hrec
  | some pm₀ =>
    simp only [hdec, Option.map_some, Option.some.injEq, Prod.mk.injEq, Function.update_idem] at hrec
    rcases hrec with ⟨hst', ht', hi', _⟩
    exact ⟨ht'.symm, hi'.symm, v', hst'.symm, hsync'⟩

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem lFS_receive_idx_eq (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {v : FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)}
    {a : Header Pt} {e : ℕ × LibsignalCiphertextWithSalt32}
    {x : FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256) × ℕ × (LibsignalMsgPublicPart × Plain ℓ)}
    (hrecv : (lFS C codec ℓ encT idOf 25000).receive v a e = some x) : x.2.1 = e.1 := by
  rcases e with ⟨i, ct⟩
  unfold lFS FSAEAD.fromAEADPRG at hrecv
  dsimp only at hrecv
  rcases hlk : v.skippedKeys.lookup i with _ | key
  · rw [hlk] at hrecv
    dsimp only at hrecv
    split_ifs at hrecv
    rw [Option.map_eq_some_iff] at hrecv
    rcases hrecv with ⟨_, _, rfl⟩
    rfl
  · rw [hlk, Option.map_eq_some_iff] at hrecv
    rcases hrecv with ⟨_, _, rfl⟩
    rfl

theorem evalCK_some_some_epoch_idx_eq
    {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) (w : List (BitVec 8)) (c c' : Fig8C Pt)
    {t i : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (heval : predictReceiveWithSnapshots (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
      (fs := lFS P.C P.codec ℓ encT idOf 25000) P sC Q w c c' = some (some (t, i, pm))) :
    t = c'.1.1 ∧ i = c'.2.1 := by
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  unfold predictReceiveWithSnapshots predictReceive at heval
  rcases hk : Kept.eval (fig := fig) (fs := fs) c' (sC.kept Q) with _ | r_k
  · rw [hk] at heval
    rcases hs : sentEval (fs := fs) sC.sent c c' with _ | r_s
    · rw [hs] at heval
      simp only [Option.orElse_none, Option.map_eq_some_iff] at heval
      rcases heval with ⟨seed, _, hdec⟩
      unfold kDecryptFig8 at hdec
      split at hdec <;> [simp only [Option.some.injEq, Prod.mk.injEq] at hdec; cases hdec]
      exact ⟨hdec.1.symm, hdec.2.1.symm⟩
    · rw [hs] at heval
      cases heval
      unfold sentEval at hs
      simp only [Option.map_eq_some_iff] at hs
      rcases hs with ⟨_, _, _, hfs, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, hpair2⟩
      rcases Prod.mk.inj hpair2 with ⟨rfl, _⟩
      exact ⟨rfl, lFS_receive_idx_eq P.C P.codec ℓ encT idOf hfs⟩
  · rw [hk] at heval
    cases heval
    unfold Kept.eval at hk
    rcases hfull : (sC.kept Q).full with _ | st
    · rw [hfull] at hk
      simp only [Option.map_eq_some_iff] at hk
      rcases hk with ⟨_, _, _, hfs, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, hpair2⟩
      rcases Prod.mk.inj hpair2 with ⟨rfl, _⟩
      exact ⟨rfl, lFS_receive_idx_eq P.C P.codec ℓ encT idOf hfs⟩
    · rw [hfull] at hk
      simp only [Option.some.injEq, Option.map_eq_some_iff] at hk
      rcases hk with ⟨⟨_, _, _, _⟩, hrcv, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, hpair2⟩
      rcases Prod.mk.inj hpair2 with ⟨rfl, _⟩
      exact lFig8_receive_epoch_idx_eq Dh encPt P.C P.codec ℓ encT idOf lam st c' hrcv

omit [DecidableEq Pt] [SampleableType Pt] in
theorem simInvCLazy_inject_amb_reject
    {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    (P : Params PQ PQC) (Inv : PQ → Prop) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (qep q r : ℕ) (hr : 0 < r) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))) (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCLazy P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    {w0 : Bool} (hw0 : w0 = false) :
    let winBefore' := fun j => if j = s.amb then w0 else winBefore j
    SimInvCLazy P Inv ℓ Dh encPt encT qep q (r - 1) x₀ s_R { s with amb := s.amb + 1 } s_fig8 ec winBefore' epExp :=
  { hinv with
    hmeta := ⟨hinv.hmeta.hb, hinv.hmeta.hwin_R, hinv.hmeta.hwin_mir, hinv.hmeta.hwin_fig8, hinv.hmeta.hstop,
      hinv.hmeta.hepoch_R, hinv.hmeta.hepoch_fig8, hinv.hmeta.hidx_R, hinv.hmeta.hidx_fig8, hinv.hmeta.htL_R,
      hinv.hmeta.htL_fig8, hinv.hmeta.hchall_R, hinv.hmeta.hchall_fig8, hinv.hmeta.hcomp_R, hinv.hmeta.hcomp_fig8,
      hinv.hmeta.hcorrs_R, hinv.hmeta.hcorrs_fig8, hinv.hmeta.hmaxAcc_R, hinv.hmeta.hmaxAcc_fig8, hinv.hmeta.htrans_R, hinv.hmeta.htrans_fig8⟩
    hwinBefore := fun j hj => by
      dsimp only at hj ⊢
      by_cases h0 : j = s.amb <;> [simp [h0, hw0]; (simp only [h0, ↓reduceIte]; exact hinv.hwinBefore j (by omega))]
    hamb := by
      have := hinv.hamb
      dsimp only
      omega
    hamb_strict := fun hpos => by
      have := hinv.hamb_strict hpos
      dsimp only
      omega
    hidx_le := fun R => by
      have := hinv.hidx_le R
      dsimp only
      omega
    hhon_len := by have := hinv.hhon_len; dsimp only; omega }

omit [DecidableEq Pt] [SampleableType Pt] in
theorem simInvCXLazy_inject_amb_reject
    {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q r : ℕ) (hr : 0 < r) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {w0 : Bool} (hw0 : w0 = false) :
    let winBefore' := fun j => if j = sC.base.amb then w0 else winBefore j
    SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R
      { sC with base := { sC.base with amb := sC.base.amb + 1 } } s_fig8 ec winBefore' epExp :=
  let hsimr := simInvCLazy_inject_amb_reject P
    (InvB Inv q r) ℓ Dh encPt encT qep q r hr x₀ s_R sC.base s_fig8 ec winBefore epExp hinv.hsim hw0
  { hsim := { hsimr with hpqInv := fun R => InvB.mono (Nat.sub_le r 1) (hsimr.hpqInv R) }, huniq := hinv.huniq,
    hkept := ⟨hinv.hkept.hfull, hinv.hkept.hrs, hinv.hkept.hvR⟩, hidx := hinv.hidx, hsync := hinv.hsync }

theorem simInvCLazy_inject_known_accept
    {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    (P : Params PQ PQC) (Inv : PQ → Prop) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (qep q r : ℕ) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))) (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCLazy P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (ci : ℕ) (g : GhostChain) (i : ℕ) (pq' : PQ) (hg_elem : (s.chains Q)[ci]? = some g)
    (v' : RatchetReceiverState (BitVec 256) (BitVec 256)) (hsync' : ChainSync (g.accept i) v')
    (pos : SM.Pos) (hpos_ep : pos.epoch = g.epoch) (hpq' : Inv pq') :
    let st' : Fig8St Pt := { (s_fig8.st Q) with vR := Function.update (s_fig8.st Q).vR g.epoch (some v') }
    let mir' := s.mir.accept Q () pos
    let s' : SimState PQ Pt ℓ :=
      { s with mir := mir', pq := Function.update s.pq Q pq', unackA := s.unackA && Q != Party.A, chains := Function.update s.chains Q ((s.chains Q).modify ci (·.accept i)) }
    let s_fig8' := s_fig8.accept Q st' pos
    let s_R' := s_R.accept Q (expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' Q st' (ec Q)) pos
    SimInvCLazy P Inv ℓ Dh encPt encT qep q (r - 1) x₀ s_R' s' s_fig8' ec winBefore epExp := by
  intro st' mir' s' s_fig8' s_R'
  have hg_mem : g ∈ s.chains Q := List.mem_of_getElem? hg_elem
  rcases hinv.hchains_sync Q g hg_mem with ⟨hg_ep_le, hrecv, hg_key_sync, _⟩
  have hmir_ep : mir'.epoch = s.mir.epoch := WP2A.I3.accept_epoch_eq_of_le s.mir Q () pos (hpos_ep ▸ hg_ep_le)
  have hinWin_eq : ∀ R, inReceiveOnlyEpoch mir' R = inReceiveOnlyEpoch s.mir R := fun R => by
    unfold inReceiveOnlyEpoch
    rw [hmir_ep]
  have hmod_set := modify_eq_set_of_getElem? (s.chains Q) ci g (·.accept i) hg_elem
  have hchains_ep : ∀ R, (s'.chains R).map (·.epoch) = (s.chains R).map (·.epoch) := fun R => by
    dsimp only [s']
    by_cases hR : R = Q
    · subst hR
      rw [Function.update_self, hmod_set]
      exact map_epoch_set_accept _ ci g i hg_elem
    · rw [Function.update_of_ne hR]
  have hnodup : ((s.chains Q).map (·.epoch)).Nodup := by
    cases Q <;> [exact hinv.hchainsA_ep ▸ epListA_nodup _; exact hinv.hchainsB_ep ▸ epListB_nodup _]
  exact
    { hmeta := by
        have hs'_eq : s' = { mir := s.mir.accept Q () pos, pq := Function.update s.pq Q pq', pn := s.pn, unackA := s.unackA && Q != Party.A, honest := s.honest, chains := Function.update s.chains Q ((s.chains Q).modify ci (·.accept i)), amb := s.amb, stopped := false } := by
          dsimp only [s', mir']
          rw [hinv.hmeta.hstop]
        rw [hs'_eq]
        exact hinv.hmeta.accept_preserves Q _ st' pos _ _ _ _ _ _
      hcomp := comp_healedBy_false_accept s.mir 3 Q () pos hinv.hcomp
      hec := fun R hR => hinv.hec R (hinWin_eq R ▸ hR)
      hwinBefore := hinv.hwinBefore
      hamb := by
        dsimp only [s']
        have := hinv.hamb
        omega
      hamb_strict := fun hpos => by
        dsimp only [s'] at hpos ⊢
        rw [hmir_ep] at hpos
        have := hinv.hamb_strict hpos
        omega
      hidx_le := fun R => by
        dsimp only [s', mir', SM.GameState.accept, SM.GameState.delete]
        have := hinv.hidx_le R
        omega
      hhon_len := by
        dsimp only [s']
        have := hinv.hhon_len
        omega
      hep_le := fun R => by
        dsimp only [s']
        rw [hmir_ep]
        exact hinv.hep_le R
      hep_adj := fun R => by
        dsimp only [s']
        rw [hinWin_eq R, hmir_ep]
        exact hinv.hep_adj R
      hst_R := fun R => by
        dsimp only [s_R', s_fig8', SM.GameState.accept, SM.GameState.delete]
        by_cases hR : R = Q
        · subst hR
          simp [Function.update_self]
        · simp only [Function.update_of_ne hR]
          rw [hinv.hst_R R]
          unfold expectedGhost
          have hresolve_R : (resolveSim (encT (Dh.dh x₀ Dh.base)) s').chains R = (resolveSim (encT
            (Dh.dh x₀ Dh.base)) s).chains R := by
            unfold resolveSim resolveSpkChains
            cases R <;> cases Q <;> first | contradiction | simp [s']
          have hunack_R : (R == Party.A && s'.unackA) = (R == Party.A && s.unackA) := by
            cases R <;> cases Q <;> first | contradiction | simp [s']
          have htoGhost_R : toGhost P (resolveSim (encT (Dh.dh x₀ Dh.base)) s') R (s_fig8.st R) = toGhost P (resolveSim
            (encT (Dh.dh x₀ Dh.base)) s) R (s_fig8.st R) := by
            unfold toGhost
            simp only [resolveSim_mir, resolveSim_pn, resolveSim_unackA, resolveSim_pq, hunack_R, hresolve_R]
            dsimp only [s']
            simp [congrFun hmir_ep R, Function.update_of_ne hR]
          dsimp only [s']
          rw [hinWin_eq R, htoGhost_R]
          rfl
      hst_id := fun R => by
        dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete]
        by_cases hR : R = Q <;> [(subst hR; simp [Function.update_self, st', hinv.hst_id R]); simp [Function.update_of_ne hR, hinv.hst_id R]]
      htcur := fun R => by
        dsimp only [s_fig8', s', SM.GameState.accept, SM.GameState.delete]
        rw [hmir_ep]
        by_cases hR : R = Q <;> [(subst hR; simp [Function.update_self, st', hinv.htcur R]); simp [Function.update_of_ne hR, hinv.htcur R]]
      hepExp0 := hinv.hepExp0
      hspur := fun R => by
        rcases hinv.hspur R with ⟨rk, T, h1, h2⟩
        refine ⟨rk, T, fun hinw => ?_,
          fun hn => ?_⟩ <;> (rw [hinWin_eq R] at *; dsimp only [s_fig8', s']; rw [hmir_ep]; dsimp only [mir', SM.GameState.accept, SM.GameState.delete])
        · by_cases hR : R = Q <;> [(subst hR; simpa [Function.update_self, st'] using h1 hinw); simpa [Function.update_of_ne hR] using h1 hinw]
        · by_cases hR : R = Q <;> [(subst hR; simpa [Function.update_self, st'] using h2 hn); simpa [Function.update_of_ne hR] using h2 hn]
      hchainsA := by
        dsimp only [s']
        rw [hmir_ep]
        cases Q <;> [exact (by rw [Function.update_self, hmod_set]; exact chainsEpochInvA_set_accept hinv.hchainsA ci g i hg_elem); exact (by rw [Function.update_of_ne (by decide)]; exact hinv.hchainsA)]
      hchainsA_ep := by
        rw [hchains_ep .A]
        dsimp only [s']
        rw [hmir_ep]
        exact hinv.hchainsA_ep
      hchainsB_ep := by
        rw [hchains_ep .B]
        dsimp only [s']
        rw [hmir_ep]
        exact hinv.hchainsB_ep
      hchainsB_none := fun g₀ hg₀ => by
        dsimp only [s'] at hg₀
        cases Q
        · rw [Function.update_of_ne (by decide)] at hg₀
          exact hinv.hchainsB_none g₀ hg₀
        · rw [Function.update_self, hmod_set] at hg₀
          rcases List.mem_or_eq_of_mem_set hg₀ with h0 | rfl <;> [exact hinv.hchainsB_none g₀ h0; (rw [accept_key]; exact hinv.hchainsB_none g hg_mem)]
      hcorrB0 := by
        dsimp only [s', mir']
        exact hcorrB0_accept_modify hinv.hcorrB0
      hchains_sync := fun R g₀ hg₀ => by
        dsimp only [s', s_fig8', SM.GameState.accept, SM.GameState.delete] at hg₀ ⊢
        rw [hmir_ep]
        by_cases hR : R = Q
        · subst hR
          rw [Function.update_self, hmod_set] at hg₀
          simp only [Function.update_self, st']
          rcases List.mem_iff_getElem?.mp hg₀ with ⟨j, hj⟩
          have hj_lt : j < (s.chains R).length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
          by_cases hj_ci : j = ci
          · subst hj_ci
            rw [List.getElem?_set_self hj_lt, Option.some.injEq] at hj
            subst hj
            rw [accept_epoch, accept_key]
            exact ⟨hg_ep_le, hrecv, hg_key_sync, v', by simp [Function.update_self], hsync'⟩
          · rw [List.getElem?_set_ne (Ne.symm hj_ci)] at hj
            rcases hinv.hchains_sync R g₀ (List.mem_of_getElem? hj) with ⟨h1, h2, h3, v₀, hv₀, hsync₀⟩
            exact ⟨h1, h2, h3,
              v₀, by rw [Function.update_of_ne (nodup_distinct_epoch hnodup hg_elem j hj_lt hj_ci g₀ hj), hv₀], hsync₀⟩
        · rw [Function.update_of_ne hR] at hg₀
          simp only [Function.update_of_ne hR]
          exact hinv.hchains_sync R g₀ hg₀
      hhon := fun wc hwc => by
        dsimp only [s'] at hwc ⊢
        rw [hmir_ep]
        exact hinv.hhon wc hwc
      htrans_hon := fun rec_f hrec => hinv.htrans_hon rec_f (List.mem_of_mem_filter hrec)
      hcoll := fun t₁ t₂ ht₁ ht₂ hdh => hinv.hcoll t₁ t₂ (hmir_ep ▸ ht₁) (hmir_ep ▸ ht₂) hdh
      hpqInv := fun R => by dsimp only [s']; by_cases hR : R = Q <;> [(subst hR; simp [Function.update_self, hpq']); simp [Function.update_of_ne hR, hinv.hpqInv R]] }

theorem simInvCXLazy_inject_known_accept
    {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q r : ℕ) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (Q : Party) (ci : ℕ) (g : GhostChain) (i : ℕ) (pq' : PQ) (hg_elem : (sC.base.chains Q)[ci]? = some g)
    (v' : RatchetReceiverState (BitVec 256) (BitVec 256)) (hsync' : ChainSync (g.accept i) v')
    (pos : SM.Pos) (hpos_ep : pos.epoch = g.epoch) (hpq' : InvB Inv q r pq')
    (s' : SimState PQ Pt ℓ) (hs' : s' =
      { sC.base with mir := sC.base.mir.accept Q () pos, pq := Function.update sC.base.pq Q pq', unackA := sC.base.unackA && Q != Party.A, chains := Function.update sC.base.chains Q ((sC.base.chains Q).modify ci (·.accept i)) })
    (s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hs_fig8' : s_fig8' =
      s_fig8.accept Q { (s_fig8.st Q) with vR := Function.update (s_fig8.st Q).vR g.epoch (some v') } pos)
    (s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (hs_R' : s_R' = s_R.accept Q (expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' Q
      { (s_fig8.st Q) with vR := Function.update (s_fig8.st Q).vR g.epoch (some v') } (ec Q)) pos)
    (kept' : Party → Kept Pt) (hkept' : KeptInv P Dh encPt encT idOf lam { sC with base := s', kept := kept' } s_fig8')
    (hsync8' : EpochSync P Dh encPt encT idOf s'.honest sC.sent sC.snaps s_fig8' epExp) :
    SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R'
      { sC with base := s', kept := kept' } s_fig8' ec winBefore epExp := by
  subst hs' hs_fig8' hs_R'
  have hsimr := simInvCLazy_inject_known_accept P
    (InvB Inv q r) ℓ Dh encPt encT qep q r x₀ s_R sC.base s_fig8 ec winBefore epExp hinv.hsim Q ci g i pq'
    hg_elem v' hsync' pos hpos_ep hpq'
  have hmir_ep := WP2A.I3.accept_epoch_eq_of_le sC.base.mir Q () pos
    (hpos_ep ▸ (hinv.hsim.hchains_sync Q g (List.mem_of_getElem? hg_elem)).1)
  exact ⟨{ hsimr with hpqInv := fun R => InvB.mono (Nat.sub_le r 1) (hsimr.hpqInv R) }, hinv.huniq, hkept',
    fun wc hwc hep => hinv.hidx wc hwc (hmir_ep ▸ hep), hsync8'⟩

theorem epochSync_recv_new_lazy
    {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q r : ℕ) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (Q : Party) (w : List (BitVec 8)) (c c' : Fig8C Pt) (hmem : (w, c) ∈ sC.base.honest)
    (hsnd : Party.senderOf c.1.1 = Q.other) (hhdr : c'.1 = c.1) (hnew : c.1.1 = (s_fig8.st Q).tcur + 1)
    (st' : Fig8St Pt) (res : ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))
    (hfig : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (s_fig8.st Q) c' = some (st', res))
    (honest' : List (List (BitVec 8) × Fig8C Pt))
    (s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hst : s_fig8'.st = Function.update s_fig8.st Q st') (hwin : s_fig8'.win = false → s_fig8.win = false)
    (hhon : ∀ wc ∈ honest', wc ∈ sC.base.honest) :
    EpochSync P Dh encPt encT idOf honest' sC.sent sC.snaps s_fig8' epExp := fun hw' => by
  obtain ⟨K, rk, hK⟩ := hinv.hsync (hwin hw')
  have hle_other : c.1.1 ≤ (s_fig8.st Q.other).tcur := by
    have := (hinv.hsim.hhon (w, c) hmem).2.2.2
    rwa [hsnd, ← hinv.hsim.htcur Q.other] at this
  have hgap_other : (s_fig8.st Q.other).tcur ≤ (s_fig8.st Q).tcur + 1 := by
    simpa [Party.other_other] using hK.hgap Q.other
  have ht_eq : (s_fig8.st Q.other).tcur = c.1.1 := by omega
  obtain ⟨_, x, hγ_other, hT_other, hup⟩ := hK.hahead Q.other (by rw [Party.other_other]; omega)
  rw [Party.other_other, ht_eq] at hup
  have hT_c : c.1.2 = some (Dh.dh x Dh.base) := by
    have := hK.hhdr (w, c) hmem (by rw [hsnd, ht_eq])
    rw [hsnd, hT_other] at this
    exact this.symm
  dsimp only [lFig8, SM.Construction.scheme, SM.Construction.receive] at hfig
  rw [congrArg Prod.fst hhdr, (congrArg Prod.snd hhdr).trans hT_c] at hfig
  split_ifs at hfig with hcond
  have hsends_Q : Q.sendsIn c.1.1 = false := by
    rw [hinv.hsim.hst_id Q] at hcond
    cases hq : Q.sendsIn c.1.1 <;> [rfl; simp [hq] at hcond]
  simp only [hnew, Function.update_self] at hfig
  rw [← hnew] at hfig
  cases hfs : (lFS P.C P.codec ℓ encT idOf 25000).receive
    ((lFS P.C P.codec ℓ encT idOf 25000).initReceiver ((rootPRNG P.C.F encPt).up (s_fig8.st Q).root
    ((dhScheme Dh).receive (s_fig8.st Q).γ (Dh.dh x Dh.base)).2).2) c'.1 c'.2 with
  | none => simp [hfs] at hfig
  | some vim =>
    rcases vim with ⟨v', i, m⟩
    simp only [hfs, Option.some.injEq, Prod.mk.injEq] at hfig
    rcases hfig with ⟨hst', _⟩
    rw [hup] at hfs hst'
    have hrecv_v' := recvAgrees_receive P encT idOf (K c.1.1) ⟨K c.1.1, 0, []⟩ v' c'.1 c'.2 (i, m) ⟨rfl,
      fun _ h => by cases h⟩ hfs
    have hst_Q : s_fig8'.st Q = st' := by rw [hst, Function.update_self]
    have hst_other : s_fig8'.st Q.other = s_fig8.st Q.other := by
      rw [hst, Function.update_of_ne (Party.other_ne Q)]
    have htcur_all : ∀ R, (s_fig8'.st R).tcur = c.1.1 := fun R => by
      rcases party_eq_or_other Q R with rfl | rfl <;> [rw [hst_Q, ← hst']; rw [hst_other, ht_eq]]
    have hmax_old : max (s_fig8.st .A).tcur (s_fig8.st .B).tcur = c.1.1 := by
      cases Q <;> [have : (s_fig8.st .B).tcur = c.1.1 := ht_eq; have : (s_fig8.st .A).tcur = c.1.1 := ht_eq] <;> omega
    have hmax_new : max (s_fig8'.st .A).tcur (s_fig8'.st .B).tcur = c.1.1 := by simp [htcur_all]
    exact ⟨K, rk,
      { hhon := fun wc hwc => hK.hhon wc (hhon wc hwc)
        hhdr := fun wc hwc ht_wc => by
          by_cases hS : Party.senderOf wc.2.1.1 = Q
          · rw [hS, htcur_all Q] at ht_wc
            rw [← ht_wc, hsnd] at hS
            exact absurd hS (Party.other_ne Q)
          · have hne : s_fig8'.st (Party.senderOf wc.2.1.1) = s_fig8.st (Party.senderOf
              wc.2.1.1) := by rw [hst, Function.update_of_ne hS]
            rw [hne] at ht_wc ⊢
            exact hK.hhdr wc (hhon wc hwc) ht_wc
        hsent := hK.hsent
        hrecv := fun R t₀ v₀ hvR => by
          rcases party_eq_or_other Q R with rfl | rfl
          · rw [hst_Q, ← hst'] at hvR
            dsimp only at hvR
            rw [Function.update_idem] at hvR
            by_cases ht₀ : t₀ = c.1.1
            · subst ht₀
              rw [Function.update_self, Option.some.injEq] at hvR
              exact hvR ▸ hrecv_v'
            · rw [Function.update_of_ne ht₀] at hvR
              exact hK.hrecv Q t₀ v₀ hvR
          · rw [hst_other] at hvR
            exact hK.hrecv Q.other t₀ v₀ hvR
        hsend := fun R v₀ hvS hsends => by
          rcases party_eq_or_other Q R with rfl | rfl <;> [(rw [htcur_all Q, hsends_Q] at hsends; cases hsends); (rw [hst_other] at hvS hsends ⊢; exact hK.hsend Q.other v₀ hvS hsends)]
        hahead := fun R h_ah => by
          rw [htcur_all R, htcur_all R.other] at h_ah
          omega
        hequal := fun R _ hsends => by
          rcases party_eq_or_other Q R with rfl | rfl
          · rw [htcur_all Q, hsends_Q] at hsends
            cases hsends
          · rw [Party.other_other, hst_other, hst_Q, ← hst']
            dsimp only
            rw [show ((dhScheme Dh).receive (s_fig8.st Q).γ (Dh.dh x Dh.base)).1 = .pub (Dh.dh x Dh.base) by cases (s_fig8.st Q).γ <;> rfl]
            exact ⟨rfl, x, hγ_other, rfl⟩
        hgap := fun R => by
          rw [htcur_all R, htcur_all R.other]
          omega
        hvS := fun R hsends => by
          rcases party_eq_or_other Q R with rfl | rfl <;> [(rw [htcur_all Q, hsends_Q] at hsends; cases hsends); (rw [hst_other] at hsends ⊢; exact hK.hvS Q.other hsends)]
        hsent_ep := fun e he => by
          have h1 := hK.hsent_ep e he
          rcases party_eq_or_other Q (Party.senderOf
            e.1.1.1) with hS | hS <;> [(rw [← hS] at h1 ⊢; rw [htcur_all Q]; omega); (rw [← hS] at h1 ⊢; rw [hst_other]; exact h1)]
        hroot := fun R => by
          rcases party_eq_or_other Q R with rfl | rfl <;> [(rw [hst_Q, ← hst']; dsimp only; rw [← ht_eq]; exact hK.hroot Q.other); (rw [hst_other]; exact hK.hroot Q.other)]
        hγ_exp := fun R hsends => by
          rcases party_eq_or_other Q R with rfl | rfl <;> [(rw [htcur_all Q, hsends_Q] at hsends; cases hsends); (rw [hst_other] at hsends ⊢; exact hK.hγ_exp Q.other hsends)]
        hStep := fun t₀ ht1 => hK.hStep t₀ (by rw [hmax_new] at ht1; rw [hmax_old]; exact ht1)
        hsnaps := fun snap hsnap => by rw [hmax_new]; exact SnapSync.congr (hK.hsnaps snap hsnap) (by rw [hmax_old]) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) }⟩

theorem simInvCLazy_deliver_newChain_accept
    {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Inv : PQ → Prop) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (qep q r : ℕ) (x₀ : BitVec 256)
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))} {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : SimInvCLazy P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (hinw_Q : inReceiveOnlyEpoch s.mir Q = false) (hQ_recv : Q.sendsIn (s.mir.epoch Q + 1) = false)
    (hinw_other : inReceiveOnlyEpoch s.mir Q.other = false) (hep_other : s.mir.epoch Q.other = s.mir.epoch Q + 1)
    (i : ℕ) (pq' : PQ) (pos : SM.Pos) (hpos_ep : pos.epoch = s.mir.epoch Q + 1)
    (v' : RatchetReceiverState (BitVec 256) (BitVec 256))
    (hsync' : ChainSync ((GhostChain.mk (some (encT (Dh.dh (epExp (s.mir.epoch Q + 1)) Dh.base))) (s.mir.epoch Q +
      1) 0 []).accept i) v')
    (hT_ne0 : Dh.dh (epExp (s.mir.epoch Q + 1)) Dh.base ≠ 0) (hpq' : Inv pq') :
    let rc := epExp (s.mir.epoch Q + 2)
    let spkKey := encT (Dh.dh x₀ Dh.base)
    let t := s.mir.epoch Q + 1
    let T := Dh.dh (epExp t) Dh.base
    let srk := encT T
    let p₁ := (rootPRNG P.C.F encPt).up (s_fig8.st Q).root (Dh.dh (epExp (s.mir.epoch Q)) T)
    let p₂ := (rootPRNG P.C.F encPt).up p₁.1 (Dh.dh rc T)
    let g_init : GhostChain := ⟨some srk, t, 0, []⟩
    let st' : Fig8St Pt :=
      { (s_fig8.st Q) with root := p₁.1, vR := Function.update (s_fig8.st Q).vR t (some v'), γ := .pub T, tcur := t }
    let pn_new := BitVec.ofNat 32 (s.mir.idx Q - 1)
    let s' : SimState PQ Pt ℓ :=
      { s with mir := s.mir.accept Q () pos, pq := Function.update s.pq Q pq', unackA := s.unackA && Q != Party.A, chains := Function.update s.chains Q (pushChain (s.chains Q) (g_init.accept i)) }
    let s_fig8' := s_fig8.accept Q st' pos
    let s_R' := s_R.accept Q (withEager (toGhost P (resolveSim spkKey s') Q st') p₂.1 (some ⟨KeyPair.generate P.C rc,
      ⟨p₂.2, 0⟩⟩) pn_new) pos
    let ec' := Function.update ec Q rc
    SimInvCLazy P Inv ℓ Dh encPt encT qep q r x₀ s_R' s' s_fig8' ec' winBefore epExp := by
  intro rc spkKey t T srk p₁ p₂ g_init st' pn_new s' s_fig8' s_R' ec'
  have hep'_Q : s'.mir.epoch Q = s.mir.epoch Q + 1 := by
    dsimp only [s', SM.GameState.accept, SM.GameState.delete]
    simp [Function.update_self, hpos_ep]
  have hep'_other : s'.mir.epoch Q.other = s.mir.epoch Q.other := by
    dsimp only [s', SM.GameState.accept, SM.GameState.delete]
    simp [Function.update_of_ne (Party.other_ne Q)]
  have hinw'_Q : inReceiveOnlyEpoch s'.mir Q = true := by
    unfold inReceiveOnlyEpoch
    rw [hep'_Q, hQ_recv]
    rfl
  have hinw'_other : inReceiveOnlyEpoch s'.mir Q.other = false := by
    unfold inReceiveOnlyEpoch at hinw_other ⊢
    rw [hep'_other]
    exact hinw_other
  have hmax_eq : max (s'.mir.epoch .A) (s'.mir.epoch .B) = max (s.mir.epoch .A) (s.mir.epoch .B) := by
    cases Q <;> (dsimp only [Party.other] at hep_other hep'_other; rw [hep'_Q, hep'_other, hep_other]; omega)
  have hpos_AB : 0 < s.mir.epoch .A ∨ 0 < s.mir.epoch .B := by
    cases Q <;> [exact Or.inr (by change 0 < s.mir.epoch Party.A.other; omega); exact Or.inl (by change 0 < s.mir.epoch Party.B.other; omega)]
  exact
    { hmeta := by
        have hm := hinv.hmeta.accept_preserves Q (withEager (toGhost P (resolveSim spkKey s') Q st') p₂.1 (some
          ⟨KeyPair.generate P.C rc, ⟨p₂.2, 0⟩⟩) pn_new) st' pos
          (Function.update s.pq Q pq') s.pn (s.unackA && Q !=
            Party.A) s.honest (Function.update s.chains Q (pushChain (s.chains Q) (g_init.accept i))) s.amb
        dsimp only [s']
        rwa [hinv.hmeta.hstop]
      hcomp := comp_healedBy_false_accept s.mir 3 Q () pos hinv.hcomp
      hec := fun R hR => by
        rcases party_eq_or_other Q R with rfl | rfl <;> [(rw [hinw'_Q] at hR; cases hR); (dsimp only [ec']; rw [Function.update_of_ne (Party.other_ne Q)]; exact hinv.hec Q.other hinw_other)]
      hwinBefore := hinv.hwinBefore, hamb := hinv.hamb, hamb_strict := fun _ => hinv.hamb_strict hpos_AB
      hidx_le := fun R => by
        have := hinv.hidx_le R
        dsimp only [s', SM.GameState.accept, SM.GameState.delete]
        omega
      hhon_len := hinv.hhon_len
      hep_le := fun R => by
        rcases party_eq_or_other Q R with rfl | rfl <;> [exact hep'_Q.symm ▸ hep_other ▸ hinv.hep_le Q.other; exact hep'_other.symm ▸ hinv.hep_le Q.other]
      hep_adj := fun R => by
        rcases party_eq_or_other Q R with rfl | rfl
        · rw [hep'_Q, hep'_other, hep_other]
          exact ⟨fun _ => le_rfl, Nat.le_succ _⟩
        · rw [hinw'_other, hep'_other, Party.other_other, hep'_Q, hep_other]
          exact ⟨fun h => (by cases h), Nat.le_succ _⟩
      hst_R := fun R => by
        dsimp only [s_R', s_fig8', SM.GameState.accept, SM.GameState.delete, ec']
        rcases party_eq_or_other Q R with rfl | rfl
        · simp only [Function.update_self]
          rw [expectedGhost_of_inWin_true P Dh encPt spkKey s' Q st' rc T hinw'_Q rfl]
          rfl
        · simp only [Function.update_of_ne (Party.other_ne Q), hinv.hst_R Q.other]
          exact expectedGhost_congr_other P Dh encPt spkKey s s' Q.other (s_fig8.st Q.other) (ec
            Q.other) hep'_other.symm rfl
            (by dsimp only [s']; rw [Function.update_of_ne (Party.other_ne Q)]) rfl (by dsimp only [s']; cases Q <;> simp)
            (by dsimp only [s']; rw [Function.update_of_ne (Party.other_ne Q)])
      hst_id := fun R => by
        dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete]
        by_cases hRQ : R = Q <;> [(subst hRQ; simp [Function.update_self, st', hinv.hst_id R]); simp [Function.update_of_ne hRQ, hinv.hst_id R]]
      htcur := fun R => by
        dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete]
        rcases party_eq_or_other Q R with rfl | rfl <;> [simp [Function.update_self, st', t, hep'_Q]; simp [Function.update_of_ne (Party.other_ne Q), hep'_other, hinv.htcur Q.other]]
      hepExp0 := hinv.hepExp0
      hspur := fun R => by
        rcases party_eq_or_other Q R with rfl | rfl
        · exact ⟨p₁.1, T,
            fun _ => by dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete, ec', rc]; simp only [Function.update_self, st', hep'_Q, t]; exact ⟨trivial, trivial, hT_ne0, trivial⟩, fun h => by rw [hinw'_Q] at h; cases h⟩
        · rcases hinv.hspur Q.other with ⟨rk, Tb, _, hnotinw_O⟩
          exact ⟨rk, Tb, fun h => (by rw [hinw'_other] at h; cases h),
            fun _ => (by dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete]; rw [Function.update_of_ne (Party.other_ne Q), hep'_other]; exact hnotinw_O hinw_other)⟩
      hchainsA := by
        dsimp only [s']
        cases Q
        · rw [Function.update_self, hep'_Q]
          exact chainsEpochInvA_pushChain hinv.hchainsA hQ_recv (g_init.accept i) (accept_epoch g_init
            i) (by rw [accept_key]; rfl)
        · rw [Function.update_of_ne (by decide)]
          exact (show s'.mir.epoch .A = s.mir.epoch .A from hep'_other) ▸ hinv.hchainsA
      hchainsA_ep := by
        dsimp only [s']
        cases Q
        · rw [Function.update_self, hep'_Q]
          have hmod : (s.mir.epoch .A + 1) % 2 = 0 := by
            change decide ((s.mir.epoch .A + 1) % 2 = 1) = false at hQ_recv
            rw [decide_eq_false_iff_not] at hQ_recv
            omega
          rw [show (s.mir.epoch .A + 1) / 2 = s.mir.epoch .A / 2 + 1 by omega]
          exact pushChain_map_epoch_epListA _ _ _ hinv.hchainsA_ep (by rw [accept_epoch]; dsimp only [g_init, t]; omega)
        · rw [Function.update_of_ne (by decide)]
          exact (show s'.mir.epoch .A = s.mir.epoch .A from hep'_other) ▸ hinv.hchainsA_ep
      hchainsB_ep := by
        dsimp only [s']
        cases Q
        · rw [Function.update_of_ne (by decide)]
          exact (show s'.mir.epoch .B = s.mir.epoch .B from hep'_other) ▸ hinv.hchainsB_ep
        · rw [Function.update_self, hep'_Q]
          have hmod : (s.mir.epoch .B + 1) % 2 = 1 := by
            simp only [Party.sendsIn, beq_eq_false_iff_ne] at hQ_recv
            omega
          rw [show (s.mir.epoch .B + 1 + 1) / 2 = (s.mir.epoch .B + 1) / 2 + 1 by omega]
          exact pushChain_map_epoch_epListB _ _ _ hinv.hchainsB_ep (by rw [accept_epoch]; dsimp only [g_init, t]; omega)
      hchainsB_none := fun g' hg' => by
        dsimp only [s'] at hg'
        cases Q
        · rw [Function.update_of_ne (by decide)] at hg'
          exact hinv.hchainsB_none g' hg'
        · rw [Function.update_self, pushChain_eq_drop_append, List.mem_append, List.mem_singleton] at hg'
          rcases hg' with h0 | rfl <;> [exact hinv.hchainsB_none g' (List.mem_of_mem_drop h0); (rw [accept_key]; rfl)]
      hchains_sync := fun R g' hg' => by
        dsimp only [s', s_fig8', SM.GameState.accept, SM.GameState.delete] at hg' ⊢
        rcases party_eq_or_other Q R with rfl | rfl
        · rw [Function.update_self, pushChain_eq_drop_append, List.mem_append, List.mem_singleton] at hg'
          simp only [Function.update_self, hep'_Q]
          rcases hg' with hdrop | rfl
          · rcases hinv.hchains_sync Q g' (List.mem_of_mem_drop hdrop) with ⟨hep_g', hrecv_g', hkey_g', v₀, hv₀, hsync₀⟩
            exact ⟨by omega, hrecv_g', hkey_g', v₀, by simp [st', Function.update_of_ne (show g'.epoch ≠ t by dsimp only [t]; omega), hv₀], hsync₀⟩
          · rw [accept_epoch, accept_key]
            exact ⟨by dsimp only [g_init, t]; omega, hQ_recv, rfl, v', by simp [st', g_init, t, Function.update_self], hsync'⟩
        · rw [Function.update_of_ne (Party.other_ne Q)] at hg'
          simp only [Function.update_of_ne (Party.other_ne Q), hep'_other]
          exact hinv.hchains_sync Q.other g' hg'
      hhon := fun wc hwc => by
        rcases hinv.hhon wc hwc with ⟨h1, h2, h3, h4⟩
        dsimp only [s']
        rw [hmax_eq]
        refine ⟨h1, h2, h3, ?_⟩
        rcases party_eq_or_other Q (Party.senderOf
          wc.2.1.1) with hS | hS <;> [(rw [← hS] at h4 ⊢; rw [show (s.mir.accept Q () pos).epoch Q = s.mir.epoch Q + 1 from hep'_Q]; omega); (rw [← hS] at h4 ⊢; rw [show (s.mir.accept Q () pos).epoch Q.other = s.mir.epoch Q.other from hep'_other]; exact h4)]
      htrans_hon := fun rec_f hrec => hinv.htrans_hon rec_f (List.mem_of_mem_filter hrec)
      hcoll := by
        dsimp only [s']
        rw [hmax_eq]
        exact hinv.hcoll
      hcorrB0 := by
        dsimp only [s']
        exact hcorrB0_accept_pushChain (by rw [accept_key]; rfl) hinv.hcorrB0
      hpqInv := fun R => by dsimp only [s']; by_cases hRQ : R = Q <;> [(subst hRQ; rw [Function.update_self]; exact hpq'); (rw [Function.update_of_ne hRQ]; exact hinv.hpqInv R)] }

theorem simInvCXLazy_deliver_newChain_accept
    {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q r : ℕ) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (Q : Party) (hinw_Q : inReceiveOnlyEpoch sC.base.mir Q = false) (hQ_recv : Q.sendsIn (sC.base.mir.epoch Q +
      1) = false)
    (hinw_other : inReceiveOnlyEpoch sC.base.mir Q.other = false) (hep_other : sC.base.mir.epoch Q.other =
      sC.base.mir.epoch Q + 1)
    (i : ℕ) (pq' : PQ) (pos : SM.Pos) (hpos_ep : pos.epoch = sC.base.mir.epoch Q + 1)
    (v' : RatchetReceiverState (BitVec 256) (BitVec 256))
    (hsync' : ChainSync ((GhostChain.mk (some (encT (Dh.dh (epExp (sC.base.mir.epoch Q +
      1)) Dh.base))) (sC.base.mir.epoch Q + 1) 0 []).accept i) v')
    (hT_ne0 : Dh.dh (epExp (sC.base.mir.epoch Q + 1)) Dh.base ≠ 0) (hpq' : InvB Inv q r pq')
    (kept' : Party → Kept Pt) (s' : SimState PQ Pt ℓ)
    (hs' : s' = let t := sC.base.mir.epoch Q + 1; let srk := encT (Dh.dh (epExp t) Dh.base); let g_init : GhostChain := ⟨some srk, t, 0, []⟩
      { sC.base with mir := sC.base.mir.accept Q () pos, pq := Function.update sC.base.pq Q pq', unackA := sC.base.unackA && Q != Party.A, chains := Function.update sC.base.chains Q (pushChain (sC.base.chains Q) (g_init.accept i)) })
    (s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hs_fig8' : s_fig8' = let t := sC.base.mir.epoch Q + 1; let T := Dh.dh (epExp t) Dh.base; let p₁ := (rootPRNG P.C.F encPt).up (s_fig8.st Q).root (Dh.dh (epExp (sC.base.mir.epoch Q)) T)
      s_fig8.accept Q { (s_fig8.st Q) with root := p₁.1, vR := Function.update (s_fig8.st Q).vR t (some v'), γ := .pub T, tcur := t } pos)
    (hkept' : KeptInv P Dh encPt encT idOf lam { sC with base := s', kept := kept' } s_fig8')
    (hsync8' : EpochSync P Dh encPt encT idOf s'.honest sC.sent sC.snaps s_fig8' epExp) :
    ∃ s_R' ec', SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R'
      { sC with base := s', kept := kept' } s_fig8' ec' winBefore epExp := by
  subst hs' hs_fig8'
  refine ⟨_, _, simInvCLazy_deliver_newChain_accept P
    (InvB Inv q r) Dh encPt encT qep q r x₀ hinv.hsim Q hinw_Q hQ_recv hinw_other hep_other i pq' pos hpos_ep
    v' hsync' hT_ne0 hpq', hinv.huniq, hkept', fun wc hwc hep_wc => ?_, hsync8'⟩
  have hle_ep := (hinv.hsim.hhon wc hwc).2.2.2
  dsimp only [SM.GameState.accept, SM.GameState.delete] at hep_wc
  by_cases hSQ : Party.senderOf wc.2.1.1 = Q
  · rw [hSQ, Function.update_self, hpos_ep] at hep_wc
    rw [hSQ] at hle_ep
    omega
  · rw [Function.update_of_ne hSQ] at hep_wc
    exact hinv.hidx wc hwc hep_wc

omit [SampleableType Pt] in
theorem fwdCPure_of_win_true
    (P : Params (List (BitVec 8)) (BitVec 512)) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party →
      IdentityKey) (lam : Pt) (qep : ℕ) (c3a : Bool)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool) (ci? : Option ℕ) (T : PublicKey) (pq' : List (BitVec 8))
    (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt) (x : JointC (List (BitVec 8)) Pt ℓ) (hwin : x.2.1.win = true) :
    (fwdCPure P ℓ Dh encPt encT idOf lam qep c3a Q w isDel ci? T pq' honestC c' x).2.1 = x.1 ∧
    (fwdCPure P ℓ Dh encPt encT idOf lam qep c3a Q w isDel ci? T pq' honestC c' x).2.2.1 = x.2.1 := by
  have hplain : (fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w isDel ci? T pq' none c' x).2.1 = x.1 ∧
      (fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w isDel ci? T pq' none c' x).2.2.1 = x.2.1 := by
    unfold fwdCPure
    dsimp only
    rw [fwdPure_of_win_true P ℓ Dh encPt encT idOf lam qep x.1.base Q c' x.2.1 hwin]
    unfold onAnswerPure
    exact ⟨rfl, rfl⟩
  rcases honestC with _ | c₀
  · exact hplain
  unfold fwdCPure
  dsimp only
  split
  · cases predictReceiveWithSnapshots (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (fs :=
      lFS P.C P.codec ℓ encT idOf 25000) P x.1 Q w c₀ c' with
    | none => exact ⟨rfl, rfl⟩
    | some ev => cases ev with
      | none => exact ⟨rfl, rfl⟩
      | some tip =>
        dsimp only
        rw [show deliverPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) SM.Config.h1 Q c₀ x.2.1 = (none, x.2.1) by unfold deliverPure; simp [hwin]]
        exact ⟨rfl, rfl⟩
  · exact hplain

private theorem fwdCPure_plain_deliver_eq_of_not_honest
    (P : Params (List (BitVec 8)) (BitVec 512)) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (Q : Party) (w : List (BitVec 8)) (ci? : Option ℕ) (T : PublicKey) (pq' : List (BitVec 8)) (c' : Fig8C Pt)
    (x : JointC (List (BitVec 8)) Pt ℓ) (hsafe : x.1.base.mir.safeInj 3 = true)
    (hcomp : ∀ p ∈ x.1.base.mir.comp, SM.healedBy x.1.base.mir.tL 3 p.epoch = false)
    (hc'_not_hon : ∀ wc ∈ x.1.base.honest, wc.2 ≠ c') (htriv_eq : ∀ pos,
      x.2.1.trivial 3 pos = x.1.base.mir.trivial 3 pos)
    (hep_lt : x.1.base.mir.epoch Q < c'.1.1) :
    (fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w true ci? T pq' none c' x).2.1 = x.1 ∧
    clearWin (fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w true ci? T pq' none c' x).2.2.1 = clearWin x.2.1 := by
  have hfwd : fwdPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 x.1.base Q c' x.2.1 =
      injectPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 Q c' x.2.1 := by
    unfold fwdPure
    rw [List.any_eq_false.mpr fun wc hwc => by simp [hc'_not_hon wc hwc]]
    rfl
  unfold fwdCPure clearWin
  dsimp only
  rw [hfwd]
  unfold injectPure
  split
  · unfold onAnswerPure
    exact ⟨rfl, rfl⟩
  · rcases hrec : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (x.2.1.st Q) c' with _ | ⟨st', t', i', pm⟩
    · unfold onAnswerPure
      exact ⟨rfl, rfl⟩
    · obtain ⟨ht', _⟩ := lFig8_receive_epoch_idx_eq Dh encPt P.C P.codec ℓ encT idOf lam (x.2.1.st Q) c' hrec
      dsimp only
      split
      · unfold onAnswerPure
        exact ⟨rfl, rfl⟩
      · rw [htriv_eq, trivial_false_of_newChain_inject hsafe hcomp Q ⟨Q.other, t', i'⟩ (by dsimp only; omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> (unfold onAnswerPure; exact ⟨rfl, rfl⟩)

private theorem hc_not_hon_of_ne {P : Params (List (BitVec 8)) (BitVec 512)} {Inv : ℕ → List (BitVec 8) → Prop} {ℓ : ℕ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    (hinj : Function.Injective encT) {lam : Pt} {qep q r : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8))}
    {sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ}
    {g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC g ec winBefore epExp)
    {w : List (BitVec 8)} {c c' : Fig8C Pt} (hc_mem : (w, c) ∈ sC.base.honest)
    (htowire : LibsignalSim.toWire c' = w) (hne : c ≠ c') :
    ∀ wc ∈ sC.base.honest, wc.2 ≠ c' := fun wc hwc heq => by
  rcases wc with ⟨w₁, c₁⟩
  dsimp only at heq
  subst c₁
  have hwc_mem : (w, c') ∈ sC.base.honest := by rwa [← (hinv.hsim.hhon (w₁, c') hwc).1.1.trans htowire]
  exact hne (honestEntryInvC_unique P (InvB Inv q r) Dh encT hinj epExp sC.base hinv.huniq hc_mem hwc_mem
    (hinv.hsim.hhon (w, c) hc_mem).1 (hinv.hsim.hhon (w, c') hwc_mem).1
    (hinv.hsim.hcoll c.1.1 c'.1.1 (hinv.hsim.hhon (w, c) hc_mem).2.1 (hinv.hsim.hhon (w, c') hwc_mem).2.1))

theorem simRecvStepCGen_deliver_knownChain_preserves_simInvCXLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hinj : Function.Injective encT) (hdec : ∀ T, decT (encT T) = some T)
    (lam : Pt) (qep q r' r : ℕ) (hS : SpqrCLocal P.spqr q Inv) (hr : r' <
      r) (Q : Party) (w : List (BitVec 8)) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC { g with win := false } ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) (List (BitVec 8))} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    {pq' : List (BitVec 8)} {salt : Salt} (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    {ci : ℕ} (hfind : (sC.base.chains Q).findIdx? (fun ch => ch.key == some h.senderRatchetKey) = some ci)
    (hrej_f : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = false) :
    let i := h.counter.toNat + 1
    let ser := w.take (w.length - 8)
    let tag := bytesToWord64LE (w.drop (w.length - 8))
    let honestC := (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
    let ch := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩
    let c_mk : Fig8C Pt := match honestC with
      | some c₀ =>
        if c₀.2.2.2 = effectiveHkdfSalt32 salt then c₀ else ((ch.epoch, decT h.senderRatchetKey), (i, ((ser,
          tag), effectiveHkdfSalt32 salt)))
      | none => ((ch.epoch, decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
    let r_out := fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true (some ci) h.senderRatchetKey pq' honestC c_mk
      (sC, g, false)
    ∃ s_R' ec' winBefore',
      SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' r_out.2.1
      { r_out.2.2.1 with win := false } ec' winBefore' epExp := by
  intro i ser tag honestC ch c_mk r_out
  have hinv_mono := simInvCXLazy_mono_r hinv (Nat.le_of_lt hr)
  cases hg_win : g.win
  swap
  · have hwin := fwdCPure_of_win_true P ℓ Dh encPt encT idOf lam qep true Q w true
      (some ci) h.senderRatchetKey pq' honestC c_mk (sC, g, false) hg_win
    dsimp only [r_out]
    rw [hwin.1, hwin.2]
    exact ⟨s_R, ec, winBefore, hinv_mono⟩
  have hg_eq0 : { g with win := false } = g := by
    cases g
    subst hg_win
    rfl
  rw [hg_eq0] at hinv
  have hmeta := hinv.hsim.hmeta
  have hpq' := InvB.recv hS (hinv.hsim.hpqInv Q) hspqr
  rcases deliver_inTransit_syncC P (InvB Inv q r) Dh encT hinj epExp
    (max (sC.base.mir.epoch .A) (sC.base.mir.epoch .B)) hmeta hinv.huniq
    (fun wc hwc => ⟨(hinv.hsim.hhon wc hwc).1,
      (hinv.hsim.hhon wc hwc).2.1⟩) (fun rec_f hrec => ⟨(hinv.hsim.htrans_hon rec_f hrec).1,
      (hinv.hsim.htrans_hon rec_f hrec).2.1⟩)
    hinv.hsim.hcoll Q w htr_mir with ⟨_, c, r_fig8, hc_mem, hc_sender, hr_fig8, hpos_fig8, hhonC, hfwd_c⟩
  rcases honestEntryInvC_eq_raw P (InvB Inv q r) Dh encT epExp (hinv.hsim.hhon (w, c) hc_mem).1 hparse with ⟨_,
    hsrk, hctr, hc_raw⟩
  rcases getElem?_of_findIdx_ghost (sC.base.chains Q) h.senderRatchetKey ci hfind with ⟨ch', hch_elem', hch_key'⟩
  have hch_eq : ch = ch' := by simp [ch, hch_elem']
  have hch_elem : (sC.base.chains Q)[ci]? = some ch := hch_eq ▸ hch_elem'
  have hch_key : ch.key = some h.senderRatchetKey := hch_eq ▸ hch_key'
  rcases hinv.hsim.hchains_sync Q ch (List.mem_of_getElem? hch_elem) with ⟨hch_ep_le, hch_recv, hch_key_sync,
    v_old, hvR, hsync_old⟩
  simp only [show ch.key.isNone = false by rw [hch_key]; rfl, Bool.false_eq_true, ↓reduceIte, hch_key] at hch_key_sync
  have hch_ep : ch.epoch = c.1.1 := hinv.hsim.hcoll ch.epoch c.1.1
    (by cases Q <;> [exact le_trans hch_ep_le (le_max_left _ _); exact le_trans hch_ep_le (le_max_right _ _)])
    (hinv.hsim.hhon (w, c) hc_mem).2.1 (hinj ((Option.some.inj hch_key_sync).symm.trans hsrk))
  let c' : Fig8C Pt := ((ch.epoch, decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
  have hc_decomp : c = ((ch.epoch, decT h.senderRatchetKey), (i, c.2.2)) := by
    have hc1 : c.1 = (ch.epoch, decT h.senderRatchetKey) := by
      rw [hch_ep, hsrk, hdec]
      exact congrArg Prod.fst hc_raw
    rcases c with ⟨c1, c21, c22⟩
    dsimp only at hc1 hctr ⊢
    rw [hc1, ← hctr]
  have hpos_mir_eq : r_mir.pos = ⟨Q.other, ch.epoch, i⟩ := by
    rcases hinv.hsim.htrans_hon r_fig8 (List.mem_of_find?_eq_some hr_fig8) with ⟨_, hpos_s, hpos_e, hpos_i⟩
    have hpred := List.find?_some hr_fig8
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
    rw [← hpos_fig8]
    cases hr_pos : r_fig8.pos
    simp only [hr_pos] at hpos_s hpos_e hpos_i ⊢
    rw [hpred.2] at hpos_s hpos_e hpos_i
    rw [hpos_s, hc_sender, hpos_e, ← hch_ep, hpos_i, ← hctr]
  have haccept_step : ∀ (c_acc : Fig8C Pt) (st' : Fig8St Pt) (pm : LibsignalMsgPublicPart × Plain ℓ),
      c_acc = ((ch.epoch, decT h.senderRatchetKey), (i, c_acc.2.2)) →
      (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (g.st Q) c_acc = some (st', ch.epoch, i, pm) →
      let s' : SimState (List (BitVec 8)) Pt ℓ :=
        { sC.base with mir := sC.base.mir.accept Q () r_mir.pos, pq := Function.update sC.base.pq Q pq', unackA := sC.base.unackA && Q != Party.A, chains := Function.update sC.base.chains Q ((sC.base.chains Q).modify ci (·.accept i)) }
      let kept' := Function.update sC.kept Q (Kept.recv (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (fs :=
        lFS P.C P.codec ℓ encT idOf 25000) c_acc (sC.kept Q))
      let g' := g.accept Q st' r_mir.pos
      ∃ s_R' ec' winBefore',
        SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' { sC with base := s', kept := kept' }
        { g' with win := false } ec' winBefore' epExp := by
    intro c_acc st' pm hc_acc hfig_acc s' kept' g'
    rcases lFig8_receive_knownChain_accept P ℓ Dh encPt encT idOf lam Q (g.st Q) (sC.base.mir.epoch Q) ch v_old
      (hinv.hsim.hst_id Q) (hinv.hsim.htcur Q) hch_ep_le hch_recv hvR hsync_old h.counter hrej_f
      (decT h.senderRatchetKey) c_acc.2.2 (hc_acc ▸ hfig_acc) with ⟨_, _, v', hst', hsync'⟩
    have hkept' : KeptInv P Dh encPt encT idOf lam { sC with base := s', kept := kept' } g' :=
      keptInv_recv_accept hinv.hkept Q (hinv.hsim.hst_id Q) c_acc st' (ch.epoch, i, pm) hfig_acc rfl rfl
    have hsync8' : EpochSync P Dh encPt encT idOf s'.honest sC.sent sC.snaps g' epExp :=
      epochSync_recv_old P Dh encPt encT idOf lam sC.base.honest s'.honest sC.sent g g' hinv.hsync Q c_acc st'
      (ch.epoch, i, pm) hfig_acc
      (by rw [show c_acc.1.1 = ch.epoch by rw [hc_acc], hinv.hsim.htcur Q]; exact hch_ep_le) rfl (fun hw =>
      hw) (fun _ hwc => hwc)
    rw [show { g' with win := false } = g' by cases g; subst hg_win; rfl]
    subst hst'
    exact ⟨_, ec, winBefore,
      simInvCXLazy_mono_r
      (simInvCXLazy_inject_known_accept P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC g ec winBefore epExp
      hinv Q ci ch i pq' hch_elem v' hsync' r_mir.pos
      (by rw [hpos_mir_eq]) hpq' s' rfl g' rfl _ rfl kept' hkept' hsync8') (Nat.le_sub_one_of_lt hr)⟩
  dsimp only [r_out, c_mk, honestC]
  rw [hhonC]
  dsimp only
  by_cases hsalt : c.2.2.2 = effectiveHkdfSalt32 salt
  · simp only [hsalt, ↓reduceIte]
    unfold fwdCPure
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hfwd_c]
    unfold deliverPure
    simp only [hg_win, Bool.false_eq_true, ↓reduceIte, hr_fig8, SM.Config.h1, Bool.false_and]
    rcases hfig : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (g.st Q) c with _ | ⟨st', t', i', pm⟩
    · unfold onAnswerPure
      exact ⟨s_R, ec, winBefore, hinv_mono⟩
    · rcases lFig8_receive_epoch_idx_eq Dh encPt P.C P.codec ℓ encT idOf lam (g.st Q) c hfig with ⟨ht', hi'⟩
      rw [← hch_ep] at ht'
      rw [← hctr] at hi'
      subst ht' hi'
      unfold onAnswerPure onAcceptPure
      simp only [↓reduceIte, htr_mir, hpos_fig8]
      exact haccept_step c st' pm hc_decomp hfig
  · simp only [hsalt, ↓reduceIte]
    have hc_ne : c ≠ c' := fun heq => hsalt (congrArg (fun z : Fig8C Pt => z.2.2.2) heq)
    have hc_ne_dec : decide (c ≠ c') = true := decide_eq_true hc_ne
    change ∃ s_R' ec' winBefore', SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R'
      (fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true (some ci) h.senderRatchetKey pq' (some c) c' (sC,
        g, false)).2.1
      { (fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true (some ci) h.senderRatchetKey pq' (some c) c' (sC,
        g, false)).2.2.1 with win := false } ec' winBefore' epExp
    unfold fwdCPure
    dsimp only
    rcases hsafe : sC.base.mir.safeInj 3 with _ | _
    · simp only [hc_ne_dec, Bool.not_false, Bool.and_self, ↓reduceIte]
      rcases heval : predictReceiveWithSnapshots (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (fs :=
        lFS P.C P.codec ℓ encT idOf 25000) P sC Q w c c' with _ | (_ | ⟨t_ev, i_ev, pm_ev⟩)
      · exact ⟨s_R, ec, winBefore, hinv_mono⟩
      · exact ⟨s_R, ec, winBefore, hinv_mono⟩
      · rcases evalCK_some_some_epoch_idx_eq P ℓ Dh encPt encT idOf lam sC Q w c c' heval with ⟨ht_ev, hi_ev⟩
        dsimp only [c'] at ht_ev hi_ev
        subst ht_ev hi_ev
        dsimp only
        unfold deliverPure
        simp only [hg_win, Bool.false_eq_true, ↓reduceIte, hr_fig8, SM.Config.h1, Bool.false_and]
        rcases hfig : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (g.st Q) c with _ | ⟨st', t', i', pm⟩
        · exact ⟨s_R, ec, winBefore, hinv_mono⟩
        · rcases lFig8_receive_epoch_idx_eq Dh encPt P.C P.codec ℓ encT idOf lam (g.st Q) c hfig with ⟨ht', hi'⟩
          rw [← hch_ep] at ht'
          rw [← hctr] at hi'
          subst ht' hi'
          unfold onAcceptPure
          simp only [↓reduceIte, htr_mir, hpos_fig8]
          exact haccept_step c st' pm hc_decomp hfig
    · simp only [hc_ne_dec, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hc'_not_hon :=
        hc_not_hon_of_ne hinj hinv hc_mem
        (toWire_raw_eq w hlen ch.epoch (decT h.senderRatchetKey) i (effectiveHkdfSalt32 salt)) hc_ne
      have hfwd_c' : fwdPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep +
        1) SM.Config.h1 sC.base Q c' g =
          injectPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 Q c' g := by
        unfold fwdPure
        rw [List.any_eq_false.mpr fun wc hwc => by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isSome_iff_ne_none, not_and]; exact fun h => absurd h (hc'_not_hon wc hwc)]
        rfl
      have htr_fig8' : (g.inTransit Q.other c').isSome = false := by
        rcases htr_f : g.inTransit Q.other c' with _ | r_f
        · rfl
        have hpred := List.find?_some htr_f
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
        exact False.elim (hc'_not_hon _ (hinv.hsim.htrans_hon r_f (List.mem_of_find?_eq_some htr_f)).1 hpred.2)
      rw [hfwd_c']
      unfold injectPure
      simp only [show (g.win || (g.inTransit Q.other c').isSome || !(g.safeInj 3)) = false by rw [hg_win, htr_fig8', hmeta.safeInj_fig8, hsafe]; rfl, Bool.false_eq_true, ↓reduceIte]
      rcases hfig' : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (g.st Q) c' with _ | ⟨st', t', i', pm⟩
      · unfold onAnswerPure
        exact ⟨s_R, ec, winBefore, hinv_mono⟩
      · rcases lFig8_receive_epoch_idx_eq Dh encPt P.C P.codec ℓ encT idOf lam (g.st Q) c' hfig' with ⟨ht', hi'⟩
        dsimp only [c'] at ht' hi'
        subst ht' hi'
        simp only [show ¬ ((qep + 1) + 1 < ch.epoch) by have := hinv.hsim.hep_le Q; omega, ↓reduceIte]
        by_cases htriv : g.trivial 3 ⟨Q.other, ch.epoch, i⟩ = true
        · simp only [htriv, ↓reduceIte]
          unfold onAnswerPure onAcceptPure
          simp only [↓reduceIte, htr_mir, ← hpos_mir_eq]
          exact haccept_step c' st' pm rfl hfig'
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
          unfold onAnswerPure
          exact ⟨s_R, ec, winBefore, hinv_mono⟩

theorem simRecvStepC_deliver_preserves_simInvCXLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hinj : Function.Injective encT) (hdec : ∀ T, decT (encT T) = some T)
    (lam : Pt) (qep q r' r : ℕ) (hS : SpqrCLocal P.spqr q Inv) (hr : r' <
      r) (Q : Party) (w : List (BitVec 8)) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC { g with win := false } ec winBefore epExp) :
    let out := simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC, (g, false))
    ∃ s_R' ec' winBefore',
      SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' out.2.1
      { out.2.2.1 with win := false } ec' winBefore' epExp := by
  have hinv_mono := simInvCXLazy_mono_r hinv (Nat.le_of_lt hr)
  have hstop := hinv.hsim.hmeta.hstop
  have hwin_mir := hinv.hsim.hmeta.hwin_mir
  unfold simRecvStepC simRecvStepCGen
  simp only [hstop, hwin_mir, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.not_true, Bool.false_and]
  rcases htr_mir : sC.base.mir.inTransit Q.other w with _ | r_mir
  · simp only [Option.isNone_none, ↓reduceIte]
    exact ⟨s_R, ec, winBefore, hinv_mono⟩
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  by_cases hlen : w.length < 9
  · simp only [hlen, ↓reduceIte]
    exact ⟨s_R, ec, winBefore, hinv_mono⟩
  simp only [hlen, ↓reduceIte]
  rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, body⟩
  · exact ⟨s_R, ec, winBefore, hinv_mono⟩
  dsimp only
  by_cases haddr : (!(addressCheckPasses h.addresses (P.expectedAddrs Q))) = true
  · simp only [haddr, ↓reduceIte]
    exact ⟨s_R, ec, winBefore, hinv_mono⟩
  simp only [haddr, Bool.false_eq_true, ↓reduceIte]
  by_cases hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = true
  · simp only [hpan, ↓reduceIte]
    exact ⟨s_R, ec, winBefore, hinv_mono⟩
  simp only [hpan, Bool.false_eq_true, ↓reduceIte]
  rcases hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet with _ | ⟨pq', salt⟩
  · exact ⟨s_R, ec, winBefore, hinv_mono⟩
  dsimp only
  cases hfind : (sC.base.chains Q).findIdx? (fun ch => ch.key == some h.senderRatchetKey)
  swap
  · rename_i ci
    dsimp only
    by_cases hrej : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = true
    · simp only [hrej, ↓reduceIte]
      exact ⟨s_R, ec, winBefore, hinv_mono⟩
    simp only [hrej, Bool.false_eq_true, ↓reduceIte]
    exact simRecvStepCGen_deliver_knownChain_preserves_simInvCXLazy P Inv ℓ Dh encPt encT decT idOf hinj hdec
      lam qep q r' r hS hr Q w x₀ s_R sC g ec winBefore epExp hinv htr_mir hlen hparse hspqr hfind
      (Bool.eq_false_iff.mpr hrej)
  dsimp only
  simp only [show { sC.base with amb := sC.base.amb + 1, stopped := false } = { sC.base with amb := sC.base.amb + 1 } by cases h_s : sC.base; rw [h_s] at hstop; subst hstop; rfl]
  split
  · exact ⟨s_R, ec, winBefore, hinv_mono⟩
  split
  · exact ⟨s_R, ec, winBefore, hinv_mono⟩
  rename_i _ hnot_zero
  let x₁ : JointC (List (BitVec 8)) Pt ℓ :=
    if inReceiveOnlyEpoch sC.base.mir Q || (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) then
    ({ sC with base := { sC.base with amb := sC.base.amb + 1 } }, g, false) else (sC, g, false)
  obtain ⟨winBefore₁,
    hinv₁_sub1⟩ : ∃ winBefore₁,
    SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R x₁.1
    { x₁.2.1 with win := false } ec winBefore₁ epExp := by
    dsimp only [x₁]
    split
    · exact ⟨_, simInvCXLazy_inject_amb_reject P Inv ℓ Dh encPt encT idOf lam qep q r (Nat.zero_lt_of_lt hr) x₀ s_R sC
        { g with win := false } ec winBefore epExp hinv rfl⟩
    · exact ⟨winBefore, simInvCXLazy_mono_r hinv (Nat.sub_le r 1)⟩
  have hinv₁ := simInvCXLazy_mono_r hinv₁_sub1 (Nat.le_sub_one_of_lt hr)
  have hx1_eqs : x₁.1.base.honest = sC.base.honest ∧ x₁.1.base.mir = sC.base.mir ∧ x₁.2.1 = g := by
    dsimp only [x₁]
    split <;> exact ⟨rfl, rfl, rfl⟩
  split
  · exact ⟨s_R, ec, winBefore₁, hinv₁⟩
  rename_i hnot_bound
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot_bound
  have hinw_Q : inReceiveOnlyEpoch sC.base.mir Q = false := Bool.eq_false_iff.mpr hnot_bound.1.1
  rcases hT : decT h.senderRatchetKey with _ | T
  · exact ⟨s_R, ec, winBefore₁, hinv₁⟩
  dsimp only
  let i := h.counter.toNat + 1
  let ser := w.take (w.length - 8)
  let tag := bytesToWord64LE (w.drop (w.length - 8))
  let c_fb : Fig8C Pt := ((sC.base.mir.epoch Q + 1, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
  rcases deliver_inTransit_syncC P (InvB Inv q r) Dh encT hinj epExp
    (max (sC.base.mir.epoch .A) (sC.base.mir.epoch .B)) hinv.hsim.hmeta hinv.huniq
    (fun wc hwc => ⟨(hinv.hsim.hhon wc hwc).1,
      (hinv.hsim.hhon wc hwc).2.1⟩) (fun rec_f hrec => ⟨(hinv.hsim.htrans_hon rec_f hrec).1,
      (hinv.hsim.htrans_hon rec_f hrec).2.1⟩)
    hinv.hsim.hcoll Q w htr_mir with ⟨_, c, r_fig8, hc_mem, hc_sender, hr_fig8, hpos_fig8, hhonC, hfwd_c⟩
  rcases honestEntryInvC_eq_raw P (InvB Inv q r) Dh encT epExp (hinv.hsim.hhon (w, c) hc_mem).1 hparse with ⟨_,
    hsrk, hctr, hc_raw⟩
  have htriv₁ : ∀ pos, x₁.2.1.trivial 3 pos = x₁.1.base.mir.trivial 3 pos := fun pos => by
    rw [hx1_eqs.2.2, hx1_eqs.2.1]
    exact hinv.hsim.hmeta.trivial_fig8 3 pos
  split
  · rename_i hev_true
    have hepoch : c.1.1 ≠ sC.base.mir.epoch Q + 1 := by
      change (((sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map fun c =>
        decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true at hev_true
      rw [hhonC] at hev_true
      simpa using hev_true
    have hev := fwdEvictCPure_deliver_eq_of_not_honest P ℓ Dh encPt encT idOf lam qep true Q w h.senderRatchetKey
      pq' c_fb x₁ (fun h => by cases h)
      (hx1_eqs.2.1.symm ▸ hinv.hsim.hcomp) (fun wc hwc =>
        hc_not_hon_of_ne hinj hinv hc_mem (toWire_raw_eq w hlen (sC.base.mir.epoch Q +
        1) (some T) i (effectiveHkdfSalt32 salt)) (fun h => hepoch (congrArg (fun z : Fig8C Pt =>
        z.1.1) h)) wc (hx1_eqs.1 ▸ hwc))
      htriv₁ (by rw [hx1_eqs.2.1]; dsimp only [c_fb]; omega)
    change ∃ s_R' ec' winBefore',
      SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R'
      (fwdEvictCPure P ℓ Dh encPt encT idOf lam qep true Q w true h.senderRatchetKey pq' c_fb x₁).2.1
      (clearWin (fwdEvictCPure P ℓ Dh encPt encT idOf lam qep true Q w true h.senderRatchetKey pq' c_fb
      x₁).2.2.1) ec' winBefore' epExp
    rw [hev.1, hev.2]
    exact ⟨s_R, ec, winBefore₁, hinv₁⟩
  · rename_i hev_false
    have hepoch : c.1.1 = sC.base.mir.epoch Q + 1 := by
      change ¬((((sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 ==
        Q.other).map (·.2)).map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true) = true at hev_false
      rw [hhonC] at hev_false
      simpa using hev_false
    let honestC := (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
    let c_mk : Fig8C Pt :=
      match honestC with | some c₀ => if c₀.2.2.2 = effectiveHkdfSalt32 salt then c₀ else c_fb | none => c_fb
    let r_out := fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true none h.senderRatchetKey pq' honestC c_mk x₁
    change ∃ s_R' ec' winBefore',
      SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' r_out.2.1
      { r_out.2.2.1 with win := false } ec' winBefore' epExp
    cases hg_win : g.win
    swap
    · have hwin := fwdCPure_of_win_true P ℓ Dh encPt encT idOf lam qep true Q w true none h.senderRatchetKey
        pq' honestC c_mk x₁ (hx1_eqs.2.2.symm ▸ hg_win)
      dsimp only [r_out]
      rw [hwin.1, hwin.2]
      exact ⟨s_R, ec, winBefore₁, hinv₁⟩
    have hg_eq0 : { g with win := false } = g := by
      cases g
      subst hg_win
      rfl
    rw [hx1_eqs.2.2, hg_eq0] at hinv₁_sub1
    have hpq' : InvB Inv q (r - 1) pq' := InvB.mono (Nat.sub_le r 1) (InvB.recv hS (hinv.hsim.hpqInv Q) hspqr)
    have hT_eq : T = Dh.dh (epExp (sC.base.mir.epoch Q + 1)) Dh.base := by
      rw [hsrk, hepoch, hdec] at hT
      exact Option.some.inj hT.symm
    have hT_ne0 : Dh.dh (epExp (sC.base.mir.epoch Q + 1)) Dh.base ≠ 0 := fun h0 =>
      hnot_zero (by rw [hT, hT_eq, h0]; simp)
    have hsrk_ep : h.senderRatchetKey = encT (Dh.dh (epExp (sC.base.mir.epoch Q + 1)) Dh.base) := hepoch ▸ hsrk
    have hQ_recv := sendsIn_succ_false_of_inWin_false sC.base.mir Q hinw_Q
    have hep_other : sC.base.mir.epoch Q.other = sC.base.mir.epoch Q + 1 := by
      have h1 : sC.base.mir.epoch Q + 1 ≤ sC.base.mir.epoch Q.other := by
        rw [← hepoch, ← hc_sender]
        exact (hinv.hsim.hhon (w, c) hc_mem).2.2.2
      have h2 := (hinv.hsim.hep_adj Q.other).2
      rw [Party.other_other] at h2
      omega
    have hinw_other : inReceiveOnlyEpoch sC.base.mir Q.other = false := Bool.eq_false_iff.mpr fun h0 => by
      have := (hinv.hsim.hep_adj Q.other).1 h0
      rw [Party.other_other] at this
      omega
    have hc_decomp : c = ((sC.base.mir.epoch Q + 1, some T), (i, ((ser, tag), c.2.2.2))) := by
      have hc1 : c.1 = (sC.base.mir.epoch Q + 1, some T) := by
        rw [← hepoch, hT_eq, ← hepoch]
        exact congrArg Prod.fst hc_raw
      have hc221 : c.2.2.1 = (ser, tag) := congrArg (fun z : Fig8C Pt => z.2.2.1) hc_raw
      rcases c with ⟨c1, c21, c221, c222⟩
      dsimp only at hc1 hctr hc221 ⊢
      rw [hc1, ← hctr, hc221]
    have hpos_mir_ep : r_mir.pos.epoch = sC.base.mir.epoch Q + 1 := by
      have hpred := List.find?_some hr_fig8
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
      rw [← hpos_fig8, (hinv.hsim.htrans_hon r_fig8 (List.mem_of_find?_eq_some hr_fig8)).2.2.1, hpred.2, hepoch]
    let g_init : GhostChain := ⟨some h.senderRatchetKey, sC.base.mir.epoch Q + 1, 0, []⟩
    have hrej_init : g_init.rejects i = false := by
      rw [g_init_rejects_eq _ _ i (by dsimp only [i]; omega) (by dsimp only [i]; omega)]
      exact decide_eq_false hnot_bound.1.2
    rcases (hinv.hsim.hspur Q).choose_spec.choose_spec.2 hinw_Q with ⟨hγ_Q, _, _⟩
    have haccept_new : ∀ (st' : Fig8St Pt) (pm : LibsignalMsgPublicPart × Plain ℓ),
        (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (g.st Q) c = some (st', sC.base.mir.epoch Q + 1,
          i, pm) →
        let s' : SimState (List (BitVec 8)) Pt ℓ :=
          { x₁.1.base with mir := x₁.1.base.mir.accept Q () r_mir.pos, pq := Function.update x₁.1.base.pq Q pq', unackA := x₁.1.base.unackA && Q != Party.A, chains := Function.update x₁.1.base.chains Q (pushChain (x₁.1.base.chains Q) (g_init.accept i)) }
        let kept' :=
          Function.update x₁.1.kept Q (Kept.recv (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (fs :=
          lFS P.C P.codec ℓ encT idOf 25000) c (x₁.1.kept Q))
        let g' := g.accept Q st' r_mir.pos
        ∃ s_R' ec' winBefore',
          SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' { x₁.1 with base := s', kept := kept' }
          { g' with win := false } ec' winBefore' epExp := by
      intro st' pm hfig s' kept' g'
      rcases lFig8_receive_newChain_accept P ℓ Dh encPt encT idOf lam Q (g.st Q) (sC.base.mir.epoch Q)
        (epExp (sC.base.mir.epoch Q)) h.senderRatchetKey (hinv.hsim.hst_id Q)
        (hinv.hsim.htcur Q) hQ_recv hγ_Q h.counter hrej_init T ((ser, tag), c.2.2.2) (hc_decomp ▸ hfig) with ⟨_,
        _, v', hst', hsync'⟩
      have hkept' : KeptInv P Dh encPt encT idOf lam { x₁.1 with base := s', kept := kept' } g' :=
        keptInv_recv_accept hinv₁_sub1.hkept Q (hinv.hsim.hst_id Q) c st' (sC.base.mir.epoch Q + 1, i, pm) hfig rfl rfl
      have hsync8' :=
        epochSync_recv_new_lazy P Inv Dh encPt encT idOf lam qep q
        (r - 1) x₀ s_R x₁.1 g ec winBefore₁ epExp hinv₁_sub1 Q w c c
        (hx1_eqs.1.symm ▸ hc_mem) hc_sender rfl (by rw [hinv.hsim.htcur Q]; exact hepoch) st' (sC.base.mir.epoch Q + 1,
        i, pm) hfig s'.honest g' rfl (fun h => h) (fun _ hwc => hwc)
      rw [show { g' with win := false } = g' by cases g; subst hg_win; rfl]
      obtain ⟨s_R', ec',
        hinv_new⟩ :=
        simInvCXLazy_deliver_newChain_accept P Inv Dh encPt encT idOf lam qep q
        (r - 1) x₀ s_R x₁.1 g ec winBefore₁ epExp hinv₁_sub1 Q
        (hx1_eqs.2.1.symm ▸ hinw_Q) (hx1_eqs.2.1.symm ▸ hQ_recv) (hx1_eqs.2.1.symm ▸ hinw_other)
          (hx1_eqs.2.1.symm ▸ hep_other) i pq' r_mir.pos (hx1_eqs.2.1.symm ▸ hpos_mir_ep) v'
        (by rw [hx1_eqs.2.1, ← hsrk_ep]; exact hsync') (hx1_eqs.2.1.symm ▸ hT_ne0) hpq' kept' s'
          (by dsimp only [s', g_init]; rw [hx1_eqs.2.1, hsrk_ep]) g'
          (by dsimp only [g']; rw [hst', hx1_eqs.2.1, ← hT_eq]) hkept' hsync8'
      exact ⟨s_R', ec', winBefore₁, simInvCXLazy_mono_r hinv_new (Nat.le_sub_one_of_lt hr)⟩
    have htr_x1 : x₁.1.base.mir.inTransit Q.other w = some r_mir := hx1_eqs.2.1.symm ▸ htr_mir
    have hdeliv_c : ∀ res_d, res_d = deliverPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) SM.Config.h1 Q c g →
        (res_d.1 = none ∧ res_d.2 = g ∧ False) ∨ (res_d = (some .rejected, g)) ∨
        (∃ st' pm, (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (g.st Q) c = some (st',
          sC.base.mir.epoch Q + 1, i, pm) ∧
          res_d = (some (.accepted (sC.base.mir.epoch Q + 1) i (if g.chall.contains r_fig8.pos then none else some pm)),
            g.accept Q st' r_fig8.pos)) := fun _ hr => by
      subst hr
      unfold deliverPure
      have hr_f : g.inTransit Q.other c = some r_fig8 := hg_eq0 ▸ hr_fig8
      simp only [hg_win, Bool.false_eq_true, ↓reduceIte, hr_f, SM.Config.h1, Bool.false_and]
      cases hfig : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (g.st Q) c with
      | none => exact Or.inr (Or.inl rfl)
      | some val =>
        rcases val with ⟨st', t', i', pm⟩
        rcases lFig8_receive_epoch_idx_eq Dh encPt P.C P.codec ℓ encT idOf lam (g.st Q) c hfig with ⟨ht', hi'⟩
        rw [hepoch] at ht'
        rw [← hctr] at hi'
        subst ht' hi'
        exact Or.inr (Or.inr ⟨st', pm, rfl, rfl⟩)
    dsimp only [r_out, c_mk, honestC]
    rw [hhonC]
    dsimp only
    by_cases hsalt : c.2.2.2 = effectiveHkdfSalt32 salt
    · simp only [hsalt, ↓reduceIte]
      unfold fwdCPure
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, hx1_eqs.2.2]
      have hfwd_c1 : fwdPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep +
        1) SM.Config.h1 x₁.1.base Q c g =
        deliverPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) SM.Config.h1 Q c g := by
        have h := hfwd_c (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1
        rw [hg_eq0] at h
        unfold fwdPure at h ⊢
        rw [hx1_eqs.1, hx1_eqs.2.1]
        exact h
      rw [hfwd_c1]
      rcases hdeliv_c _ rfl with ⟨_, _, hf⟩ | hr | ⟨st', pm, hfig, hr⟩
      · cases hf
      · rw [hr]
        unfold onAnswerPure
        dsimp only
        rw [← hx1_eqs.2.2]
        exact ⟨s_R, ec, winBefore₁, hinv₁⟩
      · rw [hr]
        unfold onAnswerPure onAcceptPure
        dsimp only
        rw [htr_x1, hpos_fig8]
        exact haccept_new st' pm hfig
    · simp only [hsalt, ↓reduceIte]
      have hc_ne : c ≠ c_fb := fun heq => hsalt (congrArg (fun z : Fig8C Pt => z.2.2.2) heq)
      have hc_ne_dec : decide (c ≠ c_fb) = true := decide_eq_true hc_ne
      change ∃ s_R' ec' winBefore', SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R'
        (fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true none h.senderRatchetKey pq' (some c) c_fb x₁).2.1
        { (fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true none h.senderRatchetKey pq'
          (some c) c_fb x₁).2.2.1 with win := false } ec' winBefore' epExp
      cases hsafe : x₁.1.base.mir.safeInj 3
      · unfold fwdCPure
        simp only [hc_ne_dec, hsafe, Bool.not_false, Bool.and_self, ↓reduceIte, hx1_eqs.2.2]
        rcases heval : predictReceiveWithSnapshots (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (fs :=
          lFS P.C P.codec ℓ encT idOf 25000) P x₁.1 Q w c c_fb with _ | (_ | ⟨t_ev, i_ev, pm_ev⟩)
        · dsimp only
          rw [← hx1_eqs.2.2]
          exact ⟨s_R, ec, winBefore₁, hinv₁⟩
        · exact ⟨s_R, ec, winBefore₁, hinv₁⟩
        · rcases evalCK_some_some_epoch_idx_eq P ℓ Dh encPt encT idOf lam x₁.1 Q w c c_fb heval with ⟨ht_ev, hi_ev⟩
          dsimp only [c_fb] at ht_ev hi_ev
          subst ht_ev hi_ev
          dsimp only
          rcases hdeliv_c _ rfl with ⟨_, _, hf⟩ | hr | ⟨st', pm, hfig, hr⟩
          · cases hf
          · rw [hr]
            dsimp only
            rw [← hx1_eqs.2.2]
            exact ⟨s_R, ec, winBefore₁, hinv₁⟩
          · rw [hr]
            dsimp only
            unfold onAcceptPure
            dsimp only
            rw [htr_x1, hpos_fig8]
            exact haccept_new st' pm hfig
      · have hplain_eq : fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true none h.senderRatchetKey pq'
          (some c) c_fb x₁ =
            fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w true none h.senderRatchetKey pq' none c_fb x₁ := by
              unfold fwdCPure
              simp [hsafe]
        rw [hplain_eq]
        have hpres :=
          fwdCPure_plain_deliver_eq_of_not_honest P ℓ Dh encPt encT idOf lam qep Q w none h.senderRatchetKey
          pq' c_fb x₁ hsafe
          (hx1_eqs.2.1.symm ▸ hinv.hsim.hcomp) (fun wc hwc =>
            hc_not_hon_of_ne hinj hinv hc_mem (toWire_raw_eq w hlen (sC.base.mir.epoch Q +
            1) (some T) i (effectiveHkdfSalt32 salt)) hc_ne wc (hx1_eqs.1 ▸ hwc))
          htriv₁ (by rw [hx1_eqs.2.1]; dsimp only [c_fb]; omega)
        unfold clearWin at hpres
        rw [hpres.1, hpres.2]
        exact ⟨s_R, ec, winBefore₁, hinv₁⟩

theorem kemFailSimImpl_deliver_preserves_simInvCXLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hinj : Function.Injective encT) (hdec : ∀ T, decT (encT T) = some T)
    (lam : Pt) (qep q r' r : ℕ) (hS : SpqrCLocal P.spqr q Inv) (hr : r' <
      r) (Q : Party) (w : List (BitVec 8)) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (tr : KemFailTrackState P.C.F)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC { g with win := false } ec winBefore epExp)
    (z : Option (SM.RecvResult (Plain ℓ)) × (LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ ×
      (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) × KemFailTrackState P.C.F))
    (hz : z ∈ support ((kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep (.inr (.inl (.inl (.inr (Q,
      w)))))).run (sC, (g, false), tr))) :
    ∃ s_R' ec' winBefore',
      SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' z.2.1
      { z.2.2.1.1 with win := false } ec' winBefore' epExp := by
  have heq := kemFailSimImpl_deliver_eq_simRecvStepC P K ℓ Dh encPt encT decT idOf lam qep sC (g, false) tr Q w hz
  rw [congrArg (·.2.1) heq, congrArg (·.2.2.1) heq]
  exact simRecvStepC_deliver_preserves_simInvCXLazy P Inv ℓ Dh encPt encT decT idOf hinj hdec lam qep q r' r
    hS hr Q w x₀ s_R sC g ec winBefore epExp hinv

theorem simRecvStepC_deliver_epoch_cases_of_simInvCXLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) {InvPQ : ℕ → List (BitVec 8) → Prop} (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ) {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8))}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (Q : Party) (w : List (BitVec 8)) (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (gh : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool)
    (hsim : SimInvCXLazy P InvPQ ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC
      { gh.1 with win := false } ec winBefore epExp) :
    let s' := (simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC, gh)).2.1.base
    s'.honest = sC.base.honest ∧ (s'.mir.epoch = sC.base.mir.epoch ∨
      (inReceiveOnlyEpoch sC.base.mir Q = false ∧ inReceiveOnlyEpoch s'.mir Q = true ∧ s'.mir.epoch =
        Function.update sC.base.mir.epoch Q (sC.base.mir.epoch Q + 1))) := by
  obtain ⟨hhon, hmir_cases⟩ := simRecvStepC_deliver_honest_and_mir P ℓ Dh encPt encT decT idOf lam qep Q w sC gh
  refine ⟨hhon, ?_⟩
  rcases hmir_cases with hmir | ⟨r_mir, htr_mir, hmir⟩
  · exact Or.inl (congrArg (·.epoch) hmir)
  · have hmir_pred := List.find?_some htr_mir
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmir_pred
    have hmap_mem : (r_mir.pos,
      w) ∈ ({ gh.1 with win := false }).trans.map (fun r : SM.Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) =>
      (r.pos, LibsignalSim.toWire r.ct)) := by
      rw [← hsim.hsim.hmeta.htrans_fig8, ← hmir_pred.2]
      exact List.mem_map_of_mem (List.mem_of_find?_eq_some htr_mir)
    rcases List.mem_map.mp hmap_mem with ⟨r₀, hr₀, hpair₀⟩
    rcases hsim.hsim.htrans_hon r₀ hr₀ with ⟨hc_mem, hsender₀, hep₀, _⟩
    have hpos₀ : r₀.pos = r_mir.pos := congrArg Prod.fst hpair₀
    have hc_sender : Party.senderOf r₀.ct.1.1 = Q.other := by rw [← hsender₀, hpos₀, hmir_pred.1]
    have hpos_ep : r_mir.pos.epoch = r₀.ct.1.1 := by rw [← hpos₀, hep₀]
    have hc_le_other : r₀.ct.1.1 ≤ sC.base.mir.epoch Q.other := by
      have := (hsim.hsim.hhon _ hc_mem).2.2.2
      rwa [hc_sender] at this
    have hother_le : sC.base.mir.epoch Q.other ≤ sC.base.mir.epoch Q + 1 := by
      have h := (hsim.hsim.hep_adj Q.other).2
      cases Q <;> exact h
    have hep_acc : (simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC,
      gh)).2.1.base.mir.epoch = Function.update sC.base.mir.epoch Q (max (sC.base.mir.epoch Q) r_mir.pos.epoch) := by
      rw [hmir]
      rfl
    by_cases hle : r_mir.pos.epoch ≤ sC.base.mir.epoch Q
    · exact Or.inl (by rw [hep_acc, Nat.max_eq_left hle, Function.update_eq_self])
    · have heq_ep : r_mir.pos.epoch = sC.base.mir.epoch Q + 1 := by omega
      have hmax_eq : max (sC.base.mir.epoch Q) r_mir.pos.epoch = sC.base.mir.epoch Q + 1 := by omega
      have hsender_ep : Party.senderOf (sC.base.mir.epoch Q + 1) = Q.other := by rwa [← heq_ep, hpos_ep]
      refine Or.inr ⟨?_, ?_, by rw [hep_acc, hmax_eq]⟩
      · unfold inReceiveOnlyEpoch
        revert hsender_ep
        generalize sC.base.mir.epoch Q = n
        cases Q <;> unfold Party.senderOf Party.other Party.sendsIn <;> split <;> intro h <;> cases h <;>
          simp_all <;> omega
      · unfold inReceiveOnlyEpoch
        rw [hep_acc, hmax_eq, Function.update_self]
        revert hsender_ep
        generalize sC.base.mir.epoch Q = n
        cases Q <;> unfold Party.senderOf Party.other Party.sendsIn <;> split <;> intro h <;> cases h <;> simp_all

theorem simRecvStepC_deliver_preserves_evictedSpurHistGameInv_of_simInvCXLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (hspqr_eq : P.spqr = spqrV1SessionUniformCoins P.C.F K)
    {InvPQ : ℕ → List (BitVec 8) → Prop} (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hinj : Function.Injective encT) (lam : Pt) (qep q r w_rem : ℕ)
    (hInv_top : ∀ n st, InvPQ n st → ∃ w_top, CryptoVerification.SpqrV1Sync.SendTotal.TopStateW P.C.F K st w_top)
    (Q : Party) (w : List (BitVec 8)) (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (gh : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool)
    (hInv : EvictedSpurHistGameInv P K qep w_rem sC)
    (hEx : EvictedSpurSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r sC gh.1) :
    EvictedSpurHistGameInv P K qep w_rem (simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC, gh)).2.1 := by
  rcases hEx with ⟨x₀, s_R, ec, winBefore, epExp, hsim, _⟩
  unfold simRecvStepC simRecvStepCGen
  by_cases hst : sC.base.stopped = true
  · simp [hst, hInv]
  simp only [hst, Bool.false_eq_true, ↓reduceIte]
  by_cases hwin : sC.base.mir.win = true
  · simp [hwin, hInv]
  simp only [hwin, Bool.false_eq_true, ↓reduceIte]
  rcases htr_mir : sC.base.mir.inTransit Q.other w with _ | r_mir
  · simp [hInv]
  simp only [Option.isNone_some, Bool.and_false, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases deliver_inTransit_mem hsim.hsim.hmeta (fun r hr => ⟨(hsim.hsim.htrans_hon r hr).1,
    (hsim.hsim.htrans_hon r hr).2.1⟩) Q w htr_mir with ⟨c, hc_mem, hc_sender⟩
  have hhonC := honestC_eq_some_of_memC P (InvB InvPQ q r) Dh encT hinj epExp
    (max (sC.base.mir.epoch .A) (sC.base.mir.epoch .B)) sC.base hsim.huniq Q w c hc_mem hc_sender (fun wc hwc =>
    ⟨(hsim.hsim.hhon wc hwc).1, (hsim.hsim.hhon wc hwc).2.1⟩) hsim.hsim.hcoll
  by_cases hlen : w.length < 9
  · simp [hlen, hInv]
  simp only [hlen, ↓reduceIte]
  rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, body⟩
  · exact hInv
  dsimp only
  by_cases haddr : (!(addressCheckPasses h.addresses (P.expectedAddrs Q))) = true
  · simp [haddr, hInv]
  simp only [haddr, Bool.false_eq_true, ↓reduceIte]
  by_cases hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = true
  · simp [hpan, hInv]
  simp only [hpan, Bool.false_eq_true, ↓reduceIte]
  rcases hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet with _ | ⟨pq', salt⟩
  · exact hInv
  dsimp only
  have hreach : Corr.SpqrReachFrom (spqrV1SessionUniformCoins P.C.F K) (sC.base.pq Q) pq' :=
    .recv (.refl _) (hspqr_eq ▸ hspqr)
  rcases hsim.hsim.hpqInv Q with ⟨n_q, _, hInv_q⟩
  rcases hInv_top n_q (sC.base.pq Q) hInv_q with ⟨w_acc, hw_acc⟩
  cases hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey)
  swap
  · rename_i ci
    dsimp only
    split
    · exact hInv
    rcases fwdCPure_deliver_base_cases P ℓ Dh encPt encT idOf lam qep true Q w (some ci) h.senderRatchetKey pq' _ _ (sC,
      gh) with hbase_eq | ⟨i₁, m₁, hbase_eq⟩
    · exact evictedSpurHistGameInv_preserve_of_unchanged_pq_honest hInv (congrArg (·.honest) hbase_eq)
        (congrArg (·.pq) hbase_eq) (fun R t ht => by rwa [hbase_eq] at ht) (fun R => by rw [hbase_eq])
    · exact evictedSpurHistGameInv_deliver_existing_chain hInv hreach hbase_eq (fun R =>
        hbase_eq ▸ onAcceptPure_epoch_le qep Q w true _ i₁ m₁ (some ci) h.senderRatchetKey pq' sC.base R)
  have hstop := Bool.eq_false_iff.mpr hst
  simp only [show { sC.base with amb := sC.base.amb + 1, stopped := false } = { sC.base with amb := sC.base.amb + 1 } by cases h_s : sC.base; rw [h_s] at hstop; subst hstop; rfl]
  let x₁ : JointC (List (BitVec 8)) Pt ℓ :=
    if inReceiveOnlyEpoch sC.base.mir Q || (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) then
    ({ sC with base := { sC.base with amb := sC.base.amb + 1 } }, gh) else (sC, gh)
  have hx1 : x₁.1.base.honest = sC.base.honest ∧ x₁.1.base.pq = sC.base.pq ∧ x₁.1.base.chains = sC.base.chains ∧
    x₁.1.base.mir = sC.base.mir ∧ x₁.2.1 = gh.1 := by
    dsimp only [x₁]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hInv₁ := evictedSpurHistGameInv_preserve_of_unchanged_pq_honest hInv hx1.1 hx1.2.1
    (fun R t ht => by rwa [hx1.2.2.1] at ht) (fun R => by rw [hx1.2.2.2.1])
  split
  · exact hInv
  split
  · exact hInv
  split
  · exact hInv₁
  rcases hT : decT h.senderRatchetKey with _ | T
  · exact hInv₁
  dsimp only
  let c_fb : Fig8C Pt := ((sC.base.mir.epoch Q + 1, some T), (h.counter.toNat + 1, ((w.take (w.length - 8),
    bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)))
  split
  · rename_i hev_true
    have hepoch : c.1.1 ≠ sC.base.mir.epoch Q + 1 := by
      change (((sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map fun c =>
        decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true at hev_true
      rw [hhonC] at hev_true
      simpa using hev_true
    have hev := fwdEvictCPure_deliver_eq_of_not_honest P ℓ Dh encPt encT idOf lam qep true Q w h.senderRatchetKey
      pq' c_fb x₁ (fun h => by cases h)
      (hx1.2.2.2.1.symm ▸ hsim.hsim.hcomp) (fun wc hwc =>
        hc_not_hon_of_ne hinj hsim hc_mem (toWire_raw_eq w hlen (sC.base.mir.epoch Q + 1) (some T) (h.counter.toNat +
        1) (effectiveHkdfSalt32 salt)) (fun h => hepoch (congrArg (fun z : Fig8C Pt => z.1.1) h)) wc (hx1.1 ▸ hwc))
      (fun pos => by rw [hx1.2.2.2.2, hx1.2.2.2.1]; exact hsim.hsim.hmeta.trivial_fig8 3 pos)
        (by rw [hx1.2.2.2.1]; dsimp only [c_fb]; omega)
    change EvictedSpurHistGameInv P K qep w_rem
      (fwdEvictCPure P ℓ Dh encPt encT idOf lam qep true Q w true h.senderRatchetKey pq' c_fb x₁).2.1
    rw [hev.1]
    exact hInv₁
  · rename_i hev_false
    have hepoch : c.1.1 = sC.base.mir.epoch Q + 1 := by
      change ¬((((sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 ==
        Q.other).map (·.2)).map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true) = true at hev_false
      rw [hhonC] at hev_false
      simpa using hev_false
    let honestC := (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
    let c_mk : Fig8C Pt :=
      match honestC with | some c₀ => if c₀.2.2.2 = effectiveHkdfSalt32 salt then c₀ else c_fb | none => c_fb
    have hc_mk_ep : c_mk.1.1 = c.1.1 := by
      dsimp only [c_mk, honestC]
      rw [hhonC]
      dsimp only
      split <;> [rfl; exact hepoch.symm]
    change EvictedSpurHistGameInv P K qep w_rem
      (fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true none h.senderRatchetKey pq' honestC c_mk x₁).2.1
    rcases fwdCPure_deliver_base_cases P ℓ Dh encPt encT idOf lam qep true Q w none h.senderRatchetKey pq'
      honestC c_mk x₁ with hbase_eq | ⟨i₁, m₁, hbase_eq⟩
    · exact evictedSpurHistGameInv_preserve_of_unchanged_pq_honest hInv₁ (congrArg (·.honest) hbase_eq)
        (congrArg (·.pq) hbase_eq) (fun R t ht => by rwa [hbase_eq] at ht) (fun R => by rw [hbase_eq])
    · exact evictedSpurHistGameInv_deliver_new_chain hInv₁ (hx1.1.symm ▸ hc_mem) hc_mk_ep hc_sender hparse
        (hx1.2.1.symm ▸ hw_acc) (hx1.2.1.symm ▸ hspqr_eq ▸ hspqr) hbase_eq
        (fun R => hbase_eq ▸ onAcceptPure_epoch_le qep Q w true _ i₁ m₁ none h.senderRatchetKey pq' x₁.1.base R)

omit [DecidableEq Pt] [SampleableType Pt] in
theorem validSpurBase_of_inWin_false_and_root_eq {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    {P : Params PQ PQC} {Inv : PQ → Prop} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {qep q r' : ℕ} {x₀ : BitVec 256}
    {s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))} {s s' : SimState PQ Pt ℓ}
    {s_fig8 s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec' : Party → BitVec 256} {winBefore' : ℕ → Bool} {epExp : ℕ → BitVec 256}
    {R : Party} {rk_base : Ratchet.RootKey} {T_base : Pt}
    (hsim' : SimInvCLazy P Inv ℓ Dh encPt encT qep q r' x₀ s_R' s' s_fig8' ec' winBefore' epExp)
    (hbase : ValidSpurBase P ℓ Dh encPt s s_fig8 epExp R rk_base T_base)
    (hinw : inReceiveOnlyEpoch s.mir R = false) (hinw' : inReceiveOnlyEpoch s'.mir R = false)
    (hep : s'.mir.epoch R = s.mir.epoch R) (hroot : (s_fig8'.st R).root = (s_fig8.st R).root) :
    ValidSpurBase P ℓ Dh encPt s' s_fig8' epExp R rk_base T_base := by
  rcases hsim'.hspur R with ⟨_, _, _, hni⟩
  rcases hni hinw' with ⟨hγ', hpos', hvS'⟩
  exact ⟨fun h => (by rw [hinw'] at h; cases h), fun _ => ⟨hγ',
    fun h0 => (by have hpos0 := hpos' h0; rw [hroot, hep] at hpos0 ⊢; exact ⟨((hbase.2 hinw).2.1 (hep ▸ h0)).1, hpos0.2⟩), hvS'⟩⟩

omit [DecidableEq Pt] [SampleableType Pt] in
theorem evictedSpurSimInvLazy_party_of_inWin_true
    {P : Params (List (BitVec 8)) (BitVec 512)} {K : MlKem} {InvPQ : ℕ → List (BitVec 8) → Prop}
    (hInv_top : ∀ n pq, InvPQ n pq → CryptoVerification.SpqrV1Sync.SendTotal.TopState P.C.F K pq)
    {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {qep q r' : ℕ} {x₀ : BitVec 256}
    {s_R' : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8))}
    {sC' : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ}
    {g' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec' : Party → BitVec 256} {winBefore' : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hhist' : Proofs.Refinement.SpqrHistoryInv P K sC'.base)
    (hsim' : SimInvCXLazy P InvPQ ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' sC'
      { g' with win := false } ec' winBefore' epExp)
    (R : Party) (hinw' : inReceiveOnlyEpoch sC'.base.mir R = true) :
    ∃ w_acc rk_base T_base, ValidEvictAccWitness P K sC'.base R w_acc ∧
      ValidSpurBase P ℓ Dh encPt sC'.base { g' with win := false } epExp R rk_base T_base ∧
      (inReceiveOnlyEpoch sC'.base.mir R = false → spurBadList P encPt Dh R rk_base T_base
        (Proofs.Refinement.evictedSpurCandList P epExp w_acc (Proofs.Refinement.honestBeforeEpoch sC'.base.honest
          (Proofs.Refinement.evictAccEpoch sC'.base.mir R)))
        (epExp (sC'.base.mir.epoch R)) = false) := by
  rcases hsim'.hsim.hspur R with ⟨rk, T, ht, hf⟩
  obtain ⟨w_acc, hw⟩ := exists_validEvictAccWitness hInv_top hhist' hsim'.hsim R
  exact ⟨w_acc, rk, T, hw, ⟨fun h => ⟨(ht h).1, (ht h).2.1, (ht h).2.2.1⟩, hf⟩, fun h => by rw [hinw'] at h; cases h⟩

omit [DecidableEq Pt] [SampleableType Pt] in
theorem evictedSpurSimInvLazy_of_step
    {P : Params (List (BitVec 8)) (BitVec 512)} {K : MlKem} {InvPQ : ℕ → List (BitVec 8) → Prop}
    (hInv_top : ∀ n pq, InvPQ n pq → CryptoVerification.SpqrV1Sync.SendTotal.TopState P.C.F K pq)
    {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {qep q r' : ℕ} {x₀ : BitVec 256}
    {s_R' : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8))}
    {sC sC' : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ}
    {g g' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec' : Party → BitVec 256} {winBefore' : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hhist' : Proofs.Refinement.SpqrHistoryInv P K sC'.base)
    (hsim' : SimInvCXLazy P InvPQ ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' sC'
      { g' with win := false } ec' winBefore' epExp)
    (hspur_lazy : ∀ R, ∃ w_acc rk_base T_base, ValidEvictAccWitness P K sC.base R w_acc ∧
      ValidSpurBase P ℓ Dh encPt sC.base { g with win := false } epExp R rk_base T_base ∧
      (inReceiveOnlyEpoch sC.base.mir R = false → spurBadList P encPt Dh R rk_base T_base
        (Proofs.Refinement.evictedSpurCandList P epExp w_acc (Proofs.Refinement.honestBeforeEpoch sC.base.honest
          (Proofs.Refinement.evictAccEpoch sC.base.mir R)))
        (epExp (sC.base.mir.epoch R)) = false))
    (hpres : ∀ R, inReceiveOnlyEpoch sC'.base.mir R = false →
      sC'.base.mir.epoch R = sC.base.mir.epoch R ∧ (∀ wc ∈ sC.base.honest, wc ∈ sC'.base.honest) ∧
      Proofs.Refinement.honestBeforeEpoch sC'.base.honest (Proofs.Refinement.evictAccEpoch sC'.base.mir R) =
        Proofs.Refinement.honestBeforeEpoch sC.base.honest (Proofs.Refinement.evictAccEpoch sC.base.mir R) ∧
      Corr.SpqrReachFrom (spqrV1SessionUniformCoins P.C.F K) (sC.base.pq R) (sC'.base.pq R) ∧
      (∀ rk_b T_b, ValidSpurBase P ℓ Dh encPt sC.base { g with win := false } epExp R rk_b T_b →
        ValidSpurBase P ℓ Dh encPt sC'.base { g' with win := false } epExp R rk_b T_b)) :
    EvictedSpurSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r' sC' g' := by
  refine ⟨x₀, s_R', ec', winBefore', epExp, hsim', fun R => ?_⟩
  by_cases hinw' : inReceiveOnlyEpoch sC'.base.mir R = false
  · obtain ⟨hep, hhon_sub, hhon_before, hreach, hbase_pres⟩ := hpres R hinw'
    have hinw : inReceiveOnlyEpoch sC.base.mir R = false := by
      unfold inReceiveOnlyEpoch at hinw' ⊢
      rwa [hep] at hinw'
    have hev_eq : Proofs.Refinement.evictAccEpoch sC'.base.mir R = Proofs.Refinement.evictAccEpoch sC.base.mir R := by
      unfold Proofs.Refinement.evictAccEpoch
      rw [hinw', hinw, hep]
    obtain ⟨w_acc, rk, T, hw_acc, hbase, hno_spur⟩ := hspur_lazy R
    exact ⟨w_acc, rk, T,
      fun hge => by rw [hev_eq] at hge ⊢; obtain ⟨w1, c1, h1, b1, p1, p2, s1, hm, h2, h3, h4, h5, h6, h7⟩ := hw_acc hge; exact ⟨w1, c1, h1, b1, p1, p2, s1, hhon_sub _ hm, h2, h3, h4, h5, h6, Proofs.Refinement.spqrReachFrom_trans h7 hreach⟩,
      hbase_pres rk T hbase, fun _ => by rw [hhon_before, hep]; exact hno_spur hinw⟩
  · exact evictedSpurSimInvLazy_party_of_inWin_true hInv_top hhist' hsim' R (Bool.eq_true_of_not_eq_false hinw')


theorem simCorrPureC_preserves_simInvCLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r' r : ℕ) (hr : r' ≤ r) (Q : Party) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hguard_f : (!(sC.base.mir.corrAllowed Q) || inReceiveOnlyEpoch sC.base.mir Q ||
      !(SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = false) :
    let s := sC.base
    let figSt := s_fig8.st Q
    let chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
        match figSt.γ with
        | .exp x => Function.update s.chains Party.A ((s.chains Party.A).map fun g =>
            if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => s.chains
      else s.chains
    let s' : SimState (List (BitVec 8)) Pt ℓ := { s with mir := s.mir.afterCorr Q, chains := chains }
    SimInvCLazy P (InvB Inv q r') ℓ Dh encPt encT qep q r' x₀ (s_R.afterCorr Q) s'
      (s_fig8.afterCorr Q) ec winBefore epExp := by
  intro s figSt chains s'
  have hcorr_mir : s.mir.corrAllowed Q = true := by
    revert hguard_f
    cases s.mir.corrAllowed Q <;> simp
  have hinw_mir : inReceiveOnlyEpoch s.mir Q = false := by
    revert hguard_f
    cases inReceiveOnlyEpoch s.mir Q <;> simp
  have hB0 : Q = .B → s.mir.epoch .B = 0 → figSt.γ = .exp x₀ := fun hQB hep0 => by
    subst hQB
    rcases hinv.hsim.hspur .B with ⟨_, _, _, hni⟩
    have hγ := (hni hinw_mir).1
    rwa [hep0, hinv.hsim.hepExp0] at hγ
  have hres_eq : resolveSim (encT (Dh.dh x₀ Dh.base)) s' =
    { resolveSim (encT (Dh.dh x₀ Dh.base)) s with mir := s.mir.afterCorr Q } :=
    resolveSim_afterCorr_B_epoch0 Dh encT (encT (Dh.dh x₀ Dh.base)) s Q figSt x₀ rfl hB0
  have hchains_ep : ∀ R, (chains R).map (·.epoch) = (s.chains R).map (·.epoch) := fun R => by
    dsimp only [chains]
    split
    · cases figSt.γ with
      | pub _ => rfl
      | exp x => dsimp only; cases R with
        | A =>
          rw [Function.update_self]
          exact c8_map_epoch_resolve_list (s.chains .A) (encT (Dh.dh x Dh.base))
        | B => rw [Function.update_of_ne (by decide : Party.B ≠ Party.A)]
    · rfl
  refine
    { hmeta := hinv.hsim.hmeta.afterCorr_preserves Q chains
      hcomp := comp_healedBy_false_afterCorr s.mir 3 Q hcorr_mir hinv.hsim.hcomp
      hec := hinv.hsim.hec, hwinBefore := hinv.hsim.hwinBefore
      hamb := by
        have := hinv.hsim.hamb
        dsimp [s', s]
        omega
      hamb_strict := fun h => by
        have := hinv.hsim.hamb_strict h
        dsimp [s', s]
        omega
      hidx_le := fun R => by
        change sC.base.mir.idx R + r' ≤ q
        have := hinv.hsim.hidx_le R
        omega
      hhon_len := by
        have := hinv.hsim.hhon_len
        dsimp [s', s]
        omega
      hep_le := hinv.hsim.hep_le, hep_adj := hinv.hsim.hep_adj
      hst_R := fun R => by
        change s_R.st R = expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' R (s_fig8.st R) (ec R)
        rw [hinv.hsim.hst_R R]
        exact c8_expectedGhost_congr P Dh encPt (encT
          (Dh.dh x₀ Dh.base)) s s' R (s_fig8.st R) (ec R) rfl (by rw [hres_eq]) (fun _ => rfl) rfl rfl rfl
      hst_id := hinv.hsim.hst_id, htcur := hinv.hsim.htcur, hepExp0 := hinv.hsim.hepExp0, hspur := hinv.hsim.hspur
      hchainsA := by
        dsimp only [s', chains]
        split
        · cases figSt.γ with
          | pub _ => exact hinv.hsim.hchainsA
          | exp x =>
            dsimp only
            rw [Function.update_self]
            exact chainsEpochInvA_resolve hinv.hsim.hchainsA (encT (Dh.dh x Dh.base))
        · exact hinv.hsim.hchainsA
      hchainsA_ep := by
        change (chains .A).map (·.epoch) = epListA (s.mir.epoch .A / 2)
        rw [hchains_ep .A]
        exact hinv.hsim.hchainsA_ep
      hchainsB_ep := by
        change (chains .B).map (·.epoch) = epListB ((s.mir.epoch .B + 1) / 2)
        rw [hchains_ep .B]
        exact hinv.hsim.hchainsB_ep
      hchainsB_none := by
        have hB : chains .B = s.chains .B := by
          dsimp only [chains]
          split <;> [cases figSt.γ <;> simp; rfl]
        dsimp only [s']
        rw [hB]
        exact hinv.hsim.hchainsB_none
      hchains_sync := fun R g' hg' => ?_
      hhon := hinv.hsim.hhon, htrans_hon := hinv.hsim.htrans_hon, hcoll := hinv.hsim.hcoll
      hcorrB0 := hcorrB0_afterCorr hB0 hinv.hsim.hcorrB0
      hpqInv := fun R => InvB.mono hr (hinv.hsim.hpqInv R) }
  by_cases hcond : (Q == Party.B && s.mir.epoch Party.B == 0) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨hQB, hep0⟩
    have hchains_eq : chains =
      Function.update s.chains Party.A ((s.chains Party.A).map fun g =>
      if g.key.isNone then { g with key := some (encT (Dh.dh x₀ Dh.base)) } else g) := by
      simp [chains, hQB, hep0, hB0 hQB hep0]
    cases R with
    | B =>
      change g' ∈ chains .B at hg'
      rw [hchains_eq, Function.update_of_ne (by decide : Party.B ≠ Party.A)] at hg'
      exact hinv.hsim.hchains_sync .B g' hg'
    | A =>
      change g' ∈ chains .A at hg'
      rw [hchains_eq, Function.update_self, List.mem_map] at hg'
      rcases hg' with ⟨g, hg, rfl⟩
      rcases hinv.hsim.hchains_sync .A g hg with ⟨hgep, hgsend, hgkey, v, hvR, hsync⟩
      rw [show (if g.key.isNone then { g with key := some (encT (Dh.dh x₀ Dh.base)) } else g).epoch = g.epoch by split <;> rfl,
        show (if (if g.key.isNone then { g with key := some (encT (Dh.dh x₀ Dh.base)) } else g).key.isNone then some (encT (Dh.dh x₀ Dh.base))
          else (if g.key.isNone then { g with key := some (encT (Dh.dh x₀ Dh.base)) } else g).key) = (if g.key.isNone then some (encT (Dh.dh x₀ Dh.base)) else g.key) by cases hk : g.key <;> simp [hk]]
      exact ⟨hgep, hgsend, hgkey, v,
        hvR, by split <;> [exact ⟨hsync.last_eq, hsync.last_lt, hsync.nodup_skipped, hsync.len_skipped, hsync.mem_skipped, hsync.skippedKeys_le⟩; exact hsync]⟩
  · change g' ∈ chains R at hg'
    rw [show chains = s.chains from ite_eq_right hcond] at hg'
    exact hinv.hsim.hchains_sync R g' hg'

theorem simCorrPureC_preserves_simInvCXLazy_of_guard_false
    (P : Params (List (BitVec 8)) (BitVec 512)) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r' r : ℕ) (hq32 : q < 2 ^ 32) (hr : r' ≤ r)
    (Q : Party) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hguard_f : (!(sC.base.mir.corrAllowed Q) || inReceiveOnlyEpoch sC.base.mir Q ||
      !(SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = false) :
    let s := sC.base
    let figSt := s_fig8.st Q
    let chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
        match figSt.γ with
        | .exp x => Function.update s.chains Party.A ((s.chains Party.A).map fun g =>
            if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => s.chains
      else s.chains
    let g_snap := toGhost (P := P) { s with chains := chains } Q figSt
    let s' : SimState (List (BitVec 8)) Pt ℓ := { s with mir := s.mir.afterCorr Q, chains := chains }
    let sC' : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ :=
      { sC with base := s', kept := Function.update sC.kept Q (Kept.ofSt figSt), snaps := (Q, s.mir.epoch Q,
        g_snap) :: sC.snaps }
    SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ (s_R.afterCorr Q) sC'
      (s_fig8.afterCorr Q) ec winBefore epExp := by
  intro s figSt chains g_snap s' sC'
  have hinw_mir : inReceiveOnlyEpoch s.mir Q = false := by
    revert hguard_f
    cases inReceiveOnlyEpoch s.mir Q <;> simp
  have hnospk_mir : SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q = true := by
    revert hguard_f
    cases SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q <;> simp
  refine ⟨simCorrPureC_preserves_simInvCLazy P Inv ℓ Dh encPt encT idOf lam qep q r' r hr Q x₀ s_R sC s_fig8
    ec winBefore epExp hinv hguard_f,
    hinv.huniq, c8_keptInv_corr P Dh encPt encT idOf lam Q sC s' ((Q, s.mir.epoch Q,
      g_snap) :: sC.snaps) s_fig8 hinv.hkept rfl (fun _ _ => rfl), hinv.hidx, fun hwin' => ?_⟩
  rcases hinv.hsync hwin' with ⟨K, rk, hK⟩
  refine ⟨K, rk, { hK with hsnaps := fun snap hsnap => ?_ }⟩
  rcases List.mem_cons.mp hsnap with rfl | hsnap
  swap
  exact hK.hsnaps snap hsnap
  have hsends_Q : Q.sendsIn (s.mir.epoch Q) = true := by
    unfold inReceiveOnlyEpoch at hinw_mir
    simpa using hinw_mir
  have hchains_Q : chains Q = s.chains Q := by
    cases Q <;> [dsimp [chains]; (dsimp [chains]; split <;> [cases figSt.γ <;> simp; rfl])]
  have hno_none_Q : ∀ g ∈ s.chains Q, g.key.isNone = false := by
    cases Q with
    | B => exact hinv.hsim.hchainsB_none
    | A =>
      exact chainsEpochInvA_no_none hinv.hsim.hchainsA
        (by unfold SM.noAliceCorrWhileAliceBelowEpoch10 at hnospk_mir; simpa using hnospk_mir)
  rcases hinv.hsim.hspur Q with ⟨_, _, _, hni⟩
  rcases hni hinw_mir with ⟨hγ_Q, _, vS, hvS, _⟩
  have hsend_Q : vS.chainKey = lChainAt P.C.F (K (s.mir.epoch Q)) vS.lastIndex := by
    have h := hK.hsend Q vS hvS (by rw [hinv.hsim.htcur Q]; exact hsends_Q)
    rwa [hinv.hsim.htcur Q] at h
  refine ⟨hsends_Q, by change s.mir.epoch Q ≤ max (s_fig8.st .A).tcur (s_fig8.st .B).tcur; rw [hinv.hsim.htcur .A, hinv.hsim.htcur .B]; cases Q <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _],
    by change figSt.root = rk (s.mir.epoch Q); rw [← hinv.hsim.htcur Q]; exact hK.hroot Q,
    ⟨vS.lastIndex, by have := hinv.hsim.hidx_le Q; omega, by dsimp only [g_snap, toGhost, figSt, s]; rw [hγ_Q, hvS]; dsimp only; rw [hsend_Q]⟩, ?_, ?_⟩
  · intro rc_ch hrc_ch
    dsimp only [g_snap, toGhost] at hrc_ch
    rw [hchains_Q, List.mem_map] at hrc_ch
    rcases hrc_ch with ⟨g, hg, rfl⟩
    rcases hinv.hsim.hchains_sync Q g hg with ⟨hgep, _, hgkey, v, hvR, hsync_g⟩
    rw [hno_none_Q g hg, ite_eq_right Bool.false_ne_true] at hgkey
    rcases hK.hrecv Q g.epoch v hvR with ⟨hv_ck, hv_sk⟩
    refine ⟨g.epoch,
      hgep, by dsimp only [figSt]; rw [hvR, hgkey]; rfl, ⟨v.lastIndex, hsync_g.last_lt, by dsimp only [figSt]; rw [hvR]; dsimp only; rw [hv_ck]⟩, fun mk hmk => ?_⟩
    dsimp only [figSt] at hmk
    rw [hvR] at hmk
    dsimp only at hmk
    rw [List.mem_filterMap] at hmk
    rcases hmk with ⟨j, hj, hmap_j⟩
    rcases hlk : v.skippedKeys.lookup j with _ | seed
    · rw [hlk] at hmap_j
      cases hmap_j
    · rw [hlk, Option.map_some, Option.some.injEq] at hmap_j
      subst hmap_j
      dsimp only
      rcases hsync_g.mem_skipped j hj with ⟨hj1, hj_le, _⟩
      have hctr : (BitVec.ofNat 32 (j - 1)).toNat + 1 = j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsync_g.last_lt; omega)]
        omega
      have hseed : seed = lSeedAt P.C.F (K g.epoch) j := hv_sk (j, seed) (c8_mem_of_lookup hlk)
      rw [hctr, hseed]
  · intro h2
    have h2' : 2 ≤ sC.base.mir.epoch Q := h2
    have hlast_ep : ((s.chains Q).map (·.epoch)).getLast? = some (s.mir.epoch Q - 1) := by
      dsimp only [s]
      cases Q with
      | A => have : sC.base.mir.epoch .A % 2 = 1 := by simpa [Party.sendsIn, s] using hsends_Q
             rw [hinv.hsim.hchainsA_ep, c8_epListA_getLast]
             congr 1
             omega
      | B => have : sC.base.mir.epoch .B % 2 = 0 := by simpa [Party.sendsIn, s] using hsends_Q
             rw [hinv.hsim.hchainsB_ep, c8_epListB_getLast (by omega)]
             congr 1
             omega
    rw [List.getLast?_map, Option.map_eq_some_iff] at hlast_ep
    rcases hlast_ep with ⟨g_last, hglast, hg_ep⟩
    have hmem_last := List.mem_of_getLast? hglast
    rcases hinv.hsim.hchains_sync Q g_last hmem_last with ⟨_, _, hgkey_last, v_last, hvR_last, _⟩
    rw [hno_none_Q g_last hmem_last, ite_eq_right Bool.false_ne_true, hg_ep] at hgkey_last
    dsimp only [g_snap, toGhost, figSt]
    rw [hchains_Q, List.getLast?_map, hglast, Option.map_some]
    exact ⟨_, rfl, by rw [hvR_last]; dsimp only; rw [hgkey_last]; rfl⟩

omit [DecidableEq Pt] [SampleableType Pt] in
private lemma mem_support_runProbeStep_extract {α : Type}
    (P : Params (List (BitVec 8)) (BitVec 512)) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (comp : StateT (LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
      (StateT (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) ProbComp) α)
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (tr : KemFailTrackState P.C.F)
    {z : α × (LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ ×
      (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) × KemFailTrackState P.C.F)}
    (hz : z ∈ support ((runProbeStep P ℓ Dh encPt encT decT idOf lam qep comp).run (sC, (g, false), tr))) :
    ∃ (w : (α × LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ) ×
        (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool)),
      z = (w.1.1, (w.1.2, w.2, tr)) ∧
      (w.1.1, (w.1.2, w.2)) ∈ support (((comp.run sC).run (g, false)) >>= fun r => pure (r.1.1, (r.1.2, r.2))) := by
  rw [runProbeStep_run, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hz⟩
  simp only [support_pure, Set.mem_singleton_iff] at hz
  exact ⟨w, hz, MonadAttach.mem_support_bind.mpr ⟨w, hw, by simp⟩⟩

theorem kemFailSimImpl_corr_preserves_simInvCXLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r' r : ℕ) (hq32 : q < 2 ^ 32) (hr : r' ≤ r)
    (Q : Party) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (tr : KemFailTrackState P.C.F)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC { g with win := false } ec winBefore epExp)
    (z : Option (GhostState (List (BitVec 8))) × (LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ ×
      (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) × KemFailTrackState P.C.F))
    (hz : z ∈ support ((kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep (.inr (.inr Q))).run (sC, (g,
      false), tr))) :
    z.2.1.base.honest = sC.base.honest ∧ z.2.1.base.mir.epoch = sC.base.mir.epoch ∧
    z.2.1.base.pq = sC.base.pq ∧ z.2.2.1.1.st = g.st ∧
    ∃ s_R' ec' winBefore',
      SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' z.2.1
      { z.2.2.1.1 with win := false } ec' winBefore' epExp := by
  obtain ⟨w, rfl, hw_step⟩ := mem_support_runProbeStep_extract P ℓ Dh encPt encT decT idOf lam qep _ sC g tr hz
  change (w.1.1, (w.1.2, w.2)) ∈ support (stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inr Q) (sC, (g,
    false))) at hw_step
  rw [c8_stepSimCNone_corr_eq, support_pure, Set.mem_singleton_iff] at hw_step
  have hstop := hinv.hsim.hmeta.hstop
  have hwin_mir := hinv.hsim.hmeta.hwin_mir
  by_cases hguard : (!(sC.base.mir.corrAllowed Q) || inReceiveOnlyEpoch sC.base.mir Q ||
    !(SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = true
  · have hcorr_eq : c8_simCorrPureC P Dh encT Q (sC, (g, false)) = (none, (sC, (g, false))) := by
      unfold c8_simCorrPureC
      dsimp only
      rw [hstop, ite_eq_right Bool.false_ne_true, hwin_mir, Bool.false_or, hguard, ite_eq_left rfl]
    rw [hcorr_eq] at hw_step
    have hsC_eq : w.1.2 = sC := congrArg (·.2.1) hw_step
    have hg_eq : w.2.1 = g := congrArg (·.2.2.1) hw_step
    dsimp only
    rw [hsC_eq, hg_eq]
    exact ⟨rfl, rfl, rfl, rfl, s_R, ec, winBefore, simInvCXLazy_mono_r hinv hr⟩
  · have hguard_f := Bool.eq_false_iff.mpr hguard
    cases hg_win : g.win
    · have hg_eq0 : { g with win := false } = g := by cases g; simp_all
      rw [hg_eq0] at hinv
      have hcorr_mir : sC.base.mir.corrAllowed Q = true := by
        revert hguard_f
        cases sC.base.mir.corrAllowed Q <;> simp
      have hcorrPure_fig8 : corrPure Q g = (some (g.st Q), g.afterCorr Q) := by
        unfold corrPure
        rw [hg_win, hinv.hsim.hmeta.corrAllowed_fig8 Q, hcorr_mir]
        rfl
      have hcorr_eq : (c8_simCorrPureC P Dh encT Q (sC, (g, false))).2 =
          (let s := sC.base; let figSt := g.st Q
           let chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
               match figSt.γ with | .exp x => Function.update s.chains Party.A ((s.chains Party.A).map fun g => if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g) | _ => s.chains
             else s.chains
           ({ sC with base := { s with mir := s.mir.afterCorr Q, chains := chains }, kept := Function.update sC.kept Q (Kept.ofSt figSt),
                      snaps := (Q, s.mir.epoch Q, toGhost (P := P) { s with chains := chains } Q figSt) :: sC.snaps }, g.afterCorr Q, false)) := by
        unfold c8_simCorrPureC
        dsimp only
        rw [hstop, ite_eq_right Bool.false_ne_true, hwin_mir, Bool.false_or, hguard_f, ite_eq_right Bool.false_ne_true,
          hcorrPure_fig8]
        rfl
      have hg_after_eq : { g.afterCorr Q with win := false } = g.afterCorr Q := by
        unfold SM.GameState.afterCorr SM.GameState.leak
        cases g
        simp_all
      have hsC_eq : w.1.2 = (c8_simCorrPureC P Dh encT Q (sC, (g, false))).2.1 := congrArg (·.2.1) hw_step
      have hg_eq : w.2.1 = (c8_simCorrPureC P Dh encT Q (sC, (g, false))).2.2.1 := congrArg (·.2.2.1) hw_step
      dsimp only
      rw [hsC_eq, hg_eq, hcorr_eq, hg_after_eq]
      exact ⟨rfl, rfl, rfl, rfl, s_R.afterCorr Q, ec, winBefore,
        simCorrPureC_preserves_simInvCXLazy_of_guard_false P Inv ℓ Dh encPt encT idOf lam qep q r' r hq32 hr Q
        x₀ s_R sC g ec winBefore epExp hinv hguard_f⟩
    · have hcorr_eq : c8_simCorrPureC P Dh encT Q (sC, (g, false)) = (none, (sC, (g, false))) := by
        unfold c8_simCorrPureC
        dsimp only
        rw [hstop, ite_eq_right Bool.false_ne_true, hwin_mir, Bool.false_or, hguard_f, ite_eq_right Bool.false_ne_true, show corrPure Q g = (none, g) by unfold corrPure; rw [hg_win]; rfl]
      rw [hcorr_eq] at hw_step
      have hsC_eq : w.1.2 = sC := congrArg (·.2.1) hw_step
      have hg_eq : w.2.1 = g := congrArg (·.2.2.1) hw_step
      dsimp only
      rw [hsC_eq, hg_eq]
      exact ⟨rfl, rfl, rfl, rfl, s_R, ec, winBefore, simInvCXLazy_mono_r hinv hr⟩

/-- `corr` queries of `kemFailSimImpl` preserve `EvictedSpurHistSimInvLazy` with probe flag `false`. -/
theorem evictedSpurHistSimInvLazy_corr_step
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (InvPQ : ℕ → List (BitVec 8) → Prop)
    (hInv_top : ∀ n pq, InvPQ n pq → CryptoVerification.SpqrV1Sync.SendTotal.TopState P.C.F K pq)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey →
      Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r' r w_rem : ℕ) (hq32 : q < 2 ^ 32) (hr : r' ≤ r)
    (Q : Party) (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (tr : KemFailTrackState P.C.F)
    (hInv : EvictedSpurHistSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r w_rem sC g)
    (z : Option (GhostState (List (BitVec 8))) × (LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ ×
      (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) × KemFailTrackState P.C.F))
    (hz : z ∈ support ((kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep (.inr (.inr Q))).run (sC, (g, false), tr)))
    (_hcand : z.2.2.2.cand = none) :
    z.2.2.1.2 = false ∧
      EvictedSpurHistSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r' w_rem z.2.1 z.2.2.1.1 := by
  have hfl := kemFailSimImpl_corr_flag_eq_false P K ℓ Dh encPt encT decT idOf lam qep Q sC g tr z hz
  have hgame' := kemFailSimImpl_corr_preserves_evictedSpurHistGameInv P K ℓ Dh encPt encT decT idOf lam qep w_rem Q sC
    (g, false) tr hInv.1 z hz
  rcases hInv.2 with ⟨x₀, s_R, ec, winBefore, epExp, hsim, hspur_lazy⟩
  obtain ⟨hhon, hep, hpq, hst, s_R', ec', winBefore',
    hsim'⟩ := kemFailSimImpl_corr_preserves_simInvCXLazy P K InvPQ ℓ Dh encPt encT decT idOf lam qep q r' r
    hq32 hr Q x₀ s_R sC g tr ec winBefore epExp hsim z hz
  refine ⟨hfl, hgame', evictedSpurSimInvLazy_of_step hInv_top hgame'.hhist hsim' hspur_lazy fun R hinw' => ?_⟩
  have hepR := congrFun hep R
  have hinw : inReceiveOnlyEpoch sC.base.mir R = false := by
    unfold inReceiveOnlyEpoch at hinw' ⊢
    rwa [hepR] at hinw'
  have hev_eq : Proofs.Refinement.evictAccEpoch z.2.1.base.mir R = Proofs.Refinement.evictAccEpoch sC.base.mir R := by
    unfold Proofs.Refinement.evictAccEpoch
    rw [hinw', hinw, hepR]
  exact ⟨hepR, fun _ h => hhon ▸ h, by rw [hhon, hev_eq], by rw [hpq]; exact .refl _,
    fun rk_b T_b hb => validSpurBase_of_inWin_false_and_root_eq hsim'.hsim hb hinw hinw' hepR (by change (z.2.2.1.1.st R).root = (g.st R).root; rw [hst])⟩

omit [DecidableEq Pt] [SampleableType Pt] in
theorem lFig8_receive_root_eq_of_tcur_eq {PQ PQC : Type}
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (st st' : Fig8St Pt) (c : Fig8C Pt) {t' i' : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hrec : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive st c = some (st', t', i', pm))
    (htcur : st'.tcur = st.tcur) : st'.root = st.root := by
  unfold lFig8 SM.Construction.scheme SM.Construction.receive at hrec
  dsimp only at hrec
  split at hrec
  · cases hrec
  by_cases heq : c.1.1 = st.tcur + 1
  · rw [ite_eq_left heq] at hrec
    cases hc12 : c.1.2 with
    | none =>
      rw [hc12] at hrec
      cases hrec
    | some Tn =>
      rw [hc12] at hrec
      dsimp only at hrec
      split at hrec
      · cases hrec
      split at hrec
      · cases hrec
      simp only [Option.some.injEq, Prod.mk.injEq] at hrec
      have : st'.tcur = c.1.1 := by rw [← hrec.1]
      omega
  · rw [ite_eq_right heq] at hrec
    dsimp only at hrec
    split at hrec
    · cases hrec
    split at hrec
    · cases hrec
    simp only [Option.some.injEq, Prod.mk.injEq] at hrec
    rw [← hrec.1]

omit [SampleableType Pt] in
theorem deliverPure_root_eq_of_tcur_eq {PQ PQC : Type}
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (Q : Party) (c : Fig8C Pt)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (R : Party)
    (htcur : ((deliverPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) SM.Config.h1 Q c g).2.st R).tcur =
      (g.st R).tcur) :
    ((deliverPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) SM.Config.h1 Q c g).2.st R).root =
      (g.st R).root := by
  revert htcur
  unfold deliverPure
  split
  · intro _
    rfl
  cases g.inTransit Q.other c with
  | none =>
    intro _
    rfl
  | some _ =>
    dsimp only
    cases hrec : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (g.st Q) c with
    | none =>
      dsimp only
      split <;> (intro _; rfl)
    | some val =>
      rcases val with ⟨st', _, _, _⟩
      dsimp only
      split
      · unfold SM.GameState.accept SM.GameState.delete
        dsimp only
        by_cases hRQ : R = Q
        · subst hRQ
          rw [Function.update_self]
          exact lFig8_receive_root_eq_of_tcur_eq P ℓ Dh encPt encT idOf lam (g.st R) st' c hrec
        · rw [Function.update_of_ne hRQ]
          intro _
          rfl
      · unfold SM.GameState.accept SM.GameState.delete
        dsimp only
        by_cases hRQ : R = Q
        · subst hRQ
          rw [Function.update_self]
          exact lFig8_receive_root_eq_of_tcur_eq P ℓ Dh encPt encT idOf lam (g.st R) st' c hrec
        · rw [Function.update_of_ne hRQ]
          intro _
          rfl

omit [SampleableType Pt] in
theorem injectPure_root_eq_of_tcur_eq {PQ PQC : Type}
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (Q : Party) (c : Fig8C Pt)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (R : Party)
    (htcur : ((injectPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep +
      1) SM.Config.h1 Q c g).2.st R).tcur = (g.st R).tcur) :
    ((injectPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 Q c g).2.st R).root =
      (g.st R).root := by
  revert htcur
  unfold injectPure
  split
  · intro _
    rfl
  cases hrec : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (g.st Q) c with
  | none =>
    intro _
    rfl
  | some val =>
    rcases val with ⟨st', _, _, _⟩
    dsimp only
    split
    · intro _
      rfl
    split
    · unfold SM.GameState.accept
      dsimp only
      by_cases hRQ : R = Q
      · subst hRQ
        rw [Function.update_self]
        exact lFig8_receive_root_eq_of_tcur_eq P ℓ Dh encPt encT idOf lam (g.st R) st' c hrec
      · rw [Function.update_of_ne hRQ]
        intro _
        rfl
    · split <;> (intro _; rfl)

omit [SampleableType Pt] in
theorem fwdPure_root_eq_of_tcur_eq {PQ PQC : Type}
    (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)
    (s : SimState PQ Pt ℓ) (Q : Party) (c : Fig8C Pt)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (R : Party)
    (htcur : ((fwdPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep +
      1) SM.Config.h1 s Q c g).2.st R).tcur = (g.st R).tcur) :
    ((fwdPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 s Q c g).2.st R).root =
      (g.st R).root := by
  revert htcur
  unfold fwdPure
  split <;> [exact deliverPure_root_eq_of_tcur_eq P ℓ Dh encPt encT idOf lam Q c g R; exact injectPure_root_eq_of_tcur_eq P ℓ Dh encPt encT idOf lam qep Q c g R]

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem onAcceptPure_pq_cases {PQ : Type}
    (qep : ℕ) (Q : Party) (w : List (BitVec 8)) (isDel : Bool) (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ)
      (T : PublicKey) (pq' : PQ) (s : SimState PQ Pt ℓ) :
    (onAcceptPure qep Q w isDel t i m ci? T pq' s).2.pq = s.pq ∨ (onAcceptPure qep Q w isDel t i m ci? T pq' s).2.pq =
      Function.update s.pq Q pq' := by
  unfold onAcceptPure
  dsimp only
  cases isDel <;> simp only [Bool.false_eq_true,
    ↓reduceIte] <;> split <;>
    [exact Or.inl rfl; (split <;> [exact Or.inr rfl; exact Or.inl rfl]); exact Or.inl rfl; exact Or.inr rfl]

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem onAnswerPure_pq_cases {PQ : Type}
    (qep : ℕ) (Q : Party) (w : List (BitVec 8)) (isDel : Bool) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (res : Option (SM.RecvResult (LibsignalMsgPublicPart × Plain ℓ))) (s : SimState PQ Pt ℓ) :
    (onAnswerPure qep Q w isDel ci? T pq' res s).2.pq = s.pq ∨ (onAnswerPure qep Q w isDel ci? T pq' res s).2.pq =
      Function.update s.pq Q pq' := by
  unfold onAnswerPure
  cases res with
  | none => exact Or.inl rfl
  | some r8 =>
    cases r8 with
    | rejected => exact Or.inl rfl
    | accepted t₁ i₁ _ => exact onAcceptPure_pq_cases qep Q w isDel t₁ i₁ _ ci? T pq' s

omit [SampleableType Pt] in
theorem fwdCPure_pq_cases_and_root_eq
    (P : Params (List (BitVec 8)) (BitVec 512)) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party →
      IdentityKey) (lam : Pt) (qep : ℕ) (c3a : Bool)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool) (ci? : Option ℕ) (T : PublicKey) (pq' : List (BitVec 8))
    (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt) (x : JointC (List (BitVec 8)) Pt ℓ) :
    let out := fwdCPure P ℓ Dh encPt encT idOf lam qep c3a Q w isDel ci? T pq' honestC c' x
    (out.2.1.base.pq = x.1.base.pq ∨ out.2.1.base.pq = Function.update x.1.base.pq Q pq') ∧
    (∀ R, (out.2.2.1.st R).tcur = (x.2.1.st R).tcur → (out.2.2.1.st R).root = (x.2.1.st R).root) := by
  have hplain : let out := fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w isDel ci? T pq' none c' x
      (out.2.1.base.pq = x.1.base.pq ∨ out.2.1.base.pq = Function.update x.1.base.pq Q pq') ∧
      (∀ R, (out.2.2.1.st R).tcur = (x.2.1.st R).tcur → (out.2.2.1.st R).root = (x.2.1.st R).root) := by
    unfold fwdCPure
    dsimp only
    exact ⟨onAnswerPure_pq_cases qep Q w isDel ci? T pq' _ x.1.base,
      fun R => fwdPure_root_eq_of_tcur_eq P ℓ Dh encPt encT idOf lam qep x.1.base Q c' x.2.1 R⟩
  cases honestC with
  | none => exact hplain
  | some c₀ =>
    unfold fwdCPure
    dsimp only
    split
    swap
    exact hplain
    cases predictReceiveWithSnapshots (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (fs :=
      lFS P.C P.codec ℓ encT idOf 25000) P x.1 Q w c₀ c' with
    | none => exact ⟨Or.inl rfl, fun _ _ => rfl⟩
    | some ev => cases ev with
      | none => exact ⟨Or.inl rfl, fun _ _ => rfl⟩
      | some tip =>
        rcases tip with ⟨t₁, i₁, pm₁⟩
        dsimp only
        split
        · exact ⟨onAcceptPure_pq_cases qep Q w true t₁ i₁ pm₁.2 ci? T pq' x.1.base,
            fun R => deliverPure_root_eq_of_tcur_eq P ℓ Dh encPt encT idOf lam Q c₀ x.2.1 R⟩
        · exact ⟨Or.inl rfl,
            fun R => deliverPure_root_eq_of_tcur_eq P ℓ Dh encPt encT idOf lam Q c₀ x.2.1 R⟩

omit [SampleableType Pt] in
theorem fwdEvictCPure_pq_cases_and_root_eq
    (P : Params (List (BitVec 8)) (BitVec 512)) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party →
      IdentityKey) (lam : Pt) (qep : ℕ) (c3a : Bool)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool) (T : PublicKey) (pq' : List (BitVec 8)) (c' : Fig8C Pt)
      (x : JointC (List (BitVec 8)) Pt ℓ) :
    let out := fwdEvictCPure P ℓ Dh encPt encT idOf lam qep c3a Q w isDel T pq' c' x
    (out.2.1.base.pq = x.1.base.pq ∨ out.2.1.base.pq = Function.update x.1.base.pq Q pq') ∧
    (∀ R, (out.2.2.1.st R).tcur = (x.2.1.st R).tcur → (out.2.2.1.st R).root = (x.2.1.st R).root) := by
  unfold fwdEvictCPure
  split <;> [exact ⟨Or.inl rfl, fun _ _ => rfl⟩; exact fwdCPure_pq_cases_and_root_eq P ℓ Dh encPt encT idOf lam qep false Q w isDel none T pq' none c' x]

omit [SampleableType Pt] in
theorem simRecvStepC_pq_reach_and_root_eq_of_tcur_eq
    (P : Params (List (BitVec 8)) (BitVec 512)) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (Q : Party) (w : List (BitVec 8)) (isDel : Bool)
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (gh : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) :
    let out := simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w isDel (sC, gh)
    (∀ R, Corr.SpqrReachFrom P.spqr (sC.base.pq R) (out.2.1.base.pq R)) ∧
    (∀ R, (out.2.2.1.st R).tcur = (gh.1.st R).tcur → (out.2.2.1.st R).root = (gh.1.st R).root) := by
  have hrefl : (∀ R, Corr.SpqrReachFrom P.spqr (sC.base.pq R) (sC.base.pq R)) ∧ (∀ R,
    (gh.1.st R).tcur = (gh.1.st R).tcur → (gh.1.st R).root = (gh.1.st R).root) := ⟨fun _ => .refl _, fun _ _ => rfl⟩
  unfold simRecvStepC simRecvStepCGen
  by_cases hst : sC.base.stopped = true
  · simp [hst, Corr.SpqrReachFrom.refl]
  simp only [hst, Bool.false_eq_true, ↓reduceIte]
  by_cases hwin : sC.base.mir.win = true
  · simp [hwin, Corr.SpqrReachFrom.refl]
  simp only [hwin, Bool.false_eq_true, ↓reduceIte]
  by_cases hdel : (isDel && (sC.base.mir.inTransit Q.other w).isNone) = true
  · simp [hdel, Corr.SpqrReachFrom.refl]
  simp only [hdel, Bool.false_eq_true, ↓reduceIte]
  by_cases hinj : (!isDel &&
    ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(ratchetKeyAdmissible P.codec
    decT encT w))) = true
  · simp [hinj, Corr.SpqrReachFrom.refl]
  simp only [hinj, Bool.false_eq_true, ↓reduceIte]
  by_cases hlen : w.length < 9
  · simp [hlen, Corr.SpqrReachFrom.refl]
  simp only [hlen, ↓reduceIte]
  rcases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, body⟩
  · exact hrefl
  dsimp only
  by_cases haddr : (!(addressCheckPasses h.addresses (P.expectedAddrs Q))) = true
  · simp [haddr, Corr.SpqrReachFrom.refl]
  simp only [haddr, Bool.false_eq_true, ↓reduceIte]
  by_cases hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = true
  · simp [hpan, Corr.SpqrReachFrom.refl]
  simp only [hpan, Bool.false_eq_true, ↓reduceIte]
  rcases hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet with _ | ⟨pq', salt⟩
  · exact hrefl
  dsimp only
  have hpq_reach : ∀ (pq_post : Party → List (BitVec 8)), (pq_post = sC.base.pq ∨ pq_post =
    Function.update sC.base.pq Q pq') → ∀ R, Corr.SpqrReachFrom P.spqr (sC.base.pq R) (pq_post R) :=
    fun pq_post hc R => by
    rcases hc with rfl | rfl
    · exact .refl _
    by_cases hRQ : R = Q <;>
      [(subst hRQ; rw [Function.update_self]; exact .recv (.refl _) hspqr); (rw [Function.update_of_ne hRQ]; exact .refl _)]
  cases (sC.base.chains Q).findIdx? (fun ch => ch.key == some h.senderRatchetKey) with
  | none =>
    dsimp only
    let x₁ : JointC (List (BitVec 8)) Pt ℓ :=
      if inReceiveOnlyEpoch sC.base.mir Q || (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) then
        ({ sC with base := { sC.base with amb := sC.base.amb + 1, stopped := false } }, gh) else (sC, gh)
    have hx1_pq : x₁.1.base.pq = sC.base.pq := by
      dsimp only [x₁]
      split <;> rfl
    have hx1_g : x₁.2.1 = gh.1 := by
      dsimp only [x₁]
      split <;> rfl
    have hrefl₁ : (∀ R, Corr.SpqrReachFrom P.spqr (sC.base.pq R) (x₁.1.base.pq R)) ∧ (∀ R,
      (x₁.2.1.st R).tcur = (gh.1.st R).tcur → (x₁.2.1.st R).root = (gh.1.st R).root) := by
      rw [hx1_pq, hx1_g]
      exact hrefl
    split
    · exact hrefl
    split
    · exact hrefl
    split
    · exact hrefl₁
    rcases decT h.senderRatchetKey with _ | T
    · exact hrefl₁
    dsimp only
    split
    · obtain ⟨hpq, hroot⟩ :=
        fwdEvictCPure_pq_cases_and_root_eq P ℓ Dh encPt encT idOf lam qep true Q w isDel h.senderRatchetKey pq' _ x₁
      rw [hx1_pq] at hpq
      rw [hx1_g] at hroot
      exact ⟨hpq_reach _ hpq, hroot⟩
    · obtain ⟨hpq, hroot⟩ :=
        fwdCPure_pq_cases_and_root_eq P ℓ Dh encPt encT idOf lam qep true Q w isDel none h.senderRatchetKey pq' _ _ x₁
      rw [hx1_pq] at hpq
      rw [hx1_g] at hroot
      exact ⟨hpq_reach _ hpq, hroot⟩
  | some ci =>
    dsimp only
    split
    · exact hrefl
    obtain ⟨hpq, hroot⟩ :=
      fwdCPure_pq_cases_and_root_eq P ℓ Dh encPt encT idOf lam qep true Q w isDel (some ci) h.senderRatchetKey pq' _ _
      (sC, gh)
    exact ⟨hpq_reach _ hpq, hroot⟩

private theorem simRecvStepCGen_inject_knownChain_preserves_simInvCXLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hinj : Function.Injective encT) (lam : Pt) (qep q r' r : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (hr : r' < r) (Q : Party) (w : List (BitVec 8)) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC { g with win := false } ec winBefore epExp)
    (hguard : ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(ratchetKeyAdmissible
      P.codec decT encT w)) = false)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    {pq' : List (BitVec 8)} {salt : Salt} (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false) {ci : ℕ}
    (hfind : (sC.base.chains Q).findIdx? (fun ch => ch.key == some h.senderRatchetKey) = some ci)
    (hrej_f : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = false) :
    let i := h.counter.toNat + 1
    let ser := w.take (w.length - 8)
    let tag := bytesToWord64LE (w.drop (w.length - 8))
    let honestC := (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
    let ch := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩
    let c_mk : Fig8C Pt := match honestC with
      | some c₀ =>
        if c₀.2.2.2 = effectiveHkdfSalt32 salt then c₀ else ((ch.epoch, decT h.senderRatchetKey), (i, ((ser,
          tag), effectiveHkdfSalt32 salt)))
      | none => ((ch.epoch, decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
    let r_out := fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w false (some ci) h.senderRatchetKey pq' honestC c_mk
      (sC, g, false)
    ∃ s_R' ec' winBefore',
      SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' r_out.2.1
      { r_out.2.2.1 with win := false } ec' winBefore' epExp := by
  intro i ser tag honestC ch c_mk r_out
  cases hg_win : g.win
  swap
  · have hfwd_win := fwdPure_of_win_true P ℓ Dh encPt encT idOf lam qep sC.base Q c_mk g hg_win
    have hna := fwdCPure_inject_of_fwdPure_not_accepted P ℓ Dh encPt encT idOf lam qep Q w
      (some ci) h.senderRatchetKey pq' honestC c_mk (sC, g, false)
      (fun _ _ _ => by dsimp only; rw [hfwd_win]; simp) (by dsimp only; rw [hfwd_win])
    rw [hna.1, hna.2]
    exact ⟨s_R, ec, winBefore, simInvCXLazy_mono_r hinv (Nat.le_of_lt hr)⟩
  have hg_eq0 : { g with win := false } = g := by
    cases g
    simp_all
  rw [hg_eq0] at hinv
  have hmeta := hinv.hsim.hmeta
  have hpq' : InvB Inv q r pq' := InvB.recv hS (hinv.hsim.hpqInv Q) hspqr
  have htr_mir : (sC.base.mir.inTransit Q.other w).isSome = false := by
    revert hguard
    cases (sC.base.mir.inTransit Q.other w).isSome <;> simp
  have hsafe_mir : sC.base.mir.safeInj 3 = true := by
    revert hguard
    cases (sC.base.mir.inTransit Q.other w).isSome <;> cases sC.base.mir.safeInj 3 <;> simp
  have himg : ratchetKeyAdmissible P.codec decT encT w = true := by
    revert hguard
    cases (sC.base.mir.inTransit Q.other w).isSome <;> cases sC.base.mir.safeInj 3 <;>
      cases ratchetKeyAdmissible P.codec decT encT w <;> simp
  rcases lOnImage_some_of_parse P decT encT w h body himg hlen hparse with ⟨T, hdecT, hencT⟩
  rcases getElem?_of_findIdx_ghost (sC.base.chains Q) h.senderRatchetKey ci hfind with ⟨ch', hch_elem', hch_key'⟩
  have hch_eq : ch = ch' := by simp [ch, hch_elem']
  have hch_elem : (sC.base.chains Q)[ci]? = some ch := by rw [hch_eq, hch_elem']
  have hch_key : ch.key = some h.senderRatchetKey := by rw [hch_eq, hch_key']
  rcases hinv.hsim.hchains_sync Q ch (List.mem_of_getElem? hch_elem) with ⟨hch_ep_le, hch_recv, hch_key_sync,
    v_old, hvR, hsync_old⟩
  rw [show ch.key.isNone = false by rw [hch_key]; rfl] at hch_key_sync
  simp only [Bool.false_eq_true, ↓reduceIte, hch_key] at hch_key_sync
  have hsrk_eq : h.senderRatchetKey = encT (Dh.dh (epExp ch.epoch) Dh.base) := Option.some.inj hch_key_sync
  let c : Fig8C Pt := ((ch.epoch, decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
  have hmkC : c_mk = c :=
    mkC_eq_raw_of_honest_epochC P (InvB Inv q r) Dh encT decT hinj epExp sC.base Q w h body
    (sC.base.pq Q) pq' salt ch.epoch hdecT hencT
    (fun wc hwc => (hinv.hsim.hhon wc hwc).1) hparse hspqr hpan (fun wc hwc hwc_w _ => by
      rcases wc with ⟨w₀, c₀⟩
      dsimp only at hwc_w ⊢
      subst w₀
      rcases honestEntryInvC_eq_raw P (InvB Inv q r) Dh encT epExp (hinv.hsim.hhon (w, c₀) hwc).1 hparse with ⟨_, hsrk₀, _, _⟩
      exact hinv.hsim.hcoll c₀.1.1 ch.epoch (hinv.hsim.hhon (w, c₀) hwc).2.1 (by cases Q <;> [exact le_trans hch_ep_le (le_max_left _ _); exact le_trans hch_ep_le (le_max_right _ _)]) (hinj (hsrk₀.symm.trans hsrk_eq))) (hinv.hsim.hpqInv Q)
  have htoWire : LibsignalSim.toWire c = w :=
    toWire_raw_eq w hlen ch.epoch (decT h.senderRatchetKey) i (effectiveHkdfSalt32 salt)
  have hfwd := fwdPure_of_inTransit_false (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep +
    1) SM.Config.h1 sC.base Q w c g (fun wc hwc => (hinv.hsim.hhon wc hwc).1.1) htoWire htr_mir
  have hguard_fig8 : (g.win || (g.inTransit Q.other c).isSome || !(g.safeInj 3)) = false := by
    rw [hmeta.hwin_fig8, inTransit_fig8_isSome_of_toWire hmeta Q w c htoWire htr_mir, hmeta.safeInj_fig8, hsafe_mir]
    rfl
  let pos : SM.Pos := ⟨Q.other, ch.epoch, i⟩
  cases hfig : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (g.st Q) c with
  | none =>
    have hinj_fig8 : injectPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 Q c g =
      (some .rejected, g) := by
      unfold injectPure
      simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig]
    have hna := fwdCPure_inject_of_fwdPure_not_accepted P ℓ Dh encPt encT idOf lam qep Q w
      (some ci) h.senderRatchetKey pq' honestC c_mk (sC, g, false)
      (fun _ _ _ => by dsimp only; rw [hmkC, hfwd, hinj_fig8]; simp) (by dsimp only; rw [hmkC, hfwd, hinj_fig8])
    rw [hna.1, hna.2, hg_eq0]
    exact ⟨s_R, ec, winBefore, simInvCXLazy_mono_r hinv (Nat.le_of_lt hr)⟩
  | some res_fig =>
    rcases res_fig with ⟨st', t', i', pub, m⟩
    rcases lFig8_receive_knownChain_accept P ℓ Dh encPt encT idOf lam Q (g.st Q) (sC.base.mir.epoch Q) ch v_old
      (hinv.hsim.hst_id Q) (hinv.hsim.htcur Q) hch_ep_le hch_recv hvR hsync_old h.counter hrej_f
      (decT h.senderRatchetKey) ((ser, tag), effectiveHkdfSalt32 salt) hfig with ⟨ht', hi', v', hst', hsync'⟩
    subst ht' hi'
    have hnot_gt : ¬ (qep + 1 < ch.epoch) := by
      have := hinv.hsim.hep_le Q
      omega
    have hnot_gt_fig8 : ¬ ((qep + 1) + 1 < ch.epoch) := by omega
    by_cases htriv : sC.base.mir.trivial 3 pos = true
    · let s' : SimState (List (BitVec 8)) Pt ℓ :=
        { sC.base with mir := sC.base.mir.accept Q () pos, pq := Function.update sC.base.pq Q pq', unackA := sC.base.unackA && Q != Party.A, chains := Function.update sC.base.chains Q ((sC.base.chains Q).modify ci (·.accept i)) }
      let kept' := Function.update sC.kept Q (Kept.recv (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) (fs :=
        lFS P.C P.codec ℓ encT idOf 25000) c (sC.kept Q))
      let sC' : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ := { sC with base := s', kept := kept' }
      let g' := g.accept Q st' pos
      let s_R' := s_R.accept Q (expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' Q st' (ec Q)) pos
      have hinj_fig8 : injectPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 Q c g =
        (some (.accepted ch.epoch i (some (pub, m))), g') := by
        unfold injectPure
        simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig, hnot_gt_fig8, show g.trivial 3 ⟨Q.other,
          ch.epoch, h.counter.toNat + 1⟩ = true by rw [hmeta.trivial_fig8, htriv]]
        rfl
      have hr_out : r_out = (some (.accepted ch.epoch i (some m)), (sC', g', false)) := by
        dsimp only [r_out]
        rw [show fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w false (some ci) h.senderRatchetKey pq' honestC c_mk
          (sC, g, false) =
              fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w false (some ci) h.senderRatchetKey pq' none c_mk (sC,
                g, false) by unfold fwdCPure; cases honestC <;> simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte], hmkC]
        unfold fwdCPure
        dsimp only
        rw [hfwd, hinj_fig8]
        unfold onAnswerPure onAcceptPure
        simp only [hnot_gt, show sC.base.mir.trivial 3 ⟨Q.other, ch.epoch, i⟩ = true from htriv, ↓reduceIte]
        rfl
      have hg'_win : { g' with win := false } = g' := by
        unfold g' SM.GameState.accept SM.GameState.delete
        cases g
        simp_all
      have hkept' : KeptInv P Dh encPt encT idOf lam sC' g' :=
        keptInv_recv_accept hinv.hkept Q (hinv.hsim.hst_id Q) c st' _ hfig rfl rfl
      have hsync8' : EpochSync P Dh encPt encT idOf s'.honest sC.sent sC.snaps g' epExp :=
        epochSync_recv_old P Dh encPt encT idOf lam sC.base.honest s'.honest sC.sent g g' hinv.hsync Q c st' _ hfig
        (by rw [hinv.hsim.htcur Q]; exact hch_ep_le) rfl (fun hw => hw) (fun _ hwc => hwc)
      rw [hr_out]
      dsimp only
      rw [hg'_win]
      exact ⟨s_R', ec, winBefore,
        simInvCXLazy_mono_r
        (by subst hst'; exact simInvCXLazy_inject_known_accept P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC g ec winBefore epExp hinv Q ci ch i pq' hch_elem v' hsync' pos rfl hpq' s' rfl g' rfl s_R' rfl kept' hkept' hsync8') (Nat.le_sub_one_of_lt hr)⟩
    · have hinj_fig8 : injectPure (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1 Q c g =
        (some .rejected, { g with win := true }) := by
        unfold injectPure
        simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig, hnot_gt_fig8, show g.trivial 3 ⟨Q.other,
          ch.epoch, h.counter.toNat + 1⟩ = false by rw [hmeta.trivial_fig8, Bool.eq_false_iff.mpr htriv]]
        rfl
      have hna := fwdCPure_inject_of_fwdPure_not_accepted P ℓ Dh encPt encT idOf lam qep Q w
        (some ci) h.senderRatchetKey pq' honestC c_mk (sC, g, false)
        (fun _ _ _ => by dsimp only; rw [hmkC, hfwd, hinj_fig8]; simp) (by dsimp only; rw [hmkC, hfwd, hinj_fig8])
      rw [hna.1, hna.2, hg_eq0]
      exact ⟨s_R, ec, winBefore, simInvCXLazy_mono_r hinv (Nat.le_of_lt hr)⟩

theorem kemFailSimImpl_inject_preserves_simInvCXLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (Inv : ℕ → List (BitVec 8) → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hinj : Function.Injective encT) (lam : Pt) (qep q r' r : ℕ)
    (hS : SpqrCLocal P.spqr q Inv) (hr : r' < r) (Q : Party) (w : List (BitVec 8)) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState (List (BitVec 8))) (Plain ℓ) (List (BitVec 8)))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (tr : KemFailTrackState P.C.F)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC { g with win := false } ec winBefore epExp)
    (z : Option (SM.RecvResult (Plain ℓ)) × (LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ ×
      (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) × KemFailTrackState P.C.F))
    (hz : z ∈ support ((kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep (.inr (.inl (.inr (Q, w))))).run (sC,
      (g, false), tr))) :
    ∃ s_R' ec' winBefore',
      SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' z.2.1
      { z.2.2.1.1 with win := false } ec' winBefore' epExp := by
  obtain ⟨w_out, rfl, hw_step⟩ := mem_support_runProbeStep_extract P ℓ Dh encPt encT decT idOf lam qep _ sC g tr hz
  change (w_out.1.1, (w_out.1.2, w_out.2)) ∈ support (stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inl (.inr (Q,
    w))) (sC, (g, false))) at hw_step
  rw [stepSimCNone_inject_eq, support_pure, Set.mem_singleton_iff,
    simRecvStepC_eq_gen_false P ℓ Dh encPt encT decT idOf lam qep Q w false (sC, g, false) (Or.inl rfl)] at hw_step
  have hsC_eq : w_out.1.2 = (simRecvStepCGen P ℓ Dh encPt encT decT idOf lam qep false Q w false (sC, g,
    false)).2.1 := congrArg (·.2.1) hw_step
  have hg_eq : w_out.2.1 = (simRecvStepCGen P ℓ Dh encPt encT decT idOf lam qep false Q w false (sC, g,
    false)).2.2.1 := congrArg (·.2.2.1) hw_step
  change ∃ s_R' ec' winBefore',
    SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R' w_out.1.2 (clearWin w_out.2.1) ec' winBefore' epExp
  rw [hsC_eq, hg_eq]
  have hinv_mono := simInvCXLazy_mono_r hinv (Nat.le_of_lt hr)
  have hstop := hinv.hsim.hmeta.hstop
  unfold simRecvStepCGen
  simp only [hstop, hinv.hsim.hmeta.hwin_mir, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
    Bool.true_and]
  by_cases hguard : ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(ratchetKeyAdmissible
    P.codec decT encT w)) = true
  · simp only [hguard, ↓reduceIte]
    exact ⟨s_R, ec, winBefore, hinv_mono⟩
  simp only [hguard, Bool.false_eq_true, ↓reduceIte]
  have hguard_f := Bool.eq_false_iff.mpr hguard
  by_cases hlen : w.length < 9
  · simp only [hlen, ↓reduceIte]
    exact ⟨s_R, ec, winBefore, hinv_mono⟩
  simp only [hlen, ↓reduceIte]
  rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, body⟩
  · exact ⟨s_R, ec, winBefore, hinv_mono⟩
  dsimp only
  by_cases haddr : (!(addressCheckPasses h.addresses (P.expectedAddrs Q))) = true
  · simp only [haddr, ↓reduceIte]
    exact ⟨s_R, ec, winBefore, hinv_mono⟩
  simp only [haddr, Bool.false_eq_true, ↓reduceIte]
  by_cases hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = true
  · simp only [hpan, ↓reduceIte]
    exact ⟨s_R, ec, winBefore, hinv_mono⟩
  simp only [hpan, Bool.false_eq_true, ↓reduceIte]
  rcases hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet with _ | ⟨pq', salt⟩
  · exact ⟨s_R, ec, winBefore, hinv_mono⟩
  dsimp only
  cases hfind : (sC.base.chains Q).findIdx? (fun ch => ch.key == some h.senderRatchetKey)
  swap
  · rename_i ci
    dsimp only
    by_cases hrej : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = true
    · simp only [hrej, ↓reduceIte]
      exact ⟨s_R, ec, winBefore, hinv_mono⟩
    simp only [hrej, Bool.false_eq_true, ↓reduceIte]
    exact simRecvStepCGen_inject_knownChain_preserves_simInvCXLazy P Inv ℓ Dh encPt encT decT idOf hinj lam qep
      q r' r hS hr Q w x₀ s_R sC g ec winBefore epExp hinv hguard_f hlen hparse hspqr (Bool.eq_false_iff.mpr hpan) hfind
      (Bool.eq_false_iff.mpr hrej)
  dsimp only
  simp only [show { sC.base with amb := sC.base.amb + 1, stopped := false } = { sC.base with amb := sC.base.amb + 1 } by cases h_s : sC.base; rw [h_s] at hstop; subst hstop; rfl]
  have htr_mir : (sC.base.mir.inTransit Q.other w).isSome = false := by
    revert hguard_f
    cases (sC.base.mir.inTransit Q.other w).isSome <;> simp
  have hsafe_mir : sC.base.mir.safeInj 3 = true := by
    revert hguard_f
    cases (sC.base.mir.inTransit Q.other w).isSome <;> cases sC.base.mir.safeInj 3 <;> simp
  let x₁ : JointC (List (BitVec 8)) Pt ℓ :=
    if inReceiveOnlyEpoch sC.base.mir Q || (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) then
    ({ sC with base := { sC.base with amb := sC.base.amb + 1 } }, g, false) else (sC, g, false)
  obtain ⟨winBefore₁,
    hinv₁⟩ : ∃ winBefore₁,
    SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R x₁.1 (clearWin x₁.2.1) ec winBefore₁ epExp := by
    dsimp only [x₁]
    split
    · exact ⟨_, simInvCXLazy_mono_r (simInvCXLazy_inject_amb_reject P Inv ℓ Dh encPt encT idOf lam qep q r
        (Nat.zero_lt_of_lt hr) x₀ s_R sC { g with win := false } ec winBefore epExp hinv rfl) (Nat.le_sub_one_of_lt hr)⟩
    · exact ⟨winBefore, hinv_mono⟩
  have htriv₁ := fun pos => hinv₁.hsim.hmeta.trivial_fig8 3 pos
  have hhon₁ : ∀ wc ∈ x₁.1.base.honest, wc.1 = LibsignalSim.toWire wc.2 := fun wc hwc => (hinv₁.hsim.hhon wc hwc).1.1
  have hmir₁ : x₁.1.base.mir = sC.base.mir := by
    dsimp only [x₁]
    split <;> rfl
  split
  · exact ⟨s_R, ec, winBefore, hinv_mono⟩
  split
  · exact ⟨s_R, ec, winBefore, hinv_mono⟩
  split
  · exact ⟨s_R, ec, winBefore₁, hinv₁⟩
  rcases decT h.senderRatchetKey with _ | T
  · dsimp only
    exact ⟨s_R, ec, winBefore₁, hinv₁⟩
  dsimp only
  split
  · unfold fwdEvictCPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hpres := fwdCPure_inject_of_epoch_lt P ℓ Dh encPt encT idOf lam qep Q w none h.senderRatchetKey pq' none
      ((sC.base.mir.epoch Q + 1, some T), (h.counter.toNat + 1, ((w.take (w.length - 8),
        bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)))
      x₁ (hmir₁ ▸ hsafe_mir) (hmir₁ ▸ hinv.hsim.hcomp) hhon₁ (toWire_raw_eq w hlen (sC.base.mir.epoch Q +
        1) (some T) (h.counter.toNat + 1) (effectiveHkdfSalt32 salt))
      (hmir₁ ▸ htr_mir) htriv₁ (by rw [hmir₁]; dsimp only; omega)
    rw [hpres.1, hpres.2]
    exact ⟨s_R, ec, winBefore₁, hinv₁⟩
  · rename_i hev_false
    have hev_f := Bool.eq_false_iff.mpr hev_false
    let honestC := (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
    let c_fb : Fig8C Pt := ((sC.base.mir.epoch Q + 1, some T), (h.counter.toNat + 1, ((w.take (w.length - 8),
      bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)))
    let c_mk : Fig8C Pt :=
      match honestC with | some c => if c.2.2.2 = effectiveHkdfSalt32 salt then c else c_fb | none => c_fb
    have hc_mk_props : LibsignalSim.toWire c_mk = w ∧ sC.base.mir.epoch Q < c_mk.1.1 := by
      dsimp only [c_mk, honestC]
      cases hfind_hon : sC.base.honest.find? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with
      | none =>
        simp only [Option.map_none]
        exact ⟨toWire_raw_eq w hlen (sC.base.mir.epoch Q + 1) (some T) (h.counter.toNat +
          1) (effectiveHkdfSalt32 salt), by dsimp only [c_fb]; omega⟩
      | some wc =>
        rcases wc with ⟨w_c, c_h⟩
        simp only [Option.map_some]
        split_ifs with hsalt
        · have hpred := List.find?_some hfind_hon
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          simp only [hfind_hon, Option.map_some, beq_eq_false_iff_ne, Ne, Option.some.injEq, decide_eq_true_eq] at hev_f
          exact ⟨hpred.1 ▸ (hinv.hsim.hhon (w_c,
            c_h) (List.mem_of_find?_eq_some hfind_hon)).1.1.symm, by have := Decidable.of_not_not hev_f; omega⟩
        · exact ⟨toWire_raw_eq w hlen (sC.base.mir.epoch Q + 1) (some T) (h.counter.toNat +
            1) (effectiveHkdfSalt32 salt), by dsimp only [c_fb]; omega⟩
    have hpres := fwdCPure_inject_of_epoch_lt P ℓ Dh encPt encT idOf lam qep Q w none h.senderRatchetKey pq'
      honestC c_mk x₁ (hmir₁ ▸ hsafe_mir) (hmir₁ ▸ hinv.hsim.hcomp) hhon₁ hc_mk_props.1 (hmir₁ ▸ htr_mir) htriv₁
      (hmir₁ ▸ hc_mk_props.2)
    change ∃ s_R' ec' winBefore',
      SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R'
      (fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w false none h.senderRatchetKey pq' honestC c_mk x₁).2.1
      (clearWin (fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w false none h.senderRatchetKey pq' honestC
      c_mk x₁).2.2.1) ec' winBefore' epExp
    rw [hpres.1, hpres.2]
    exact ⟨s_R, ec, winBefore₁, hinv₁⟩

/-- `inject` queries of `kemFailSimImpl` preserve `EvictedSpurHistSimInvLazy` with probe flag `false`. -/
theorem evictedSpurHistSimInvLazy_inject_step
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (hspqr_eq : P.spqr = spqrV1SessionUniformCoins P.C.F K)
    (InvPQ : ℕ → List (BitVec 8) → Prop)
    (hInv_top : ∀ n pq, InvPQ n pq → CryptoVerification.SpqrV1Sync.SendTotal.TopState P.C.F K pq)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey →
      Option Pt)
    (idOf : Party → IdentityKey) (hinj : Function.Injective encT) (_hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r' r w_rem : ℕ) (hS : Proofs.Refinement.SpqrCLocal P.spqr q InvPQ) (hr : r' < r)
    (Q : Party) (w : List (BitVec 8)) (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (tr : KemFailTrackState P.C.F)
    (hInv : EvictedSpurHistSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r w_rem sC g)
    (z : Option (SM.RecvResult (Plain ℓ)) × (LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ ×
      (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) × KemFailTrackState P.C.F))
    (hz : z ∈ support ((kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep (.inr (.inl (.inr (Q, w))))).run (sC,
      (g, false), tr)))
    (_hcand : z.2.2.2.cand = none) :
    z.2.2.1.2 = false ∧
      EvictedSpurHistSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r' w_rem z.2.1 z.2.2.1.1 := by
  have hfl := kemFailSimImpl_inject_flag_eq_false P K ℓ Dh encPt encT decT idOf lam qep Q w sC g tr z hz
  rcases hInv.2 with ⟨x₀, s_R, ec, winBefore, epExp, hsim, hspur_lazy⟩
  obtain ⟨s_R', ec', winBefore',
    hsim'⟩ := kemFailSimImpl_inject_preserves_simInvCXLazy P K InvPQ ℓ Dh encPt encT decT idOf hinj lam qep q
    r' r hS hr Q w x₀ s_R sC g tr ec winBefore epExp hsim z hz
  obtain ⟨w_out, rfl, hw_step⟩ := mem_support_runProbeStep_extract P ℓ Dh encPt encT decT idOf lam qep _ sC g tr hz
  change (w_out.1.1, (w_out.1.2, w_out.2)) ∈ support (stepSimCNone P ℓ Dh encPt encT decT idOf lam qep (.inl (.inr (Q,
    w))) (sC, (g, false))) at hw_step
  rw [stepSimCNone_inject_eq, support_pure, Set.mem_singleton_iff] at hw_step
  have hsC_eq : w_out.1.2 = (simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w false (sC, (g,
    false))).2.1 := congrArg (·.2.1) hw_step
  have hg_eq : w_out.2.1 = (simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w false (sC, (g,
    false))).2.2.1 := congrArg (·.2.2.1) hw_step
  obtain ⟨hhon_eq, hep_eq,
    hhist'⟩ := simRecvStepC_inject_preserves_spqrHistoryInv_and_epoch_of_simInvC P K hspqr_eq ℓ Dh encPt encT
    decT idOf lam qep Q w (sC, (g, false)) hsim.hsim.hcomp hInv.1.hhist
  obtain ⟨hreach_pq,
    hroot_eq⟩ := simRecvStepC_pq_reach_and_root_eq_of_tcur_eq P ℓ Dh encPt encT decT idOf lam qep Q w false sC (g,
    false)
  have hgame' : EvictedSpurHistGameInv P K qep w_rem w_out.1.2 := ⟨hsC_eq ▸ hhist',
    (by unfold remSendEpochs; rw [hsC_eq, hep_eq] : remSendEpochs qep w_out.1.2.base.mir = remSendEpochs qep sC.base.mir) ▸ hInv.1.hw_rem⟩
  refine ⟨hfl, hgame', evictedSpurSimInvLazy_of_step hInv_top hgame'.hhist hsim' hspur_lazy fun R hinw' => ?_⟩
  have hepR : w_out.1.2.base.mir.epoch R = sC.base.mir.epoch R := by
    rw [hsC_eq]
    exact congrFun hep_eq R
  have hhon : w_out.1.2.base.honest = sC.base.honest := by
    rw [hsC_eq]
    exact hhon_eq
  have hinw : inReceiveOnlyEpoch sC.base.mir R = false := by
    unfold inReceiveOnlyEpoch at hinw' ⊢
    rwa [hepR] at hinw'
  have hev_eq : Proofs.Refinement.evictAccEpoch w_out.1.2.base.mir R =
    Proofs.Refinement.evictAccEpoch sC.base.mir R := by
    unfold Proofs.Refinement.evictAccEpoch
    rw [hinw', hinw, hepR]
  exact ⟨hepR, fun _ h => hhon ▸ h, by rw [hhon, hev_eq], by rw [hsC_eq]; exact hspqr_eq ▸ hreach_pq R,
    fun rk_b T_b hb => validSpurBase_of_inWin_false_and_root_eq hsim'.hsim hb hinw hinw' hepR (by
      change (w_out.2.1.st R).root = (g.st R).root
      rw [hg_eq]
      exact hroot_eq R (by rw [← hg_eq, hsim'.hsim.htcur R, hsim.hsim.htcur R, hepR]))⟩

theorem evictedSpurSimInvLazy_deliver_step
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (hspqr_eq : P.spqr = spqrV1SessionUniformCoins P.C.F K)
    (InvPQ : ℕ → List (BitVec 8) → Prop)
    (hInv_top : ∀ n pq, InvPQ n pq → CryptoVerification.SpqrV1Sync.SendTotal.TopState P.C.F K pq)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey →
      Option Pt)
    (idOf : Party → IdentityKey) (hinj : Function.Injective encT) (hdec : ∀ T, decT (encT T) = some T)
    (lam : Pt) (qep q r' r w_rem : ℕ) (hS : SpqrCLocal P.spqr q InvPQ) (hr : r' < r) (Q : Party) (w : List (BitVec 8))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (tr : KemFailTrackState P.C.F)
    (hInv : EvictedSpurHistGameInv P K qep w_rem sC)
    (hEx : EvictedSpurSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r sC g)
    (z : Option (SM.RecvResult (Plain ℓ)) × (LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ ×
      (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) × KemFailTrackState P.C.F))
    (hz : z ∈ support ((kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep (.inr (.inl (.inl (.inr (Q,
      w)))))).run (sC, (g, false), tr))) :
    EvictedSpurSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r' z.2.1 z.2.2.1.1 := by
  have heq := kemFailSimImpl_deliver_eq_simRecvStepC P K ℓ Dh encPt encT decT idOf lam qep sC (g, false) tr Q w hz
  have hsC_eq : z.2.1 = (simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC, (g,
    false))).2.1 := congrArg (·.2.1) heq
  have hg_eq : z.2.2.1.1 = (simRecvStepC P ℓ Dh encPt encT decT idOf lam qep Q w true (sC, (g,
    false))).2.2.1 := congrArg (·.2.2.1) heq
  have hgame' : EvictedSpurHistGameInv P K qep w_rem z.2.1 :=
    hsC_eq.symm ▸ simRecvStepC_deliver_preserves_evictedSpurHistGameInv_of_simInvCXLazy P K hspqr_eq ℓ Dh encPt
    encT decT idOf hinj lam qep q r w_rem hInv_top Q w sC (g, false) hInv hEx
  rcases hEx with ⟨x₀, s_R, ec, winBefore, epExp, hsim, hspur_lazy⟩
  obtain ⟨s_R', ec', winBefore',
    hsim'⟩ := kemFailSimImpl_deliver_preserves_simInvCXLazy P K InvPQ ℓ Dh encPt encT decT idOf hinj hdec lam
    qep q r' r hS hr Q w x₀ s_R sC g tr ec winBefore epExp hsim z hz
  obtain ⟨hhon_eq, hep_cases⟩ :=
    simRecvStepC_deliver_epoch_cases_of_simInvCXLazy P ℓ Dh encPt encT decT idOf lam qep q r Q w sC (g, false) hsim
  obtain ⟨hreach_pq,
    hroot_eq⟩ := simRecvStepC_pq_reach_and_root_eq_of_tcur_eq P ℓ Dh encPt encT decT idOf lam qep Q w true sC (g, false)
  refine evictedSpurSimInvLazy_of_step hInv_top hgame'.hhist hsim' hspur_lazy fun R hinw' => ?_
  have hhon : z.2.1.base.honest = sC.base.honest := by
    rw [hsC_eq]
    exact hhon_eq
  have hepR : z.2.1.base.mir.epoch R = sC.base.mir.epoch R := by
    rw [hsC_eq] at hinw' ⊢
    rcases hep_cases with hep_eq | ⟨_, hinwQ_t, hep_upd⟩
    · exact congrFun hep_eq R
    · rw [hep_upd, Function.update_of_ne (fun h => by subst h; rw [hinwQ_t] at hinw'; cases hinw')]
  have hinw : inReceiveOnlyEpoch sC.base.mir R = false := by
    unfold inReceiveOnlyEpoch at hinw' ⊢
    rwa [hepR] at hinw'
  have hev_eq : Proofs.Refinement.evictAccEpoch z.2.1.base.mir R = Proofs.Refinement.evictAccEpoch sC.base.mir R := by
    unfold Proofs.Refinement.evictAccEpoch
    rw [hinw', hinw, hepR]
  exact ⟨hepR, fun _ h => hhon ▸ h, by rw [hhon, hev_eq], by rw [hsC_eq]; exact hspqr_eq ▸ hreach_pq R,
    fun rk_b T_b hb => validSpurBase_of_inWin_false_and_root_eq hsim'.hsim hb hinw hinw' hepR (by
      change (z.2.2.1.1.st R).root = (g.st R).root
      rw [hg_eq]
      exact hroot_eq R (by rw [← hg_eq, hsim'.hsim.htcur R, hsim.hsim.htcur R, hepR]))⟩

/-- `deliver` queries of `kemFailSimImpl` preserve `EvictedSpurHistSimInvLazy`. -/
theorem evictedSpurHistSimInvLazy_deliver_step
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (hspqr_eq : P.spqr = spqrV1SessionUniformCoins P.C.F K)
    (InvPQ : ℕ → List (BitVec 8) → Prop)
    (hInv_top : ∀ n pq, InvPQ n pq → CryptoVerification.SpqrV1Sync.SendTotal.TopState P.C.F K pq)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey →
      Option Pt)
    (idOf : Party → IdentityKey) (hinj : Function.Injective encT) (hdec : ∀ T, decT (encT T) = some T)
    (lam : Pt) (qep q r' r w_rem : ℕ) (hS : SpqrCLocal P.spqr q InvPQ) (hr : r' < r) (Q : Party) (w : List (BitVec 8))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (tr : KemFailTrackState P.C.F)
    (hInv : EvictedSpurHistSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r w_rem sC g)
    (z : Option (SM.RecvResult (Plain ℓ)) × (LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ ×
      (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) × KemFailTrackState P.C.F))
    (hz : z ∈ support ((kemFailSimImpl P K ℓ Dh encPt encT decT idOf lam qep (.inr (.inl (.inl (.inr (Q,
      w)))))).run (sC, (g, false), tr)))
    (_hcand : z.2.2.2.cand = none) :
    EvictedSpurHistSimInvLazy P K InvPQ ℓ Dh encPt encT idOf lam qep q r' w_rem z.2.1 z.2.2.1.1 :=
  ⟨(congrArg (·.2.1) (kemFailSimImpl_deliver_eq_simRecvStepC P K ℓ Dh encPt encT decT idOf lam qep sC (g,
    false) tr Q w hz)).symm ▸
      simRecvStepC_deliver_preserves_evictedSpurHistGameInv_of_simInvCXLazy P K hspqr_eq ℓ Dh encPt encT decT
        idOf hinj lam qep q r w_rem hInv_top Q w sC (g, false) hInv.1 hInv.2,
    evictedSpurSimInvLazy_deliver_step P K hspqr_eq InvPQ hInv_top ℓ Dh encPt encT decT idOf hinj hdec lam qep
      q r' r w_rem hS hr Q w sC g tr hInv.1 hInv.2 z hz⟩

omit [SampleableType Pt] [DecidableEq Pt] in
theorem lFig8_send_not_inWin_indep_coin
    (P : Params (List (BitVec 8)) (BitVec 512)) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Q : Party) (st : Fig8St Pt) (t : ℕ) (hst_id : st.id = Q) (htcur : st.tcur = t) (hsends : Q.sendsIn t = true)
    (pm : LibsignalMsgPublicPart × Plain ℓ) (c₁ c₂ : BitVec 256) :
    (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).send st pm c₁ =
      (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).send st pm c₂ := by
  unfold lFig8 SM.Construction.scheme SM.Construction.send
  dsimp only
  rw [show st.id.sendsIn (st.tcur + 1) = false by rw [hst_id, htcur]; exact sendsIn_succ_of_sendsIn Q t hsends]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Same-epoch sends in `kemFailSendStep` preserve `EvictedSpurHistSimInvLazy`. -/
theorem kemFailSendStep_same_epoch_preserves_evictedSpurHistSimInvLazy
    (P : Params (List (BitVec 8)) (BitVec 512)) (K : MlKem) (hspqr_eq : P.spqr = spqrV1SessionUniformCoins P.C.F K)
    (Inv : ℕ → List (BitVec 8) → Prop)
    (hInv_top : ∀ n pq, Inv n pq → CryptoVerification.SpqrV1Sync.SendTotal.TopState P.C.F K pq)
    (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r' r w_rem : ℕ) (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32) (hr : r' < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r_coin : Option (BitVec 512))
    (sC : LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ)
    (g : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (tr : KemFailTrackState P.C.F)
    (hInv : EvictedSpurHistSimInvLazy P K Inv ℓ Dh encPt encT idOf lam qep q r w_rem sC g)
    (hinw : inReceiveOnlyEpoch sC.base.mir Q = false)
    (z : Option (List (BitVec 8)) × (LibsignalToModularSchemeSimState (List (BitVec 8)) Pt ℓ ×
      (SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) × Bool) × KemFailTrackState P.C.F))
    (hz : z ∈ support ((kemFailSendStep P K ℓ Dh encPt encT decT idOf lam qep Q m₀ chal r_coin).run (sC, (g,
      false), tr))) :
    EvictedSpurHistSimInvLazy P K Inv ℓ Dh encPt encT idOf lam qep q r' w_rem z.2.1 z.2.2.1.1 := by
  have hr0 : 0 < r := Nat.zero_lt_of_lt hr
  rcases hInv.2 with ⟨x₀, s_R, ec, winBefore, epExp, hinv, hspur_lazy⟩
  rcases kemFailSendStep_support_eq_simSendStep P K Inv ℓ Dh encPt encT decT idOf lam qep q r hS hr0 Q m₀ chal
    r_coin s_R sC g tr hinv.hsim.hmeta (hinv.hsim.hpqInv Q) z hz with
    ⟨_, hsC_eq, hg_eq⟩ | ⟨hg_win_f, hnoBob, s₁, hep, hsafeCh, rq, c_cka, _, hz_eq⟩
  · rw [hsC_eq, congrArg Prod.fst hg_eq]
    exact ⟨hInv.1, x₀, s_R, ec, winBefore, epExp, simInvCXLazy_mono_r hinv (Nat.le_of_lt hr), hspur_lazy⟩
  · have hg_clear : { g with win := false } = g := by cases g; simp_all
    rw [hg_clear] at hinv hspur_lazy
    rcases c7_sendsIn_of_inWin_false sC.base.mir Q hnoBob hinw with ⟨hsends, ht_ge1⟩
    rcases c7_epMgmt_of_sendsIn_succ_false sC.base.mir 3 qep Q r_coin.isSome
      (sendsIn_succ_of_sendsIn Q (sC.base.mir.epoch Q) hsends) hep with ⟨rfl, _⟩
    obtain ⟨pq', salt, pqMsg, s_fig8₁_c, hspqr_send, hmk, hep_fig8_c, _, hf8_c, hsim_c⟩ :=
      simSendStep_expand_of_sameMeta P Inv ℓ Dh encPt encT idOf lam qep q r hS hr0 Q m₀ chal r_coin.isSome
        sC.base.mir rq c_cka s_R sC.base g hinv.hsim.hmeta hep hsafeCh (hinv.hsim.hpqInv Q)
    obtain ⟨pq'2, salt2, pqMsg2, s_fig8₁, hspqr2, _, hep_fig8, _, hf8_ec, hsim_ec⟩ :=
      simSendStep_expand_of_sameMeta P Inv ℓ Dh encPt encT idOf lam qep q r hS hr0 Q m₀ chal r_coin.isSome
        sC.base.mir rq (ec Q) s_R sC.base g hinv.hsim.hmeta hep hsafeCh (hinv.hsim.hpqInv Q)
    rcases Prod.mk.inj (Option.some.inj (hspqr_send.symm.trans hspqr2)) with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    have hs_fig8₁_eq : s_fig8₁_c = s_fig8₁ := Option.some.inj (hep_fig8_c.symm.trans hep_fig8)
    set pub : LibsignalMsgPublicPart :=
      ⟨if sC.base.mir.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q,
      pqMsg, effectiveHkdfSalt32 salt, if Q == Party.A && sC.base.unackA then P.addrAB else none⟩
    have hsend_coin_eq :=
      lFig8_send_not_inWin_indep_coin P ℓ Dh encPt encT idOf lam Q (g.st Q) (sC.base.mir.epoch Q)
      (hinv.hsim.hst_id Q) (hinv.hsim.htcur Q) hsends (pub,
      chal.elim m₀ (fun m₁ => if s_R.b then m₁ else m₀)) c_cka (ec Q)
    dsimp only at hz_eq
    rw [show simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal r_coin.isSome sC.base.mir rq c_cka (sC.base,
      g) = simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal r_coin.isSome sC.base.mir rq (ec Q) (sC.base,
      g) by rw [hsim_c, hsim_ec, hf8_c, hf8_ec, hs_fig8₁_eq, hsend_coin_eq]] at hz_eq
    subst hz_eq
    dsimp only
    have hpres := c7_simSendStep_preserves_simInvCLazy_at_ec P Inv ℓ Dh hDh encPt encT decT idOf hX hD hrt hid
      lam qep q r hS hq32 hr0 Q m₀ chal r_coin.isSome sC.base.mir rq x₀ s_R sC.base g ec winBefore epExp
      hinv.hsim hnoBob hep hsafeCh hinv.hsim.hcoll
    set res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal r_coin.isSome sC.base.mir rq (ec Q) (sC.base, g)
    set sC' := cxSend P Dh encPt encT idOf lam Q sC res.2.1 res.1
    have hbase : sC'.base = res.2.1 := c7_cxSend_base P Dh encPt encT idOf lam Q sC res.2.1 res.1
    rcases hpres.2.2.1 hinv.huniq hinv.hidx with ⟨huniq', hidx'⟩
    rcases hpres.2.2.2 sC rfl hinv.hkept hinv.hsync with ⟨hkept', hsync'⟩
    have hcx_sub1 : SimInvCXLazy P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ _ sC' res.2.2 _ winBefore epExp :=
      ⟨hbase ▸ hpres.1, hbase ▸ huniq', hkept', hbase ▸ hidx', hsync'⟩
    have hres_win : { res.2.2 with win := false } = res.2.2 := by
      have hw := hcx_sub1.hsim.hmeta.hwin_fig8
      revert hw
      cases res.2.2
      simp_all
    have hcx := simInvCXLazy_mono_r (hres_win.symm ▸ hcx_sub1) (Nat.le_sub_one_of_lt hr)
    have hres_2_1 : res.2.1 = _ := congrArg (·.2.1) hsim_ec
    obtain ⟨_, _, _, hinw_f⟩ := hinv.hsim.hspur Q
    rcases hinw_f hinw with ⟨_, hpos_ep, v, hvS, _⟩
    rcases hpos_ep (by omega) with ⟨_, hTcur⟩
    obtain ⟨seed, i,
      hc_aead⟩ := lFig8_send_eq_lAead_not_inWin P ℓ Dh encPt encT idOf lam epExp Q (g.st Q) (sC.base.mir.epoch Q)
      (hinv.hsim.hst_id Q) (hinv.hsim.htcur Q) hsends hTcur v hvS _ (chal.elim m₀ (fun m₁ =>
      if s_R.b then m₁ else m₀)) (ec Q)
    rcases hinv.hsim.hpqInv Q with ⟨n_pq, _, hI_pq⟩
    rcases hInv_top n_pq (sC.base.pq Q) hI_pq with ⟨w_top, hw_top⟩
    have hsender : Party.senderOf (sC.base.mir.epoch Q) = Q := by
      cases Q <;> simp [Party.sendsIn, Party.senderOf] at hsends ⊢ <;> omega
    have hpq' : sC'.base.pq = Function.update sC.base.pq Q pq' := by rw [hbase, hres_2_1]
    have hep' : sC'.base.mir.epoch = sC.base.mir.epoch := by
      rw [hbase, hres_2_1]
      rfl
    have hhon' : sC'.base.honest =
        (LibsignalSim.toWire ((sC.base.mir.epoch Q, some (Dh.dh (epExp (sC.base.mir.epoch Q)) Dh.base)),
            (i, ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).enc seed (i, (sC.base.mir.epoch Q,
              some (Dh.dh (epExp (sC.base.mir.epoch Q)) Dh.base))) (pub,
              chal.elim m₀ (fun m₁ => if s_R.b then m₁ else m₀)))),
         ((sC.base.mir.epoch Q, some (Dh.dh (epExp (sC.base.mir.epoch Q)) Dh.base)),
            (i, ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).enc seed (i, (sC.base.mir.epoch Q,
              some (Dh.dh (epExp (sC.base.mir.epoch Q)) Dh.base))) (pub,
              chal.elim m₀ (fun m₁ => if s_R.b then m₁ else m₀))))) :: sC.base.honest := by
      rw [hbase, hres_2_1, ← hc_aead]
    have hgame' : EvictedSpurHistGameInv P K qep w_rem sC' :=
      evictedSpurHistGameInv_send_same_epoch hspqr_eq hInv.1 hsender hspqr_send hpq' hhon'
        (fun R t' ht' => by rwa [hbase, hres_2_1] at ht') hw_top
        (lAead_enc_parse_pqRatchet P ℓ encT idOf hrt Q sC.base.unackA (sC.base.pq Q) pq' rq salt seed i
          (sC.base.mir.epoch Q) (Dh.dh (epExp (sC.base.mir.epoch Q)) Dh.base) _ (chal.elim m₀ (fun m₁ =>
          if s_R.b then m₁ else m₀)) rfl hspqr_send)
        (fun w₀ c₀ hmem hsender₀ => hsender₀ ▸ (hinv.hsim.hhon (w₀, c₀) hmem).2.2.2) (fun R => by rw [hep'])
    refine ⟨hgame', evictedSpurSimInvLazy_of_step hInv_top hgame'.hhist hcx hspur_lazy fun R hinw' => ?_⟩
    have hepR := congrFun hep' R
    have hinwR : inReceiveOnlyEpoch sC.base.mir R = false := by
      unfold inReceiveOnlyEpoch at hinw' ⊢
      rwa [hepR] at hinw'
    have hev_eq : Proofs.Refinement.evictAccEpoch sC'.base.mir R = Proofs.Refinement.evictAccEpoch sC.base.mir R := by
      unfold Proofs.Refinement.evictAccEpoch
      rw [hinw', hinwR, hepR]
    refine ⟨hepR, fun _ h => hhon'.symm ▸ List.mem_cons_of_mem _ h, ?_, ?_, ?_⟩
    · rw [hhon', hev_eq]
      exact Proofs.Refinement.honestBeforeEpoch_cons_of_le sC.base.honest _ _
        (Proofs.Refinement.evictAccEpoch sC.base.mir R)
        (evictAccEpoch_le_of_inWin_false hinw
          (fun P => ⟨(hinv.hsim.hep_adj P).1, fun _ => (hinv.hsim.hep_adj P).2⟩) R)
    · rw [hpq']
      by_cases hRQ : R = Q
      · subst hRQ
        rw [Function.update_self]
        exact .send (.refl _) (hspqr_eq ▸ hspqr_send)
      · rw [Function.update_of_ne hRQ]
        exact .refl _
    · intro rk_b T_b hb
      rw [hres_win, hbase]
      exact hpres.2.1 R rk_b T_b hb

end CorrSimInvCX

end KemFailSimCoupling

end CryptoVerification.LibsignalSession.HeadlineV1
