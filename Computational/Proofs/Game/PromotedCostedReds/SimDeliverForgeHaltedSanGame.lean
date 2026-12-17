/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNECell -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame -- proof-setup: allow-public-import

/-!
# Sanitized-to-Dedup Coupling for `SimDeliverForgeHalted`

Defines `simDeliverForgeOracleDedupTrackHalted`, proves the polymorphic runner coupling
`DFRunnerSpec.simulateQ_simDeliverForgeOracleSanTrackHalted_eq` (shared by both Cell and Bucket),
and instantiates it for `runBaseDFCellTPaper`. -/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedSanGame

open OracleSpec OracleComp
open _root_.ReductionDsl (isGameQuery)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM (Config initState noBobSendInEpoch0)
open _root_.CryptoGames.SM.Thm1 (Mirror)
open _root_.CryptoGames.SM.Construction.DeliverForge
  (AdversaryDF AdversaryCompDF specDF challSimDF'Paper sameHdrScheme)
open _root_.CryptoGames.LibsignalSession (IdentityKey PublicKey GhostState Params)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFig8)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimFig8St SimFig8C scPostSendPure mkPub
  deliverForgeSemHook semRecvHook semCorrHookDedup semHandleHookDedup simDeliverForgeOracleDedup
  makesAtMostQueries_iff_isGameQuery stateT_lift_run)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState initSimC)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement
  (KemFailTrackState initKemFailTrack stepKemFailSend stepKemFailDeliver)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSession.HeadlineV1 (runBaseDFCellTPaper)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore (semHandleHookDedupS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame (GameSanInv keptInv_send)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
  (simulateQ_runner_eq_of_inv SanInv sanInv_init semRecvHook_sanInv_gen semCorrHookDedup_sanInv_gen)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (simDeliverForgeOracleSan)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
  (simDeliverForgeOracleSan_inr_inl_eq simDeliverForgeOracleSan_inr_inr_eq_of_support)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
  (DFRunnerSpec implDF_liftM_probComp runCellDF cellImplDF_liftM_probComp cellRunnerSpec
   runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
  (semSendTrackHalted simDeliverForgeOracleSanTrackHalted simDeliverForgeClampSanTrackHalted)

/-- Dedup-leak tracker-halted `DeliverForge` semantic oracle (intermediate between
`simDeliverForgeOracleSanTrackHalted` and `simDeliverForgeOracleTrackHalted`). -/
@[expose] def simDeliverForgeOracleDedupTrackHalted {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ) :
    QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
      (StateT ((LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)) × KemFailTrackState P.C.F)
        (AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)))
  | .inl n => StateT.lift (query (spec := unifSpec + specDF (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n))
  | .inr (.inl (.inl (.inl (.inl (Q, m, r))))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ =>
    semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m none r
  | .inr (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ =>
    semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ (some m₁) r
  | .inr (.inl (.inl (.inr (Q, w)))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ => do
    let j? := sC.base.honest.reverse.findIdx? (fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
    let (res, s') ← semRecvHook P Dh encPt encT decT lam
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w true
    let tr' := match res, j? with
      | some (.accepted _ _ _), some j => stepKemFailDeliver P.C.F K tr Q j
      | _, _ => tr
    return (res, (s', tr'))
  | .inr (.inl (.inr (Q, w))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ => do
    let (res, s') ← semRecvHook P Dh encPt encT decT lam
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w false
    return (res, (s', tr))
  | .inr (.inr Q) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ => do
    let (res, s') ← semCorrHookDedup P Dh encT
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) sC ex Q
    return (res, (s', tr))

@[expose] def simDeliverForgeClampDedupTrackHalted {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) :
    AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) :=
  show AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) Bool
  from do
    let pqrKey ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
      AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
        (BitVec 256))
    let sC₀ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
    let tr₀ := initKemFailTrack P.C.F pqrKey
    (simulateQ (simDeliverForgeOracleDedupTrackHalted P K Dh encPt encT decT lam qep B) A).run'
      ((sC₀, []), tr₀)

section RunnerHaltedSan

variable {PQ Pt St : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep : ℕ}
  {tL : Option ℕ} {tStar : ℕ} {cfg : Config (LibsignalMsgPublicPart × Plain ℓ)}
  {P : Params PQ (BitVec 512)} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
  {impl : QueryImpl
    (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
    (StateT St ProbComp)}
  {projMir : St → Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)}
  {projGS : St → CryptoGames.SM.GameState (SimFig8St Pt)
    (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)}

/-- Polymorphic support-inversion lemma for `semSendTrackHalted` run under any `DFRunnerSpec`:
either `(sC, ms)` is unchanged, or a `transmitQueryDF`/`challQueryDF` query produced `(res, ms₁)`
and updated `sC` via `scPostSendPure` when `res = some c`. -/
theorem semSendTrackHalted_runner_mem
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (K : MlKem) (sC sC₁ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex ex₁ : List (Fig8C Pt))
    (tr tr₁ : KemFailTrackState P.C.F) (ms ms₁ : St) (Q : Party) (m₀ : Plain ℓ)
    (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) (out₁ : Option Bytes)
    (hx : ((out₁, ((sC₁, ex₁), tr₁)), ms₁) ∈ support ((simulateQ impl
        (semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ chal r)).run ms)) :
    (sC₁ = sC ∧ ms₁ = ms) ∨
      ∃ s₁, ∃ _rq : BitVec 512, ∃ rc : Option (BitVec 256), ∃ pq' pub res,
        sC.base.mir.epMgmt 3 qep Q r.isSome = some s₁ ∧
        (res, ms₁) ∈ support ((simulateQ impl (match chal with
          | none => CryptoGames.SM.Construction.DeliverForge.transmitQueryDF Q (pub, m₀) rc
          | some m₁ => CryptoGames.SM.Construction.DeliverForge.challQueryDF Q (pub, m₀) (pub, m₁) rc)).run ms) ∧
        match res with
        | none => sC₁ = sC
        | some c => sC₁ = scPostSendPure P Dh encPt encT lam sC s₁ Q m₀ chal.isSome pq'
            (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
              BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) c := by
  have hlift {α : Type} (p : ProbComp α) (s : St) := implDF_liftM_probComp impl h.inl_eq p s
  unfold semSendTrackHalted at hx
  have hpure : ∀ {o' tr'}, ((out₁, ((sC₁, ex₁), tr₁)), ms₁) ∈ support
      ((simulateQ impl (pure (o', ((sC, ex), tr')))).run ms) → (sC₁ = sC ∧ ms₁ = ms) := by
    intro _ _ h0
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h0
    exact ⟨h0.1.2.1.1, h0.2⟩
  by_cases href : (sC.base.stopped || sC.base.mir.win || !noBobSendInEpoch0 sC.base.mir Q) = true
  · simp only [href, ↓reduceIte] at hx; exact Or.inl (hpure hx)
  simp only [href, Bool.false_eq_true, ↓reduceIte] at hx
  rcases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁ <;> simp only [hep] at hx
  · exact Or.inl (hpure hx)
  by_cases hch : (chal.isSome && !s₁.safeCh 3 Q) = true
  · simp only [hch, ↓reduceIte] at hx; exact Or.inl (hpure hx)
  simp only [hch, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hx
  obtain ⟨⟨rq, s_rq⟩, hrq, hx⟩ := hx
  have hs_rq : s_rq = ms := by
    rcases r with _ | _ <;> simp only [simulateQ_pure, StateT.run_pure, hlift,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hrq
    · obtain ⟨_, _, _, rfl⟩ := hrq; rfl
    · exact hrq.2
  subst s_rq
  by_cases hcand : (stepKemFailSend P.C.F K tr Q rq).cand.isSome = true
  · simp only [hcand, ↓reduceIte] at hx; exact Or.inl (hpure hx)
  simp only [hcand, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hx
  obtain ⟨⟨rc, s_rc⟩, hrc, hx⟩ := hx
  have hs_rc : s_rc = ms := by
    rcases r with _ | _ <;> simp only [map_eq_bind_pure_comp, Function.comp_def,
      simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, hlift,
      bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hrc
    · exact hrc.2
    · obtain ⟨_, _, _, rfl⟩ := hrc; rfl
  subst s_rc
  rcases hmk : mkPub (P := P) sC.base Q rq (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
      BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩ <;>
    simp only [hmk] at hx
  · exact Or.inl (hpure hx)
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨res, ms'⟩, hqStep, hEq⟩ := hx
  rcases res with _ | c <;> simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hEq
  · rcases hEq with ⟨⟨_, ⟨rfl, _⟩, _⟩, rfl⟩; exact Or.inr ⟨s₁, rq, rc, pq', pub, none, rfl, hqStep, rfl⟩
  · rcases hEq with ⟨⟨_, ⟨hsC₁, _⟩, _⟩, rfl⟩; exact Or.inr ⟨s₁, rq, rc, pq', pub, some c, rfl, hqStep, hsC₁⟩

private theorem semSendTrackHalted_runner_sanInv
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (K : MlKem) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState P.C.F) (ms : St) (Q : Party) (m₀ : Plain ℓ)
    (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) (hInv : SanInv q (m + 1) sC (projGS ms)) :
    ∀ x ∈ support ((simulateQ impl
        (semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ chal r)).run ms),
      SanInv q m x.1.2.1.1 (projGS x.2) := by
  rintro ⟨⟨out₁, ⟨sC₁, ex₁⟩, tr₁⟩, ms₁⟩ hx
  have hm1 : m + 1 ≤ q := hInv.hgame.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  rcases semSendTrackHalted_runner_mem h K sC sC₁ ex ex₁ tr tr₁ ms ms₁ Q m₀ chal r out₁ hx with
    ⟨rfl, rfl⟩ | ⟨s₁, rq, rc, pq', pub, res, _, hqStep, hpost⟩
  · exact hInv0
  · have hstep : GameSanInv q m (projGS ms₁) ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
      rcases chal with _ | m₁
      · exact h.transmitQueryDF_sanInv Q (pub, m₀) rc ms ms₁ res hInv.hgame hqStep
      · exact h.challQueryDF_sanInv Q (pub, m₀) (pub, m₁) rc ms ms₁ res hInv.hgame hqStep
    rcases res with _ | c
    · subst hpost; exact ⟨hstep.1, hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩
    · subst hpost; refine ⟨hstep.1, ?_, hInv0.hchains, ?_⟩
      · intro R; unfold scPostSendPure; by_cases hR : R = Q
        · subst hR; simp only [Function.update_self]
          exact (keptInv_send (hInv.hkept R)).mono (Nat.mul_le_mul_left 25000 (by omega))
        · simp only [Function.update_of_ne hR]; exact hInv0.hkept R
      · intro wc hwc; unfold scPostSendPure at hwc
        rcases List.mem_cons.mp hwc with rfl | hwc
        · exact hstep.2 c rfl
        · exact hInv0.hhonest wc hwc

theorem simulateQ_runner_simDeliverForgeOracleSanTrackHalted_eq
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (K : MlKem) (decT : PublicKey → Option Pt) (B T Kc Bsk : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) α)
    (m : ℕ) (hq : oa.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)) m)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState P.C.F) (ms : St)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk)
    (hInv : SanInv q m sC (projGS ms)) :
    (simulateQ impl ((simulateQ (simDeliverForgeOracleSanTrackHalted P K Dh encPt encT decT lam
        qep B T Kc Bsk) oa).run ((sC, ex), tr))).run ms =
      (simulateQ impl ((simulateQ (simDeliverForgeOracleDedupTrackHalted P K Dh encPt encT decT lam
        qep B) oa).run ((sC, ex), tr))).run ms := by
  have hrun := h.toSanRunner (q := q)
  refine simulateQ_runner_eq_of_inv impl _ _ (h.inl_lift _ fun _ => rfl) (h.inl_lift _ fun _ => rfl)
    (fun m st s => SanInv q m st.1.1 (projGS s))
    (fun m' t ⟨⟨sC, ex⟩, tr⟩ s hInv' => ?_)
    (fun m' t ⟨⟨sC, ex⟩, tr⟩ s hInv' => ?_) oa m hq ((sC, ex), tr) ms hInv
  · have hm1 : m' + 1 ≤ q := hInv'.hgame.hm
    rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · rfl
    · rfl
    · have hdl := simDeliverForgeOracleSan_inr_inl_eq P Dh encPt encT decT lam qep
        (.inl (.inr (Q, w))) (sC, ex) (B0 := 25000 * (q - (m' + 1))) (T := T) (Kc := Kc)
        (Bsk := Bsk) (B := B) (by omega) hInv'.hkept (by omega)
        (fun R g hg => by have := hInv'.hchains R g hg; omega)
      have hpost : (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)).onDeliverPost =
          fun _ _ _ ex' => pure ex' := rfl
      dsimp only [simDeliverForgeOracleSan, simDeliverForgeOracleDedup, StateT.run, StateT.mk] at hdl
      unfold semHandleHookDedupS semHandleHookDedup at hdl; dsimp only [] at hdl
      rw [hpost] at hdl; simp only [pure_bind, Prod.mk.eta, bind_pure] at hdl
      dsimp only [simDeliverForgeOracleSanTrackHalted, simDeliverForgeOracleDedupTrackHalted,
        StateT.run, StateT.mk]; rw [hdl]; rfl
    · have hij := simDeliverForgeOracleSan_inr_inl_eq P Dh encPt encT decT lam qep
        (.inr (Q, w)) (sC, ex) (B0 := 25000 * (q - (m' + 1))) (T := T) (Kc := Kc)
        (Bsk := Bsk) (B := B) (by omega) hInv'.hkept (by omega)
        (fun R g hg => by have := hInv'.hchains R g hg; omega)
      dsimp only [simDeliverForgeOracleSan, simDeliverForgeOracleDedup, semHandleHookDedupS,
        semHandleHookDedup, StateT.run, StateT.mk] at hij
      dsimp only [simDeliverForgeOracleSanTrackHalted, simDeliverForgeOracleDedupTrackHalted,
        StateT.run, StateT.mk]; rw [hij]
    · dsimp only [simDeliverForgeOracleSanTrackHalted, simDeliverForgeOracleDedupTrackHalted]
      simp only [StateT.run_mk, simulateQ_bind, StateT.run_bind]; congr 1
      exact simDeliverForgeOracleSan_inr_inr_eq_of_support P Dh encPt encT decT lam qep Q (sC, ex)
        impl s (T := T) (Kc := Kc) (Bsk := Bsk) (B := B) fun ⟨⟨res, ex'⟩, s'⟩ hx fig8st hres t_ep v hv => by
          obtain ⟨-, hst_eq⟩ := h.onCr_sanInv Q ex ex' s s' res hInv'.hgame hx
          rw [hst_eq fig8st hres] at hv; exact ((hInv'.hgame.hparty Q).2 t_ep v hv).mono (by omega)
  · rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · exact semSendTrackHalted_runner_sanInv h K sC ex tr s Q m₀ none r hInv'
    · exact semSendTrackHalted_runner_sanInv h K sC ex tr s Q m₀ (some m₁) r hInv'
    all_goals
      rintro ⟨⟨_, ⟨sC₁, ex₁⟩, _⟩, s₁⟩ hx
      dsimp only [simDeliverForgeOracleDedupTrackHalted] at hx
      simp only [StateT.run_mk, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
        simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      obtain ⟨⟨⟨_, _, _⟩, _⟩, hstep, ⟨_, ⟨rfl, rfl⟩, _⟩, rfl⟩ := hx
    · exact semRecvHook_sanInv_gen hrun P Dh encPt encT decT lam sC ex s Q w true hInv' _ hstep
    · exact semRecvHook_sanInv_gen hrun P Dh encPt encT decT lam sC ex s Q w false hInv' _ hstep
    · exact semCorrHookDedup_sanInv_gen hrun P Dh encT sC ex s Q hInv' _ hstep

end RunnerHaltedSan

/-- Sanitized-to-dedup oracle coupling in `runBaseDFCellTPaper` (for any `B`, under
`25000 * q ≤ T`, `25001 * q + 25000 ≤ Kc`, `25000 * q ≤ Bsk`). -/
theorem runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSanTrackHalted_eq_dedup
    {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ) (tL : Option ℕ) (t : ℕ) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    runBaseDFCellTPaper fig (qep + 1) tL t sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSanTrackHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A)) =
      runBaseDFCellTPaper fig (qep + 1) tL t sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampDedupTrackHalted P K Dh encPt encT decT lam qep B A)) := by
  subst hid; dsimp only
  rw [runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF,
    runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF]
  refine bind_congr fun k => bind_congr fun b => ?_
  unfold simDeliverForgeClampSanTrackHalted simDeliverForgeClampDedupTrackHalted
  simp only [runCellDF, simulateQ_bind, StateT.run_bind, cellImplDF_liftM_probComp,
    StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, simulateQ_pure, StateT.run_pure,
    bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_
  rw [simulateQ_runner_simDeliverForgeOracleSanTrackHalted_eq
    (cellRunnerSpec P Dh encPt encT lam qep tL t) K decT B T Kc Bsk A q
    ((makesAtMostQueries_iff_isGameQuery A q).mp hq)
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []
    (initKemFailTrack P.C.F pqrKey) ({ st := fun _ => (), b := b }, initState _ k false)
    hT hKc hBsk (sanInv_init P Dh encPt encT lam q k pqrKey false)]

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedSanGame
