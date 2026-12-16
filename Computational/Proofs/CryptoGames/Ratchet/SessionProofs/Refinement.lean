/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepCorrSend -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliver
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
public import Computational.Proofs.CryptoGames.SM.Theorem1Reductions -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.BucketAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalSim -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Epoch0Events
import Computational.Proofs.CryptoGames.SM.Theorem1.Lemma17
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.Theorem8And12Statements
public import Computational.Proofs.CryptoGames.SM.LibsignalGameProofDefs
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalSMInstanceProofDefs
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalWireRoundTrip -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Defs
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Simulation -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepBase

/-!
# Proof of `libsignal_refines`

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Combines the per-query `CloseByState` step lemmas, initial-state coupling, and bad-event bounds to
prove `libsignal_refines_proof`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC]

local macro "Bytes" : term => `(List (BitVec 8))
local macro "BV256" : term => `(BitVec 256)
local macro "unif256" : term => `(($ᵗ BitVec 256 : ProbComp (BitVec 256)))

theorem evalDist_withEagerCoins_initSim {α : Type} (Pt : Type) {ℓ : ℕ}
    (pqA pqB : PQ) (f : (Party → BV256) → ProbComp α) :
    withEagerCoins (initSim (Pt := Pt) (ℓ := ℓ) pqA pqB).mir f =
      (unif256 >>= fun eA₀ => f (fun Q => match Q with | .A => eA₀ | .B => 0)) := rfl

theorem sample_four_eq (f : (BV256 × BV256 × BV256 × BV256) → ProbComp Bool) :
    𝒟[($ᵗ (BV256 × BV256 × BV256 × BV256) : ProbComp _) >>= f] =
      𝒟[unif256 >>= fun k_root => unif256 >>= fun x₀ => unif256 >>= fun eA₀ => unif256 >>= fun pqrKey =>
        f (k_root, x₀, eA₀, pqrKey)] := by
  rw [sample_prod_bind]
  refine evalDist_bind_congr _ _ _ fun _ => ?_
  rw [sample_prod_bind]
  refine evalDist_bind_congr _ _ _ fun _ => ?_
  rw [sample_prod_bind]

theorem run_win_prob_le_auth {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Key] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (hΔ : 0 < Δ) (A : SM.Adversary St Msg Coins C) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => SM.run sm Δ qep SM.Config.h1 b A >>= fun (_, s) => pure s.win] {true} ≤
      ∑ t ∈ Finset.range (qep + 2), ∑ tL ∈ admissibleLastLeakGuesses Δ t,
        SM.authAdvantage sm Δ qep tL t (Thm1.challSim Δ qep A) := by
  let fAuth (t : ℕ) (tL : Option ℕ) : (Bool × Thm1.Mirror Msg C) × SM.GameState St Msg C → ProbComp Bool :=
    fun z => pure (z.2.win && SM.authLosingConditionsAvoided Δ tL t z.2)
  have hclose : Thm1L17.CloseBySum Δ qep
      (($ᵗ Bool : ProbComp Bool) >>= fun b => SM.run sm Δ qep SM.Config.h1 b A >>= fun (_, s) => pure s.win)
      (($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ Key : ProbComp Key) >>= fun k =>
        (simulateQ (Thm1L17.fullImpl sm Δ qep SM.Config.h2) A).run (SM.initState sm k b) >>= fun _ => pure false)
      (fun t tL => ($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ Key : ProbComp Key) >>= fun k =>
        (simulateQ (Thm1L17.fullImpl sm Δ qep (SM.Config.auth t))
          ((simulateQ (Thm1.simImpl Δ qep (fun _ => none) none) A).run (Thm1.toMirror (SM.initState sm k b)))).run
          (Thm1L17.toAuth (SM.initState sm k b)) >>= fAuth t tL) := by
    unfold SM.run; simp only [bind_assoc]
    refine Thm1L17.closeBySum_bind Δ qep ($ᵗ Bool : ProbComp Bool) fun b =>
      Thm1L17.closeBySum_bind Δ qep ($ᵗ Key : ProbComp Key) fun k =>
        Thm1L17.closeBySum_simulateQ sm Δ qep hΔ A (fun z => pure z.2.win) (fun _ => pure false) fAuth
          (fun _ _ hwin => by simp [hwin]) (fun t tL z hwin hok => by simp [fAuth, hwin, hok])
          (Thm1L17.wfState_init sm Δ k b) rfl
  have htr := (hclose {true}).1
  dsimp only [fAuth] at htr; simp_rw [← Thm1L17.authGame_challSim_evalDist sm Δ qep _ _ A] at htr
  have hzero : 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ Key : ProbComp Key) >>= fun k =>
      (simulateQ (Thm1L17.fullImpl sm Δ qep SM.Config.h2) A).run (SM.initState sm k b) >>= fun _ => pure false] {true} = 0 := by
    rw [evalDist_bind_congr ($ᵗ Bool) _ (fun _ => pure false) fun _ => by
      rw [evalDist_bind_congr ($ᵗ Key) _ (fun _ => pure false) fun _ => OracleComp.evalDist_bind_const _ _]
      exact OracleComp.evalDist_bind_const _ _]
    rw [OracleComp.evalDist_bind_const]; simp
  rwa [hzero, zero_add] at htr

section Helpers
variable (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)

local notation "smF8" => lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
local notation "SPec" => SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes
local notation "F8GS" => SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
local notation "GGS" => SM.GameState (GhostState PQ) (Plain ℓ) Bytes
local notation "runS" => runSim P ℓ Dh encPt encT decT idOf lam qep
local notation "runE" => runSimEager P ℓ Dh encPt encT decT idOf lam qep

private theorem simInv_run_closeByRefines {α : Type}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hrt : RoundTrip.RtHyp P ℓ) (hinj : Function.Injective encT)
    (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hS : SpqrOffCorrectLocal P.spqr) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (q r : ℕ) (hq32 : q < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[unif256] {x | Dh.dh x Dh.base = Q} ≤ δ) (post : α → Bool)
    {p : (unifSpec + SPec).Domain → Prop} [DecidablePred p]
    (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC Bytes α) (hq : oa.IsQueryBoundP p r)
    (x₀ : BV256) (s_R : GGS) (s : SimState PQ Pt ℓ) (s_fig8 : F8GS)
    (ec : Party → BV256) (winBefore : ℕ → Bool) (epExp : ℕ → BV256)
    (hinv : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp) :
    CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post oa s_R s s_fig8 ec winBefore := by
  induction oa using OracleComp.inductionOn generalizing r s_R s s_fig8 ec winBefore epExp with
  | pure a =>
    exact closeByState_pure P ℓ Dh encPt encT decT idOf lam qep q δ post a s_R s s_fig8 ec winBefore
      hinv.hmeta.hwin_R hinv.hmeta.hwin_fig8
  | query_bind t cont ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hq
    rcases t with u | q_sm
    · exact closeByState_inl_bind P ℓ Dh encPt encT decT idOf lam qep q δ post u cont s_R s s_fig8 ec winBefore
        fun x => ih x r (by simpa [hp_inl u] using hq.2 x) s_R s s_fig8 ec winBefore epExp hinv
    · have hr : 0 < r := hq.1.resolve_left (not_not.mpr (hp_inr q_sm))
      have ih' : ∀ ans s_R' s' s_fig8' ec' winBefore' epExp',
          SimInv P ℓ Dh encPt encT qep q (r - 1) x₀ s_R' s' s_fig8' ec' winBefore' epExp' →
          CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post (cont ans) s_R' s' s_fig8' ec' winBefore' :=
        fun ans => ih ans (r - 1) (by simpa [hp_inr q_sm] using hq.2 ans)
      rcases q_sm with (((⟨Q, m, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q
      · exact closeByState_transmit_step P ℓ Dh encPt encT decT idOf hX hdec hrt hinj hdum hz hS
          hid lam qep q r hq32 δ hδ hr post Q m rc cont x₀ s_R s s_fig8 ec winBefore epExp hinv ih'
      · exact closeByState_chall_step P ℓ Dh encPt encT decT idOf hX hdec hrt hinj hdum hz hS
          hid lam qep q r hq32 δ hδ hr post Q m₀ m₁ rc cont x₀ s_R s s_fig8 ec winBefore epExp hinv ih'
      · exact closeByState_deliver_step P ℓ Dh encPt encT decT idOf hX hdec hrt hinj hdum hz hS
          hid lam qep q r hq32 δ hδ hr post Q w cont x₀ s_R s s_fig8 ec winBefore epExp hinv ih'
      · exact closeByState_inject_step P ℓ Dh encPt encT decT idOf hX hdec hrt hinj hdum hz hS
          hid lam qep q r hq32 δ hδ hr post Q w cont x₀ s_R s s_fig8 ec winBefore epExp hinv ih'
      · exact closeByState_corr_step P ℓ Dh encPt encT decT idOf hX hdec hrt hinj hdum hz hS
          hid lam qep q r hq32 δ hδ hr post Q cont x₀ s_R s s_fig8 ec winBefore epExp hinv ih'

private theorem evalDist_runSim_init_eq_eager (hS : ∀ st r, (P.spqr.send st r).isSome)
    (A : LibAdv PQ PQC ℓ) (f : Bool → Bool → SimState PQ Pt ℓ × F8GS → Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ (BV256 × BV256) : ProbComp _) >>= fun k =>
        unif256 >>= fun pqrKey =>
          runS none A (initSim (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
            SM.initState smF8 k b) >>= fun z => pure (f b z.1 z.2)] =
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => unif256 >>= fun k_root => unif256 >>= fun x₀ =>
        unif256 >>= fun eA₀ => unif256 >>= fun pqrKey =>
          runE none A (initSim (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
            SM.initState smF8 (k_root, x₀) b) (fun Q => match Q with | .A => eA₀ | .B => 0) >>=
            fun z => pure (f b z.1 z.2.1)] := by
  refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b => ?_
  rw [sample_prod_bind]
  refine evalDist_bind_congr unif256 _ _ fun k_root => evalDist_bind_congr unif256 _ _ fun x₀ => ?_
  refine (evalDist_bind_congr unif256 _ _ fun pqrKey => ?_).trans
    (OracleComp.evalDist_bind_bind_swap unif256 unif256 _)
  rw [evalDist_runSim_eq_withEagerCoins_runSimEager P ℓ Dh encPt encT decT idOf lam qep none hS A _
    (fun a s => pure (f b a s)), evalDist_withEagerCoins_initSim Pt]

end Helpers

section MainRefines
variable (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
include hX hdec

local notation "onImg" => ratchetKeyAdmissible P.codec decT encT

/-- Bounds the boolean distribution distance between `libsignalSessionScheme` (`configR1OnCurve`)
and `lFig8` (`Config.h1` with `simRun`) by the spurious-step, ambiguous-receive, collision, and
epoch-0 bad events. -/
theorem sim_game_boolDist_le (hrt : RoundTrip.RtHyp P ℓ)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hS : SpqrOffCorrectLocal P.spqr) (idOf : Party → IdentityKey)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (lam : Pt) (qep q : ℕ) (hq32 : q < 2 ^ 32)
    (δ : ℝ≥0∞) (hδ : ∀ Q : Pt, 𝒟[unif256] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (A : LibAdv PQ PQC ℓ) (hq : SM.MakesAtMostQueries A q) :
    let onImage := onImg
    (𝒟[SM.gameR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve onImage) A]).boolDist
      (𝒟[SM.game (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1
          (LibsignalSim.simRun P Dh encT decT qep none A)]) ≤
      (LibsignalSim.forgedEpochStartSpuriousStepTerm P.C.F encPt Dh q +
        𝒟[simNoneWinEvent P ℓ Dh encPt encT decT idOf lam qep A] {true}) +
      (LibsignalSim.spuriousStepTerm P.C.F encPt Dh q qep + (qep + 2) * (q + qep + 2) * δ) +
      𝒟[eps0Event P ℓ encPt lam onImage qep A] {true} := by
  intro onImage
  let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let initSt k_root x₀ pqrKey b :=
    (initSim (Pt := Pt) (ℓ := ℓ) (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), SM.initState sm (k_root, x₀) b)
  let ec0 eA₀ : Party → BV256 := fun Q => match Q with | .A => eA₀ | .B => 0
  let winAt := runWinAt (α := Bool) P ℓ Dh encPt encT decT idOf lam qep
  let runS := runSim (α := Bool) P ℓ Dh encPt encT decT idOf lam qep
  let cWinInit : ℕ → ProbComp Bool := fun idx =>
    ($ᵗ Bool : ProbComp Bool) >>= fun b => unif256 >>= fun k_root => unif256 >>= fun x₀ =>
      unif256 >>= fun eA₀ => unif256 >>= fun pqrKey => winAt A (initSt k_root x₀ pqrKey b) (ec0 eA₀) (fun _ => false) idx
  have hclose : CloseByRefines (q + 1)
      (LibsignalSim.spuriousStepTerm P.C.F encPt Dh q qep + (qep + 2) * (q + qep + 2) * δ)
      (SM.gameR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve onImage) A)
      (SM.game sm 3 (qep + 1) SM.Config.h1 (LibsignalSim.simRun P Dh encT decT qep none A))
      cWinInit (eps0Event P ℓ encPt lam onImage qep A) := by
    refine closeByRefines_congr_all
      ((congrArg evalDist (gameR_eq_runRCont _ _ _ _ _)).trans (evalDist_bind_congr ($ᵗ Bool) _ _ fun _ => sample_four_eq _))
      ((congrArg evalDist (game_simRun_none_eq_runSim P ℓ Dh encPt encT decT idOf lam qep A)).trans
        (evalDist_runSim_init_eq_eager P ℓ Dh encPt encT decT idOf lam qep hS.1 A fun b a s => b == a || s.2.win))
      (fun _ _ => rfl)
      ((congrArg evalDist (eps0Event_eq_runRCont _ _ _ _ _ _ _)).trans (evalDist_bind_congr ($ᵗ Bool) _ _ fun _ => sample_four_eq _)) ?_
    refine closeByRefines_bind (q + 1) _ ($ᵗ Bool) fun b => closeByRefines_bind (q + 1) _ unif256 fun k_root =>
      closeByRefines_bind (q + 1) _ unif256 fun x₀ => closeByRefines_mono_d (stepSlack_init_le P encPt Dh q qep δ) ?_
    have hbad_le : 𝒟[unif256] {eA₀ | decide (Dh.dh eA₀ Dh.base = Dh.dh x₀ Dh.base) = true} ≤
        2 * ((q + qep + 2 : ℝ≥0∞) * δ) := by
      rw [show {eA₀ : BV256 | decide (Dh.dh eA₀ Dh.base = Dh.dh x₀ Dh.base) = true} =
        {eA₀ | Dh.dh eA₀ Dh.base = Dh.dh x₀ Dh.base} by ext; simp]
      refine (hδ (Dh.dh x₀ Dh.base)).trans ?_
      rw [← mul_assoc]; refine le_mul_of_one_le_left (by positivity) ?_
      calc (1 : ℝ≥0∞) ≤ 2 * 2 := by norm_num
        _ ≤ 2 * (q + qep + 2 : ℝ≥0∞) := by gcongr; exact le_add_of_nonneg_left (by positivity)
    refine closeByRefines_bind_of_bad (q + 1) unif256 (fun eA₀ => decide (Dh.dh eA₀ Dh.base = Dh.dh x₀ Dh.base)) hbad_le
      fun eA₀ hbad => closeByRefines_bind (q + 1) _ unif256 fun pqrKey =>
        closeByRefines_mono_d (stepSlack_mono P encPt Dh q qep δ (Nat.sub_le qep _))
          (simInv_run_closeByRefines P ℓ Dh encPt encT decT idOf lam qep hX hdec hrt hinj hdum hz hS hid q q hq32 δ hδ
            (fun b' => b == b') (fun _ => by rintro ⟨⟩) (fun _ => rfl) A hq x₀ _ _ _ _ (fun _ => false) _
            (simInv_init P ℓ Dh encPt encT idOf lam qep q hX b k_root x₀ eA₀ pqrKey (of_decide_eq_false hbad)))
  have hsum : (∑ idx ∈ Finset.range (q + 1), 𝒟[cWinInit idx] {true}) ≤
      LibsignalSim.forgedEpochStartSpuriousStepTerm P.C.F encPt Dh q +
        𝒟[simNoneWinEvent P ℓ Dh encPt encT decT idOf lam qep A] {true} := by
    rw [Finset.sum_range_succ']
    have h0 : 𝒟[cWinInit 0] {true} = 𝒟[simNoneWinEvent P ℓ Dh encPt encT decT idOf lam qep A] {true} := by
      rw [simNoneWinEvent_eq_runSim, evalDist_runSim_init_eq_eager P ℓ Dh encPt encT decT idOf lam qep hS.1 A fun _ _ s => s.2.win]; rfl
    have hsucc : (∑ j ∈ Finset.range q, 𝒟[cWinInit (j + 1)] {true}) ≤
        LibsignalSim.forgedEpochStartSpuriousStepTerm P.C.F encPt Dh q := by
      rw [spurBoundPt_eq_mul_spurUnitPt P.C.F encPt Dh q]
      refine (Finset.sum_le_sum fun j _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      refine evalDist_bind_true_le_of_support _ _ _ fun b _ => evalDist_bind_true_le_of_support _ _ _ fun k_root _ =>
        evalDist_bind_true_le_of_support _ _ _ fun x₀ _ => ?_
      rw [OracleComp.evalDist_bind_bind_swap unif256 unif256]
      refine evalDist_bind_true_le_of_support _ _ _ fun pqrKey _ => ?_
      have h1 : 𝒟[unif256 >>= fun eA₀ => winAt A (initSt k_root x₀ pqrKey b) (ec0 eA₀) (fun _ => false) (j + 1)] =
          𝒟[runS (some j) A (initSt k_root x₀ pqrKey b) >>= fun r => pure (r.2.1.stopped && r.2.2.win)] := by
        rw [evalDist_runSim_eq_withEagerCoins_runSimEager P ℓ Dh encPt encT decT idOf lam qep (some j) hS.1 A _
          (fun _ s => pure (s.1.stopped && s.2.win)), evalDist_withEagerCoins_initSim Pt]; rfl
      rw [h1]; exact runSim_some_stopped_and_win_prob_le P ℓ Dh encPt encT decT idOf lam qep j A _ rfl
    rw [h0]; gcongr
  exact (boolDist_le_of_closeByRefines hclose).trans (by gcongr)

section FinalBounds
variable (hrt : SignalRoundTripShort P.codec) (hL : LengthsOk P ℓ) (hfit : SignalEncodeFits32 P.codec)
  (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
  (hS : SpqrOffCorrectLocal P.spqr) (idOf : Party → IdentityKey)
  (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (lam : Pt) (qep q : ℕ) (hq32 : q < 2 ^ 32)
  (δ : ℝ≥0∞) (hδ : ∀ Q : Pt, 𝒟[unif256] {x | Dh.dh x Dh.base = Q} ≤ δ)
  (A : LibAdv PQ PQC ℓ) (hq : SM.MakesAtMostQueries A q)
include hX hdec hrt hL hfit hinj hdum hz hS hid hq32 hδ hq

local notation "smF8" => lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
local notation "simR" => LibsignalSim.simRun P Dh encT decT qep none A

private theorem libsignal_refines_core (authB : ℝ≥0∞)
    (hauth : 𝒟[simNoneWinEvent P ℓ Dh encPt encT decT idOf lam qep A] {true} ≤ authB) :
    SM.hybridAdvantageR (libsignalSessionScheme P ℓ encPt lam) (2 + 1) qep (configR1OnCurve onImg) A ≤
        SM.hybridAdvantage smF8 (2 + 1) (qep + 1) SM.Config.h1 simR
      + 2 * authB
      + 2 * LibsignalSim.forgedEpochStartSpuriousStepTerm P.C.F encPt Dh q
      + 2 * LibsignalSim.spuriousStepTerm P.C.F encPt Dh q qep
      + 2 * LibsignalSim.epoch0Term P ℓ encPt lam onImg qep q A
      + 2 * ((qep + 2) * (q + qep + 2) * δ) := by
  have hrt' : RoundTrip.RtHyp P ℓ := ⟨hrt, hL, hfit⟩
  set cR := 𝒟[SM.gameR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve onImg) A]
  set cS := 𝒟[SM.game smF8 3 (qep + 1) SM.Config.h1 simR]
  have hdist := sim_game_boolDist_le P ℓ Dh encPt encT decT hX hdec hrt' hinj hdum hz hS idOf hid lam qep q hq32 δ hδ A hq
  have heps0 := eps0Event_le_eps0 P ℓ Dh encPt encT decT hX hdec hinj hdum hrt' lam qep q A hq
  unfold SM.hybridAdvantageR
  refine (boolBias_le_add_two_mul_boolDist cR cS).trans ?_
  refine (by gcongr : cS.boolBias + 2 * cR.boolDist cS ≤ cS.boolBias + 2 * ((_ + _) + (_ + _) + _)).trans ?_
  refine (by gcongr : _ ≤ cS.boolBias + 2 * ((_ + authB) + (_ + _) + LibsignalSim.epoch0Term P ℓ encPt lam onImg qep q A)).trans_eq ?_
  change _ = cS.boolBias + _ + _ + _ + _ + _; ring

/-- Reduces the R1 hybrid advantage of `libsignalSessionScheme` to the Fig. 8 H1 hybrid advantage,
the Fig. 8 authenticity advantages, and the spurious-step, epoch-0, and collision bounds. -/
theorem libsignal_refines_proof :
    SM.hybridAdvantageR (libsignalSessionScheme P ℓ encPt lam) (2 + 1) qep (configR1OnCurve onImg) A ≤
        SM.hybridAdvantage smF8 (2 + 1) (qep + 1) SM.Config.h1 simR
      + 2 * ∑ t ∈ Finset.range ((qep + 1) + 2), ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) t,
          SM.authAdvantage smF8 (2 + 1) (qep + 1) tL t (Thm1.challSim (2 + 1) (qep + 1) simR)
      + 2 * LibsignalSim.forgedEpochStartSpuriousStepTerm P.C.F encPt Dh q
      + 2 * LibsignalSim.spuriousStepTerm P.C.F encPt Dh q qep
      + 2 * LibsignalSim.epoch0Term P ℓ encPt lam onImg qep q A
      + 2 * ((qep + 2) * (q + qep + 2) * δ) :=
  libsignal_refines_core P ℓ Dh encPt encT decT hX hdec hrt hL hfit hinj hdum hz hS idOf hid lam qep q hq32 δ hδ A hq _
    (run_win_prob_le_auth smF8 (2 + 1) (qep + 1) (by omega) simR)

/-- Stage-2 `canon`-bucket counterpart of `libsignal_refines_proof` routing `simNoneWinEvent`
through `BucketAuthBridge.run_win_prob_le_bucketAuth`. -/
theorem libsignal_refines_proof_bucket :
    SM.hybridAdvantageR (libsignalSessionScheme P ℓ encPt lam) (2 + 1) qep (configR1OnCurve onImg) A ≤
        SM.hybridAdvantage smF8 (2 + 1) (qep + 1) SM.Config.h1 simR
      + 2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
          CryptoGames.SM.BucketAuthBridge.bucketAuthAdvantage smF8 (2 + 1) (qep + 1) tL
            (Thm1.challSim (2 + 1) (qep + 1) simR)
      + 2 * LibsignalSim.forgedEpochStartSpuriousStepTerm P.C.F encPt Dh q
      + 2 * LibsignalSim.spuriousStepTerm P.C.F encPt Dh q qep
      + 2 * LibsignalSim.epoch0Term P ℓ encPt lam onImg qep q A
      + 2 * ((qep + 2) * (q + qep + 2) * δ) :=
  libsignal_refines_core P ℓ Dh encPt encT decT hX hdec hrt hL hfit hinj hdum hz hS idOf hid lam qep q hq32 δ hδ A hq _
    (CryptoGames.SM.BucketAuthBridge.run_win_prob_le_bucketAuth smF8 (2 + 1) (qep + 1) (by omega) simR)

end FinalBounds
end MainRefines

end CryptoGames.LibsignalSM.Proofs.Refinement
