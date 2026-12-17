/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliver
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Deliver.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.EvictedMismatch.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Honest
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Amb
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.HelpersC
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.KnownSeedEval
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Sync
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Honest
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Inject

/-!
# Refinement without salt binding: the deliver step

Proves `closeByStateCK_deliver_step`, closing one `deliver` step of the C coupling across
not-in-transit, SPQR error/panic, known-chain, new-epoch, and evicted-epoch cases, including
salt-steered honest wires under case 3 and evicted salt mismatches (`DEV-LS36`).
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

local notation "BV256" => BitVec 256
local notation "Bytes" => List (BitVec 8)
local notation:max "fUpd" => Function.update

section DeliverInternals

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC]
variable {P : Params PQ PQC} {Inv : ℕ → PQ → Prop} {ℓ : ℕ} {Dh : DHFun BV256 Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {qep q r : ℕ} {δ : ℝ≥0∞} {x₀ : BV256}
  {Q : Party} {w : Bytes} {E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ)))}
  {s_R : SM.GameState (GhostState PQ) (Plain ℓ) Bytes}
  {sC : LibsignalToModularSchemeSimState PQ Pt ℓ}
  {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
  {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}

local notation "GGS" => SM.GameState (GhostState PQ) (Plain ℓ) Bytes
local notation "F8GS" => SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
local notation "SStC" => LibsignalToModularSchemeSimState PQ Pt ℓ
local notation "lF8" => lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
local notation "lFS25" => lFS P.C P.codec ℓ encT idOf 25000
local notation "sms" => libsignalSessionScheme P ℓ encPt lam
local notation "adm" => ratchetKeyAdmissible P.codec decT encT
local notation "SInvX" => SimInvCX P Inv ℓ Dh encPt encT idOf lam qep
local notation "CBK" => CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep
set_option quotPrecheck false in
local notation "DelIH" => ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
  SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore' epExp' →
  CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore'
local macro "p9" f:ident : term => `($f P ℓ Dh encPt encT decT idOf lam qep)
local macro "del_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.not_false, Bool.false_or, Option.isNone_some, $xs,*])

private theorem deliver_deliverPure_of_receive_none {Key : Type}
    (sm : SMScheme Key (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) BV256 (Fig8C Pt))
    (c : Fig8C Pt) (s : F8GS) (hrcv : sm.receive (s.st Q) c = none) :
    ∃ a, (a = none ∨ a = some .rejected) ∧ deliverPure sm SM.Config.h1 Q c s = (a, s) := by
  unfold deliverPure
  by_cases hw : s.win = true
  · exact ⟨none, Or.inl rfl, by simp [hw]⟩
  simp only [hw, Bool.false_eq_true, ↓reduceIte]
  cases s.inTransit Q.other c with
  | none => exact ⟨none, Or.inl rfl, rfl⟩
  | some _ => exact ⟨some .rejected, Or.inr rfl, by simp [hrcv, SM.Config.h1]⟩

private theorem del_inTransit_sync (hinj : Function.Injective encT)
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) Bytes} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    {c : Fig8C Pt}
    (hhonC : (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c) :
    (∃ r_R, s_R.inTransit Q.other w = some r_R ∧ r_R.pos = r_mir.pos) ∧
    (∃ r_fig8, s_fig8.inTransit Q.other c = some r_fig8 ∧ r_fig8.pos = r_mir.pos ∧
      ∀ {Key : Type} (sm : SMScheme Key (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) BV256 (Fig8C Pt))
        (K₀ qep₀ : ℕ) (cfg : SM.Config (LibsignalMsgPublicPart × Plain ℓ)),
        fwdPure sm K₀ qep₀ cfg sC.base Q c s_fig8 = deliverPure sm cfg Q c s_fig8) := by
  have hsim := hinv.hsim
  set M := max (maxActiveEp sC.base.mir .A) (maxActiveEp sC.base.mir .B)
  rcases deliver_inTransit_syncC P (InvB Inv q r) Dh encT hinj epExp M hsim.hmeta hinv.huniq
    (fun wc hwc => ⟨(hsim.hhon wc hwc).1, (hsim.hhon wc hwc).2.1⟩)
    (fun rec_f hrec_f => ⟨(hsim.htrans_hon rec_f hrec_f).1, (hsim.htrans_hon rec_f hrec_f).2.1⟩)
    hsim.hcoll Q w htr_mir with
    ⟨hR, c₀, r_fig8, _, _, hr_fig8, hpos_fig8, hhonC₀, hfwd_eq⟩
  have hc₀_eq : c₀ = c := Option.some.inj (hhonC₀.symm.trans hhonC); subst c₀
  exact ⟨hR, r_fig8, hr_fig8, hpos_fig8, fun sm K₀ qep₀ cfg => hfwd_eq sm K₀ qep₀ cfg⟩

private theorem deliver_saltMismatch_safe_fwd (Q : Party)
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (c c' : Fig8C Pt) (hc_mem : (w, c) ∈ sC.base.honest)
    (h1 : c'.1.1 = c.1.1) (h2 : c'.2.1 = c.2.1)
    (hsalt : c.2.2.2 ≠ c'.2.2.2) (hsafe : sC.base.mir.safeInj 3 = true) :
    (∀ s₁ : SimState PQ Pt ℓ, s₁.honest = sC.base.honest →
      fwdPure lF8 3 (qep + 1) SM.Config.h1 s₁ Q c' s_fig8 =
        injectPure lF8 3 (qep + 1) SM.Config.h1 Q c' s_fig8) ∧
    (s_fig8.win || (s_fig8.inTransit Q.other c').isSome || !s_fig8.safeInj 3) = false :=
  deliver_fwdPure_eq_injectPure_and_guard idOf lam hinv.hsim Q c' hsafe
    fun wc hwc hwc_eq => by
      have hwc_c := hinv.huniq wc hwc (w, c) hc_mem (by rw [hwc_eq, h1]) (by rw [hwc_eq, h2])
      exact hsalt (congrArg (fun x : Fig8C Pt => x.2.2.2) ((congrArg Prod.snd hwc_c).symm.trans hwc_eq))

private theorem closeByStateCK_deliver_reject_of_step
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) Bytes} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (hstep : ∀ k, (p9 stepSimCEager) k (.inl (.inl (.inr (Q, w)))) (sC, s_fig8, false) ec =
      pure (some .rejected, ((sC, s_fig8, false), ec)))
    (ih : DelIH) :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  have hR_map := hmeta.inTransit_R_map Q.other w
  rw [htr_mir, Option.map_some] at hR_map
  rcases Option.map_eq_some_iff.mp hR_map with ⟨r_R, hr_R, _⟩
  have hstepR : stepR sms 3 qep (configR1OnCurve adm) (.inl (.inl (.inr (Q, w)))) s_R =
      (($ᵗ BV256 : ProbComp BV256) >>= fun _ => pure (some .rejected, s_R)) := by
    rw [stepR_deliver_R1Inj_some P ℓ encPt decT encT lam qep Q w s_R r_R hmeta.hwin_R hr_R]
    congr 1; funext rc; rw [hrcv rc]
  exact (p9 closeByStateCK_inr_const_rc_same_amb) q δ (.inl (.inl (.inr (Q, w)))) E
    s_R s_R sC sC s_fig8 s_fig8 false false ec ec winBefore (some .rejected)
    (stepR_deliver_D0_eq_R1Inj P ℓ encPt decT encT lam qep Q w s_R) hstepR (hstep none)
    (fun idx _ => hstep (some idx)) rfl le_rfl
    (ih (some .rejected) s_R sC s_fig8 false ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))

private theorem closeByStateCK_deliver_reject_same
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) Bytes} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (huse : ∀ k, simRecvUsesCoin P encT decT k Q w true (sC.base, s_fig8) = false)
    (hres : ∀ k, (p9 simRecvStep) k Q w true 0 (sC.base, s_fig8) = (some .rejected, (sC.base, s_fig8)))
    (hresC : (p9 simRecvStepC) Q w true (sC, s_fig8, false) = (some .rejected, (sC, s_fig8, false)))
    (ih : DelIH) :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore :=
  closeByStateCK_deliver_reject_of_step hinv htr_mir hrcv
    (fun k => stepSimCEager_deliver_of_not_stops_same_epoch hinv.hsim.hec (huse k)
      (simRecvStops_eq_false_of (by dsimp only [JointC.sim]; rw [hres k]; exact hinv.hsim.hmeta.hstop))
      hresC rfl ((p9 evictStopsC_of_res_amb) true k Q w true _ _ hresC rfl))
    ih

private theorem stepSimCEager_deliver_eq_eager {k : Option ℕ} {x : JointC PQ Pt ℓ}
    (hstop : ((p9 simRecvStepEager) k Q w true x.sim ec).2.1.stopped = true)
    (hnpW : recvPanicsW P Q w x.1.base = false) :
    (p9 stepSimCEager) k (.inl (.inl (.inr (Q, w)))) x ec =
      (let res := (p9 simRecvStepEager) k Q w true x.sim ec
       let used : Party → Bool :=
         if simRecvUsesCoin P encT decT k Q w true x.sim then (· == Q) else (fun _ => false)
       updateAllEagerCoins x.1.base.mir res.2.1.mir used ec >>= fun ec' =>
         pure (res.1, (x.withSim res.2, ec'))) := by
  change (p9 stepSimCEagerDeliver) k Q w x ec = _
  unfold stepSimCEagerDeliver simRecvStepEager
  unfold simRecvStepEager at hstop
  simp only [hnpW, Bool.not_false, Bool.and_true]
  by_cases huse : simRecvUsesCoin P encT decT k Q w true x.sim = true
  · simp [huse]
  simp only [Bool.not_eq_true] at huse
  simp only [huse, Bool.false_eq_true, ↓reduceIte] at hstop ⊢
  rw [(p9 evictStopsC_of_simRecvStep_stopped) k k Q w true 0 x hstop]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hstepC : (p9 stepSimC) k (.inl (.inl (.inr (Q, w)))) x =
      pure (((p9 simRecvStep) k Q w true 0 x.sim).1,
        x.withSim ((p9 simRecvStep) k Q w true 0 x.sim).2) := by
    by_cases hs0 : x.1.base.stopped = true
    · rw [(p9 stepSimC_of_stopped) k _ x hs0]
      have hsr : (p9 simRecvStep) k Q w true 0 x.sim = (none, x.sim) := by
        unfold simRecvStep JointC.sim; simp [hs0]
      rw [hsr]; rcases x with ⟨sC, s_fig8, fl⟩; rfl
    simp only [Bool.not_eq_true] at hs0
    have hstops : (p9 simRecvStops) k Q w true x.sim = true := by
      rw [(p9 simRecvStops_eq_of_not_recvPanicsW) k Q w true x.sim hnpW hs0, hstop]
    simp only [stepSimC, hstops, ↓reduceIte]; rw [stepSim_deliver_eq]; simp [huse]
  rw [hstepC, pure_bind]; rfl

private theorem evalDist_stepSimCEager_deliver_stoppedK (j : ℕ) {x : JointC PQ Pt ℓ}
    (hstop : ((p9 simRecvStepEager) (some j) Q w true x.sim ec).2.1.stopped = true)
    (hnpW : recvPanicsW P Q w x.1.base = false) :
    𝒟[(p9 stepSimCEager) (some j) (.inl (.inl (.inr (Q, w)))) x ec >>=
        fun r => E.contWinS j r.1 r.2.1 r.2.2] =
      𝒟[(pure ((p9 simRecvStepEager) (some j) Q w true x.sim ec).2.2.win : ProbComp Bool)] := by
  set res := (p9 simRecvStepEager) (some j) Q w true x.sim ec
  rw [stepSimCEager_deliver_eq_eager hstop hnpW]; simp only [bind_assoc, pure_bind]
  exact evalDist_bind_const_of_support _ _ (pure res.2.2.win) fun ec' hec' =>
    E.h_stopped_win j res.1 (x.withSim res.2) ec' hstop
      (validEagerCoins_of_mem_support_updateAllEagerCoins x.1.base.mir res.2.1.mir _ ec ec' hec')

private theorem closeByStateCK_deliver_amb_win (hamb_lt : sC.base.amb < q)
    (hstop0 : ((p9 simRecvStepEager) (some sC.base.amb) Q w true (sC.base, s_fig8) ec).2.1.stopped = true)
    (hnpW : recvPanicsW P Q w sC.base = false)
    (hw0 : ((p9 simRecvStepEager) (some sC.base.amb) Q w true (sC.base, s_fig8) ec).2.2.win = true) :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore :=
  (p9 closeByStateCK_inr_amb_stopEq_win) q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec
    winBefore hamb_lt (by
      have h := evalDist_stepSimCEager_deliver_stoppedK (E := E) sC.base.amb
        (x := (sC, s_fig8, false)) hstop0 hnpW
      dsimp only [JointC.sim] at h; rwa [hw0] at h)

private theorem closeByStateCK_deliver_amb_reject (hr : 0 < r)
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) Bytes} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (hstop0 : ((p9 simRecvStepEager) (some sC.base.amb) Q w true (sC.base, s_fig8) ec).2.1.stopped = true)
    (hnpW : recvPanicsW P Q w sC.base = false)
    (hnone : (p9 stepSimCEager) none (.inl (.inl (.inr (Q, w)))) (sC, s_fig8, false) ec =
      pure (some .rejected,
        (({ sC with base := { sC.base with amb := sC.base.amb + 1 } }, s_fig8, false), ec)))
    (ih : ∀ s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SInvX q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore' epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E (some .rejected) s_R' sC' s_fig8' fl' ec' winBefore') :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
  cases hw0 : ((p9 simRecvStepEager) (some sC.base.amb) Q w true (sC.base, s_fig8) ec).2.2.win with
  | true => exact closeByStateCK_deliver_amb_win (by have := hinv.hsim.hamb; omega) hstop0 hnpW hw0
  | false =>
    have hmeta := hinv.hsim.hmeta
    have hR_map := hmeta.inTransit_R_map Q.other w
    rw [htr_mir, Option.map_some] at hR_map
    rcases Option.map_eq_some_iff.mp hR_map with ⟨r_R, hr_R, _⟩
    have hstepR : stepR sms 3 qep (configR1OnCurve adm) (.inl (.inl (.inr (Q, w)))) s_R =
        (($ᵗ BV256 : ProbComp BV256) >>= fun _ => pure (some .rejected, s_R)) := by
      rw [stepR_deliver_R1Inj_some P ℓ encPt decT encT lam qep Q w s_R r_R hmeta.hwin_R hr_R]
      congr 1; funext rc; rw [hrcv rc]
    have hw0_dist : 𝒟[(p9 stepSimCEager) (some sC.base.amb) (.inl (.inl (.inr (Q, w))))
          (sC, s_fig8, false) ec >>= fun r => E.contWinS sC.base.amb r.1 r.2.1 r.2.2] =
        𝒟[(pure false : ProbComp Bool)] := by
      have h := evalDist_stepSimCEager_deliver_stoppedK (E := E) sC.base.amb
        (x := (sC, s_fig8, false)) hstop0 hnpW
      dsimp only [JointC.sim] at h; rwa [hw0] at h
    exact (p9 closeByStateCK_inr_amb_stopEq_false) q δ (.inl (.inl (.inr (Q, w)))) E s_R sC
      { sC with base := { sC.base with amb := sC.base.amb + 1 } } s_fig8 s_fig8 false false
      ec ec winBefore (some .rejected) ($ᵗ BV256) (fun _ => s_R)
      (stepR_deliver_D0_eq_R1Inj P ℓ encPt decT encT lam qep Q w s_R) hstepR hnone hw0_dist
      rfl le_rfl fun _ =>
        ih s_R { sC with base := { sC.base with amb := sC.base.amb + 1 } } s_fig8 false ec _ epExp
          (simInvCX_inject_amb_reject P Inv ℓ Dh encPt encT idOf lam qep q r hr x₀ s_R sC s_fig8
            ec winBefore epExp hinv rfl)

private theorem closeByStateCK_inr_deliver_amb_badCoin {d₁ : ℝ≥0∞} {r_win' : ℕ}
    (hamb_lt : sC.base.amb < q) (hwinBefore : ∀ j < sC.base.amb, winBefore j = false)
    (bad : BV256 → Bool) (hbad : 𝒟[($ᵗ BV256 : ProbComp BV256)] {x | bad x = true} ≤ d₁)
    (hslack : d₁ + stepSlack P encPt Dh q qep δ r_win' ≤
      stepSlack P encPt Dh q qep δ (remWin qep sC.base.mir))
    (fR : BV256 → Option (RecvResult (Plain ℓ)) × GGS)
    (fS : BV256 → Option (RecvResult (Plain ℓ)) × (JointC PQ Pt ℓ × (Party → BV256)))
    (hans : ∀ x, (fR x).1 = (fS x).1)
    (hD0 : stepR sms 3 qep (configEpoch0Distinguisher adm) (.inl (.inl (.inr (Q, w)))) s_R =
      stepR sms 3 qep (configR1OnCurve adm) (.inl (.inl (.inr (Q, w)))) s_R)
    (hstepR : stepR sms 3 qep (configR1OnCurve adm) (.inl (.inl (.inr (Q, w)))) s_R =
      ($ᵗ BV256 : ProbComp BV256) >>= fun x => pure (fR x))
    (hstop0 : ((p9 simRecvStepEager) (some sC.base.amb) Q w true (sC.base, s_fig8) ec).2.1.stopped = true)
    (hnpW : recvPanicsW P Q w sC.base = false)
    (hstepSim : (p9 stepSimCEager) none (.inl (.inl (.inr (Q, w)))) (sC, s_fig8, false) ec =
      ($ᵗ BV256 : ProbComp BV256) >>= fun x => pure (fS x))
    (hamb : ∀ x, (fS x).2.1.1.base.amb = sC.base.amb + 1)
    (hrem : ∀ x, bad x = false → remWin qep (fS x).2.1.1.base.mir ≤ r_win')
    (hcont : ∀ winBefore', (∀ j < sC.base.amb + 1, winBefore' j = false) →
      ∀ x, bad x = false → CloseByPostK P ℓ Dh encPt qep q δ E (fS x).1 (fR x).2 (fS x).2.1.1
        (fS x).2.1.2.1 (fS x).2.1.2.2 (fS x).2.2 winBefore') :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
  cases hw0 : ((p9 simRecvStepEager) (some sC.base.amb) Q w true (sC.base, s_fig8) ec).2.2.win with
  | true => exact closeByStateCK_deliver_amb_win hamb_lt hstop0 hnpW hw0
  | false =>
    intro hpost
    let winBefore' : ℕ → Bool := fun j => if j = sC.base.amb then false else winBefore j
    have hwb' : ∀ j < sC.base.amb + 1, winBefore' j = false := fun j hj => by
      dsimp only [winBefore']; by_cases heq : j = sC.base.amb
      · simp [heq]
      · simp [heq, hwinBefore j (by omega)]
    have hw0_dist : 𝒟[(p9 stepSimCEager) (some sC.base.amb) (.inl (.inl (.inr (Q, w))))
          (sC, s_fig8, false) ec >>= fun r => E.contWinS sC.base.amb r.1 r.2.1 r.2.2] =
        𝒟[(pure false : ProbComp Bool)] := by
      have h := evalDist_stepSimCEager_deliver_stoppedK (E := E) sC.base.amb
        (x := (sC, s_fig8, false)) hstop0 hnpW
      dsimp only [JointC.sim] at h; rwa [hw0] at h
    refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
      (closeByRefinesH_mono_d hslack
        (closeByRefinesH_bind_of_bad_support (q + 1) ($ᵗ BV256) bad hbad fun x hx hbx =>
          closeByRefinesH_mono_d (stepSlack_mono P encPt Dh q qep δ (hrem x hbx))
            (hcont winBefore' hwb' x hbx (hpost (fS x) (by
              rw [hstepSim, MonadAttach.mem_support_bind]; exact ⟨x, hx, by simp⟩)))))
    · simp only [hstepR, bind_assoc, pure_bind, hans]
    · simp only [hstepSim, bind_assoc, pure_bind]
    · intro idx _
      exact (p9 evalDist_contWin_inr_amb_stopEq_bind) (.inl (.inl (.inr (Q, w)))) E
        (sC, s_fig8, false) ec ($ᵗ BV256) fS hamb hstepSim false hw0_dist winBefore idx
    · simp only [hD0, hstepR, bind_assoc, pure_bind, hans]
    · simp only [hstepSim, bind_assoc, pure_bind]

private theorem closeByStateCK_deliver_saltMismatch_unsafe
    (hDh : Dh.Commutes) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) Bytes} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (c c' : Fig8C Pt) (hc_mem : (w, c) ∈ sC.base.honest) (hc_sender : Party.senderOf c.1.1 = Q.other)
    (h1 : c'.1 = c.1) (h2 : c'.2.1 = c.2.1) (h3 : c'.2.2.1 = c.2.2.1)
    (hc_ne : decide (c ≠ c') = true) (hsafe : sC.base.mir.safeInj 3 = false)
    {ci? : Option ℕ} {T : PublicKey} {pq' : PQ} {s₁ : SimState PQ Pt ℓ}
    (hs₁_mir : s₁.mir = sC.base.mir)
    (hstepC_mis : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
      fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true ci? T pq' (some c) c'
        ({ sC with base := s₁ }, s_fig8, false))
    (huse : simRecvUsesCoin P encT decT none Q w true (sC.base, s_fig8) = false)
    (hstops : (p9 simRecvStops) none Q w true (sC.base, s_fig8) = false)
    (hclose_rej : (lF8).receive (s_fig8.st Q) c' = none →
      (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
        (some .rejected, ({ sC with base := s₁ }, s_fig8, false)) →
      CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore)
    (hclose_acc : ∀ st' t' i' pub m pm,
      predictReceiveWithSnapshots (fig := lF8) (fs := lFS25) P sC Q w c c' =
        some (some (t', i', pub, m)) →
      (lF8).receive (s_fig8.st Q) c' = some (st', t', i', pub, m) →
      (lF8).receive (s_fig8.st Q) c = some (st', t', i', pm) →
      CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore) :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
  have hsim := hinv.hsim; have hmeta := hsim.hmeta
  cases heval : predictReceiveWithSnapshots (fig := lF8) (fs := lFS25) P sC Q w c c' with
  | none =>
    have heval₁ : predictReceiveWithSnapshots (fig := lF8) (fs := lFS25) P
        { sC with base := s₁ } Q w c c' = none := heval
    have hstepC_p : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
        (some .rejected, ({ sC with base := s₁ }, s_fig8, ((lF8).receive (s_fig8.st Q) c').isSome)) := by
      rw [hstepC_mis]; unfold fwdCPure
      simp only [hc_ne, hs₁_mir, hsafe, Bool.not_false, Bool.and_self, ↓reduceIte, heval₁, Bool.false_or]
    cases hfig : (lF8).receive (s_fig8.st Q) c' with
    | some _ =>
      refine (p9 closeByStateCK_inr_of_fl_step) q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8
        false ec winBefore fun z hz => ?_
      have hstep := stepSimCEager_deliver_of_not_stops_same_epoch hsim.hec huse hstops
        hstepC_p (by dsimp only; rw [hs₁_mir])
      rw [hstep, hfig, Option.isSome_some, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    | none =>
      rw [hfig, Option.isSome_none] at hstepC_p
      exact hclose_rej hfig hstepC_p
  | some ev =>
    have hspec := KeptInv.evalCK_spec P Inv Dh encPt encT idOf lam qep q r hX hDh hid x₀
      s_R sC s_fig8 ec winBefore epExp hinv hmeta.hwin_fig8 Q w c c' hc_mem hc_sender
      (by rw [htr_mir]; rfl) h1 h2 h3
    have heval₁ : predictReceiveWithSnapshots (fig := lF8) (fs := lFS25) P
        { sC with base := s₁ } Q w c c' = some ev := heval
    have hresync_rej : (lF8).receive (s_fig8.st Q) c' = none →
        (∀ x, ev = some x → (lF8).receive (s_fig8.st Q) c = none) →
        CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
      intro hfig' hfig; refine hclose_rej hfig' ?_
      rw [hstepC_mis]; unfold fwdCPure
      simp only [hc_ne, hs₁_mir, hsafe, Bool.not_false, Bool.and_self, ↓reduceIte, heval₁]
      rcases ev with _ | x
      · rfl
      · rcases deliver_deliverPure_of_receive_none lF8 c s_fig8 (hfig x rfl) with ⟨a, ha, hz⟩
        rw [hz]; rcases ha with rfl | rfl <;> rfl
    rcases ev with _ | x
    · exact hresync_rej (hspec.1 heval) (fun _ hx => by cases hx)
    · rcases hspec.2 x heval with ⟨st', hfig', pm, hfig⟩ | ⟨hfig', hfig⟩
      · rcases x with ⟨t', i', pub, m⟩
        exact hclose_acc st' t' i' pub m pm heval hfig' hfig
      · exact hresync_rej hfig' (fun _ _ => hfig)

private theorem simInvC_deliver_newChain {Inv' : PQ → Prop} {s : SimState PQ Pt ℓ}
    {winBefore' : ℕ → Bool}
    (hinv : SimInvC P Inv' ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hinw_Q : inReceiveOnlyEpoch s.mir Q = false) (hQ_recv : Q.sendsIn (s.mir.epoch Q + 1) = false)
    (hinw_other : inReceiveOnlyEpoch s.mir Q.other = false)
    (hep_other : s.mir.epoch Q.other = s.mir.epoch Q + 1)
    (i : ℕ) (pq' : PQ) (rc : BV256) (amb' : ℕ)
    (hamb'_le : amb' + (r - 1) ≤ q) (hamb'_strict : amb' + (r - 1) < q)
    (hwb' : ∀ j < amb', winBefore' j = false) (pos : SM.Pos) (hpos_ep : pos.epoch = s.mir.epoch Q + 1)
    (v' : RatchetReceiverState BV256 BV256)
    (hsync' : ChainSync (GhostChain.accept ⟨some (encT (Dh.dh (epExp (s.mir.epoch Q + 1)) Dh.base)),
      s.mir.epoch Q + 1, 0, []⟩ i) v')
    (hT_ne0 : Dh.dh (epExp (s.mir.epoch Q + 1)) Dh.base ≠ 0)
    (hspur_false : ∀ wc ∈ s.honest, spurBadSingle P encPt Dh Q
      ((rootPRNG P.C.F encPt).up (s_fig8.st Q).root
        (Dh.dh (epExp (s.mir.epoch Q)) (Dh.dh (epExp (s.mir.epoch Q + 1)) Dh.base))).1
      (Dh.dh (epExp (s.mir.epoch Q + 1)) Dh.base) wc.1 wc.2.2.2.2 (epExp wc.2.1.1) rc = false)
    (hcoll_false : ∀ e ≤ s.mir.epoch Q + 1, Dh.dh rc Dh.base ≠ Dh.dh (epExp e) Dh.base)
    (hpq' : Inv' pq') :
    let t := s.mir.epoch Q + 1
    let T := Dh.dh (epExp t) Dh.base
    let p₁ := (rootPRNG P.C.F encPt).up (s_fig8.st Q).root (Dh.dh (epExp (s.mir.epoch Q)) T)
    let p₂ := (rootPRNG P.C.F encPt).up p₁.1 (Dh.dh rc T)
    let g_init : GhostChain := ⟨some (encT T), t, 0, []⟩
    let st' : Fig8St Pt :=
      { s_fig8.st Q with
        root := p₁.1, vR := fUpd (s_fig8.st Q).vR t (some v'), γ := .pub T, tcur := t }
    let s' : SimState PQ Pt ℓ :=
      { s with
        mir := s.mir.accept Q () pos, pq := fUpd s.pq Q pq', unackA := s.unackA && Q != Party.A,
        chains := fUpd s.chains Q (pushChain (s.chains Q) (g_init.accept i)), amb := amb' }
    let s_R' := s_R.accept Q
      (withEager (toGhost P (resolveSim (encT (Dh.dh x₀ Dh.base)) s') Q st') p₂.1
        (some ⟨KeyPair.generate P.C rc, ⟨p₂.2, 0⟩⟩) (BitVec.ofNat 32 (s.mir.idx Q - 1))) pos
    let ec' := fUpd ec Q rc
    let epExp' := fUpd epExp (s.mir.epoch Q + 2) rc
    SimInvC P Inv' ℓ Dh encPt encT qep q (r - 1) x₀ s_R' s' (s_fig8.accept Q st' pos)
      ec' winBefore' epExp' := by
  intro t T p₁ p₂ g_init st' s' s_R' ec' epExp'
  let spkKey := encT (Dh.dh x₀ Dh.base); let s_fig8' := s_fig8.accept Q st' pos
  have hne_other : Q.other ≠ Q := by cases Q <;> decide
  have hother : ∀ R, R ≠ Q → R = Q.other := fun R h => by cases Q <;> cases R <;> simp_all [Party.other]
  have hep'_Q : s'.mir.epoch Q = s.mir.epoch Q + 1 := by
    dsimp only [s', SM.GameState.accept, SM.GameState.delete]
    simp [Function.update_self, hpos_ep, Nat.max_eq_right (Nat.le_succ _)]
  have hep'_other : s'.mir.epoch Q.other = s.mir.epoch Q.other := by
    dsimp only [s', SM.GameState.accept, SM.GameState.delete]; simp [Function.update_of_ne hne_other]
  have hidx_eq : s'.mir.idx = s.mir.idx := rfl
  have hinw'_Q : inReceiveOnlyEpoch s'.mir Q = true := by unfold inReceiveOnlyEpoch; rw [hep'_Q, hQ_recv]; rfl
  have hinw'_other : inReceiveOnlyEpoch s'.mir Q.other = false := by
    unfold inReceiveOnlyEpoch at hinw_other ⊢; rw [hep'_other]; exact hinw_other
  have hM_eq : max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B) = s.mir.epoch Q + 1 := by
    cases Q <;> {
      dsimp only [Party.other] at hep_other hinw_other
      simp only [maxActiveEp, hinw_Q, hinw_other, hep_other, Bool.false_eq_true, ↓reduceIte]; omega }
  have hM'_eq : max (maxActiveEp s'.mir .A) (maxActiveEp s'.mir .B) = s.mir.epoch Q + 2 := by
    cases Q <;> {
      dsimp only [Party.other] at hep_other hep'_other hinw'_other
      simp only [maxActiveEp, hinw'_Q, hinw'_other, hep'_Q, hep'_other, hep_other,
        Bool.false_eq_true, ↓reduceIte]; omega }
  have hepExp'_le : ∀ e ≤ s.mir.epoch Q + 1, epExp' e = epExp e := fun e he =>
    Function.update_of_ne (show e ≠ s.mir.epoch Q + 2 by omega) rc epExp
  have hepExp'_top : epExp' (s.mir.epoch Q + 2) = rc := Function.update_self (s.mir.epoch Q + 2) rc epExp
  refine
    { hmeta := by
        dsimp only [s_R', s']; rw [hinv.hmeta.hstop]
        exact hinv.hmeta.accept_preserves Q _ st' pos (fUpd s.pq Q pq') s.pn
          (s.unackA && Q != Party.A) s.honest
          (fUpd s.chains Q (pushChain (s.chains Q) (g_init.accept i))) amb'
      hcomp := comp_healedBy_false_accept s.mir 3 Q () pos hinv.hcomp
      hec := fun R hR => by
        by_cases hRQ : R = Q
        · subst hRQ; rw [hinw'_Q] at hR; cases hR
        · rw [hother R hRQ]; dsimp only [ec']
          rw [Function.update_of_ne hne_other]; exact hinv.hec Q.other hinw_other
      hwinBefore := hwb'
      hamb := hamb'_le
      hamb_strict := fun _ => hamb'_strict
      hidx_le := fun R => by have := hinv.hidx_le R; rw [hidx_eq]; omega
      hhon_len := by have := hinv.hhon_len; dsimp only [s']; omega
      hep_le := fun R => by
        by_cases hRQ : R = Q
        · subst hRQ; rw [hep'_Q, ← hep_other]; exact hinv.hep_le R.other
        · rw [hother R hRQ, hep'_other]; exact hinv.hep_le Q.other
      hep_adj := fun R => by
        by_cases hRQ : R = Q
        · subst hRQ; rw [hep'_Q, hep'_other, hep_other]; exact ⟨fun _ => le_rfl, Nat.le_succ _⟩
        · rw [hother R hRQ, hinw'_other, hep'_other, show Q.other.other = Q by cases Q <;> rfl,
            hep'_Q, hep_other]
          exact ⟨(fun h => by cases h), Nat.le_succ _⟩
      hst_R := fun R => by
        by_cases hRQ : R = Q
        · subst hRQ; dsimp only [s_R', s_fig8', SM.GameState.accept, SM.GameState.delete, ec']
          simp only [Function.update_self]
          rw [expectedGhost_of_inWin_true P Dh encPt spkKey s' R st' rc T hinw'_Q rfl]; rfl
        · dsimp only [s_R', s_fig8', SM.GameState.accept, SM.GameState.delete, ec']
          simp only [Function.update_of_ne hRQ, hinv.hst_R R]
          exact expectedGhost_congr_other P Dh encPt spkKey s s' R (s_fig8.st R) (ec R)
            (by rw [hother R hRQ, hep'_other]) rfl (by dsimp only [s']; rw [Function.update_of_ne hRQ]) rfl
            (by dsimp only [s']; cases R <;> cases Q <;> simp at hRQ ⊢)
            (by dsimp only [s']; rw [Function.update_of_ne hRQ])
      hst_id := fun R => by
        dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete]
        by_cases hRQ : R = Q
        · subst hRQ; simp [Function.update_self, st', hinv.hst_id R]
        · simp [Function.update_of_ne hRQ, hinv.hst_id R]
      htcur := fun R => by
        dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete]
        by_cases hRQ : R = Q
        · subst hRQ; simp [Function.update_self, st', t, hep'_Q]
        · rw [hother R hRQ]; simp [Function.update_of_ne hne_other, hep'_other, hinv.htcur Q.other]
      hepExp0 := by rw [hepExp'_le 0 (by omega)]; exact hinv.hepExp0
      hspur := fun R => by
        by_cases hRQ : R = Q
        · subst hRQ
          refine ⟨p₁.1, T, fun _ => ?_, (fun h => by rw [hinw'_Q] at h; cases h), fun wc hwc _ _ _ => ?_⟩
          · dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete, ec']
            simp only [Function.update_self, st', hep'_Q, t]; exact ⟨trivial, trivial, hT_ne0, hepExp'_top⟩
          · have hwc_le : wc.2.1.1 ≤ s.mir.epoch R + 1 := by
              have := (hinv.hhon wc hwc).2.1; rwa [hM_eq] at this
            rw [hep'_Q, show maxActiveEp s'.mir R = s.mir.epoch R + 2 by simp [maxActiveEp, hinw'_Q, hep'_Q],
              hepExp'_le wc.2.1.1 hwc_le, hepExp'_top]
            exact ⟨by omega, hspur_false wc hwc⟩
        · rw [hother R hRQ]
          rcases hinv.hspur Q.other with ⟨rk_base, T_base, _, hnotinw_O, hev_O⟩
          have hst_O : s_fig8'.st Q.other = s_fig8.st Q.other := by
            dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete]; simp [Function.update_of_ne hne_other]
          have hchains_O : s'.chains Q.other = s.chains Q.other := by
            dsimp only [s']; simp [Function.update_of_ne hne_other]
          have hmax_O : maxActiveEp s'.mir Q.other = maxActiveEp s.mir Q.other := by
            simp [maxActiveEp, hinw'_other, hinw_other, hep'_other]
          refine ⟨rk_base, T_base, (fun h => by rw [hinw'_other] at h; cases h), fun _ => ?_,
            fun wc hwc hsender hle hnot_mem => ?_⟩
          · rw [hst_O, hep'_other, hidx_eq, hepExp'_le (s.mir.epoch Q.other) (by omega)]
            exact hnotinw_O hinw_other
          · rw [hep'_other] at hle ⊢; rw [hchains_O] at hnot_mem
            rw [hmax_O, hepExp'_le wc.2.1.1 (by omega),
              hepExp'_le (maxActiveEp s.mir Q.other) (by simp [maxActiveEp, hinw_other, hep_other])]
            exact hev_O wc hwc hsender hle hnot_mem
      hchainsA := by
        dsimp only [s']; by_cases hQA : Q = .A
        · subst hQA; rw [Function.update_self, hep'_Q]
          exact chainsEpochInvA_pushChain hinv.hchainsA hQ_recv (g_init.accept i)
            (accept_epoch g_init i) (by rw [accept_key]; rfl)
        · rw [Function.update_of_ne (Ne.symm hQA), hother .A (Ne.symm hQA), hep'_other,
            ← hother .A (Ne.symm hQA)]
          exact hinv.hchainsA
      hchainsA_ep := by
        dsimp only [s']; by_cases hQA : Q = .A
        · subst hQA; rw [Function.update_self, hep'_Q]
          have hmod : (s.mir.epoch .A + 1) % 2 = 0 := by
            change decide ((s.mir.epoch .A + 1) % 2 = 1) = false at hQ_recv
            rw [decide_eq_false_iff_not] at hQ_recv; omega
          rw [show (s.mir.epoch .A + 1) / 2 = s.mir.epoch .A / 2 + 1 by omega]
          exact pushChain_map_epoch_epListA (s.chains .A) (g_init.accept i) (s.mir.epoch .A / 2)
            hinv.hchainsA_ep (by rw [accept_epoch]; dsimp only [g_init, t]; omega)
        · rw [Function.update_of_ne (Ne.symm hQA), hother .A (Ne.symm hQA), hep'_other,
            ← hother .A (Ne.symm hQA)]
          exact hinv.hchainsA_ep
      hchainsB_ep := by
        dsimp only [s']; by_cases hQB : Q = .B
        · subst hQB; rw [Function.update_self, hep'_Q]
          have hmod : (s.mir.epoch .B + 1) % 2 = 1 := by
            simp only [Party.sendsIn, Bool.and_eq_false_iff, bne_eq_false_iff_eq,
              beq_eq_false_iff_ne] at hQ_recv; omega
          rw [show (s.mir.epoch .B + 1 + 1) / 2 = (s.mir.epoch .B + 1) / 2 + 1 by omega]
          exact pushChain_map_epoch_epListB (s.chains .B) (g_init.accept i) ((s.mir.epoch .B + 1) / 2)
            hinv.hchainsB_ep (by rw [accept_epoch]; dsimp only [g_init, t]; omega)
        · rw [Function.update_of_ne (Ne.symm hQB), hother .B (Ne.symm hQB), hep'_other,
            ← hother .B (Ne.symm hQB)]
          exact hinv.hchainsB_ep
      hchainsB_none := fun g' hg' => by
        dsimp only [s'] at hg'; by_cases hQB : Q = .B
        · subst hQB
          rw [Function.update_self, pushChain_eq_drop_append, List.mem_append, List.mem_singleton] at hg'
          rcases hg' with hg' | rfl
          · exact hinv.hchainsB_none g' (List.mem_of_mem_drop hg')
          · rw [accept_key]; rfl
        · rw [Function.update_of_ne (Ne.symm hQB)] at hg'; exact hinv.hchainsB_none g' hg'
      hchains_sync := fun R g' hg' => by
        by_cases hRQ : R = Q
        · subst hRQ; dsimp only [s'] at hg'
          rw [Function.update_self, pushChain_eq_drop_append, List.mem_append, List.mem_singleton] at hg'
          dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete]
          simp only [Function.update_self, hep'_Q]
          rcases hg' with hg'_drop | rfl
          · rcases hinv.hchains_sync R g' (List.mem_of_mem_drop hg'_drop) with
              ⟨hep_g', hrecv_g', hkey_g', v₀, hv₀, hsync₀⟩
            rw [hepExp'_le g'.epoch (by omega)]
            exact ⟨by omega, hrecv_g', hkey_g', v₀,
              by simp [st', Function.update_of_ne (show g'.epoch ≠ t by dsimp only [t]; omega), hv₀],
              hsync₀⟩
          · rw [accept_epoch, accept_key, hepExp'_le (s.mir.epoch R + 1) le_rfl]
            exact ⟨le_rfl, hQ_recv, rfl, v', by simp [st', g_init, t, Function.update_self], hsync'⟩
        · rw [hother R hRQ] at hg' ⊢; dsimp only [s'] at hg'
          rw [Function.update_of_ne hne_other] at hg'
          dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete]
          simp only [Function.update_of_ne hne_other, hep'_other]
          rcases hinv.hchains_sync Q.other g' hg' with ⟨hep_g', hrecv_g', hkey_g', v₀, hv₀, hsync₀⟩
          rw [hepExp'_le g'.epoch (by omega)]; exact ⟨hep_g', hrecv_g', hkey_g', v₀, hv₀, hsync₀⟩
      hhon := fun wc hwc => by
        rcases hinv.hhon wc hwc with ⟨hhon_wc, hle_M, hsends_wc, hle_ep⟩
        rw [hM_eq] at hle_M; rw [hM'_eq]
        refine ⟨by unfold HonestEntryInvC at hhon_wc ⊢; dsimp only at hhon_wc ⊢
                   rw [hepExp'_le wc.2.1.1 hle_M]; exact hhon_wc,
          by omega, hsends_wc, ?_⟩
        by_cases hSQ : Party.senderOf wc.2.1.1 = Q
        · rw [hSQ, hep'_Q]; rw [hSQ] at hle_ep; omega
        · rw [hother _ hSQ, hep'_other]; rw [hother _ hSQ] at hle_ep; exact hle_ep
      htrans_hon := fun rec_f hrec_f => hinv.htrans_hon rec_f (List.mem_of_mem_filter hrec_f)
      hcoll := by
        rw [hM'_eq]; intro t₁ t₂ ht₁ ht₂ hdh
        by_cases ht₁_top : t₁ = s.mir.epoch Q + 2
        · subst ht₁_top; by_cases ht₂_top : t₂ = s.mir.epoch Q + 2
          · exact ht₂_top.symm
          · exfalso; rw [hepExp'_top, hepExp'_le t₂ (by omega)] at hdh
            exact hcoll_false t₂ (by omega) hdh
        · by_cases ht₂_top : t₂ = s.mir.epoch Q + 2
          · subst ht₂_top; exfalso; rw [hepExp'_le t₁ (by omega), hepExp'_top] at hdh
            exact hcoll_false t₁ (by omega) hdh.symm
          · rw [hepExp'_le t₁ (by omega), hepExp'_le t₂ (by omega)] at hdh
            exact hinv.hcoll t₁ t₂ (by rw [hM_eq]; omega) (by rw [hM_eq]; omega) hdh
      hcorrB0 := by dsimp only [s']; exact hcorrB0_accept_pushChain (by rw [accept_key]; rfl) hinv.hcorrB0
      hpqInv := fun R => by
        dsimp only [s']; by_cases hRQ : R = Q
        · subst hRQ; rw [Function.update_self]; exact hpq'
        · rw [Function.update_of_ne hRQ]; exact hinv.hpqInv R }

private theorem closeByStateCK_deliver_known_accept_core
    (hinj : Function.Injective encT) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (hS : SpqrCLocal P.spqr q Inv) (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir r_R : SM.Record (Plain ℓ) Bytes} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hr_R : s_R.inTransit Q.other w = some r_R) (hpos_R : r_R.pos = r_mir.pos)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    {ci : ℕ} (hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = some ci)
    {g : GhostChain} (hg_def : g = (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩)
    (hrej : g.rejects (h.counter.toNat + 1) = false)
    (hg_elem : (sC.base.chains Q)[ci]? = some g) (hg_ep_le : g.epoch ≤ sC.base.mir.epoch Q)
    (hvR_ex : ∃ v, (s_fig8.st Q).vR g.epoch = some v)
    (hT : ((decT h.senderRatchetKey).map encT).getD dummyKey = h.senderRatchetKey)
    (hpos_ep : r_mir.pos.epoch = g.epoch)
    (c_eval c_kept : Fig8C Pt) (st' : Fig8St Pt) (t' i' : ℕ)
    (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (pm_kept : LibsignalMsgPublicPart × Plain ℓ)
    (hc_eval_eq : ((g.epoch, decT h.senderRatchetKey),
      (h.counter.toNat + 1, ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))),
        effectiveHkdfSalt32 salt))) = c_eval)
    (hfig_eval : (lF8).receive (s_fig8.st Q) c_eval = some (st', t', i', pub, m))
    (hfig_kept : (lF8).receive (s_fig8.st Q) c_kept = some (st', t', i', pm_kept))
    (hkept_ep : c_kept.1.1 = g.epoch)
    (huse : ∀ k, simRecvUsesCoin P encT decT k Q w true (sC.base, s_fig8) = false)
    (hstops : ∀ k, (p9 simRecvStops) k Q w true (sC.base, s_fig8) = false)
    (hresC : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
      (some (.accepted g.epoch (h.counter.toNat + 1)
        (if sC.base.mir.chall.contains r_mir.pos then none else some m)),
       ({ sC with
          base := { sC.base with
            mir := sC.base.mir.accept Q () r_mir.pos, pq := fUpd sC.base.pq Q pq',
            unackA := sC.base.unackA && Q != Party.A,
            chains := fUpd sC.base.chains Q ((sC.base.chains Q).modify ci (·.accept (h.counter.toNat + 1))) }
          kept := fUpd sC.kept Q (Kept.recv (fig := lF8) (fs := lFS25) c_kept (sC.kept Q)) },
        s_fig8.accept Q st' r_mir.pos, false)))
    (ih : DelIH) :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
  subst hg_def
  have hmeta := hinv.hsim.hmeta
  let g := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩; let i := h.counter.toNat + 1
  have hpq' : InvB Inv q r pq' := InvB.recv hS (hinv.hsim.hpqInv Q) hspqr
  have hpos_le_epQ : r_mir.pos.epoch ≤ sC.base.mir.epoch Q := hpos_ep ▸ hg_ep_le
  let mir' := sC.base.mir.accept Q () r_mir.pos
  have hmir_ep : mir'.epoch = sC.base.mir.epoch :=
    WP2A.I3.accept_epoch_eq_of_le sC.base.mir Q () r_mir.pos hpos_le_epQ
  have hstep_all := fun rc => receive_knownChain_expectedGhost_eqC hinj lam hid hinv.hsim Q w hlen
    hparse haddrs hspqr hpan hfind (decT h.senderRatchetKey) hT mir' hmir_ep rfl rc
  have h2_0 := (hstep_all 0).2 hrej; dsimp only at h2_0; rw [hc_eval_eq, hfig_eval] at h2_0
  rcases h2_0 with ⟨ht', hi', _, ⟨v', hst', hsync'⟩, _⟩; subst ht' hi'
  let ans : Option (RecvResult (Plain ℓ)) :=
    some (.accepted g.epoch i (if sC.base.mir.chall.contains r_mir.pos then none else some m))
  let s' : SimState PQ Pt ℓ :=
    { sC.base with
      mir := mir', pq := fUpd sC.base.pq Q pq', unackA := sC.base.unackA && Q != Party.A,
      chains := fUpd sC.base.chains Q ((sC.base.chains Q).modify ci (·.accept i)) }
  let kept' := fUpd sC.kept Q (Kept.recv (fig := lF8) (fs := lFS25) c_kept (sC.kept Q))
  let sC' : SStC := { sC with base := s', kept := kept' }
  let s_fig8' := s_fig8.accept Q st' r_mir.pos
  let s_R' := s_R.accept Q
    (expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' Q st' (ec Q)) r_mir.pos
  have hstepC : ∀ k, (p9 stepSimCEager) k (.inl (.inl (.inr (Q, w)))) (sC, s_fig8, false) ec =
      pure (ans, ((sC', s_fig8', false), ec)) := fun k =>
    stepSimCEager_deliver_of_not_stops_same_epoch hinv.hsim.hec (huse k) (hstops k) hresC hmir_ep
  have hstepR : stepR sms 3 qep (configR1OnCurve adm) (.inl (.inl (.inr (Q, w)))) s_R =
      (($ᵗ BV256 : ProbComp BV256) >>= fun _ => pure (ans, s_R')) := by
    rw [stepR_deliver_R1Inj_some P ℓ encPt decT encT lam qep Q w s_R r_R hmeta.hwin_R hr_R]
    congr 1; funext rc
    have h2_rc := (hstep_all rc).2 hrej; dsimp only at h2_rc; rw [hc_eval_eq, hfig_eval] at h2_rc
    rcases h2_rc with ⟨_, _, _, _, m_raw, hm_raw, hrec_rc⟩
    rw [hrec_rc]; dsimp only; rw [← hm_raw, hpos_R, hmeta.hchall_R]
  rcases hvR_ex with ⟨v, hvR⟩
  have hold : c_kept.1.1 ≤ (s_fig8.st Q).tcur := by
    rw [hkept_ep]; exact ((hinv.hkept.hvR Q g.epoch).mp (by dsimp only [g]; rw [hvR]; rfl)).1
  have hinv' : SInvX q (r - 1) x₀ s_R' sC' s_fig8' ec winBefore epExp := by
    subst hst'
    exact simInvCX_inject_known_accept hinv Q ci g i pq' hg_elem v' hsync' r_mir.pos hpos_ep hpq'
      s' rfl s_fig8' rfl s_R' rfl kept'
      (keptInv_recv_accept hinv.hkept Q (hinv.hsim.hst_id Q) c_kept _ (g.epoch, i, pm_kept) hfig_kept rfl rfl)
      (epochSync_recv_old P Dh encPt encT idOf lam _ _ _ _ _ hinv.hsync Q c_kept _ (g.epoch, i, pm_kept)
        hfig_kept hold rfl (fun hw => hw) (fun _ hwc => hwc))
  exact (p9 closeByStateCK_inr_const_rc_same_amb) q δ (.inl (.inl (.inr (Q, w)))) E s_R s_R' sC sC'
    s_fig8 s_fig8' false false ec ec winBefore ans
    (stepR_deliver_D0_eq_R1Inj P ℓ encPt decT encT lam qep Q w s_R) hstepR (hstepC none)
    (fun idx _ => hstepC (some idx)) rfl
    (by unfold remWin; rw [winCount_accept_of_le sC.base.mir Q () r_mir.pos hpos_le_epQ])
    (ih ans s_R' sC' s_fig8' false ec winBefore epExp hinv')

private theorem closeByStateCK_deliver_known
    (hDh : Dh.Commutes) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hinj : Function.Injective encT)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (hS : SpqrCLocal P.spqr q Inv)
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) Bytes} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (c : Fig8C Pt) (hc_mem : (w, c) ∈ sC.base.honest) (hc_sender : Party.senderOf c.1.1 = Q.other)
    (hhonC : (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    {ci : ℕ} (hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = some ci)
    (ih : DelIH) :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
  have hsim := hinv.hsim; have hmeta := hsim.hmeta
  let g := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩
  have huse : ∀ k, simRecvUsesCoin P encT decT k Q w true (sC.base, s_fig8) = false :=
    fun k => simRecvUsesCoin_of_honestC_some P encT decT k Q w true (sC.base, s_fig8) c hhonC hc_sender
  rcases honestEntryInvC_eq_raw P (InvB Inv q r) Dh encT epExp (hsim.hhon (w, c) hc_mem).1 hparse with
    ⟨_, hsrk, hctr, hc_raw⟩
  rcases getElem?_of_findIdx_ghost (sC.base.chains Q) h.senderRatchetKey ci hfind with ⟨g', hg_elem', hg_key'⟩
  have hg_eq : g = g' := by simp [g, List.getD, hg_elem']
  have hg_elem : (sC.base.chains Q)[ci]? = some g := by rw [hg_eq, hg_elem']
  have hg_key : g.key = some h.senderRatchetKey := by rw [hg_eq, hg_key']
  rcases hsim.hchains_sync Q g (List.mem_of_getElem? hg_elem) with ⟨hg_ep_le, _, hg_key_sync, v, hvR, _⟩
  have hg_none : g.key.isNone = false := by rw [hg_key]; rfl
  simp only [hg_none, Bool.false_eq_true, ↓reduceIte, hg_key] at hg_key_sync
  have hle_g : g.epoch ≤ max (maxActiveEp sC.base.mir .A) (maxActiveEp sC.base.mir .B) := by
    have h1 : g.epoch ≤ maxActiveEp sC.base.mir Q := le_trans hg_ep_le (by unfold maxActiveEp; omega)
    cases Q <;> [exact le_trans h1 (le_max_left _ _); exact le_trans h1 (le_max_right _ _)]
  have hg_ep : g.epoch = c.1.1 :=
    hsim.hcoll g.epoch c.1.1 hle_g (hsim.hhon (w, c) hc_mem).2.1
      (hinj ((Option.some.inj hg_key_sync).symm.trans hsrk))
  have hT_dec : decT h.senderRatchetKey = some (Dh.dh (epExp c.1.1) Dh.base) := by rw [hsrk, hdec]
  have hT : ((decT h.senderRatchetKey).map encT).getD dummyKey = h.senderRatchetKey := by
    rw [hT_dec, Option.map_some, Option.getD_some, hsrk]
  have hstep_all := fun rc => receive_knownChain_expectedGhost_eqC hinj lam hid hsim Q w hlen
    hparse haddrs hspqr hpan hfind (decT h.senderRatchetKey) hT sC.base.mir rfl rfl rc
  cases hrej : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) with
  | true =>
    refine closeByStateCK_deliver_reject_same hinv htr_mir (fun rc => (hstep_all rc).1 hrej) huse (fun k => ?_) ?_ ih
    · unfold simRecvStep
      del_simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan, hfind, hrej]
    · unfold simRecvStepC simRecvStepCGen
      del_simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan, hfind, hrej]
  | false =>
    obtain ⟨⟨r_R, hr_R, hpos_R⟩, r_fig8, hr_fig8, hpos_fig8, hfwd_eq⟩ :=
      del_inTransit_sync hinj hinv htr_mir hhonC
    have hpos_ep : r_mir.pos.epoch = g.epoch := by
      rw [← hpos_fig8, hg_ep]; exact inTransit_fig8_pos_epoch_eq hsim.htrans_hon hr_fig8
    have htr_none : (sC.base.mir.inTransit Q.other w).isNone = false := by rw [htr_mir]; rfl
    have hstops : ∀ k, (p9 simRecvStops) k Q w true (sC.base, s_fig8) = false := fun k =>
      simRecvStops_eq_false_of (by
        unfold simRecvStep
        del_simp [hmeta.hstop, hmeta.hwin_mir, htr_none, hlen, hparse, haddrs, hspqr, hpan, hfind,
          hrej, onAnswerPure_stopped])
    let c' : Fig8C Pt := (c.1, c.2.1, c.2.2.1, effectiveHkdfSalt32 salt)
    have hc'_eq : ((((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch, decT h.senderRatchetKey),
        (h.counter.toNat + 1, ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))),
          effectiveHkdfSalt32 salt))) = c' := by
      have h1 : (c.1.1, some (Dh.dh (epExp c.1.1) Dh.base)) = c.1 := congrArg (·.1) hc_raw.symm
      have h3 : (w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))) = c.2.2.1 :=
        congrArg (·.2.2.1) hc_raw.symm
      dsimp only [c']; rw [show ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch = c.1.1 from hg_ep,
        hT_dec, hctr, h3, h1]
    have hclose_none : ∀ c_ev,
        ((g.epoch, decT h.senderRatchetKey), (h.counter.toNat + 1,
          ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt))) = c_ev →
        (lF8).receive (s_fig8.st Q) c_ev = none →
        (p9 simRecvStepC) Q w true (sC, s_fig8, false) = (some .rejected, (sC, s_fig8, false)) →
        CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
      intro c_ev hc_ev hfig_ev hresC
      have hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none := fun rc => by
        have h2 := (hstep_all rc).2 hrej; dsimp only at h2; rw [hc_ev, hfig_ev] at h2; exact h2
      exact closeByStateCK_deliver_reject_of_step hinv htr_mir hrcv
        (fun k => stepSimCEager_deliver_of_not_stops_same_epoch hsim.hec (huse k) (hstops k) hresC rfl) ih
    by_cases hsalt : c.2.2.2 = effectiveHkdfSalt32 salt
    · have hc_eq_g : ((g.epoch, decT h.senderRatchetKey), (h.counter.toNat + 1,
          ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt))) = c := by
        rw [hc'_eq]; dsimp only [c']; rw [← hsalt]
      have hgenC : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
          fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w true (some ci) h.senderRatchetKey pq'
            none c (sC, s_fig8, false) := by
        unfold simRecvStepC simRecvStepCGen
        del_simp [hmeta.hstop, hmeta.hwin_mir, htr_none, hlen, hparse, haddrs, hspqr, hpan, hhonC, hsalt, hfind, hrej]
        unfold fwdCPure; simp
      cases hfig : (lF8).receive (s_fig8.st Q) c with
      | none =>
        have hdel : deliverPure lF8 SM.Config.h1 Q c s_fig8 = (some .rejected, s_fig8) := by
          unfold deliverPure
          simp only [hmeta.hwin_fig8, Bool.false_eq_true, ↓reduceIte, hr_fig8, hfig, SM.Config.h1, Bool.false_and]
        refine hclose_none c hc_eq_g hfig ?_
        rw [hgenC]; unfold fwdCPure; dsimp only; rw [hfwd_eq lF8 3 (qep + 1) SM.Config.h1, hdel]; rfl
      | some res =>
        rcases res with ⟨st', t', i', pub, m⟩
        have hdel : deliverPure lF8 SM.Config.h1 Q c s_fig8 =
            (some (.accepted t' i' (if sC.base.mir.chall.contains r_mir.pos then none else some (pub, m))),
             s_fig8.accept Q st' r_mir.pos) := by
          unfold deliverPure
          simp only [hmeta.hwin_fig8, Bool.false_eq_true, ↓reduceIte, hr_fig8, hfig, SM.Config.h1,
            Bool.false_and, hpos_fig8, hmeta.hchall_fig8]
        have h2_0 := (hstep_all 0).2 hrej; dsimp only at h2_0; rw [hc_eq_g, hfig] at h2_0
        rcases h2_0 with ⟨ht', hi', _⟩; subst ht' hi'
        refine closeByStateCK_deliver_known_accept_core hinj hid hS hinv htr_mir hr_R hpos_R hlen
          hparse haddrs hspqr hpan hfind rfl hrej hg_elem hg_ep_le ⟨v, hvR⟩ hT hpos_ep c c st' g.epoch
          (h.counter.toNat + 1) pub m (pub, m) hc_eq_g hfig hfig hg_ep.symm huse hstops ?_ ih
        rw [hgenC]; unfold fwdCPure; dsimp only; rw [hfwd_eq lF8 3 (qep + 1) SM.Config.h1, hdel]
        unfold onAnswerPure onAcceptPure; simp only [htr_mir, ↓reduceIte]
        cases hch : sC.base.mir.chall.contains r_mir.pos <;>
          simp only [hch, ↓reduceIte, Bool.false_eq_true, Option.map_none, Option.map_some,
            Option.getD_none, Option.getD_some]
    · have hc_ne_dec : decide (c ≠ c') = true := decide_eq_true (fun heq => hsalt (congrArg (·.2.2.2) heq))
      have hstepC_mis : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
          fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true (some ci) h.senderRatchetKey pq'
            (some c) c' (sC, s_fig8, false) := by
        unfold simRecvStepC simRecvStepCGen
        del_simp [hmeta.hstop, hmeta.hwin_mir, htr_none, hlen, hparse, haddrs, hspqr, hpan,
          hfind, hhonC, hsalt, hrej, hc'_eq]
      cases hsafe : sC.base.mir.safeInj 3 with
      | false =>
        exact closeByStateCK_deliver_saltMismatch_unsafe hDh hX hid hinv htr_mir c c' hc_mem hc_sender
          rfl rfl rfl hc_ne_dec hsafe rfl hstepC_mis (huse none) (hstops none)
          (hclose_none c' hc'_eq) fun st' t' i' pub m pm heval hfig' hfig => by
            have h2_0 := (hstep_all 0).2 hrej; dsimp only at h2_0; rw [hc'_eq, hfig'] at h2_0
            rcases h2_0 with ⟨ht', hi', _⟩; subst ht' hi'
            refine closeByStateCK_deliver_known_accept_core hinj hid hS hinv htr_mir hr_R hpos_R hlen
              hparse haddrs hspqr hpan hfind rfl hrej hg_elem hg_ep_le ⟨v, hvR⟩ hT hpos_ep c' c st' g.epoch
              (h.counter.toNat + 1) pub m pm hc'_eq hfig' hfig hg_ep.symm huse hstops ?_ ih
            rw [hstepC_mis]; unfold fwdCPure deliverPure onAcceptPure
            simp only [hc_ne_dec, hsafe, Bool.not_false, Bool.and_self, ↓reduceIte, heval,
              hmeta.hwin_fig8, Bool.false_eq_true, hr_fig8, hfig, SM.Config.h1, Bool.false_and,
              hpos_fig8, hmeta.hchall_fig8, htr_mir, hmeta.hstop]
      | true =>
        obtain ⟨hfwd_c', hguard_fig8⟩ :=
          deliver_saltMismatch_safe_fwd Q hinv c c' hc_mem rfl rfl hsalt hsafe
        have hstepC_eq : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
            fwdCPure P ℓ Dh encPt encT idOf lam qep false Q w true (some ci) h.senderRatchetKey pq'
              none c' (sC, s_fig8, false) := by
          rw [hstepC_mis]; unfold fwdCPure
          simp only [hsafe, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hfig : (lF8).receive (s_fig8.st Q) c' with
        | none =>
          have hinj_f : injectPure lF8 3 (qep + 1) SM.Config.h1 Q c' s_fig8 = (some .rejected, s_fig8) := by
            unfold injectPure; simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig]
          refine hclose_none c' hc'_eq hfig ?_
          rw [hstepC_eq]; unfold fwdCPure; dsimp only; rw [hfwd_c' sC.base rfl, hinj_f]; rfl
        | some res =>
          rcases res with ⟨st', t', i', pub, m⟩
          have h2_0 := (hstep_all 0).2 hrej; dsimp only at h2_0; rw [hc'_eq, hfig] at h2_0
          rcases h2_0 with ⟨ht', hi', _⟩; subst ht' hi'
          have hnot_gt_fig8 : ¬ ((qep + 1) + 1 < ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch) := by
            have := hsim.hep_le Q; have := hg_ep_le; dsimp only [g] at *; omega
          have hpos_mir : r_mir.pos = ⟨Q.other, g.epoch, h.counter.toNat + 1⟩ := by
            have hr_pred := List.find?_some hr_fig8
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
            rcases hsim.htrans_hon r_fig8 (List.mem_of_find?_eq_some hr_fig8) with ⟨_, hs_f, hep_f, hidx_f⟩
            rw [hr_pred.2] at hs_f hep_f hidx_f; rw [← hpos_fig8]; cases hp : r_fig8.pos
            rw [hp] at hs_f hep_f hidx_f; dsimp only at hs_f hep_f hidx_f
            rw [hs_f, hc_sender, hep_f, ← hg_ep, hidx_f, hctr]
          by_cases htriv : sC.base.mir.trivial 3 r_mir.pos = true
          · have htriv_fig8 : s_fig8.trivial 3
                ⟨Q.other, ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch, h.counter.toNat + 1⟩ = true := by
              change s_fig8.trivial 3 ⟨Q.other, g.epoch, h.counter.toNat + 1⟩ = true
              rw [← hpos_mir, hmeta.trivial_fig8, htriv]
            have hinj_f : injectPure lF8 3 (qep + 1) SM.Config.h1 Q c' s_fig8 =
                (some (.accepted g.epoch (h.counter.toNat + 1) (some (pub, m))),
                 s_fig8.accept Q st' r_mir.pos) := by
              unfold injectPure
              simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig, hnot_gt_fig8, htriv_fig8]
              rw [hpos_mir]
            refine closeByStateCK_deliver_known_accept_core hinj hid hS hinv htr_mir hr_R hpos_R hlen
              hparse haddrs hspqr hpan hfind rfl hrej hg_elem hg_ep_le ⟨v, hvR⟩ hT hpos_ep c' c' st' g.epoch
              (h.counter.toNat + 1) pub m (pub, m) hc'_eq hfig hfig hg_ep.symm huse hstops ?_ ih
            rw [hstepC_eq]; unfold fwdCPure; dsimp only; rw [hfwd_c' sC.base rfl, hinj_f]
            unfold onAnswerPure onAcceptPure
            simp only [↓reduceIte, htr_mir, hpos_mir, Option.map_some, Option.getD_some]; rfl
          · have htriv_fig8 : s_fig8.trivial 3
                ⟨Q.other, ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch, h.counter.toNat + 1⟩ = false := by
              change s_fig8.trivial 3 ⟨Q.other, g.epoch, h.counter.toNat + 1⟩ = false
              rw [← hpos_mir, hmeta.trivial_fig8, Bool.eq_false_iff.mpr htriv]
            let s_fig8' := { s_fig8 with win := true }
            have hinj_f : injectPure lF8 3 (qep + 1) SM.Config.h1 Q c' s_fig8 = (some .rejected, s_fig8') := by
              unfold injectPure
              simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig, hnot_gt_fig8, htriv_fig8, SM.Config.h1]; rfl
            have hresC : (p9 simRecvStepC) Q w true (sC, s_fig8, false) = (some .rejected, (sC, s_fig8', false)) := by
              rw [hstepC_eq]; unfold fwdCPure; dsimp only; rw [hfwd_c' sC.base rfl, hinj_f]; rfl
            exact (p9 closeByStateCK_inr_fig8_win) q δ (.inl (.inl (.inr (Q, w)))) E s_R sC sC
              s_fig8 s_fig8' false false ec ec winBefore (some .rejected)
              (stepSimCEager_deliver_of_not_stops_same_epoch hsim.hec (huse none) (hstops none) hresC rfl) rfl

private theorem closeByStateCK_deliver_newChain_accept_core
    (hX : X25519RealizesDh P.C Dh encPt encT) (hinj : Function.Injective encT)
    (hdum : ∀ T, encT T ≠ dummyKey) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BV256 : ProbComp BV256)] {x | Dh.dh x Dh.base = Q} ≤ δ) (hr : 0 < r)
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir r_R : SM.Record (Plain ℓ) Bytes} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hr_R : s_R.inTransit Q.other w = some r_R) (hpos_R : r_R.pos = r_mir.pos)
    (hpos_mir_t : r_mir.pos.epoch = sC.base.mir.epoch Q + 1)
    (c : Fig8C Pt) (hc_mem : (w, c) ∈ sC.base.honest) (hc_sender : Party.senderOf c.1.1 = Q.other)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    (hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hepoch : c.1.1 = sC.base.mir.epoch Q + 1) (hjump : ¬ 25000 < h.counter.toNat + 1 - 1)
    (c_eval : Fig8C Pt) (st' : Fig8St Pt) (t' i' : ℕ)
    (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (pm_hon : LibsignalMsgPublicPart × Plain ℓ)
    (hc_eval_eq : (((s_fig8.st Q).tcur + 1, some (Dh.dh (epExp (sC.base.mir.epoch Q + 1)) Dh.base)),
      (h.counter.toNat + 1, ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))),
        effectiveHkdfSalt32 salt))) = c_eval)
    (hfig_eval : (lF8).receive (s_fig8.st Q) c_eval = some (st', t', i', pub, m))
    (hfig_hon : (lF8).receive (s_fig8.st Q) c = some (st', t', i', pm_hon))
    (huse : ∀ k, simRecvUsesCoin P encT decT k Q w true (sC.base, s_fig8) = false)
    (hstops_not_amb : ∀ k, ((Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) && k == some sC.base.amb) = false →
      (p9 simRecvStops) k Q w true (sC.base, s_fig8) = false)
    (hstop_amb : (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) = true →
      ((p9 simRecvStepEager) (some sC.base.amb) Q w true (sC.base, s_fig8) ec).2.1.stopped = true)
    (hstepC_eq : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
      let spkAmb := Q == Party.A && (sC.base.chains Q).any (·.key.isNone)
      let amb' := if spkAmb then sC.base.amb + 1 else sC.base.amb
      let g_init : GhostChain := ⟨some h.senderRatchetKey, sC.base.mir.epoch Q + 1, 0, []⟩
      let s'_new : SimState PQ Pt ℓ :=
        { sC.base with
          mir := sC.base.mir.accept Q () r_mir.pos, pq := fUpd sC.base.pq Q pq',
          unackA := sC.base.unackA && Q != Party.A,
          chains := fUpd sC.base.chains Q (pushChain (sC.base.chains Q) (g_init.accept (h.counter.toNat + 1))),
          amb := amb' }
      let kept' := fUpd sC.kept Q (Kept.recv (fig := lF8) (fs := lFS25) c (sC.kept Q))
      (some (.accepted (sC.base.mir.epoch Q + 1) (h.counter.toNat + 1)
        (if sC.base.mir.chall.contains r_mir.pos then none else some m)),
       ({ sC with base := s'_new, kept := kept' }, s_fig8.accept Q st' r_mir.pos, false)))
    (ih : DelIH) :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
  letI : DecidableEq PQ := Classical.decEq PQ
  have hsim := hinv.hsim; have hmeta := hsim.hmeta; have hM := libX25519Rel_model hX
  have hD0 := stepR_deliver_D0_eq_R1Inj P ℓ encPt decT encT lam qep Q w s_R
  have hQQ : Q.other.other = Q := by cases Q <;> rfl
  have hpq' : InvB Inv q r pq' := InvB.recv hS (hsim.hpqInv Q) hspqr
  rcases hsim.hhon (w, c) hc_mem with ⟨hhon_c, hc_le_M, _, hc_le_sender⟩
  rcases honestEntryInvC_eq_raw P (InvB Inv q r) Dh encT epExp hhon_c hparse with ⟨_, hsrk, _, _⟩
  rcases hhon_c with ⟨_, _, ht1, _, _, hi32, _, _⟩
  let spkKey := encT (Dh.dh x₀ Dh.base); let t := sC.base.mir.epoch Q + 1
  let i := h.counter.toNat + 1; let T := Dh.dh (epExp t) Dh.base
  have hsrk' : h.senderRatchetKey = encT T := by dsimp only [T, t]; rw [← hepoch]; exact hsrk
  have hT_ne0' : T ≠ 0 := hM.dh_ne_zero (epExp t) Dh.base hM.base_ne_zero
  have hsrk_ne_spk : h.senderRatchetKey ≠ spkKey :=
    hsrk ▸ deliver_srk_ne_spkKey hinj hsim ht1 hc_le_M
  rcases inWin_eq_false_of_senderOf_succ sC.base.mir Q (hepoch ▸ hc_sender) with ⟨hinw_Q, hQ_recv⟩
  have hep_other : sC.base.mir.epoch Q.other = sC.base.mir.epoch Q + 1 := by
    have h1 : sC.base.mir.epoch Q + 1 ≤ sC.base.mir.epoch Q.other := by rw [← hepoch, ← hc_sender]; exact hc_le_sender
    have h2 : sC.base.mir.epoch Q.other ≤ sC.base.mir.epoch Q + 1 := by have := (hsim.hep_adj Q.other).2; rwa [hQQ] at this
    omega
  have hinw_other : inReceiveOnlyEpoch sC.base.mir Q.other = false := by
    rw [Bool.eq_false_iff]; intro hO; have := (hsim.hep_adj Q.other).1 hO; rw [hQQ] at this; omega
  have hamb_strict : sC.base.amb + r < q := hsim.hamb_strict (by
    cases Q <;> [exact Or.inr (by change 0 < sC.base.mir.epoch Party.A.other; omega);
      exact Or.inl (by change 0 < sC.base.mir.epoch Party.B.other; omega)])
  have hst_R_Q : s_R.st Q = toGhost P (resolveSim spkKey sC.base) Q (s_fig8.st Q) := by
    rw [hsim.hst_R Q]; simp [expectedGhost, hinw_Q, spkKey]
  rcases hsim.hspur Q with ⟨_, _, _, hspur_notinw, _⟩
  rcases hspur_notinw hinw_Q with ⟨hγ_Q, _, v_prev, hvS_Q, hv_last⟩
  have hfind_res : ((resolveSim spkKey sC.base).chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none := by
    rw [resolveSim_findIdx_eq_of_ne spkKey sC.base Q h.senderRatchetKey hsrk_ne_spk]; exact hfind
  have hchains_ep_res : ∀ g' ∈ (resolveSim spkKey sC.base).chains Q, g'.epoch ≠ (s_fig8.st Q).tcur + 1 :=
    fun g' hg' => by
      have hmem_ep : g'.epoch ∈ (sC.base.chains Q).map (·.epoch) := by
        rw [← resolveSim_chains_map_epoch spkKey sC.base Q]; exact List.mem_map_of_mem hg'
      rcases List.mem_map.mp hmem_ep with ⟨g₀, hg₀, hgep⟩
      have := (hsim.hchains_sync Q g₀ hg₀).1; rw [hsim.htcur Q, ← hgep]; omega
  let mir' := sC.base.mir.accept Q () r_mir.pos
  have hmir'_ep_tcur : mir'.epoch Q = (s_fig8.st Q).tcur + 1 := by
    dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
    simp [Function.update_self, hpos_mir_t, hsim.htcur Q, Nat.max_eq_right (Nat.le_succ _)]
  have hnew := receive_newChain_toGhost_eq (ℓ := ℓ) P Dh encPt encT idOf lam hX hid
    (resolveSim spkKey sC.base) Q (s_fig8.st Q) (hsim.hst_id Q) (hsim.htcur Q).symm
    (by rw [hsim.htcur Q]; exact hQ_recv) (epExp (sC.base.mir.epoch Q)) hγ_Q v_prev hvS_Q
    w hlen h body hparse haddrs pq' salt hspqr hpan hfind_res (fun _ _ _ => hsrk ▸ hdum _)
    hchains_ep_res T hT_ne0' hsrk'.symm mir' hmir'_ep_tcur
  dsimp only at hnew; rw [hc_eval_eq, hsim.htcur Q] at hnew
  let g_init : GhostChain := ⟨some h.senderRatchetKey, t, 0, []⟩
  have hrej_false : g_init.rejects i = false := by
    rw [g_init_rejects_eq (some h.senderRatchetKey) t i (by dsimp only [i]; omega) (by dsimp only [i] at *; omega)]
    exact decide_eq_false hjump
  have hnew0 := (hnew 0).2 hrej_false; rw [hfig_eval] at hnew0
  rcases hnew0 with ⟨ht', hi', _, ⟨v', hst'_eq, hsync'⟩, _⟩; subst ht' hi'
  let p₁ := (rootPRNG P.C.F encPt).up (s_fig8.st Q).root (Dh.dh (epExp (sC.base.mir.epoch Q)) T)
  let pn_new := BitVec.ofNat 32 (sC.base.mir.idx Q - 1)
  have hpn_eq : (if BitVec.ofNat 32 v_prev.lastIndex = 0 then (0 : BitVec 32)
      else BitVec.ofNat 32 v_prev.lastIndex - 1) = pn_new := by
    rw [hv_last]; exact bitVec_pred_eq_of_lt (sC.base.mir.idx Q) (by have := hsim.hidx_le Q; omega)
  let ans : Option (RecvResult (Plain ℓ)) :=
    some (.accepted t i (if sC.base.mir.chall.contains r_mir.pos then none else some m))
  let s_fig8' := s_fig8.accept Q st' r_mir.pos
  let s'_of : ℕ → SimState PQ Pt ℓ := fun amb' =>
    { sC.base with
      mir := mir', pq := fUpd sC.base.pq Q pq', unackA := sC.base.unackA && Q != Party.A,
      chains := fUpd sC.base.chains Q (pushChain (sC.base.chains Q) (g_init.accept i)), amb := amb' }
  let kept' := fUpd sC.kept Q (Kept.recv (fig := lF8) (fs := lFS25) c (sC.kept Q))
  let s_R'_of : ℕ → BV256 → GGS := fun amb' rc =>
    let p₂ := (rootPRNG P.C.F encPt).up p₁.1 (Dh.dh rc T)
    s_R.accept Q (withEager (toGhost P (resolveSim spkKey (s'_of amb')) Q st') p₂.1
      (some ⟨KeyPair.generate P.C rc, ⟨p₂.2, 0⟩⟩) pn_new) r_mir.pos
  have hstepR_of : ∀ amb', stepR sms 3 qep (configR1OnCurve adm) (.inl (.inl (.inr (Q, w)))) s_R =
      (($ᵗ BV256 : ProbComp BV256) >>= fun rc => pure (ans, s_R'_of amb' rc)) := fun amb' => by
    rw [stepR_deliver_R1Inj_some P ℓ encPt decT encT lam qep Q w s_R r_R hmeta.hwin_R hr_R]
    congr 1; funext rc
    have hnew_rc := (hnew rc).2 hrej_false; rw [hfig_eval] at hnew_rc
    rcases hnew_rc with ⟨_, _, _, _, m_raw', hm_eq', hrec_rc, _⟩
    rw [hpn_eq] at hrec_rc; rw [hst_R_Q]
    have hres_push :
        toGhost P { resolveSim spkKey sC.base with
          mir := mir', pq := fUpd (resolveSim spkKey sC.base).pq Q pq',
          unackA := (resolveSim spkKey sC.base).unackA && Q != Party.A,
          chains := fUpd (resolveSim spkKey sC.base).chains Q
            (pushChain ((resolveSim spkKey sC.base).chains Q) (g_init.accept i)) } Q st' =
        toGhost P (resolveSim spkKey (s'_of amb')) Q st' := by
      rw [resolveSim_pushChain_of_key_some spkKey sC.base Q (g_init.accept i) h.senderRatchetKey
        (accept_key g_init i) mir' (fUpd sC.base.pq Q pq') (sC.base.unackA && Q != Party.A) amb']
      rfl
    rw [hres_push] at hrec_rc; rw [hrec_rc]
    dsimp only [ans, s_R'_of]; rw [← hm_eq', hpos_R, hmeta.hchall_R]
  have hinw_acc_Q : inReceiveOnlyEpoch mir' Q = true := by
    unfold inReceiveOnlyEpoch; dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
    simp [Function.update_self, hpos_mir_t, Nat.max_eq_right (Nat.le_succ _), hQ_recv]
  have hinw_acc_other : inReceiveOnlyEpoch mir' Q.other = inReceiveOnlyEpoch sC.base.mir Q.other := by
    have hne_O : Q.other ≠ Q := by cases Q <;> decide
    unfold inReceiveOnlyEpoch; dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
    simp [Function.update_of_ne hne_O]
  have hupd_ec :=
    (updateAllEagerCoins_enter_inWin Q sC.base.mir mir' ec hinw_Q hinw_acc_Q hinw_acc_other hsim.hec).1
  have hwin_succ : winCount mir' = winCount sC.base.mir + 1 :=
    winCount_accept_succ sC.base.mir Q () r_mir.pos hinw_Q hpos_mir_t
  have hwin'_le_qep : winCount mir' ≤ qep := by
    have hep_succ : sC.base.mir.epoch Q + 1 ≤ qep := by have := hsim.hep_le Q.other; omega
    refine winCount_le_of_epoch_le ?_ ?_ <;> {
      dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
      cases Q <;> simp [Function.update_self, Function.update_of_ne, hpos_mir_t]
      all_goals first | exact hsim.hep_le .A | exact hsim.hep_le .B | exact hep_succ }
  have hrem_eq : remWin qep sC.base.mir = remWin qep mir' + 1 := by unfold remWin; omega
  let bad := deliverBadCoin P encPt Dh sC.base epExp Q p₁.1 T
  let d₁ : ℝ≥0∞ := (sC.base.honest.length : ℝ≥0∞) * spurUnit P.C.F encPt Dh +
    ((sC.base.mir.epoch Q + 2 : ℕ) : ℝ≥0∞) * δ
  have hbad_prob : 𝒟[($ᵗ BV256 : ProbComp BV256)] {rc | bad rc = true} ≤ d₁ :=
    deliverBadCoin_prob_le P encPt Dh δ hδ sC.base epExp Q p₁.1 T
  have hslack : d₁ + stepSlack P encPt Dh q qep δ (remWin qep mir') ≤
      stepSlack P encPt Dh q qep δ (remWin qep sC.base.mir) := by
    rw [hrem_eq]
    exact stepSlack_step_le P encPt Dh q qep δ (by have := hsim.hhon_len; omega) (by have := hsim.hep_le Q; omega)
  have hinv'_of : ∀ amb' (winBefore' : ℕ → Bool) rc,
      amb' + (r - 1) ≤ q → amb' + (r - 1) < q → (∀ j < amb', winBefore' j = false) → bad rc = false →
      SInvX q (r - 1) x₀ (s_R'_of amb' rc) { sC with base := s'_of amb', kept := kept' } s_fig8'
        (fUpd ec Q rc) winBefore' (fUpd epExp (sC.base.mir.epoch Q + 2) rc) := by
    intro amb' winBefore' rc hamb'_le hamb'_strict hwb' hbad_f
    rcases deliverBadCoin_eq_false P encPt Dh sC.base epExp Q p₁.1 T rc hbad_f with ⟨hspur_f, hcoll_f⟩
    have hsimr : SimInvC P (InvB Inv q r) ℓ Dh encPt encT qep q (r - 1) x₀
        (s_R'_of amb' rc) (s'_of amb') s_fig8' (fUpd ec Q rc) winBefore'
        (fUpd epExp (sC.base.mir.epoch Q + 2) rc) := by
      dsimp only [s_R'_of, s'_of, s_fig8', g_init, p₁, pn_new, mir', T, t]; rw [hst'_eq, hsrk']
      exact simInvC_deliver_newChain hsim hinw_Q hQ_recv hinw_other hep_other
        i pq' rc amb' hamb'_le hamb'_strict hwb' r_mir.pos hpos_mir_t v' (hsrk' ▸ hsync')
        hT_ne0' hspur_f hcoll_f hpq'
    refine
      { hsim := SimInvC.mono hsimr (fun R => InvB.mono (Nat.sub_le r 1) (hsimr.hpqInv R))
        huniq := hinv.huniq
        hkept := keptInv_recv_accept hinv.hkept Q (hsim.hst_id Q) c st' (t, i, pm_hon) hfig_hon rfl rfl
        hidx := fun wc hwc hep_wc => by
          by_cases hSQ : Party.senderOf wc.2.1.1 = Q
          · exfalso; have hsends_wc := (hsim.hhon wc hwc).2.2.1
            have hep'_Q : mir'.epoch Q = sC.base.mir.epoch Q + 1 := by
              dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
              simp [Function.update_self, hpos_mir_t, Nat.max_eq_right (Nat.le_succ _)]
            rw [hSQ, hep'_Q] at hep_wc; rw [hSQ, hep_wc, hQ_recv] at hsends_wc; cases hsends_wc
          · have hep'_ne : mir'.epoch (Party.senderOf wc.2.1.1) = sC.base.mir.epoch (Party.senderOf wc.2.1.1) := by
              dsimp only [mir', SM.GameState.accept, SM.GameState.delete]; simp [Function.update_of_ne hSQ]
            rw [hep'_ne] at hep_wc; exact hinv.hidx wc hwc hep_wc
        hsync := epochSync_recv_new P Inv Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec
          winBefore epExp hinv Q w c c hc_mem hc_sender rfl (by rw [hsim.htcur Q]; exact hepoch)
          st' (t, i, pm_hon) hfig_hon (s'_of amb').honest s_fig8' rfl (fun hw => hw) (fun _ h => h) }
  let amb' := if (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) then sC.base.amb + 1 else sC.base.amb
  let fR := fun rc => (ans, s_R'_of amb' rc)
  let fS := fun rc => (ans, (({ sC with base := s'_of amb', kept := kept' }, s_fig8', false), fUpd ec Q rc))
  have hstepSim : ∀ k, ((Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) && k == some sC.base.amb) = false →
      (p9 stepSimCEager) k (.inl (.inl (.inr (Q, w)))) (sC, s_fig8, false) ec =
        (($ᵗ BV256 : ProbComp BV256) >>= fun rc => pure (fS rc)) := fun k hk => by
    rw [stepSimCEager_deliver_of_not_stops P ℓ Dh encPt encT decT idOf lam qep k Q w
      (sC, s_fig8, false) ec (huse k) (hstops_not_amb k hk)]
    dsimp only; rw [hstepC_eq]; dsimp only [s'_of, amb']; rw [hupd_ec]; rfl
  cases hspk : (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) with
  | false =>
    have hamb_eq : amb' = sC.base.amb := by simp [amb', hspk]
    exact (p9 closeByStateCK_inr_same_amb_badCoin) q δ d₁ (remWin qep mir')
      (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore bad hbad_prob hslack fR fS
      (fun _ => rfl) hD0 (hstepR_of amb') (hstepSim none (by simp [hspk]))
      (fun idx _ => hstepSim (some idx) (by simp [hspk]))
      (fun _ => by simp [fS, s'_of, hamb_eq]) (fun _ _ => le_rfl)
      (fun rc hbad_f => ih ans (s_R'_of amb' rc) { sC with base := s'_of amb', kept := kept' }
        s_fig8' false (fUpd ec Q rc) winBefore (fUpd epExp (sC.base.mir.epoch Q + 2) rc)
        (hinv'_of amb' winBefore rc (by have := hsim.hamb; omega) (by omega)
          (hamb_eq ▸ hsim.hwinBefore) hbad_f))
  | true =>
    have hamb_eq : amb' = sC.base.amb + 1 := by simp [amb', hspk]
    exact closeByStateCK_inr_deliver_amb_badCoin (by omega) hsim.hwinBefore bad hbad_prob hslack
      fR fS (fun _ => rfl) hD0 (hstepR_of amb') (hstop_amb hspk)
      (recvPanicsW_eq_false_of P Q w sC.base hlen hparse hpan) (hstepSim none (by simp))
      (fun _ => by simp [fS, s'_of, hamb_eq]) (fun _ _ => le_rfl)
      (fun winBefore' hwb' rc hbad_f => ih ans (s_R'_of amb' rc)
        { sC with base := s'_of amb', kept := kept' } s_fig8' false (fUpd ec Q rc) winBefore'
        (fUpd epExp (sC.base.mir.epoch Q + 2) rc)
        (hinv'_of amb' winBefore' rc (by omega) (by omega) (hamb_eq ▸ hwb') hbad_f))

private theorem closeByStateCK_deliver_newChain_reject_spkAmb (hr : 0 < r)
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) Bytes} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (huse : ∀ k, simRecvUsesCoin P encT decT k Q w true (sC.base, s_fig8) = false)
    (hstops_not_amb : ∀ k, ((Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) && k == some sC.base.amb) = false →
      (p9 simRecvStops) k Q w true (sC.base, s_fig8) = false)
    (hstop_amb : (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) = true →
      ((p9 simRecvStepEager) (some sC.base.amb) Q w true (sC.base, s_fig8) ec).2.1.stopped = true)
    (hresC : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
      (some .rejected, ({ sC with base := if (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
        then { sC.base with amb := sC.base.amb + 1 } else sC.base }, s_fig8, false)))
    (ih : DelIH) :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
  cases hspk : (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) with
  | false =>
    rw [hspk] at hresC; dsimp only [Bool.false_eq_true, ↓reduceIte] at hresC
    exact closeByStateCK_deliver_reject_of_step hinv htr_mir hrcv
      (fun k => stepSimCEager_deliver_of_not_stops_same_epoch hinv.hsim.hec (huse k)
        (hstops_not_amb k (by simp [hspk])) hresC rfl) ih
  | true =>
    rw [hspk] at hresC; dsimp only [↓reduceIte] at hresC
    have hnone := stepSimCEager_deliver_of_not_stops_same_epoch hinv.hsim.hec (huse none)
      (hstops_not_amb none (by simp)) hresC rfl
    exact closeByStateCK_deliver_amb_reject hr hinv htr_mir hrcv (hstop_amb hspk)
      (recvPanicsW_eq_false_of P Q w sC.base hlen hparse hpan) hnone (ih (some .rejected))

private theorem closeByStateCK_deliver_newChain
    (hDh : Dh.Commutes) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hinj : Function.Injective encT)
    (hdum : ∀ T, encT T ≠ dummyKey) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BV256 : ProbComp BV256)] {x | Dh.dh x Dh.base = Q} ≤ δ) (hr : 0 < r)
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp)
    {r_mir : SM.Record (Plain ℓ) Bytes} (htr_mir : sC.base.mir.inTransit Q.other w = some r_mir)
    (c : Fig8C Pt) (hc_mem : (w, c) ∈ sC.base.honest) (hc_sender : Party.senderOf c.1.1 = Q.other)
    (hhonC : (sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet = false)
    (hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hepoch : c.1.1 = sC.base.mir.epoch Q + 1)
    (ih : DelIH) :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
  letI : DecidableEq PQ := Classical.decEq PQ
  have hsim := hinv.hsim; have hmeta := hsim.hmeta; have hM := libX25519Rel_model hX
  obtain ⟨⟨r_R, hr_R, hpos_R⟩, r_fig8, hr_fig8, hpos_fig8, hfwd_eq⟩ :=
    del_inTransit_sync hinj hinv htr_mir hhonC
  have hpos_mir_t : r_mir.pos.epoch = sC.base.mir.epoch Q + 1 := by
    rw [← hpos_fig8, ← hepoch]; exact inTransit_fig8_pos_epoch_eq hsim.htrans_hon hr_fig8
  rcases hsim.hhon (w, c) hc_mem with ⟨hhon_c, hc_le_M, _, _⟩
  rcases honestEntryInvC_eq_raw P (InvB Inv q r) Dh encT epExp hhon_c hparse with ⟨_, hsrk, hctr, _⟩
  rcases hhon_c with ⟨_, _, ht1, hraw_c, _, hi32, hT_c, _⟩
  rcases inWin_eq_false_of_senderOf_succ sC.base.mir Q (hepoch ▸ hc_sender) with ⟨hinw_Q, hQ_recv⟩
  let t := sC.base.mir.epoch Q + 1; let T := Dh.dh (epExp t) Dh.base
  have hsrk' : h.senderRatchetKey = encT T := by dsimp only [T, t]; rw [← hepoch]; exact hsrk
  have hT_dec : decT h.senderRatchetKey = some T := by rw [hsrk', hdec]
  have hT_ne0 : T ≠ 0 := hM.dh_ne_zero (epExp t) Dh.base hM.base_ne_zero
  have hzero_f : (decT h.senderRatchetKey == some 0) = false := by rw [hT_dec]; simp [beq_eq_false_iff_ne, hT_ne0]
  have huse : ∀ k, simRecvUsesCoin P encT decT k Q w true (sC.base, s_fig8) = false :=
    fun k => simRecvUsesCoin_of_honestC_some P encT decT k Q w true (sC.base, s_fig8) c hhonC hc_sender
  have hdec_f : decide (c.1.1 ≠ sC.base.mir.epoch Q + 1) = false := decide_eq_false (not_not.mpr hepoch)
  have hbeq_true : ∀ b : Bool, (some b == some true) = b := by decide
  let spkAmb := Q == Party.A && (sC.base.chains Q).any (·.key.isNone)
  have hstops_not_amb : ∀ k, (spkAmb && k == some sC.base.amb) = false →
      (p9 simRecvStops) k Q w true (sC.base, s_fig8) = false := fun k hk =>
    simRecvStops_eq_false_of (by
      unfold simRecvStep; dsimp only
      del_simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan, hhonC,
        Option.map_some, hfind, hbeq_true, hdec_f, hzero_f, hinw_Q,
        show (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) = spkAmb from rfl, hk]
      simp only [hT_dec]; split
      · cases spkAmb <;> simp [hmeta.hstop]
      · rw [onAnswerPure_stopped]; cases spkAmb <;> simp [hmeta.hstop])
  have hstop_amb : spkAmb = true →
      ((p9 simRecvStepEager) (some sC.base.amb) Q w true (sC.base, s_fig8) ec).2.1.stopped = true := fun hspk => by
    unfold simRecvStepEager; simp only [huse (some sC.base.amb), Bool.false_eq_true, ↓reduceIte]
    unfold simRecvStep; dsimp only
    del_simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan, hhonC,
      Option.map_some, hfind, hbeq_true, hdec_f, hzero_f, hinw_Q,
      show (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) = spkAmb from rfl,
      hspk, beq_self_eq_true, Bool.and_self]
  have hghost_all := deliver_newChain_toGhost_none_and_pos lam hX hinj hdum hid hsim Q w hlen
    hparse haddrs hspqr hpan hfind hinw_Q hQ_recv ht1 hc_le_M hsrk
  by_cases hjump : 25000 < h.counter.toNat + 1 - 1
  · have hjump0 : 25000 < h.counter.toNat := by omega
    refine closeByStateCK_deliver_newChain_reject_spkAmb hr hinv htr_mir hlen hparse hpan
      (hghost_all.1 (Or.inl hjump)) huse hstops_not_amb hstop_amb ?_ ih
    cases hspk : spkAmb <;> {
      unfold simRecvStepC simRecvStepCGen
      simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hhonC, hlen, hparse, haddrs, hspqr, hpan, hfind,
        hepoch, hzero_f, hinw_Q,
        show (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) = spkAmb from rfl, hspk, hjump0] }
  · have hjump_f : decide (25000 < h.counter.toNat + 1 - 1) = false := decide_eq_false hjump
    have hi32' : h.counter.toNat + 1 < 2 ^ 32 := by dsimp only at hi32; omega
    have hi32_f : decide (2 ^ 32 ≤ h.counter.toNat + 1) = false := decide_eq_false (by omega)
    let c' : Fig8C Pt := (c.1, c.2.1, c.2.2.1, effectiveHkdfSalt32 salt)
    have hc'_eq_raw : (((sC.base.mir.epoch Q + 1, some T), (h.counter.toNat + 1,
        ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt))) : Fig8C Pt) = c' := by
      rcases c with ⟨⟨t_c, T_c⟩, ⟨i_c, ⟨raw_c, salt_c⟩⟩⟩
      dsimp only [c', T, t] at hepoch hT_c hctr hraw_c ⊢; rw [← hepoch, ← hT_c, hctr, ← hraw_c]
    have hc'_tcur : (((s_fig8.st Q).tcur + 1, some T), (h.counter.toNat + 1,
        ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt))) = c' := by
      rw [hsim.htcur Q]; exact hc'_eq_raw
    have hghost' : ((lF8).receive (s_fig8.st Q) c' = none → ∀ rc, P.receive (s_R.st Q) w rc = none) ∧
        (∀ st' t' i' pub m, (lF8).receive (s_fig8.st Q) c' = some (st', t', i', pub, m) →
          t' = sC.base.mir.epoch Q + 1 ∧ i' = h.counter.toNat + 1) := by
      have h1 : ((sC.base.mir.epoch Q + 1, some (Dh.dh (epExp c.1.1) Dh.base)), (h.counter.toNat + 1,
          ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt))) = c' := by
        rw [hepoch]; exact hc'_eq_raw
      simpa only [h1] using hghost_all.2 hjump hi32'
    let s₁ : SimState PQ Pt ℓ := if spkAmb then { sC.base with amb := sC.base.amb + 1 } else sC.base
    have hs₁_hon : s₁.honest = sC.base.honest := by dsimp only [s₁]; split <;> rfl
    have hs₁_mir : s₁.mir = sC.base.mir := by dsimp only [s₁]; split <;> rfl
    have hstepC_base : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
        fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true none h.senderRatchetKey pq'
          (some c) (if c.2.2.2 = effectiveHkdfSalt32 salt then c else c')
          ({ sC with base := s₁ }, s_fig8, false) := by
      have hs₁_stop : ({ sC.base with amb := sC.base.amb + 1, stopped := false } : SimState PQ Pt ℓ) =
          { sC.base with amb := sC.base.amb + 1 } := congrArg (SimState.mk _ _ _ _ _ _ _) hmeta.hstop.symm
      have hx₁ : (if spkAmb = true then
            ({ sC with base := { sC.base with amb := sC.base.amb + 1, stopped := false } }, s_fig8, false)
          else (sC, s_fig8, false)) = ({ sC with base := s₁ }, s_fig8, false) := by
        dsimp only [s₁]; split <;> [rw [hs₁_stop]; rfl]
      unfold simRecvStepC simRecvStepCGen; dsimp only
      del_simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan, hhonC,
        Option.map_some, hfind, hbeq_true, hdec_f, hzero_f, hinw_Q, hjump_f, hi32_f,
        show (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) = spkAmb from rfl]
      simp only [hT_dec]; rw [hx₁]; simp only [hc'_eq_raw]
    by_cases hsalt : c.2.2.2 = effectiveHkdfSalt32 salt
    · have hc'_eq_c : c' = c := by dsimp only [c']; rw [← hsalt]
      have hstepC_sm : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
          (let z := deliverPure lF8 SM.Config.h1 Q c s_fig8
           let kept' := match z.1 with
             | some (.accepted _ _ _) => fUpd sC.kept Q (Kept.recv (fig := lF8) (fs := lFS25) c (sC.kept Q))
             | _ => sC.kept
           let a := onAnswerPure qep Q w true none h.senderRatchetKey pq' z.1 s₁
           (a.1, ({ sC with base := a.2, kept := kept' }, z.2, false))) := by
        rw [hstepC_base]; simp only [hsalt, ↓reduceIte]; unfold fwdCPure
        simp only [show decide (c ≠ c) = false from decide_eq_false (not_not.mpr rfl),
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hfwd_s₁ : fwdPure lF8 3 (qep + 1) SM.Config.h1 s₁ Q c s_fig8 = deliverPure lF8 SM.Config.h1 Q c s_fig8 := by
          dsimp only [s₁]; split <;> exact hfwd_eq lF8 3 (qep + 1) SM.Config.h1
        change (let z := fwdPure lF8 3 (qep + 1) SM.Config.h1 s₁ Q c s_fig8
          let kept' := match z.1 with
            | some (.accepted _ _ _) => fUpd sC.kept Q (Kept.recv (fig := lF8) (fs := lFS25) c (sC.kept Q))
            | _ => sC.kept
          let a := onAnswerPure qep Q w true none h.senderRatchetKey pq' z.1 s₁
          (a.1, ({ sC with base := a.2, kept := kept' }, z.2, false))) = _
        rw [hfwd_s₁]
      cases hfig : (lF8).receive (s_fig8.st Q) c with
      | none =>
        have hdel : deliverPure lF8 SM.Config.h1 Q c s_fig8 = (some .rejected, s_fig8) := by
          unfold deliverPure
          simp only [hmeta.hwin_fig8, Bool.false_eq_true, ↓reduceIte, hr_fig8, hfig, SM.Config.h1, Bool.false_and]
        refine closeByStateCK_deliver_newChain_reject_spkAmb hr hinv htr_mir hlen hparse hpan
          (hghost'.1 (hc'_eq_c.symm ▸ hfig)) huse hstops_not_amb hstop_amb ?_ ih
        rw [hstepC_sm, hdel]; rfl
      | some val =>
        rcases val with ⟨st', t', i', pub, m⟩
        obtain ⟨ht', hi'⟩ := hghost'.2 st' t' i' pub m (hc'_eq_c.symm ▸ hfig); subst ht' hi'
        refine closeByStateCK_deliver_newChain_accept_core hX hinj hdum hid hS hq32 hδ hr hinv htr_mir
          hr_R hpos_R hpos_mir_t c hc_mem hc_sender hlen hparse haddrs hspqr hpan hfind hepoch hjump
          c st' (sC.base.mir.epoch Q + 1) (h.counter.toNat + 1) pub m (pub, m)
          (hc'_tcur.trans hc'_eq_c) hfig hfig huse hstops_not_amb hstop_amb ?_ ih
        rw [hstepC_sm]
        have hdel : deliverPure lF8 SM.Config.h1 Q c s_fig8 =
            (some (.accepted (sC.base.mir.epoch Q + 1) (h.counter.toNat + 1)
              (if sC.base.mir.chall.contains r_mir.pos then none else some (pub, m))),
             s_fig8.accept Q st' r_mir.pos) := by
          unfold deliverPure
          simp only [hmeta.hwin_fig8, Bool.false_eq_true, ↓reduceIte, hr_fig8, hfig, SM.Config.h1,
            Bool.false_and, hpos_fig8, hmeta.hchall_fig8]
        rw [hdel]; unfold onAnswerPure onAcceptPure
        cases hspk : spkAmb <;> cases hch : sC.base.mir.chall.contains r_mir.pos <;>
          simp only [s₁, spkAmb, hspk, htr_mir, hch, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> rfl
    · have hc_ne_c' : decide (c ≠ c') = true :=
        decide_eq_true (fun hcc' => hsalt (congrArg (fun z : Fig8C Pt => z.2.2.2) hcc'))
      have hstepC_mis : (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
          fwdCPure P ℓ Dh encPt encT idOf lam qep true Q w true none h.senderRatchetKey pq'
            (some c) c' ({ sC with base := s₁ }, s_fig8, false) := by
        rw [hstepC_base]; simp only [hsalt, ↓reduceIte]
      cases hsafe : sC.base.mir.safeInj 3 with
      | true =>
        obtain ⟨hfwd_c', hguard_fig8⟩ :=
          deliver_saltMismatch_safe_fwd Q hinv c c' hc_mem rfl rfl hsalt hsafe
        have hstepC_fwd : ∀ s_fig8', injectPure lF8 3 (qep + 1) SM.Config.h1 Q c' s_fig8 = (some .rejected, s_fig8') →
            (p9 simRecvStepC) Q w true (sC, s_fig8, false) =
              (some .rejected, ({ sC with base := s₁ }, s_fig8', false)) := by
          intro s_fig8' hinj_f; rw [hstepC_mis]; unfold fwdCPure
          simp only [hs₁_mir, hsafe, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          change (let z := fwdPure lF8 3 (qep + 1) SM.Config.h1 s₁ Q c' s_fig8
                  let kept' := match z.1 with
                    | some (.accepted _ _ _) => fUpd sC.kept Q (Kept.recv (fig := lF8) (fs := lFS25) c' (sC.kept Q))
                    | _ => sC.kept
                  let a := onAnswerPure qep Q w true none h.senderRatchetKey pq' z.1 s₁
                  (a.1, ({ sC with base := a.2, kept := kept' }, z.2, false))) = _
          rw [hfwd_c' s₁ hs₁_hon, hinj_f]; rfl
        cases hfig : (lF8).receive (s_fig8.st Q) c' with
        | none =>
          exact closeByStateCK_deliver_newChain_reject_spkAmb hr hinv htr_mir hlen hparse hpan
            (hghost'.1 hfig) huse hstops_not_amb hstop_amb
            (hstepC_fwd s_fig8 (by unfold injectPure; simp [hguard_fig8, hfig])) ih
        | some val =>
          rcases val with ⟨st', t', i', pub, m⟩
          obtain ⟨ht', hi'⟩ := hghost'.2 st' t' i' pub m hfig; subst ht' hi'
          have hnot_gt_fig8 : ¬ ((qep + 1) + 1 < sC.base.mir.epoch Q + 1) := by have := hsim.hep_le Q; omega
          have htriv_fig8 : s_fig8.trivial 3 ⟨Q.other, sC.base.mir.epoch Q + 1, h.counter.toNat + 1⟩ = false := by
            rw [hmeta.trivial_fig8]; exact trivial_false_of_newChain_inject hsafe hsim.hcomp Q _ (Nat.le_succ _)
          let s_fig8' := { s_fig8 with win := true }
          have hinj_f : injectPure lF8 3 (qep + 1) SM.Config.h1 Q c' s_fig8 = (some .rejected, s_fig8') := by
            unfold injectPure
            simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig, hnot_gt_fig8, htriv_fig8, SM.Config.h1]; rfl
          exact (p9 closeByStateCK_inr_fig8_win) q δ (.inl (.inl (.inr (Q, w)))) E s_R sC
            { sC with base := s₁ } s_fig8 s_fig8' false false ec ec winBefore (some .rejected)
            (stepSimCEager_deliver_of_not_stops_same_epoch hsim.hec (huse none)
              (hstops_not_amb none (by simp)) (hstepC_fwd s_fig8' hinj_f) (by dsimp only; rw [hs₁_mir])) rfl
      | false =>
        exact closeByStateCK_deliver_saltMismatch_unsafe hDh hX hid hinv htr_mir c c' hc_mem hc_sender
          rfl rfl rfl hc_ne_c' hsafe hs₁_mir hstepC_mis (huse none) (hstops_not_amb none (by simp))
          (fun hfig' hresC => closeByStateCK_deliver_newChain_reject_spkAmb hr hinv htr_mir hlen hparse hpan
            (hghost'.1 hfig') huse hstops_not_amb hstop_amb hresC ih)
          fun st' t' i' pub m pm heval hfig' hfig => by
            obtain ⟨ht', hi'⟩ := hghost'.2 st' t' i' pub m hfig'; subst ht' hi'
            refine closeByStateCK_deliver_newChain_accept_core hX hinj hdum hid hS hq32 hδ hr hinv htr_mir
              hr_R hpos_R hpos_mir_t c hc_mem hc_sender hlen hparse haddrs hspqr hpan hfind hepoch hjump
              c' st' (sC.base.mir.epoch Q + 1) (h.counter.toNat + 1) pub m pm hc'_tcur hfig' hfig
              huse hstops_not_amb hstop_amb ?_ ih
            rw [hstepC_mis]; unfold fwdCPure deliverPure onAcceptPure
            simp only [hc_ne_c', hs₁_mir, hsafe, Bool.not_false, Bool.and_self, ↓reduceIte,
              show predictReceiveWithSnapshots (fig := lF8) (fs := lFS25) P { sC with base := s₁ } Q w c c' =
                some (some (sC.base.mir.epoch Q + 1, h.counter.toNat + 1, pub, m)) from heval,
              hmeta.hwin_fig8, Bool.false_eq_true, hr_fig8, hfig, SM.Config.h1, Bool.false_and,
              hpos_fig8, hmeta.hchall_fig8, htr_mir]
            cases hspk : spkAmb <;> cases hch : sC.base.mir.chall.contains r_mir.pos <;>
              simp [s₁, spkAmb, hspk, hch, hmeta.hstop]

private theorem closeByStateCK_deliver_dispatch
    (hDh : Dh.Commutes) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (hinj : Function.Injective encT)
    (hdum : ∀ T, encT T ≠ dummyKey) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BV256 : ProbComp BV256)] {x | Dh.dh x Dh.base = Q} ≤ δ) (hr : 0 < r)
    (hinv : SInvX q r x₀ s_R sC s_fig8 ec winBefore epExp) (ih : DelIH) :
    CBK q δ (.inl (.inl (.inr (Q, w)))) E s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  cases htr_mir : sC.base.mir.inTransit Q.other w with
  | none =>
    have htr_R : s_R.inTransit Q.other w = none :=
      Option.isNone_iff_eq_none.mp (by rw [hmeta.inTransit_R_isNone Q.other w, htr_mir]; rfl)
    have hresC : (p9 simRecvStepC) Q w true (sC, s_fig8, false) = (none, (sC, s_fig8, false)) := by
      unfold simRecvStepC simRecvStepCGen; simp [hmeta.hstop, hmeta.hwin_mir, htr_mir]
    have hstep : ∀ k, (p9 stepSimCEager) k (.inl (.inl (.inr (Q, w)))) (sC, s_fig8, false) ec =
        pure (none, ((sC, s_fig8, false), ec)) := fun k =>
      stepSimCEager_deliver_of_not_stops_same_epoch hinv.hsim.hec
        (by unfold simRecvUsesCoin; simp [JointC.sim, hmeta.hstop, hmeta.hwin_mir, htr_mir])
        (simRecvStops_eq_false_of (by unfold simRecvStep; simp [JointC.sim, hmeta.hstop, hmeta.hwin_mir, htr_mir]))
        hresC rfl ((p9 evictStopsC_of_res_amb) true k Q w true _ _ hresC rfl)
    exact (p9 closeByStateCK_inr_same_amb_pure) q δ (.inl (.inl (.inr (Q, w)))) E s_R s_R sC sC
      s_fig8 s_fig8 false false ec ec winBefore none
      (stepR_deliver_D0_eq_R1Inj P ℓ encPt decT encT lam qep Q w s_R)
      (stepR_deliver_R1Inj_none P ℓ encPt decT encT lam qep Q w s_R hmeta.hwin_R htr_R)
      (hstep none) (fun idx _ => hstep (some idx)) rfl le_rfl
      (ih none s_R sC s_fig8 false ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))
  | some r_mir =>
    rcases deliver_inTransit_mem hmeta
      (fun r hr => ⟨(hinv.hsim.htrans_hon r hr).1, (hinv.hsim.htrans_hon r hr).2.1⟩)
      Q w htr_mir with ⟨c, hc_mem, hc_sender⟩
    rcases (hinv.hsim.hhon (w, c) hc_mem).1 with
      ⟨_, hlen, _, _, _, _, _, h, body, hparse, _, _, _, haddrs_other, _⟩
    have haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true := by
      rw [hc_sender, show Q.other.other = Q by cases Q <;> rfl] at haddrs_other; exact haddrs_other
    have hhonC := honestC_eq_some_of_memC P (InvB Inv q r) Dh encT hinj epExp
      (max (maxActiveEp sC.base.mir .A) (maxActiveEp sC.base.mir .B)) sC.base hinv.huniq Q w c
      hc_mem hc_sender (fun wc hwc => ⟨(hinv.hsim.hhon wc hwc).1, (hinv.hsim.hhon wc hwc).2.1⟩)
      hinv.hsim.hcoll
    have hparty : (s_R.st Q).party = Q := by
      rw [hinv.hsim.hst_R Q]
      exact expectedGhost_party P Dh encPt (encT (Dh.dh x₀ Dh.base)) sC.base Q (s_fig8.st Q) (ec Q)
    have hpq : (s_R.st Q).session.pqRatchetState = sC.base.pq Q := by
      rw [hinv.hsim.hst_R Q]
      exact expectedGhost_pqRatchetState P Dh encPt (encT (Dh.dh x₀ Dh.base)) sC.base Q (s_fig8.st Q) (ec Q)
    cases hpan : P.spqr.recvPanics (sC.base.pq Q) h.pqRatchet with
    | true =>
      exact closeByStateCK_deliver_reject_of_step hinv htr_mir
        (fun rc => receive_eq_none_of_spqr_panic hparty hlen hparse (hpq ▸ hpan) rc)
        (fun k => stepSimCEager_deliver_of_recvPanics hinv.hsim.hec (recvPanicsW_eq_true_of hlen hparse haddrs hpan)
          (by unfold simRecvStepC simRecvStepCGen; simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hpan])) ih
    | false =>
    cases hspqr : P.spqr.recv (sC.base.pq Q) h.pqRatchet with
    | error e_pq =>
      exact closeByStateCK_deliver_reject_same hinv htr_mir
        (fun rc => receive_eq_none_of_spqr_error P Q (s_R.st Q) hparty w hlen h body hparse e_pq (hpq ▸ hspqr) rc)
        (fun k => by unfold simRecvUsesCoin; simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan])
        (fun k => by unfold simRecvStep; simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan])
        (by unfold simRecvStepC simRecvStepCGen; simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan]) ih
    | ok val_pq =>
      rcases val_pq with ⟨pq', salt⟩
      cases hfind : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
      | some ci =>
        exact closeByStateCK_deliver_known hDh hX hdec hinj hid hS hinv htr_mir c hc_mem hc_sender
          hhonC hlen hparse haddrs hspqr hpan hfind ih
      | none =>
        by_cases hepoch : c.1.1 = sC.base.mir.epoch Q + 1
        · exact closeByStateCK_deliver_newChain hDh hX hdec hinj hdum hid hS hq32 hδ hr hinv htr_mir
            c hc_mem hc_sender hhonC hlen hparse haddrs hspqr hpan hfind hepoch ih
        · by_cases hsalt : c.2.2.2 = effectiveHkdfSalt32 salt
          · exact closeByStateCK_deliver_reject_same hinv htr_mir
              (evicted_saltMatch_receive_none hX hinj hinv.hsim hc_mem hc_sender hlen hparse haddrs
                hspqr hfind hepoch hsalt)
              (fun k => simRecvUsesCoin_of_honestC_some P encT decT k Q w true (sC.base, s_fig8) c hhonC hc_sender)
              (fun k => by unfold simRecvStep; simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan, hfind, hhonC, hepoch])
              (by unfold simRecvStepC simRecvStepCGen; simp [hmeta.hstop, hmeta.hwin_mir, htr_mir, hlen, hparse, haddrs, hspqr, hpan, hfind, hhonC, hepoch, hsalt]) ih
          · exact closeByStateCK_evictedMismatch (isDel := true) hX hdec hinj hdum hid hr hinv
              (by dsimp only [recvGuard]; rw [htr_mir]; rfl) hc_mem hhonC hlen hparse haddrs
              hspqr hpan hfind hepoch hsalt ih

end DeliverInternals

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

/-- Closes one `deliver` step of the C coupling by dispatching across `simRecvStepCGen` cases. -/
theorem closeByStateCK_deliver_step (P : Params PQ PQC) (Inv : ℕ → PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun BV256 Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r : ℕ) (hS : SpqrCLocal P.spqr q Inv) (hq32 : q < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BV256 : ProbComp BV256)] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (hr : 0 < r) (Q : Party) (w : Bytes)
    (E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ)))) (x₀ : BV256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) Bytes)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BV256) (winBefore : ℕ → Bool) (epExp : ℕ → BV256)
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore' epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore') :
    CloseByStateCK P ℓ Dh encPt encT decT idOf lam qep q δ (.inl (.inl (.inr (Q, w)))) E
      s_R sC s_fig8 false ec winBefore :=
  closeByStateCK_deliver_dispatch hDh hX hdec hinj hdum hid hS hq32 hδ hr hinv ih

end CryptoGames.LibsignalSM.Proofs.Refinement
