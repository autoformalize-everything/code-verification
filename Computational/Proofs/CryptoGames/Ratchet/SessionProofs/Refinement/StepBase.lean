/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Simulation -- proof-setup: allow-public-import

/-!
# Base `CloseByState` combinators for the refinement

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Defines the per-step coupling predicate `CloseByState` and generic step-reduction combinators for
`libsignal_refines`.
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
local macro "EC" : term => `(Party → BitVec 256)
local macro "GhostGS" pq:term:max l:term:max : term =>
  `(SM.GameState (GhostState $pq) (Plain $l) (List (BitVec 8)))
local macro "Fig8GS" pt:term:max l:term:max : term =>
  `(SM.GameState (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l) (Fig8C $pt))
local macro "SMSpec" pq:term:max l:term:max pqc:term:max : term =>
  `(SM.spec (GhostState $pq) (Plain $l) $pqc (List (BitVec 8)))
local macro "SMAdv" pq:term:max l:term:max pqc:term:max a:term:max : term =>
  `(SM.AdversaryComp (GhostState $pq) (Plain $l) $pqc (List (BitVec 8)) $a)
local macro "sessSch" P:term:max l:term:max encPt:term:max lam:term:max : term =>
  `(libsignalSessionScheme $P $l $encPt $lam)
local macro "cfgD0" P:term:max decT:term:max encT:term:max : term =>
  `(configEpoch0Distinguisher (ratchetKeyAdmissible ($P).codec $decT $encT))
local macro "cfgR1" P:term:max decT:term:max encT:term:max : term =>
  `(configR1OnCurve (ratchetKeyAdmissible ($P).codec $decT $encT))

section StepR
variable (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q r : ℕ)

theorem stepR_D0_eq_of_simInv (x₀ : BV256) (q_sm : (SMSpec PQ ℓ PQC).Domain)
    (s_R : GhostGS PQ ℓ) (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : EC) (winBefore : ℕ → Bool) (epExp : ℕ → BV256)
    (hinv : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hq : ∀ Qw, q_sm ≠ .inl (.inr Qw)) :
    stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R := by
  refine stepR_configD0_eq_configR1Inj P ℓ encPt lam (ratchetKeyAdmissible P.codec decT encT) qep q_sm s_R hq ?_
  intro h10; rw [hinv.hmeta.hepoch_R] at h10; rw [hinv.hst_R .A, expectedGhost_chainEpochs]
  exact chainsEpochInvA_contains_zero_false hinv.hchainsA h10

end StepR

section CloseByStateSec
variable {α γ : Type} (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (δ : ℝ≥0∞) (post : α → Bool)

local notation "GGS" => GhostGS PQ ℓ
local notation "F8GS" => Fig8GS Pt ℓ
local notation "SPec" => SMSpec PQ ℓ PQC
local notation "SAdv" => SMAdv PQ ℓ PQC α
local notation "sR1" => stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT))
local notation "sD0" => stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT))
local notation "stepE" => stepSimEager P ℓ Dh encPt encT decT idOf lam qep
local notation "runE" => runSimEager P ℓ Dh encPt encT decT idOf lam qep
local notation "winAt" => runWinAt P ℓ Dh encPt encT decT idOf lam qep
local notation "ssl" => stepSlack P encPt Dh q qep δ
local macro "qInl" u:term:max : term => `(liftM (OracleSpec.query (spec := unifSpec + SPec) (.inl $u)))
local macro "qInr" q:term:max : term => `(liftM (OracleSpec.query (spec := unifSpec + SPec) (.inr $q)))

/-- Relational state-coupling predicate comparing remaining `libsignalSessionScheme` and `lFig8`
executions within `CloseByRefines`. -/
@[expose] def CloseByState (oa : SAdv) (s_R : GGS) (s : SimState PQ Pt ℓ) (s_fig8 : F8GS)
    (ec : EC) (winBefore : ℕ → Bool) : Prop :=
  CloseByRefines (q + 1) (ssl (remWin qep s.mir))
    (runRCont (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) oa s_R >>= fun z => pure (post z.1 || z.2.win))
    (runE none oa (s, s_fig8) ec >>= fun z => pure (post z.1 || z.2.1.2.win))
    (winAt oa (s, s_fig8) ec winBefore)
    (runRCont (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) oa s_R >>=
      fun z => pure ((decide (0 < z.2.maxAcc .A 0) || z.2.win) && !(z.2.corrs.contains (.B, 0))))

local notation "CBS" => CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post

theorem closeByState_pure (a : α) (s_R : GGS) (s : SimState PQ Pt ℓ) (s_fig8 : F8GS)
    (ec : EC) (winBefore : ℕ → Bool) (hwin_R : s_R.win = false) (hwin_fig8 : s_fig8.win = false) :
    CBS (pure a) s_R s s_fig8 ec winBefore := by
  unfold CloseByState; rw [runRCont_pure, runSimEager_pure]; simp only [pure_bind, hwin_R, hwin_fig8]
  exact closeByRefines_of_eq (q + 1) rfl

theorem closeByState_inl_bind (u : unifSpec.Domain) (cont : unifSpec.Range u → SAdv)
    (s_R : GGS) (s : SimState PQ Pt ℓ) (s_fig8 : F8GS) (ec : EC) (winBefore : ℕ → Bool)
    (h : ∀ x, CBS (cont x) s_R s s_fig8 ec winBefore) :
    CBS (qInl u >>= cont) s_R s s_fig8 ec winBefore := by
  unfold CloseByState
  refine closeByRefines_congr_all (by simp only [runRCont_inl_bind, bind_assoc])
    (by simp only [runSimEager_inl_bind, bind_assoc])
    (fun idx _ => evalDist_runWinAt_inl_bind P ℓ Dh encPt encT decT idOf lam qep u cont (s, s_fig8) ec winBefore idx)
    (by simp only [runRCont_inl_bind, bind_assoc])
    (closeByRefines_bind (q + 1) (ssl (remWin qep s.mir))
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) h)

theorem closeByState_inr_same_amb_pure (q_sm : (SPec).Domain) (cont : (SPec).Range q_sm → SAdv)
    (s_R s_R' : GGS) (s s' : SimState PQ Pt ℓ) (s_fig8 s_fig8' : F8GS)
    (ec ec' : EC) (winBefore : ℕ → Bool) (ans : (SPec).Range q_sm)
    (hD0 : sD0 q_sm s_R = sR1 q_sm s_R) (hstepR : sR1 q_sm s_R = pure (ans, s_R'))
    (hstepSim : stepE none q_sm (s, s_fig8) ec = pure (ans, ((s', s_fig8'), ec')))
    (hstepWin : ∀ idx, ¬ idx < s.amb → stepE (some idx) q_sm (s, s_fig8) ec = pure (ans, ((s', s_fig8'), ec')))
    (hamb : s'.amb = s.amb) (hrem : remWin qep s'.mir ≤ remWin qep s.mir)
    (hcont : CBS (cont ans) s_R' s' s_fig8' ec' winBefore) :
    CBS (qInr q_sm >>= cont) s_R s s_fig8 ec winBefore := by
  unfold CloseByState
  refine closeByRefines_congr_all (by simp only [runRCont_inr_bind, hstepR, pure_bind])
    (by simp only [runSimEager_inr_bind, hstepSim, pure_bind])
    (fun idx _ => evalDist_runWinAt_inr_same_amb_pure P ℓ Dh encPt encT decT idOf lam qep
      q_sm cont (s, s_fig8) ec ans (s', s_fig8') ec' hamb hstepWin winBefore idx)
    (by simp only [runRCont_inr_bind, hD0, hstepR, pure_bind])
    (closeByRefines_mono_d (stepSlack_mono P encPt Dh q qep δ hrem) hcont)

theorem closeByState_inr_same_amb_bind (q_sm : (SPec).Domain) (cont : (SPec).Range q_sm → SAdv)
    (s_R : GGS) (s : SimState PQ Pt ℓ) (s_fig8 : F8GS) (ec : EC) (winBefore : ℕ → Bool)
    (N : ProbComp γ) (fR : γ → (SPec).Range q_sm × GGS)
    (fS : γ → (SPec).Range q_sm × ((SimState PQ Pt ℓ × F8GS) × EC))
    (hans : ∀ x, (fR x).1 = (fS x).1)
    (hD0 : sD0 q_sm s_R = sR1 q_sm s_R) (hstepR : sR1 q_sm s_R = N >>= fun x => pure (fR x))
    (hstepSim : stepE none q_sm (s, s_fig8) ec = N >>= fun x => pure (fS x))
    (hstepWin : ∀ idx, ¬ idx < s.amb → stepE (some idx) q_sm (s, s_fig8) ec = N >>= fun x => pure (fS x))
    (hamb : ∀ x, (fS x).2.1.1.amb = s.amb) (hrem : ∀ x, remWin qep (fS x).2.1.1.mir ≤ remWin qep s.mir)
    (hcont : ∀ x, CBS (cont (fS x).1) (fR x).2 (fS x).2.1.1 (fS x).2.1.2 (fS x).2.2 winBefore) :
    CBS (qInr q_sm >>= cont) s_R s s_fig8 ec winBefore := by
  unfold CloseByState
  refine closeByRefines_congr_all (by simp only [runRCont_inr_bind, hstepR, bind_assoc, pure_bind, hans])
    (by simp only [runSimEager_inr_bind, hstepSim, bind_assoc, pure_bind])
    (fun idx _ => evalDist_runWinAt_inr_same_amb_bind P ℓ Dh encPt encT decT idOf lam qep
      q_sm cont (s, s_fig8) ec N fS hamb hstepWin winBefore idx)
    (by simp only [runRCont_inr_bind, hD0, hstepR, bind_assoc, pure_bind, hans])
    (closeByRefines_bind (q + 1) (ssl (remWin qep s.mir)) N
      fun x => closeByRefines_mono_d (stepSlack_mono P encPt Dh q qep δ (hrem x)) (hcont x))

end CloseByStateSec

end CryptoGames.LibsignalSM.Proofs.Refinement
