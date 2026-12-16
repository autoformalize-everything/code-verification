/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4Base  -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.HndlInSec
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
public import Computational.Proofs.Hndl.Pqxdh.Hop4Base  -- proof-setup: allow-public-import
import Computational.Proofs.Tactics
import VCVio.EvalDist.Monad.Basic

/-!
# Active Creation-Order HNDL Security: Hop 4 Zero-Bias & Master Bound (`ActiveHops4`)

Untrusted, proof-side only (`std3` axioms only). Completes the active creation-order post-quantum
HNDL handshake security reduction with **zero `badCt` / zero `InSecKemShCr`**:

1. **Factor-of-1 abort-on-bad bias reduction & early-abort rich simulator (§1).**
2. **Deferred `secb`-independent simulator `activeDefStep` / `simAbortDef` & modular single-step
   commutation (`FillCtx`, `fill_step_init`, `fill_step_acc`, `fill_step_test`, `fill_step_reveal`,
   `fill_step_commute`) (§2).**
3. **Hop 4 final bound (`active_hop4_prf_final_bound`, §3).**
4. **Master 3-mode active security theorem (`hndlMode_security_active`) & 3 mode corollaries
   (`keyInd1KeyHndl_le_active`, `keyInd1KeyHybrid_le_active`, `compCliHndl_le_active`, §4).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open MeasureTheory (Measure measure_ne_top)
open OracleComp.ProgramLogic (wp wp_pure wp_bind wp_add wp_mono wp_mono_of_support)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey HandshakeHdr
  KemDeltaCorrect KeyIndAdversary KeyIndQuery KeyIndResponse PreKeyBundleInput Primitives
  QueryBudget SessionId Setup activeSendCount activeSpkCount buildSecrets
  keyIndSpec sampleBytes32 sampleDRKey96 sampleKemKeyGen sampleRandom64 word256ToBytes)
open _root_.SignalPqxdh.Hndl (HkdfPrf KemIndCca KeyInd1KeyHndl)
open _root_.SignalPqxdh.Security (kemDecapsFailureTerm)
open _root_.SignalPqxdh.Security.Abstract (KeyInd1KeyHybrid
  pqxdhHndlKeyIndAdvantageBoundActiveδ pqxdhHndlKeyIndBoundActive)
open Computational.Proofs.GameHop.Advantage (boolBias_le_add_two_mul_boolDist boolBias_uniformBool)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support evalDistEq_uniformBool_beq)
open Computational.Proofs.Hndl.Pqxdh.Hop4Base (evalDistEq_bind_bind_swap evalDistEq_bind_const
  fillList fillList_congr_known fillList_cons_fresh fillList_cons_known
  fillList_find?_eq_none_of_not_mem fillList_find?_isSome_of_mem fillList_find?_of_known
  fillList_keys fillList_update_known)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (evalDist_bind_true_eq_wp
  evalDist_pure_true_eq_ite)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (activeMSend activeMSpk)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (ActiveCoreState ActiveInitSess
  ActiveKemSlot ActiveOpk ActivePKeys ActivePrfEntry ActiveRespSess ActiveSpk DhTuple activeAcceptCore
  activeAllTestedClean activeAllTestedCleanMode activeCheckBundleProv activeDispatch
  activeFindHonestPrin activeFindPrfCache activeFirstSlot activeInitiateCore
  activeIsHonestUncorrupted activeKoskBundleOk activeKoskSenderOk activeResolveSigPk
  dslHkdfPrfAdv dslKemCcaAdv genNormalSlotsLean)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops0 (activeKemHybridExp activePrfHybridExp
  evalDist_hndlModeExp_eq_activeKemHybrid0 hndlModeExp hndlModeExp_eq_compCliHndl
  hndlModeExp_eq_keyInd1KeyHndl hndlModeExp_eq_keyInd1KeyHybrid
  hndlMode_boolBias_eq_zero_of_M_eq_zero)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops23 (active_hop2_kemCca_bound
  active_hop3_hkdfPrf_bound evalDist_activeKemHybridM_eq_activePrfHybrid0)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4Base (ActiveTag Hop4Meta RichInv
  activePrfRichImpl activePrfRichRun activePrfRichStep activePrfRichStep_preserves_richInv
  backward_partner_tag evalDist_activePrfHybridM_eq_rich find?_eq_some_of_mem_map_nodup
  forward_partner_tag forward_partner_tag_of_tag init_pKeys_inj init_tag_inj
  init_tag_isSome_of_pqspkHon isDeadRich isDeadRich_empty isDeadRich_imp_bad_or_unclean
  isDeadRich_mono mem_unique_of_map_nodup pr_rich_badDh2_le pr_rich_badPk_le querySid?
  resp_pKeys_inj resp_tag_inj richAccPlug richEvalSlot richGenKem richInitPlug richInv_empty)

/-! ## §1. Factor-of-1 Abort-on-Bad Lemma & Early-Abort Rich Simulator -/

/-- If aborting `out` to a uniform coin whenever `bad` holds yields `boolBias = 0`, then
`𝒟[mx >>= out].boolBias ≤ Pr[bad]` (exact factor `1`, no factor `2` loss). -/
private theorem boolBias_le_pr_bad_of_aborted_zero {α : Type} (mx : ProbComp α)
    (bad : α → Bool) (out : α → ProbComp Bool)
    (hZero : 𝒟[mx >>= fun a => if bad a then $ᵗ Bool else out a].boolBias = 0) :
    𝒟[mx >>= out].boolBias ≤ 𝒟[mx >>= fun a => pure (bad a)] {true} := by
  set μ := 𝒟[mx >>= out]
  set ν := 𝒟[mx >>= fun a => if bad a then $ᵗ Bool else out a]
  have hNuHalf : ν {true} = 1 / 2 := by
    rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure ν] at hZero
    have hAbs : ENNReal.absDiff (ν {true}) (1 / 2) = 0 :=
      (mul_eq_zero.mp hZero).resolve_left (by simp)
    obtain ⟨h1, h2⟩ := add_eq_zero.mp hAbs
    exact le_antisymm (tsub_eq_zero_iff_le.mp h1) (tsub_eq_zero_iff_le.mp h2)
  have hTwoHalf : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hOneEq : (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := by rw [← two_mul, hTwoHalf]
  have hWpHalf : wp mx (fun a => (1 / 2 : ℝ≥0∞) * (if bad a then 1 else 0)) =
      (1 / 2 : ℝ≥0∞) * 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    rw [evalDist_bind_true_eq_wp, show (fun a => (1 / 2 : ℝ≥0∞) * (if bad a then 1 else 0)) =
      (fun a => 𝒟[(pure (bad a) : ProbComp Bool)] {true} * (1 / 2 : ℝ≥0∞)) from
      funext fun a => by rw [evalDist_pure_true_eq_ite, mul_comm],
      OracleComp.ProgramLogic.wp_const_mul, mul_comm]
  have hBound : ∀ (swap : Bool),
      (if swap then 1 / 2 else μ {true}) ≤
        (if swap then μ {true} else 1 / 2) + (1 / 2) * 𝒟[mx >>= fun a => pure (bad a)] {true} := fun swap => by
    cases swap <;>
      (simp only [Bool.false_eq_true, ↓reduceIte]; nth_rw 1 [← hNuHalf]; rw [← hWpHalf]
       simp only [μ, ν, evalDist_bind_true_eq_wp, ← wp_add]; refine wp_mono mx fun a => ?_
       cases bad a
       · simp
       · simp only [↓reduceIte, mul_one, show 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 by simp]
         first | (rw [← hOneEq]; exact MeasureTheory.measure_le_one _ _) | exact le_add_self)
  have hDiff : ENNReal.absDiff (μ {true}) (1 / 2) ≤
      (1 / 2) * 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    unfold ENNReal.absDiff
    rcases le_total (μ {true}) (1 / 2) with hLe | hGe
    · rw [tsub_eq_zero_of_le hLe, zero_add]
      exact tsub_le_iff_left.mpr (by simpa [add_comm] using hBound true)
    · rw [tsub_eq_zero_of_le hGe, add_zero]
      exact tsub_le_iff_left.mpr (by simpa [add_comm] using hBound false)
  rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure μ]
  calc 2 * ENNReal.absDiff (μ {true}) (1 / 2)
      ≤ 2 * ((1 / 2) * 𝒟[mx >>= fun a => pure (bad a)] {true}) := mul_le_mul' le_rfl hDiff
    _ = 𝒟[mx >>= fun a => pure (bad a)] {true} := by rw [← mul_assoc, hTwoHalf, one_mul]

private theorem pr_or_le_add {α : Type} (mx : ProbComp α) (p q : α → Bool) :
    𝒟[mx >>= fun a => pure (p a || q a)] {true} ≤
      𝒟[mx >>= fun a => pure (p a)] {true} + 𝒟[mx >>= fun a => pure (q a)] {true} := by
  simp only [evalDist_bind_true_eq_wp, ← wp_add]
  refine wp_mono mx fun a => ?_
  simp only [evalDist_pure_true_eq_ite]
  cases p a <;> cases q a <;> simp

private def richOutcome {S : Setup} (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) (secb : Bool) :
    ProbComp (Option Bool) := do
  let (b', finalSt, finalMeta) ←
    (simulateQ (activePrfRichImpl P (activeMSend S b) roMode allowRevealDh) A.run).run
      (ActiveCoreState.empty S secb, Hop4Meta.empty S)
  if finalMeta.badPk || finalMeta.badDh2 || !activeAllTestedClean hybridCheck finalSt then
    pure none
  else
    pure (some b')

private def simAbortRich {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh hybridCheck : Bool) :
    OracleComp (unifSpec + keyIndSpec S) Bool → ActiveCoreState S → Hop4Meta S →
    ProbComp (Option Bool)
  | .pure b', st, m =>
      if isDeadRich st m || !activeAllTestedClean hybridCheck st then pure none else pure (some b')
  | .queryBind q k, st, m =>
      match q with
      | .inl u =>
          (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v =>
            simAbortRich P M_send roMode allowRevealDh hybridCheck (k v) st m
      | .inr kq =>
          (activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>= fun ((r, st'), m') =>
            if isDeadRich st' m' then pure none
            else simAbortRich P M_send roMode allowRevealDh hybridCheck (k r) st' m'

private theorem evalDistEq_simulateQ_eq_simAbortRich {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : ActiveCoreState S) (m : Hop4Meta S)
    (hInv : RichInv P M_send st m) :
    ((simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) oa).run (st, m) >>=
      fun (b', finalSt, finalMeta) =>
        if finalMeta.badPk || finalMeta.badDh2 || !activeAllTestedClean hybridCheck finalSt then
          pure none
        else pure (some b')) =ᵈ
      (if isDeadRich st m then pure none
       else simAbortRich P M_send roMode allowRevealDh hybridCheck oa st m) := by
  induction oa using OracleComp.inductionOn generalizing st m with
  | pure b' =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      cases hD : isDeadRich st m with
      | true =>
          simp only [↓reduceIte]
          rcases isDeadRich_imp_bad_or_unclean hP hInv hybridCheck hD with h | h | h <;> simp [h]
      | false =>
          have hNoPk : m.badPk = false := by
            unfold isDeadRich at hD; cases h : m.badPk <;> simp [h] at hD ⊢
          have hNoDh2 : m.badDh2 = false := by
            unfold isDeadRich at hD; cases h : m.badDh2 <;> simp [h] at hD ⊢
          change (if m.badPk || m.badDh2 || !activeAllTestedClean hybridCheck st then pure none
            else pure (some b')) =ᵈ
            (if isDeadRich st m || !activeAllTestedClean hybridCheck st then pure none else pure (some b'))
          simp [hNoPk, hNoDh2, hD]
  | query_bind q k ih =>
      rcases q with u | kq
      · simp only [simulateQ_query_bind, StateT.run_bind, bind_assoc]
        change (liftM (OracleSpec.query (spec := unifSpec) u) >>= fun v =>
            (simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) (k v)).run (st, m) >>= _) =ᵈ
          (if isDeadRich st m then pure none
           else liftM (OracleSpec.query (spec := unifSpec) u) >>= fun v =>
             simAbortRich P M_send roMode allowRevealDh hybridCheck (k v) st m)
        cases hD : isDeadRich st m
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact evalDistEq_bind_right_of_mem_support _ fun v _ => by
            simpa only [hD, Bool.false_eq_true, ↓reduceIte] using ih v st m hInv
        · simp only [↓reduceIte]
          exact (evalDistEq_bind_right_of_mem_support _ fun v _ => by
            simpa only [hD, ↓reduceIte] using ih v st m hInv).trans (evalDistEq_bind_const _ _)
      · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
          monadLift_self, StateT.run_bind, bind_assoc]
        have hStepRun : (activePrfRichImpl P M_send roMode allowRevealDh (Sum.inr kq)).run (st, m) =
            ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>=
              fun ((r, st'), m') => pure (r, (st', m'))) := rfl
        rw [hStepRun]; simp only [bind_assoc, pure_bind]
        change ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>= fun ((r, st'), m') =>
            (simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) (k r)).run (st', m') >>= _) =ᵈ
          (if isDeadRich st m then pure none
           else (activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>= fun ((r, st'), m') =>
             if isDeadRich st' m' then pure none
             else simAbortRich P M_send roMode allowRevealDh hybridCheck (k r) st' m')
        cases hD : isDeadRich st m
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact evalDistEq_bind_right_of_mem_support _ fun ((r, st'), m') hp =>
            ih r st' m' (activePrfRichStep_preserves_richInv hP roMode allowRevealDh kq st m hInv _ hp)
        · simp only [↓reduceIte]
          refine (evalDistEq_bind_right_of_mem_support _ fun ((r, st'), m') hp => ?_).trans
            (evalDistEq_bind_const _ _)
          have hInv' := activePrfRichStep_preserves_richInv hP roMode allowRevealDh kq st m hInv _ hp
          have hD' := isDeadRich_mono hP roMode allowRevealDh kq st m hInv _ hp hD
          simpa only [hD', ↓reduceIte] using ih r st' m' hInv'

private theorem evalDistEq_richOutcome_eq_simAbortRich {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (A : KeyIndAdversary S) (secb : Bool) :
    richOutcome P b roMode allowRevealDh hybridCheck A secb =ᵈ
      simAbortRich P (activeMSend S b) roMode allowRevealDh hybridCheck A.run
        (ActiveCoreState.empty S secb) (Hop4Meta.empty S) := by
  simpa [richOutcome, isDeadRich_empty] using
    evalDistEq_simulateQ_eq_simAbortRich hP roMode allowRevealDh hybridCheck A.run
      (ActiveCoreState.empty S secb) (Hop4Meta.empty S) (richInv_empty P (activeMSend S b) secb)

/-! ## §2. Deferred `secb`-Independent State, `fill`, and Modular Single-Step Commutation -/

private def lookupKey {α : Type} [BEq α] (m : List (α × DRKey)) (k : α) : DRKey :=
  ((m.find? fun p => p.1 == k).map Prod.snd).getD default

private theorem support_sampleDRKey96_nonempty : (support sampleDRKey96).Nonempty := by
  have hB : word256ToBytes 0 ∈ support sampleBytes32 := by
    unfold sampleBytes32; rw [support_map]; exact ⟨0, by simp, rfl⟩
  refine ⟨⟨word256ToBytes 0, word256ToBytes 0, word256ToBytes 0⟩, ?_⟩
  unfold sampleDRKey96; simp only [mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨_, hB, _, hB, _, hB, rfl⟩

private theorem support_fillList_nonempty {α : Type} [BEq α]
    (known : List (α × DRKey)) (keys : List α) :
    (support (fillList known keys)).Nonempty := by
  induction keys with
  | nil => exact ⟨[], by simp [fillList]⟩
  | cons x xs ih =>
      rcases ih with ⟨rest, hRest⟩; unfold fillList
      cases known.find? fun p => p.1 == x with
      | some p => exact ⟨(x, p.2) :: rest, by simp only [mem_support_bind_iff, mem_support_pure_iff]; exact ⟨rest, hRest, rfl⟩⟩
      | none =>
          obtain ⟨dk, hdk⟩ := support_sampleDRKey96_nonempty
          exact ⟨(x, dk) :: rest, by simp only [mem_support_bind_iff, mem_support_pure_iff]; exact ⟨rest, hRest, dk, hdk, rfl⟩⟩

private theorem lookupKey_of_find?_some {α : Type} [BEq α]
    {m : List (α × DRKey)} {k : α} {dk : DRKey}
    (h : m.find? (fun p => p.1 == k) = some (k, dk)) : lookupKey m k = dk := by
  unfold lookupKey; rw [h]; rfl

private theorem lookupKey_cons_self {α : Type} [BEq α] [LawfulBEq α]
    (m : List (α × DRKey)) (k : α) (dk : DRKey) : lookupKey ((k, dk) :: m) k = dk := by
  unfold lookupKey; simp

private theorem lookupKey_cons_ne {α : Type} [BEq α] [LawfulBEq α]
    (m : List (α × DRKey)) {k k' : α} (dk : DRKey) (hne : k' ≠ k) :
    lookupKey ((k', dk) :: m) k = lookupKey m k := by
  unfold lookupKey; simp [beq_false_of_ne hne]

private theorem activeFindPrfCache_of_map {prfMap : List (ActiveTag × DRKey)} (t : ActiveTag) :
    activeFindPrfCache (prfMap.map fun p => (p.1.1, (p.1.2, p.2))) t.1.1 t.1.2 t.2 =
      (prfMap.find? fun p => p.1 == t).map Prod.snd := by
  unfold activeFindPrfCache
  induction prfMap with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨⟨⟨b, s⟩, d⟩, dk⟩; rcases t with ⟨⟨b0, s0⟩, d0⟩
      simp only [List.map_cons, List.find?_cons]
      have hCond : (((b, s) == (b0, s0)) && (d == d0)) = (((b, s), d) == ((b0, s0), d0)) := by
        cases h1 : ((b, s) == (b0, s0)) <;> cases h2 : (d == d0) <;>
          simp [beq_iff_eq] at h1 h2 ⊢ <;> tauto
      rw [hCond]; cases (((b, s), d) == ((b0, s0), d0)); exact ih; rfl

private theorem activeFindPrfCache_of_fillList_mem {known : List (ActiveTag × DRKey)}
    {keys : List ActiveTag} {prfMap : List (ActiveTag × DRKey)}
    (hm : prfMap ∈ support (fillList known keys)) {t : ActiveTag} (ht : t ∈ keys) :
    activeFindPrfCache (prfMap.map fun p => (p.1.1, (p.1.2, p.2))) t.1.1 t.1.2 t.2 =
      some (lookupKey prfMap t) := by
  obtain ⟨dk, hF⟩ := fillList_find?_isSome_of_mem hm ht
  rw [activeFindPrfCache_of_map, hF, lookupKey_of_find?_some hF]; rfl

private theorem activeFindPrfCache_of_fillList_not_mem {known : List (ActiveTag × DRKey)}
    {keys : List ActiveTag} {prfMap : List (ActiveTag × DRKey)}
    (hm : prfMap ∈ support (fillList known keys)) {t : ActiveTag} (ht : t ∉ keys) :
    activeFindPrfCache (prfMap.map fun p => (p.1.1, (p.1.2, p.2))) t.1.1 t.1.2 t.2 = none := by
  rw [activeFindPrfCache_of_map, fillList_find?_eq_none_of_not_mem hm ht]; rfl

private structure ActiveDefState (S : Setup) where
  stBase        : ActiveCoreState S
  hmeta         : Hop4Meta S
  prfTags       : List ActiveTag
  randKeys      : List ActivePKeys
  knownLeak     : List (ActiveTag × DRKey)
  knownTestReal : List (ActiveTag × DRKey)
  knownTestRand : List (ActivePKeys × DRKey)

private def ActiveDefState.empty (S : Setup) : ActiveDefState S :=
  ⟨ActiveCoreState.empty S false, Hop4Meta.empty S, [], [], [], [], []⟩

private def assembleInit {S : Setup} (m : Hop4Meta S)
    (prfMap : List (ActiveTag × DRKey)) (randMap : List (ActivePKeys × DRKey))
    (s : ActiveInitSess S) : ActiveInitSess S :=
  { s with
    drKeyReal := match m.findInitTag s.sid with | some t => lookupKey prfMap t | none => s.drKeyReal,
    drKeyRand := lookupKey randMap s.pKeys }

private def assembleResp {S : Setup} (m : Hop4Meta S)
    (prfMap : List (ActiveTag × DRKey)) (randMap : List (ActivePKeys × DRKey))
    (r : ActiveRespSess S) : ActiveRespSess S :=
  { r with
    drKeyReal := match m.findRespTag r.sid with | some t => lookupKey prfMap t | none => r.drKeyReal,
    drKeyRand := lookupKey randMap r.pKeys }

private def assembleState {S : Setup} (secb : Bool)
    (prfMap : List (ActiveTag × DRKey)) (randMap : List (ActivePKeys × DRKey))
    (dst : ActiveDefState S) : ActiveCoreState S × Hop4Meta S :=
  ({ dst.stBase with
     secb := secb,
     sessions := dst.stBase.sessions.map (assembleInit dst.hmeta prfMap randMap),
     respSessions := dst.stBase.respSessions.map (assembleResp dst.hmeta prfMap randMap),
     prfCache := prfMap.map fun p => (p.1.1, (p.1.2, p.2)) },
   dst.hmeta)

private def prfKnown {S : Setup} (secb : Bool) (dst : ActiveDefState S) : List (ActiveTag × DRKey) :=
  if secb then dst.knownLeak ++ dst.knownTestReal else dst.knownLeak

private def randKnown {S : Setup} (secb : Bool) (dst : ActiveDefState S) : List (ActivePKeys × DRKey) :=
  if secb then [] else dst.knownTestRand

private def fill {S : Setup} (secb : Bool) (dst : ActiveDefState S) :
    ProbComp (ActiveCoreState S × Hop4Meta S) := do
  let prfMap ← fillList (prfKnown secb dst) dst.prfTags
  let randMap ← fillList (randKnown secb dst) dst.randKeys
  pure (assembleState secb prfMap randMap dst)

private theorem isDeadRich_assembleState {S : Setup} (secb : Bool)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey)) (dst : ActiveDefState S) :
    isDeadRich (assembleState secb pm rm dst).1 (assembleState secb pm rm dst).2 =
      isDeadRich dst.stBase dst.hmeta := by
  simp only [isDeadRich, assembleState, List.any_map, Function.comp_def, assembleInit, assembleResp]

private theorem activeAllTestedClean_assembleState {S : Setup} (hybridCheck secb : Bool)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey)) (dst : ActiveDefState S) :
    activeAllTestedClean hybridCheck (assembleState secb pm rm dst).1 =
      activeAllTestedClean hybridCheck dst.stBase := by
  unfold activeAllTestedClean
  cases hybridCheck <;>
    simp only [activeAllTestedCleanMode, assembleState, List.any_map, Function.comp_def,
      assembleInit, assembleResp, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem richInv_assembleState_of_same_keys {S : Setup} {P : Primitives} {M_send : Nat}
    {dst : ActiveDefState S} {secb₁ secb₂ : Bool}
    {pm₁ pm₂ : List (ActiveTag × DRKey)} {rm₁ rm₂ : List (ActivePKeys × DRKey)}
    (hNd : dst.prfTags.Nodup)
    (_hK₁ : pm₁.map Prod.fst = dst.prfTags) (hK₂ : pm₂.map Prod.fst = dst.prfTags)
    (hInitIn : ∀ s ∈ dst.stBase.sessions, ∀ t, dst.hmeta.findInitTag s.sid = some t → t ∈ dst.prfTags)
    (hRespIn : ∀ r ∈ dst.stBase.respSessions, ∀ t, dst.hmeta.findRespTag r.sid = some t → t ∈ dst.prfTags)
    (hRich : RichInv P M_send (assembleState secb₁ pm₁ rm₁ dst).1 dst.hmeta) :
    RichInv P M_send (assembleState secb₂ pm₂ rm₂ dst).1 dst.hmeta := by
  have hMapI : ∀ pm rm, (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).map (·.sid) =
      dst.stBase.sessions.map (·.sid) := fun _ _ => by rw [List.map_map]; rfl
  have hMapR : ∀ pm rm, (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).map (·.sid) =
      dst.stBase.respSessions.map (·.sid) := fun _ _ => by rw [List.map_map]; rfl
  have hFindPm₂ : ∀ {t}, t ∈ dst.prfTags →
      activeFindPrfCache (pm₂.map fun p => (p.1.1, (p.1.2, p.2))) t.1.1 t.1.2 t.2 =
        some (lookupKey pm₂ t) := fun {t} ht => by
    rcases List.mem_map.mp (hK₂.symm ▸ ht : t ∈ pm₂.map Prod.fst) with ⟨⟨t', dk⟩, hMem, rfl⟩
    have hF := find?_eq_some_of_mem_map_nodup (hK₂.symm ▸ hNd : (pm₂.map Prod.fst).Nodup) hMem
    rw [activeFindPrfCache_of_map, hF, lookupKey_of_find?_some hF]; rfl
  have hCacheMap : (pm₂.map fun p => (p.1.1, (p.1.2, p.2))).map (fun e => (e.1, e.2.1)) = dst.prfTags := by
    rw [List.map_map]; exact hK₂
  refine {
    prinsNodup := hRich.prinsNodup, prinsWf := hRich.prinsWf, advWf := hRich.advWf,
    spksNodup := hRich.spksNodup, spksKeyLt := hRich.spksKeyLt, spkCntEq := hRich.spkCntEq,
    spksWf := hRich.spksWf, spksBIdxNodup := hRich.spksBIdxNodup, spksPqPkNodup := hRich.spksPqPkNodup,
    opksNodup := hRich.opksNodup, opksWf := hRich.opksWf,
    prfCacheNodup := hCacheMap ▸ hNd,
    initSidNodup := by simpa [assembleState, hMapI] using hRich.initSidNodup,
    initMetaMapSid := by simpa [assembleState, hMapI] using hRich.initMetaMapSid,
    sendCntEq := hRich.sendCntEq,
    initDh2Nodup := hRich.initDh2Nodup,
    initWf := fun s hs => by
      simp only [assembleState, List.mem_map] at hs
      rcases hs with ⟨s0, hs0, rfl⟩
      rcases hRich.initWf _ (List.mem_map_of_mem hs0) with
        ⟨ikASk, ikB, spkB, opkB?, tag?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      refine ⟨ikASk, ikB, spkB, opkB?, tag?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun t ht => ?_⟩
      have hOld := h13 t ht
      have hFindTag : dst.hmeta.findInitTag s0.sid = some t := (hRich.findInitTag_eq hM0).trans ht
      refine ⟨hOld.1, hOld.2.1, ?_⟩
      simp only [assembleInit, hFindTag]; exact hFindPm₂ (hInitIn s0 hs0 t hFindTag),
    respSidNodup := by simpa [assembleState, hMapR] using hRich.respSidNodup,
    respMetaMapSid := by simpa [assembleState, hMapR] using hRich.respMetaMapSid,
    respUsed := fun r hr => by
      simp only [assembleState, List.mem_map] at hr
      rcases hr with ⟨r0, hr0, rfl⟩
      exact hRich.respUsed (assembleResp dst.hmeta pm₁ rm₁ r0) (List.mem_map_of_mem hr0),
    seenTriplesNodup := hRich.seenTriplesNodup,
    seenTriplesLen := by simpa [assembleState] using hRich.seenTriplesLen,
    respWf := fun i hi => by
      have hi0 : i < dst.stBase.respSessions.length := by simpa [assembleState] using hi
      rcases hRich.respWf i (by simpa [assembleState] using hi0) with
        ⟨k, j, e, b, ikAPk, opkSk?, tag?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      simp only [assembleState, List.getElem_map] at hM0 hT0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
      refine ⟨k, j, e, b, ikAPk, opkSk?, tag?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
      cases hAF : activeFirstSlot b.revSlots dst.stBase.respSessions[i].pKeys.kemCt with
      | none => simp only [assembleResp, hAF] at h12 ⊢; exact h12
      | some slMin =>
          simp only [assembleResp, hAF] at h12 ⊢
          have hFindTag : dst.hmeta.findRespTag dst.stBase.respSessions[i].sid =
              some ((b.bIdx, slMin.sIdx), (P.x25519 b.spkSk ikAPk,
                P.x25519 e.secIKA0 dst.stBase.respSessions[i].pKeys.ekAPk,
                P.x25519 b.spkSk dst.stBase.respSessions[i].pKeys.ekAPk,
                opkSk?.map fun sk => P.x25519 sk dst.stBase.respSessions[i].pKeys.ekAPk)) :=
            (hRich.findRespTag_eq hM0).trans h12.1
          refine ⟨h12.1, ?_⟩; rw [hFindTag]
          exact hFindPm₂ (hRespIn dst.stBase.respSessions[i] (List.getElem_mem hi0) _ hFindTag) }

private structure DefInv {S : Setup} (P : Primitives) (M_send : Nat) (dst : ActiveDefState S) : Prop where
  rich : ∀ secb p, p ∈ support (fill secb dst) → RichInv P M_send p.1 p.2
  prfTagsNd : dst.prfTags.Nodup
  randKeysNd : dst.randKeys.Nodup
  initTagsIn : ∀ s ∈ dst.stBase.sessions, ∀ t, dst.hmeta.findInitTag s.sid = some t → t ∈ dst.prfTags
  respTagsIn : ∀ r ∈ dst.stBase.respSessions, ∀ t, dst.hmeta.findRespTag r.sid = some t → t ∈ dst.prfTags
  randKeysMem : ∀ pk, pk ∈ dst.randKeys ↔
    (∃ s ∈ dst.stBase.sessions, s.pKeys = pk) ∨ (∃ r ∈ dst.stBase.respSessions, r.pKeys = pk)
  leakWf : ∀ p ∈ dst.knownLeak, p.1 ∈ dst.prfTags ∧
    ((∃ s ∈ dst.stBase.sessions, dst.hmeta.findInitTag s.sid = some p.1 ∧ (s.revealed = true ∨ s.fresh = false)) ∨
     (∃ r ∈ dst.stBase.respSessions, dst.hmeta.findRespTag r.sid = some p.1 ∧ (r.revealed = true ∨ r.senderHon = false)))
  testRealWf : ∀ p ∈ dst.knownTestReal, p.1 ∈ dst.prfTags ∧
    ((∃ s ∈ dst.stBase.sessions, s.tested = true ∧ dst.hmeta.findInitTag s.sid = some p.1) ∨
     (∃ r ∈ dst.stBase.respSessions, r.tested = true ∧ dst.hmeta.findRespTag r.sid = some p.1))
  testRandWf : ∀ p ∈ dst.knownTestRand,
    (∃ s ∈ dst.stBase.sessions, s.tested = true ∧ s.pKeys = p.1) ∨
    (∃ r ∈ dst.stBase.respSessions, r.tested = true ∧ r.pKeys = p.1)
  testedSync :
    (∀ s ∈ dst.stBase.sessions, s.tested = true →
      ∃ t dk, dst.hmeta.findInitTag s.sid = some t ∧
        dst.knownTestReal.find? (fun p => p.1 == t) = some (t, dk) ∧
        dst.knownTestRand.find? (fun p => p.1 == s.pKeys) = some (s.pKeys, dk)) ∧
    (∀ r ∈ dst.stBase.respSessions, r.tested = true →
      ∃ t dk, dst.hmeta.findRespTag r.sid = some t ∧
        dst.knownTestReal.find? (fun p => p.1 == t) = some (t, dk) ∧
        dst.knownTestRand.find? (fun p => p.1 == r.pKeys) = some (r.pKeys, dk))

private theorem defInv_empty {S : Setup} (P : Primitives) (M_send : Nat) :
    DefInv P M_send (ActiveDefState.empty S) :=
  { rich := fun secb p hp => by
      simp only [fill, ActiveDefState.empty, fillList, pure_bind, mem_support_pure_iff] at hp
      subst hp; exact richInv_empty P M_send secb,
    prfTagsNd := List.nodup_nil, randKeysNd := List.nodup_nil,
    initTagsIn := fun _ h => absurd h List.not_mem_nil,
    respTagsIn := fun _ h => absurd h List.not_mem_nil,
    randKeysMem := fun _ => by simp [ActiveDefState.empty, ActiveCoreState.empty],
    leakWf := fun _ h => absurd h List.not_mem_nil,
    testRealWf := fun _ h => absurd h List.not_mem_nil,
    testRandWf := fun _ h => absurd h List.not_mem_nil,
    testedSync := ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩ }

private theorem DefInv.baseRich {S : Setup} {P : Primitives} {M_send : Nat}
    {dst : ActiveDefState S} (hInv : DefInv P M_send dst) :
    ∃ pm rm, pm ∈ support (fillList (prfKnown false dst) dst.prfTags) ∧
      rm ∈ support (fillList (randKnown false dst) dst.randKeys) ∧
      RichInv P M_send (assembleState false pm rm dst).1 dst.hmeta := by
  obtain ⟨pm, hpm⟩ := support_fillList_nonempty (prfKnown false dst) dst.prfTags
  obtain ⟨rm, hrm⟩ := support_fillList_nonempty (randKnown false dst) dst.randKeys
  exact ⟨pm, rm, hpm, hrm, hInv.rich false _ (by
    unfold fill; simp only [mem_support_bind_iff, mem_support_pure_iff]; exact ⟨pm, hpm, rm, hrm, rfl⟩)⟩

private theorem isDeadRich_false_init {S : Setup} {st : ActiveCoreState S} {m : Hop4Meta S}
    (hD : isDeadRich st m = false) {s : ActiveInitSess S} (hs : s ∈ st.sessions) (hTe : s.tested = true) :
    s.fresh = true ∧ s.pqspkHon = true ∧ s.revealed = false ∧ (∃ t, m.findInitTag s.sid = some t) ∧
    ∀ r ∈ st.respSessions,
      (m.findRespTag r.sid == m.findInitTag s.sid || s.pKeys == r.pKeys) = true →
      r.revealed = false ∧ r.senderHon = true := by
  unfold isDeadRich at hD; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD
  have hK := Bool.eq_false_iff.mpr (hD.1.2 s hs)
  simp only [hTe, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_false] at hK
  refine ⟨hK.1.1.1.1, hK.1.1.1.2, hK.1.1.2, ?_, fun r hr hMatch => ?_⟩
  · cases hT : m.findInitTag s.sid with
    | none => simp [hT] at hK
    | some t => exact ⟨t, rfl⟩
  · have hK2 : (r.revealed || !r.senderHon) = false :=
      Bool.eq_false_iff.mpr fun h => hK.2 r hr ⟨hMatch, h⟩
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hK2
    exact hK2

private theorem isDeadRich_false_resp {S : Setup} {st : ActiveCoreState S} {m : Hop4Meta S}
    (hD : isDeadRich st m = false) {r : ActiveRespSess S} (hr : r ∈ st.respSessions) (hTe : r.tested = true) :
    r.revealed = false ∧ r.senderHon = true ∧ (∃ t, m.findRespTag r.sid = some t) ∧
    ∀ s ∈ st.sessions,
      (m.findInitTag s.sid == m.findRespTag r.sid || s.pKeys == r.pKeys) = true →
      s.revealed = false ∧ s.fresh = true ∧ s.pqspkHon = true := by
  unfold isDeadRich at hD; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hD
  have hK := Bool.eq_false_iff.mpr (hD.2 r hr)
  simp only [hTe, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_false] at hK
  refine ⟨hK.1.1.1, hK.1.1.2, ?_, fun s hs hMatch => ?_⟩
  · cases hT : m.findRespTag r.sid with
    | none => simp [hT] at hK
    | some t => exact ⟨t, rfl⟩
  · have hK2 : (s.revealed || !s.fresh || !s.pqspkHon) = false :=
      Bool.eq_false_iff.mpr fun h => hK.2 s hs ⟨hMatch, h⟩
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hK2
    exact ⟨hK2.1.1, hK2.1.2, hK2.2⟩

private theorem find?_append_eq_of_left_none {α : Type} {l₁ l₂ : List α} {p : α → Bool}
    (h : l₁.find? p = none) : (l₁ ++ l₂).find? p = l₂.find? p := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, List.find?_cons] at h ⊢
      cases hpx : p x
      · simp only [hpx] at h ⊢; exact ih h
      · simp [hpx] at h

private theorem find?_append_eq_of_left_some {α : Type} {l₁ l₂ : List α} {p : α → Bool} {a : α}
    (h : l₁.find? p = some a) : (l₁ ++ l₂).find? p = some a := by
  induction l₁ with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.cons_append, List.find?_cons] at h ⊢
      cases hpx : p x
      · simp only [hpx] at h ⊢; exact ih h
      · simp only [hpx] at h ⊢; exact h

private def activeDefLeakKey {S : Setup} (dst : ActiveDefState S) (st' : ActiveCoreState S)
    (m' : Hop4Meta S) (prfTags' : List ActiveTag) (randKeys' : List ActivePKeys)
    (tag : ActiveTag) (mkResp : DRKey → KeyIndResponse) :
    ProbComp (KeyIndResponse × ActiveDefState S) :=
  let baseDst := { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' }
  if isDeadRich st' m' then pure (mkResp default, baseDst)
  else
    match dst.knownLeak.find? fun p => p.1 == tag with
    | some (_, dk) => pure (mkResp dk, baseDst)
    | none => sampleDRKey96 >>= fun dk => pure (mkResp dk, { baseDst with knownLeak := (tag, dk) :: dst.knownLeak })

private def activeDefTestKey {S : Setup} (dst : ActiveDefState S) (st' : ActiveCoreState S)
    (tag? : Option ActiveTag) (pk : ActivePKeys) : ProbComp (KeyIndResponse × ActiveDefState S) :=
  let baseDst := { dst with stBase := st' }
  if isDeadRich st' dst.hmeta then pure (.drKeyResp default, baseDst)
  else
    match tag? with
    | none => pure (.drKeyResp default, baseDst)
    | some t =>
        match dst.knownTestRand.find? fun p => p.1 == pk with
        | some (_, dk) => pure (.drKeyResp dk, baseDst)
        | none => sampleDRKey96 >>= fun dk =>
            pure (.drKeyResp dk, { baseDst with
              knownTestReal := (t, dk) :: dst.knownTestReal,
              knownTestRand := (pk, dk) :: dst.knownTestRand })

private def activeDefRevKey {S : Setup} (dst : ActiveDefState S) (st' : ActiveCoreState S)
    (tag? : Option ActiveTag) (fallback : DRKey) : ProbComp (KeyIndResponse × ActiveDefState S) :=
  let baseDst := { dst with stBase := st' }
  if isDeadRich st' dst.hmeta then pure (.drKeyResp default, baseDst)
  else
    match tag? with
    | none => pure (.drKeyResp fallback, baseDst)
    | some t =>
        match dst.knownLeak.find? fun p => p.1 == t with
        | some (_, dk) => pure (.drKeyResp dk, baseDst)
        | none => sampleDRKey96 >>= fun dk =>
            pure (.drKeyResp dk, { baseDst with knownLeak := (t, dk) :: dst.knownLeak })

private def activeDefInit {S : Setup} (P : Primitives) (isOpk : Bool) (sid : SessionId S)
    (u : Fin S.N_id) (bu : PreKeyBundleInput) (dst : ActiveDefState S) :
    ProbComp (KeyIndResponse × ActiveDefState S) := do
  let st := dst.stBase; let m := dst.hmeta
  let opkModeOk := if isOpk then bu.opkB?.isSome else bu.opkB?.isNone
  let lenOk := (bu.ikB.length == 32) && (bu.spkB.length == 32) &&
    (bu.pqspkB.length == SignalPqxdh.kyberPkLen) && bu.opkB?.elim true (fun p => p.2.length == 32)
  if !(opkModeOk && lenOk && !(st.sessions.any fun s => s.sid == sid)) then return (.noneResp, dst)
  let some (_, uEntry) := st.principals.find? fun p => p.1 == u.val | return (.noneResp, dst)
  let ikBP8 := P.pow8 bu.ikB; let spkBP8 := P.pow8 bu.spkB
  let opkBP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk
  if !activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8 ikBP8 spkBP8 opkBP8? then
    return (.noneResp, dst)
  let sigPkB := activeResolveSigPk st.principals bu.ikB ikBP8
  if !(P.sigVerify sigPkB (SignalPqxdh.encodeEC bu.spkB) bu.spkSig &&
       P.sigVerify sigPkB (SignalPqxdh.encodeKEM bu.pqspkB) bu.pqspkSig) then
    return (.noneResp, dst)
  let ekASk ← sampleBytes32
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bu.spkB; let dh2 := P.x25519 ekASk bu.ikB
  let dh3 := P.x25519 ekASk bu.spkB; let dh4? := bu.opkB?.map fun p => P.x25519 ekASk p.2
  let dupDh2 := m.initMeta.any fun p => p.2.1 == dh2
  let fresh := activeIsHonestUncorrupted st.principals ikBP8
  let (spkHon, opkHon, pqspkHon) :=
    activeCheckBundleProv st.principals st.spkBundles st.opkEntries ikBP8 spkBP8 opkBP8? bu.pqspkB
  match st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
  | none =>
      let coins ← sampleBytes32
      match P.kemEncaps bu.pqspkB coins with
      | none => return (.noneResp, dst)
      | some (ss, kemCt) =>
          let detDk := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
          let pKeys : ActivePKeys := ⟨uEntry.ikAPkP8, ikBP8, spkBP8, opkBP8?, ekAPk, bu.pqspkB, kemCt⟩
          let sess : ActiveInitSess S := ⟨sid, fresh, spkHon, opkHon, pqspkHon, false, false, pKeys, ekASk, detDk, default⟩
          let st' := { st with sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1 }
          let m' := { m with initMeta := (sid, dh2, none) :: m.initMeta, badDh2 := m.badDh2 || dupDh2 }
          let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
          let dst' := { dst with stBase := st', hmeta := m', randKeys := randKeys' }
          let hdr : HandshakeHdr := ⟨uEntry.ikAPk, ekAPk, bu.spkId, bu.opkB?.map Prod.fst, bu.pqspkId, kemCt⟩
          match activeFindHonestPrin st.principals ikBP8 with
          | none => return (.initUnfreshResp detDk hdr, dst')
          | some _ => return (.hdrResp hdr, dst')
  | some (_, bE) =>
      match bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
      | none => return (.noneResp, dst)
      | some slot =>
          match activeFirstSlot bE.revSlots slot.ct with
          | none => return (.noneResp, dst)
          | some slotMin =>
              let kemCt := slot.ct
              let tag : ActiveTag := ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
              let pKeys : ActivePKeys := ⟨uEntry.ikAPkP8, ikBP8, spkBP8, opkBP8?, ekAPk, bu.pqspkB, kemCt⟩
              let sess : ActiveInitSess S := ⟨sid, fresh, spkHon, opkHon, pqspkHon, false, false, pKeys, ekASk, default, default⟩
              let st' := { st with sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1 }
              let m' := { m with initMeta := (sid, dh2, some tag) :: m.initMeta, badDh2 := m.badDh2 || dupDh2 }
              let prfTags' := if dst.prfTags.any (· == tag) then dst.prfTags else tag :: dst.prfTags
              let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
              let hdr : HandshakeHdr := ⟨uEntry.ikAPk, ekAPk, bu.spkId, bu.opkB?.map Prod.fst, bu.pqspkId, kemCt⟩
              match activeFindHonestPrin st.principals ikBP8 with
              | some _ => return (.hdrResp hdr, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
              | none => activeDefLeakKey dst st' m' prfTags' randKeys' tag (fun dk => .initUnfreshResp dk hdr)

private def activeDefAcc {S : Setup} (P : Primitives) (isOpk : Bool) (sid : SessionId S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (ol : Nat) (hdr : HandshakeHdr) (dst : ActiveDefState S) :
    ProbComp (KeyIndResponse × ActiveDefState S) := do
  let st := dst.stBase; let m := dst.hmeta
  let opkIdOk := if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none
  let hdrOk := (hdr.spkId == UInt32.ofNat j.val) && (hdr.pqspkId == UInt32.ofNat j.val) &&
    opkIdOk && (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) && (hdr.kemCt.length == SignalPqxdh.kyberCtLen)
  let usedOk := if isOpk then !st.usedRecvOPK.any fun t => t == (k.val, j.val, ol)
    else !st.usedRecvNoOPK.any fun t => t == (k.val, j.val, ol)
  if !(hdrOk && usedOk) then return (.noneResp, dst)
  let ikAP8 := P.pow8 hdr.ikAPk
  if !activeKoskSenderOk st.principals st.advKeysP8 ikAP8 then return (.noneResp, dst)
  let some (_, kEntry) := st.principals.find? fun p => p.1 == k.val | return (.noneResp, dst)
  let some (_, bEntry) := st.spkBundles.find? fun p => p.1 == (k.val, j.val) | return (.noneResp, dst)
  let some oEntry := (if isOpk then
      (st.opkEntries.find? fun p => p.1 == (k.val, j.val, ol)).bind
        (fun p => if p.2.consumed then none else some p.2)
    else some ⟨[], [], [], false⟩) | return (.noneResp, dst)
  let replayOk := !st.seenTriples.any fun t =>
    t.1 == k.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2
  if !replayOk then return (.noneResp, dst)
  if !P.isCanonical hdr.ekAPk then return (.noneResp, dst)
  let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk; let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
  let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
  let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
  let z32 := List.replicate 32 (0 : UInt8)
  if !((dh1 != z32) && (dh2 != z32) && (dh3 != z32) && dh4?.elim true (fun d4 => d4 != z32)) then
    return (.noneResp, dst)
  let opkP8? := if isOpk then some oEntry.opkPkP8 else none
  let pKeys : ActivePKeys := ⟨ikAP8, kEntry.ikAPkP8, bEntry.spkPkP8, opkP8?, hdr.ekAPk, bEntry.pqPk, hdr.kemCt⟩
  let senderHon := (activeFindHonestPrin st.principals ikAP8).isSome
  let opks' := if isOpk then st.opkEntries.map fun (idx, o) =>
      if idx == (k.val, j.val, ol) then (idx, { o with consumed := true }) else (idx, o)
    else st.opkEntries
  let uOpk' := if isOpk then (k.val, j.val, ol) :: st.usedRecvOPK else st.usedRecvOPK
  let uNoOpk' := if isOpk then st.usedRecvNoOPK else (k.val, j.val, ol) :: st.usedRecvNoOPK
  let triple' := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
  let randKeys' := if dst.randKeys.any (· == pKeys) then dst.randKeys else pKeys :: dst.randKeys
  match activeFirstSlot bEntry.revSlots hdr.kemCt with
  | none =>
      match P.kemDecaps bEntry.pqSk hdr.kemCt with
      | none => return (.noneResp, dst)
      | some ss =>
          let detDk := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
          let respEntry : ActiveRespSess S := ⟨sid, senderHon, false, false, pKeys, detDk, default⟩
          let st' := { st with
            opkEntries := opks', respSessions := respEntry :: st.respSessions,
            usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: st.seenTriples,
            recvCnt := st.recvCnt + 1 }
          let m' := { m with respMeta := (sid, none) :: m.respMeta }
          return (if senderHon then .acceptFreshResp else .drKeyResp detDk,
            { dst with stBase := st', hmeta := m', randKeys := randKeys' })
  | some slotMin =>
      let tag : ActiveTag := ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
      let respEntry : ActiveRespSess S := ⟨sid, senderHon, false, false, pKeys, default, default⟩
      let st' := { st with
        opkEntries := opks', respSessions := respEntry :: st.respSessions,
        usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: st.seenTriples,
        recvCnt := st.recvCnt + 1 }
      let m' := { m with respMeta := (sid, some tag) :: m.respMeta }
      let prfTags' := if dst.prfTags.any (· == tag) then dst.prfTags else tag :: dst.prfTags
      if senderHon then
        return (.acceptFreshResp, { dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' })
      else activeDefLeakKey dst st' m' prfTags' randKeys' tag .drKeyResp

private def activeDefStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (q : KeyIndQuery S) (dst : ActiveDefState S) :
    ProbComp (KeyIndResponse × ActiveDefState S) :=
  let st := dst.stBase; let m := dst.hmeta
  match q with
  | .initPrin u => do
      if st.principals.any fun p => p.1 == u.val then return (.noneResp, dst)
      let sk ← sampleBytes32; let ik := P.x25519Base sk
      return (.initPrinResp ik ik, { dst with stBase := { st with principals := (u.val, ⟨sk, ik, P.pow8 ik, false⟩) :: st.principals } })
  | .corruptIK u =>
      match st.principals.find? fun p => p.1 == u.val with
      | none => pure (.noneResp, dst)
      | some (_, hit) =>
          pure (.corrResp hit.secIKA0 hit.secIKA0,
            { dst with stBase := { st with
                principals := st.principals.map fun (idx, e) =>
                if idx == u.val then (idx, { e with corrupted := true }) else (idx, e) } })
  | .genSPK u j => do
      if st.spkBundles.any fun p => p.1 == (u.val, j.val) then return (.noneResp, dst)
      let some (_, uEntry) := st.principals.find? fun p => p.1 == u.val | return (.noneResp, dst)
      let spkSk ← sampleBytes32; let spkPk := P.x25519Base spkSk
      let rSpk ← sampleRandom64; let spkSig := P.sigSign uEntry.secIKA0 (SignalPqxdh.encodeEC spkPk) rSpk
      let (pqPk, pqSk) ← sampleKemKeyGen P; let slots ← genNormalSlotsLean P M_send pqPk
      let dupPk := st.spkBundles.any fun p => p.2.pqPk == pqPk
      let rPq ← sampleRandom64; let pqSig := P.sigSign uEntry.secIKA0 (SignalPqxdh.encodeKEM pqPk) rPq
      let bEntry : ActiveSpk := ⟨st.spkCnt, spkSk, spkPk, P.pow8 spkPk, pqSk, pqPk, false, slots⟩
      let buOut : PreKeyBundleInput := ⟨uEntry.ikAPk, UInt32.ofNat j.val, spkPk, spkSig, none, UInt32.ofNat j.val, pqPk, pqSig⟩
      return (.bundleResp buOut,
        { dst with
          stBase := { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles, spkCnt := st.spkCnt + 1 },
          hmeta := { m with badPk := m.badPk || dupPk } })
  | .genOPK u j o => do
      if st.opkEntries.any fun p => p.1 == (u.val, j.val, o.val) then return (.noneResp, dst)
      let sk ← sampleBytes32; let pk := P.x25519Base sk
      return (.pkResp pk, { dst with stBase := { st with opkEntries := ((u.val, j.val, o.val), ⟨sk, pk, P.pow8 pk, false⟩) :: st.opkEntries } })
  | .initiateOPK u i bu => activeDefInit P true (.sendOPK u i) u bu dst
  | .initiateNoOPK u i bu => activeDefInit P false (.sendNoOPK u i) u bu dst
  | .acceptOPK k j o hdr => activeDefAcc P true (.recvOPK k j o) k j o.val hdr dst
  | .acceptNoOPK k j l hdr => activeDefAcc P false (.recvNoOPK k j l) k j l.val hdr dst
  | .testSession sid =>
      match st.sessions.find? fun s => s.sid == sid with
      | some e =>
          if e.fresh && !e.tested && !e.revealed then
            let st' := { st with sessions := st.sessions.map fun s => if s.sid == sid then { s with tested := true } else s }
            activeDefTestKey dst st' (m.findInitTag e.sid) e.pKeys
          else pure (.noneResp, dst)
      | none =>
          match st.respSessions.find? fun r => r.sid == sid with
          | none => pure (.noneResp, dst)
          | some r =>
              if r.senderHon && !r.tested && !r.revealed then
                let st' := { st with respSessions := st.respSessions.map fun x => if x.sid == sid then { x with tested := true } else x }
                activeDefTestKey dst st' (m.findRespTag r.sid) r.pKeys
              else pure (.noneResp, dst)
  | .roQuery sec => if roMode then pure (.drKeyResp (P.hkdfDerive96 sec), dst) else pure (.noneResp, dst)
  | .revealDhSecrets =>
      if allowRevealDh then
        pure (.dhSecretsResp (st.principals.map fun p => p.2.secIKA0) (st.spkBundles.map fun p => p.2.spkSk)
          (st.opkEntries.map fun p => p.2.opkSk) (st.sessions.map fun s => s.ekASk), dst)
      else pure (.noneResp, dst)
  | .revealSessionKey sid =>
      match st.sessions.find? fun s => s.sid == sid with
      | some e =>
          if e.tested then pure (.noneResp, dst)
          else
            let st' := { st with sessions := st.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s }
            activeDefRevKey dst st' (m.findInitTag e.sid) e.drKeyReal
      | none =>
          match st.respSessions.find? fun r => r.sid == sid with
          | none => pure (.noneResp, dst)
          | some r =>
              if r.tested then pure (.noneResp, dst)
              else
                let st' := { st with respSessions := st.respSessions.map fun x => if x.sid == sid then { x with revealed := true } else x }
                activeDefRevKey dst st' (m.findRespTag r.sid) r.drKeyReal
  | .registerKey sk =>
      if sk.length == 32 then
        let pk := P.x25519Base sk
        pure (.pkResp pk, { dst with stBase := { st with advKeysP8 := P.pow8 pk :: st.advKeysP8 } })
      else pure (.noneResp, dst)
  | .revealSpkSk u j =>
      match st.spkBundles.find? fun p => p.1 == (u.val, j.val) with
      | none => pure (.noneResp, dst)
      | some (_, hit) =>
          pure (.spkSkResp hit.spkSk, { dst with
            stBase := { st with
            spkBundles := st.spkBundles.map fun (idx, b) => if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b) } })

private def simAbortDef {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh hybridCheck : Bool) :
    OracleComp (unifSpec + keyIndSpec S) Bool → ActiveDefState S → ProbComp (Option Bool)
  | .pure b', dst =>
      if isDeadRich dst.stBase dst.hmeta || !activeAllTestedClean hybridCheck dst.stBase then pure none else pure (some b')
  | .queryBind q k, dst =>
      match q with
      | .inl u =>
          (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v =>
            simAbortDef P M_send roMode allowRevealDh hybridCheck (k v) dst
      | .inr kq =>
          activeDefStep P M_send roMode allowRevealDh kq dst >>= fun (r, dst') =>
            if isDeadRich dst'.stBase dst'.hmeta then pure none
            else simAbortDef P M_send roMode allowRevealDh hybridCheck (k r) dst'

-- Small `List` / `assembleState` commutation helpers
private theorem find?_map_of_pred_eq {α : Type} (f : α → α) (p : α → Bool)
    (h : ∀ x, p (f x) = p x) (l : List α) : (l.map f).find? p = (l.find? p).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.find?_cons, h]; cases p x <;> simp [ih]

private theorem find?_map_assembleInit_sid {S : Setup} (m : Hop4Meta S)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey)) (l : List (ActiveInitSess S)) (sid : SessionId S) :
    (l.map (assembleInit m pm rm)).find? (fun s => s.sid == sid) = (l.find? (fun s => s.sid == sid)).map (assembleInit m pm rm) :=
  find?_map_of_pred_eq (assembleInit m pm rm) (fun s => s.sid == sid) (fun _ => rfl) l

private theorem find?_map_assembleResp_sid {S : Setup} (m : Hop4Meta S)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey)) (l : List (ActiveRespSess S)) (sid : SessionId S) :
    (l.map (assembleResp m pm rm)).find? (fun r => r.sid == sid) = (l.find? (fun r => r.sid == sid)).map (assembleResp m pm rm) :=
  find?_map_of_pred_eq (assembleResp m pm rm) (fun r => r.sid == sid) (fun _ => rfl) l

private theorem find?_map_assembleInit_pKeys {S : Setup} (m : Hop4Meta S)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey)) (l : List (ActiveInitSess S)) (pk : ActivePKeys) :
    (l.map (assembleInit m pm rm)).find? (fun s => s.pKeys == pk) = (l.find? (fun s => s.pKeys == pk)).map (assembleInit m pm rm) :=
  find?_map_of_pred_eq (assembleInit m pm rm) (fun s => s.pKeys == pk) (fun _ => rfl) l

private theorem find?_map_assembleResp_pKeys {S : Setup} (m : Hop4Meta S)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey)) (l : List (ActiveRespSess S)) (pk : ActivePKeys) :
    (l.map (assembleResp m pm rm)).find? (fun r => pk == r.pKeys) = (l.find? (fun r => pk == r.pKeys)).map (assembleResp m pm rm) :=
  find?_map_of_pred_eq (assembleResp m pm rm) (fun r => pk == r.pKeys) (fun _ => rfl) l

private theorem map_assembleInit_cons_prf {S : Setup} (m : Hop4Meta S) (t : ActiveTag) (dk : DRKey)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey)) (l : List (ActiveInitSess S))
    (hNe : ∀ s ∈ l, ∀ t', m.findInitTag s.sid = some t' → t ≠ t') :
    l.map (assembleInit m ((t, dk) :: pm) rm) = l.map (assembleInit m pm rm) :=
  List.map_congr_left fun s hs => by
    unfold assembleInit; cases hF : m.findInitTag s.sid with
    | none => rfl | some t' => simp only [lookupKey_cons_ne pm dk (hNe s hs t' hF)]

private theorem map_assembleResp_cons_prf {S : Setup} (m : Hop4Meta S) (t : ActiveTag) (dk : DRKey)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey)) (l : List (ActiveRespSess S))
    (hNe : ∀ r ∈ l, ∀ t', m.findRespTag r.sid = some t' → t ≠ t') :
    l.map (assembleResp m ((t, dk) :: pm) rm) = l.map (assembleResp m pm rm) :=
  List.map_congr_left fun r hr => by
    unfold assembleResp; cases hF : m.findRespTag r.sid with
    | none => rfl | some t' => simp only [lookupKey_cons_ne pm dk (hNe r hr t' hF)]

private theorem map_assembleInit_cons_rand {S : Setup} (m : Hop4Meta S) (pk : ActivePKeys) (dk : DRKey)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey)) (l : List (ActiveInitSess S))
    (hNe : ∀ s ∈ l, pk ≠ s.pKeys) :
    l.map (assembleInit m pm ((pk, dk) :: rm)) = l.map (assembleInit m pm rm) :=
  List.map_congr_left fun s hs => by unfold assembleInit; simp only [lookupKey_cons_ne rm dk (hNe s hs)]

private theorem map_assembleResp_cons_rand {S : Setup} (m : Hop4Meta S) (pk : ActivePKeys) (dk : DRKey)
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey)) (l : List (ActiveRespSess S))
    (hNe : ∀ r ∈ l, pk ≠ r.pKeys) :
    l.map (assembleResp m pm ((pk, dk) :: rm)) = l.map (assembleResp m pm rm) :=
  List.map_congr_left fun r hr => by unfold assembleResp; simp only [lookupKey_cons_ne rm dk (hNe r hr)]

private theorem map_assembleInit_cons_meta_dh2 {S : Setup} {m : Hop4Meta S}
    {entry : SessionId S × Bytes × Option ActiveTag} {bd : Bool}
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveInitSess S)) (hNe : ∀ s ∈ l, entry.1 ≠ s.sid) :
    l.map (assembleInit { m with initMeta := entry :: m.initMeta, badDh2 := bd } pm rm) =
      l.map (assembleInit m pm rm) :=
  List.map_congr_left fun s hs => by unfold assembleInit Hop4Meta.findInitTag; simp [beq_false_of_ne (hNe s hs)]

private theorem map_assembleResp_cons_meta {S : Setup} {m : Hop4Meta S}
    {entry : SessionId S × Option ActiveTag}
    (pm : List (ActiveTag × DRKey)) (rm : List (ActivePKeys × DRKey))
    (l : List (ActiveRespSess S)) (hNe : ∀ r ∈ l, entry.1 ≠ r.sid) :
    l.map (assembleResp { m with respMeta := entry :: m.respMeta } pm rm) =
      l.map (assembleResp m pm rm) :=
  List.map_congr_left fun r hr => by unfold assembleResp Hop4Meta.findRespTag; simp [beq_false_of_ne (hNe r hr)]

private theorem mem_of_any_beq_true {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} {a : α} (h : l.any (· == a) = true) : a ∈ l := by
  rcases List.any_eq_true.mp h with ⟨x, hx, hEq⟩; exact (beq_iff_eq.mp hEq) ▸ hx

private theorem not_mem_of_any_beq_false {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} {a : α} (h : l.any (· == a) = false) : a ∉ l := fun hM => by
  have hA : l.any (· == a) = true := List.any_eq_true.mpr ⟨a, hM, beq_self_eq_true a⟩
  rw [h] at hA; cases hA

private theorem nodup_insertIfAbsent {α : Type} [BEq α] [LawfulBEq α]
    {l : List α} (hNd : l.Nodup) (a : α) : (if l.any (· == a) then l else a :: l).Nodup := by
  cases hIn : l.any (· == a) with
  | true => simpa using hNd
  | false => simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]; exact ⟨not_mem_of_any_beq_false hIn, hNd⟩

private theorem mem_insertIfAbsent_of_mem {α : Type} [BEq α]
    {l : List α} {a x : α} (hx : x ∈ l) : x ∈ (if l.any (· == a) then l else a :: l) := by
  split_ifs <;> simp [hx]

private theorem mem_insertIfAbsent_self {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) : a ∈ (if l.any (· == a) then l else a :: l) := by
  cases h : l.any (· == a) with | true => simp [mem_of_any_beq_true h] | false => simp

private theorem mem_insertIfAbsent_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a x : α) :
    x ∈ (if l.any (· == a) then l else a :: l) ↔ x = a ∨ x ∈ l := by
  cases h : l.any (· == a) with
  | true =>
      have ha := mem_of_any_beq_true h
      simp only [↓reduceIte]; exact ⟨Or.inr, fun h' => h'.elim (· ▸ ha) id⟩
  | false => simp

private theorem randKeysMem_cons_init {S : Setup} {rk : List ActivePKeys}
    {inits : List (ActiveInitSess S)} {resps : List (ActiveRespSess S)}
    (hMem : ∀ pk, pk ∈ rk ↔ (∃ s ∈ inits, s.pKeys = pk) ∨ (∃ r ∈ resps, r.pKeys = pk))
    (sess : ActiveInitSess S) (pk : ActivePKeys) :
    pk ∈ (if rk.any (· == sess.pKeys) then rk else sess.pKeys :: rk) ↔
      (∃ s ∈ sess :: inits, s.pKeys = pk) ∨ (∃ r ∈ resps, r.pKeys = pk) := by
  rw [mem_insertIfAbsent_iff, hMem]; simp only [List.mem_cons]; aesop

private theorem randKeysMem_cons_resp {S : Setup} {rk : List ActivePKeys}
    {inits : List (ActiveInitSess S)} {resps : List (ActiveRespSess S)}
    (hMem : ∀ pk, pk ∈ rk ↔ (∃ s ∈ inits, s.pKeys = pk) ∨ (∃ r ∈ resps, r.pKeys = pk))
    (respEntry : ActiveRespSess S) (pk : ActivePKeys) :
    pk ∈ (if rk.any (· == respEntry.pKeys) then rk else respEntry.pKeys :: rk) ↔
      (∃ s ∈ inits, s.pKeys = pk) ∨ (∃ r ∈ respEntry :: resps, r.pKeys = pk) := by
  rw [mem_insertIfAbsent_iff, hMem]; simp only [List.mem_cons]; aesop

private theorem richEvalSlot_meta_eq {S : Setup} (st0 : ActiveCoreState S) (t0 : ActiveTag)
    {m : Hop4Meta S} {res : DRKey × List ActivePrfEntry} {m0 : Hop4Meta S}
    (hmem : (res, m0) ∈ support ((richEvalSlot st0 t0).run m)) : m0 = m := by
  unfold richEvalSlot at hmem
  cases hFC : activeFindPrfCache st0.prfCache t0.1.1 t0.1.2 t0.2 <;>
    (simp only [hFC, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind] at hmem; supp_cases hmem; rfl)

private theorem evalDistEq_bind_const_of_mem {α β : Type}
    (ma : ProbComp α) (f : α → ProbComp β) (c : ProbComp β)
    (h : ∀ a ∈ support ma, f a =ᵈ c) : (ma >>= f) =ᵈ c :=
  (evalDistEq_bind_right_of_mem_support ma h).trans (evalDistEq_bind_const ma c)

private theorem evalDistEq_swap_fill2 {α β γ δ : Type}
    (ma : ProbComp α) (mb : ProbComp β) (mx : ProbComp γ) (f : α → β → γ → ProbComp δ) :
    (ma >>= fun a => mb >>= fun b => mx >>= fun c => f a b c) =ᵈ
      (mx >>= fun c => ma >>= fun a => mb >>= fun b => f a b c) := by
  pmf_swap

private theorem stateT_run_ite {σ : Type} {α : Type} (c : Prop) [Decidable c]
    (a b : StateT σ ProbComp α) (s : σ) :
    (if c then a else b).run s = if c then a.run s else b.run s := by
  split_ifs <;> rfl

private theorem prfKnown_find?_eq_none_of_not_mem {S : Setup} {P : Primitives} {M_send : Nat}
    {secb : Bool} {dst : ActiveDefState S} (hInv : DefInv P M_send dst)
    {t : ActiveTag} (ht : t ∉ dst.prfTags) :
    (prfKnown secb dst).find? (fun p => p.1 == t) = none := by
  rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
  unfold prfKnown at hp
  cases secb
  · exact ht (hInv.leakWf p hp).1
  · simp only [↓reduceIte, List.mem_append] at hp
    exact hp.elim (fun h => ht (hInv.leakWf p h).1) (fun h => ht (hInv.testRealWf p h).1)

private theorem randKnown_find?_eq_none_of_not_mem {S : Setup} {P : Primitives} {M_send : Nat}
    {secb : Bool} {dst : ActiveDefState S} (hInv : DefInv P M_send dst)
    {pk : ActivePKeys} (hpk : pk ∉ dst.randKeys) :
    (randKnown secb dst).find? (fun p => p.1 == pk) = none := by
  unfold randKnown
  cases secb
  · rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
    exact hpk ((hInv.randKeysMem p.1).mpr (hInv.testRandWf p hp |>.imp
      (fun ⟨s, hs, _, h⟩ => ⟨s, hs, h⟩) (fun ⟨r, hr, _, h⟩ => ⟨r, hr, h⟩)))
  · rfl

private theorem richEvalSlot_support_witness {S : Setup} {P : Primitives} {M_send : Nat}
    {dst : ActiveDefState S} (hInv : DefInv P M_send dst) (tag : ActiveTag)
    {pm0 : List (ActiveTag × DRKey)} {rm0 : List (ActivePKeys × DRKey)}
    (hpm0 : pm0 ∈ support (fillList (prfKnown false dst) dst.prfTags)) :
    let prfTags' := if dst.prfTags.any (· == tag) then dst.prfTags else tag :: dst.prfTags
    ∃ dk0 pm', pm'.map Prod.fst = prfTags' ∧ dk0 = lookupKey pm' tag ∧
      ((dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), dst.hmeta) ∈
        support ((richEvalSlot (assembleState false pm0 rm0 dst).1 tag).run dst.hmeta) ∧
      (∀ s ∈ dst.stBase.sessions, assembleInit dst.hmeta pm' rm0 s = assembleInit dst.hmeta pm0 rm0 s) ∧
      (∀ r ∈ dst.stBase.respSessions, assembleResp dst.hmeta pm' rm0 r = assembleResp dst.hmeta pm0 rm0 r) := by
  intro prfTags'
  cases hInT : dst.prfTags.any (· == tag) with
  | true =>
      have hTM := mem_of_any_beq_true hInT
      refine ⟨lookupKey pm0 tag, pm0, by simp [prfTags', hInT, fillList_keys hpm0], rfl, ?_,
        fun _ _ => rfl, fun _ _ => rfl⟩
      unfold richEvalSlot; simp only [assembleState]
      rw [activeFindPrfCache_of_fillList_mem hpm0 hTM]; simp
  | false =>
      have hTNm := not_mem_of_any_beq_false hInT
      obtain ⟨dk0, hdk0⟩ := support_sampleDRKey96_nonempty
      refine ⟨dk0, (tag, dk0) :: pm0, by simp [prfTags', hInT, fillList_keys hpm0],
        (lookupKey_cons_self pm0 tag dk0).symm, ?_,
        fun s hs => by
          unfold assembleInit; cases hF : dst.hmeta.findInitTag s.sid with
          | none => rfl
          | some t0 =>
              dsimp only
              rw [lookupKey_cons_ne pm0 (k := t0) (k' := tag) dk0 (by rintro rfl; exact hTNm (hInv.initTagsIn s hs _ hF))],
        fun r hr => by
          unfold assembleResp; cases hF : dst.hmeta.findRespTag r.sid with
          | none => rfl
          | some t0 =>
              dsimp only
              rw [lookupKey_cons_ne pm0 (k := t0) (k' := tag) dk0 (by rintro rfl; exact hTNm (hInv.respTagsIn r hr _ hF))]⟩
      unfold richEvalSlot; simp only [assembleState]
      rw [activeFindPrfCache_of_fillList_not_mem hpm0 hTNm]
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
        mem_support_bind_iff, mem_support_pure_iff]
      exact ⟨dk0, hdk0, rfl⟩

/-- Bundled context for single-step commutation between `fill secb dst >>= activePrfRichStep` and
`activeDefStep dst` modulo early-abort (`isDeadRich`). -/
private structure FillCtx (S : Setup) (P : Primitives) (M_send : Nat) where
  hP : CryptoWellFormedPrimitivesδ P
  roMode : Bool
  allowRevealDh : Bool
  q : KeyIndQuery S
  secb : Bool
  dst : ActiveDefState S
  hInv : DefInv P M_send dst
  hAlive : isDeadRich dst.stBase dst.hmeta = false
  contRich : KeyIndResponse → ActiveCoreState S → Hop4Meta S → ProbComp (Option Bool)
  contDef : KeyIndResponse → ActiveDefState S → ProbComp (Option Bool)
  hCont : ∀ r dst', isDeadRich dst'.stBase dst'.hmeta = false → DefInv P M_send dst' →
    (fill secb dst' >>= fun (st', m') => contRich r st' m') =ᵈ contDef r dst'
  hDeadRich : ∀ r st' m', isDeadRich st' m' = true → contRich r st' m' = pure none
  hDeadDef : ∀ r dst', isDeadRich dst'.stBase dst'.hmeta = true → contDef r dst' = pure none

private abbrev FillCtx.Goal {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send) : Prop :=
  (fill c.secb c.dst >>= fun (st, m) =>
    (activePrfRichStep P M_send c.roMode c.allowRevealDh c.q st).run m >>= fun ((r, st'), m') =>
      c.contRich r st' m') =ᵈ
  (activeDefStep P M_send c.roMode c.allowRevealDh c.q c.dst >>= fun (r, dst') => c.contDef r dst')

private theorem FillCtx.hNoPk {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send) :
    c.dst.hmeta.badPk = false := by
  have h := c.hAlive; unfold isDeadRich at h; cases hb : c.dst.hmeta.badPk <;> simp [hb] at h ⊢

private theorem FillCtx.hNoDh2 {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send) :
    c.dst.hmeta.badDh2 = false := by
  have h := c.hAlive; unfold isDeadRich at h; cases hb : c.dst.hmeta.badDh2 <;> simp [hb] at h ⊢

private theorem FillCtx.mkRich {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (dst' : ActiveDefState S) (hNd' : dst'.prfTags.Nodup)
    (hInI' : ∀ s ∈ dst'.stBase.sessions, ∀ t, dst'.hmeta.findInitTag s.sid = some t → t ∈ dst'.prfTags)
    (hInR' : ∀ r ∈ dst'.stBase.respSessions, ∀ t, dst'.hmeta.findRespTag r.sid = some t → t ∈ dst'.prfTags)
    (hStep : ∃ pm rm pm' rm',
      pm ∈ support (fillList (prfKnown false c.dst) c.dst.prfTags) ∧
      rm ∈ support (fillList (randKnown false c.dst) c.dst.randKeys) ∧
      pm'.map Prod.fst = dst'.prfTags ∧
      ∃ r, ((r, (assembleState false pm' rm' dst').1), dst'.hmeta) ∈
        support ((activePrfRichStep P M_send c.roMode c.allowRevealDh c.q
          (assembleState false pm rm c.dst).1).run c.dst.hmeta)) :
    ∀ s0 p, p ∈ support (fill s0 dst') → RichInv P M_send p.1 p.2 := by
  rcases hStep with ⟨pm, rm, pm', rm', hpm, hrm, hK', r0, hSt⟩
  have hRich0 := c.hInv.rich false _ (by
    unfold fill; simp only [mem_support_bind_iff, mem_support_pure_iff]; exact ⟨pm, hpm, rm, hrm, rfl⟩)
  have hRich' := activePrfRichStep_preserves_richInv c.hP c.roMode c.allowRevealDh c.q _ _ hRich0 _ hSt
  intro s0 p hp; unfold fill at hp; simp only [mem_support_bind_iff, mem_support_pure_iff] at hp
  rcases hp with ⟨pm2, hpm2, rm2, _, rfl⟩
  exact richInv_assembleState_of_same_keys hNd' hK' (fillList_keys hpm2) hInI' hInR' hRich'

private theorem FillCtx.nochange {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    {dst' : ActiveDefState S} {r : KeyIndResponse}
    (hInv' : isDeadRich dst'.stBase dst'.hmeta = false → DefInv P M_send dst')
    (hSame : dst'.prfTags = c.dst.prfTags ∧ dst'.randKeys = c.dst.randKeys ∧
      prfKnown c.secb dst' = prfKnown c.secb c.dst ∧ randKnown c.secb dst' = randKnown c.secb c.dst) :
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
      c.contRich r (assembleState c.secb pm rm dst').1 (assembleState c.secb pm rm dst').2) =ᵈ
      c.contDef r dst' := by
  rcases hSame with ⟨hPT, hRK, hPK, hRKw⟩
  cases hD : isDeadRich dst'.stBase dst'.hmeta with
  | true =>
      rw [c.hDeadDef r dst' hD]
      exact evalDistEq_bind_const_of_mem _ _ _ fun pm _ =>
        evalDistEq_bind_const_of_mem _ _ _ fun rm _ => by
          rw [c.hDeadRich r _ _ (by rw [isDeadRich_assembleState]; exact hD)]
  | false =>
      have hF : (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
          fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
          c.contRich r (assembleState c.secb pm rm dst').1 (assembleState c.secb pm rm dst').2) =
          (fill c.secb dst' >>= fun (st0, m0) => c.contRich r st0 m0) := by
        unfold fill; rw [hPT, hRK, hPK, hRKw]; simp [bind_assoc]
      rw [hF]; exact c.hCont r dst' hD (hInv' hD)

private theorem FillCtx.nochangeSame {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    {r : KeyIndResponse} :
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
      c.contRich r (assembleState c.secb pm rm c.dst).1 c.dst.hmeta) =ᵈ c.contDef r c.dst :=
  c.nochange (fun _ => c.hInv) ⟨rfl, rfl, rfl, rfl⟩

private theorem FillCtx.killDead {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    {st' : ActiveCoreState S} {r : KeyIndResponse} {fR : List (ActiveTag × DRKey) → List (ActivePKeys × DRKey) → KeyIndResponse}
    (hD' : isDeadRich st' c.dst.hmeta = true) :
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        c.contRich (fR pm rm) (assembleState c.secb pm rm { c.dst with stBase := st' }).1 c.dst.hmeta) =ᵈ
      c.contDef r { c.dst with stBase := st' } := by
  rw [c.hDeadDef r _ hD']
  exact evalDistEq_bind_const_of_mem _ _ _ fun pm _ =>
    evalDistEq_bind_const_of_mem _ _ _ fun rm _ => by
      rw [c.hDeadRich _ _ _ (by
        change isDeadRich (assembleState c.secb pm rm { c.dst with stBase := st' }).1
          (assembleState c.secb pm rm { c.dst with stBase := st' }).2 = true
        rw [isDeadRich_assembleState]; exact hD')]

private theorem FillCtx.closeSameMeta {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    {st' : ActiveCoreState S} {m' : Hop4Meta S} {r : KeyIndResponse}
    (hStep : ∀ pm0 rm0,
      pm0 ∈ support (fillList (prfKnown false c.dst) c.dst.prfTags) →
      rm0 ∈ support (fillList (randKnown false c.dst) c.dst.randKeys) →
      ((r, (assembleState false pm0 rm0 { c.dst with stBase := st', hmeta := m' }).1), m') ∈
        support ((activePrfRichStep P M_send c.roMode c.allowRevealDh c.q
          (assembleState false pm0 rm0 c.dst).1).run c.dst.hmeta))
    (hSess : st'.sessions = c.dst.stBase.sessions)
    (hResp : st'.respSessions = c.dst.stBase.respSessions)
    (hIM : m'.initMeta = c.dst.hmeta.initMeta)
    (hRM : m'.respMeta = c.dst.hmeta.respMeta) :
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        c.contRich r (assembleState c.secb pm rm { c.dst with stBase := st', hmeta := m' }).1 m') =ᵈ
      c.contDef r { c.dst with stBase := st', hmeta := m' } := by
  let dst' := { c.dst with stBase := st', hmeta := m' }
  have hFTI : ∀ sid, m'.findInitTag sid = c.dst.hmeta.findInitTag sid := fun _ => by simp [Hop4Meta.findInitTag, hIM]
  have hFTR : ∀ sid, m'.findRespTag sid = c.dst.hmeta.findRespTag sid := fun _ => by simp [Hop4Meta.findRespTag, hRM]
  have hInv' : DefInv P M_send dst' :=
    { c.hInv with
      rich := c.mkRich dst' c.hInv.prfTagsNd (by simpa [dst', hSess, hFTI] using c.hInv.initTagsIn)
        (by simpa [dst', hResp, hFTR] using c.hInv.respTagsIn) (by
          obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := c.hInv.baseRich
          exact ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, r, hStep pm0 rm0 hpm0 hrm0⟩),
      initTagsIn := by simpa [dst', hSess, hFTI] using c.hInv.initTagsIn,
      respTagsIn := by simpa [dst', hResp, hFTR] using c.hInv.respTagsIn,
      randKeysMem := by simpa [dst', hSess, hResp] using c.hInv.randKeysMem,
      leakWf := by simpa [dst', hSess, hResp, hFTI, hFTR] using c.hInv.leakWf,
      testRealWf := by simpa [dst', hSess, hResp, hFTI, hFTR] using c.hInv.testRealWf,
      testRandWf := by simpa [dst', hSess, hResp] using c.hInv.testRandWf,
      testedSync := by simpa [dst', hSess, hResp, hFTI, hFTR] using c.hInv.testedSync }
  exact c.nochange (fun _ => hInv') ⟨rfl, rfl, rfl, rfl⟩

/-- Shared deferred-PRF commutation for non-leaking `richEvalSlot` steps (both `initiate` & `accept`). -/
private theorem FillCtx.prfSlot_noleak {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (tag : ActiveTag) (st' : ActiveCoreState S) (m' : Hop4Meta S)
    (randKeys' : List ActivePKeys) (resp : KeyIndResponse)
    (hD' : isDeadRich st' m' = false)
    (bodyRich : List (ActiveTag × DRKey) → List (ActivePKeys × DRKey) → DRKey →
      List ActivePrfEntry → Hop4Meta S → KeyIndResponse → ProbComp (Option Bool))
    (hInv' : DefInv P M_send { c.dst with
      stBase := st', hmeta := m',
      prfTags := if c.dst.prfTags.any (· == tag) then c.dst.prfTags else tag :: c.dst.prfTags,
      randKeys := randKeys' })
    (hConsPrf : tag ∉ c.dst.prfTags → ∀ pm rm dk,
      bodyRich pm rm dk (((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta resp =
      bodyRich ((tag, dk) :: pm) rm (lookupKey ((tag, dk) :: pm) tag)
        (((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta resp)
    (hRand : ∀ pm',
      let prfTags' := if c.dst.prfTags.any (· == tag) then c.dst.prfTags else tag :: c.dst.prfTags
      let dst' := { c.dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' }
      (fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        bodyRich pm' rm (lookupKey pm' tag) (pm'.map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta resp) =ᵈ
      (fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
        c.contRich resp (assembleState c.secb pm' rm' dst').1 m')) :
    let prfTags' := if c.dst.prfTags.any (· == tag) then c.dst.prfTags else tag :: c.dst.prfTags
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta >>= fun ((dk, cache'), m0) =>
          bodyRich pm rm dk cache' m0 resp) =ᵈ
      c.contDef resp { c.dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' } := by
  intro prfTags'
  let dst' := { c.dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' }
  cases hInT : c.dst.prfTags.any (· == tag) with
  | true =>
      have hTM := mem_of_any_beq_true hInT
      refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_).trans (by
        have hEqF : (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
            fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
              c.contRich resp (assembleState c.secb pm rm' dst').1 m') =
            (fill c.secb dst' >>= fun (st0, m0) => c.contRich resp st0 m0) := by
          unfold fill; simp only [dst', prfTags', hInT, ↓reduceIte, bind_assoc, pure_bind]; rfl
        rw [hEqF]; exact c.hCont resp dst' hD' hInv')
      have hSl : ∀ rm, (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta =
          pure ((lookupKey pm tag, pm.map fun p => (p.1.1, (p.1.2, p.2))), c.dst.hmeta) := fun _ => by
        unfold richEvalSlot; simp only [assembleState]; rw [activeFindPrfCache_of_fillList_mem hpm hTM]; rfl
      simp only [hSl, pure_bind]; exact hRand pm
  | false =>
      have hTNm := not_mem_of_any_beq_false hInT
      have hSwap :
          (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
            fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
              (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta >>= fun ((dk, cache'), m0) =>
                bodyRich pm rm dk cache' m0 resp) =ᵈ
          ((fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
            sampleDRKey96 >>= fun dk => pure ((tag, dk) :: pm)) >>= fun pm' =>
            fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
              c.contRich resp (assembleState c.secb pm' rm' dst').1 m') := by
        simp only [bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_
        have hSl : ∀ rm, (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta =
            (sampleDRKey96 >>= fun dk =>
              pure ((dk, ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))), c.dst.hmeta)) := fun _ => by
          unfold richEvalSlot; simp only [assembleState]; rw [activeFindPrfCache_of_fillList_not_mem hpm hTNm]; rfl
        simp only [hSl, bind_assoc, pure_bind]
        refine (by pmf_swap : _ =ᵈ (sampleDRKey96 >>= fun dk =>
          fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
            bodyRich pm rm dk (((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta resp)).trans ?_
        peel_binds dk; simp only [hConsPrf hTNm pm _ dk]; exact hRand ((tag, dk) :: pm)
      refine hSwap.trans (((fillList_cons_fresh (prfKnown c.secb c.dst) tag c.dst.prfTags
        (prfKnown_find?_eq_none_of_not_mem c.hInv hTNm)).symm.bind_left _).trans ?_)
      have hEqF : (fillList (prfKnown c.secb c.dst) (tag :: c.dst.prfTags) >>= fun pm' =>
          fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
            c.contRich resp (assembleState c.secb pm' rm' dst').1 m') =
          (fill c.secb dst' >>= fun (st0, m0) => c.contRich resp st0 m0) := by
        unfold fill; simp only [dst', prfTags', hInT, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl
      rw [hEqF]; exact c.hCont resp dst' hD' hInv'

/-- Shared deferred-PRF commutation for leaking `richEvalSlot` steps (all 4 `knownLeak` × `prfTags` cases). -/
private theorem FillCtx.prfSlot_leak {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (tag : ActiveTag) (st' : ActiveCoreState S) (m' : Hop4Meta S)
    (randKeys' : List ActivePKeys) (respOfDk : DRKey → KeyIndResponse)
    (hD' : isDeadRich st' m' = false)
    (bodyRich : List (ActiveTag × DRKey) → List (ActivePKeys × DRKey) → DRKey →
      List ActivePrfEntry → Hop4Meta S → KeyIndResponse → ProbComp (Option Bool))
    (hNotTR : c.dst.knownLeak.find? (fun p => p.1 == tag) = none →
      c.dst.knownTestReal.find? (fun p => p.1 == tag) = none)
    (hMkInv : ∀ (kl' : List (ActiveTag × DRKey)),
      (∀ p ∈ kl', p ∈ c.dst.knownLeak ∨ p.1 = tag) →
      DefInv P M_send { c.dst with
        stBase := st', hmeta := m',
        prfTags := if c.dst.prfTags.any (· == tag) then c.dst.prfTags else tag :: c.dst.prfTags,
        randKeys := randKeys', knownLeak := kl' })
    (hConsPrf : tag ∉ c.dst.prfTags → ∀ pm rm dk,
      bodyRich pm rm dk (((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta (respOfDk dk) =
      bodyRich ((tag, dk) :: pm) rm (lookupKey ((tag, dk) :: pm) tag)
        (((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta (respOfDk dk))
    (hRand : ∀ (kl' : List (ActiveTag × DRKey)) pm' dk,
      dk = lookupKey pm' tag →
      let prfTags' := if c.dst.prfTags.any (· == tag) then c.dst.prfTags else tag :: c.dst.prfTags
      let dst' := { c.dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys', knownLeak := kl' }
      (fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        bodyRich pm' rm dk (pm'.map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta (respOfDk dk)) =ᵈ
      (fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
        c.contRich (respOfDk dk) (assembleState c.secb pm' rm' dst').1 m')) :
    let prfTags' := if c.dst.prfTags.any (· == tag) then c.dst.prfTags else tag :: c.dst.prfTags
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta >>= fun ((dk, cache'), m0) =>
          bodyRich pm rm dk cache' m0 (respOfDk dk)) =ᵈ
    (activeDefLeakKey c.dst st' m' prfTags' randKeys' tag respOfDk >>= fun x => c.contDef x.1 x.2) := by
  intro prfTags'
  let dstK (kl' : List (ActiveTag × DRKey)) : ActiveDefState S :=
    { c.dst with
      stBase := st', hmeta := m', prfTags := prfTags',
      randKeys := randKeys', knownLeak := kl' }
  unfold activeDefLeakKey; simp only [hD', Bool.false_eq_true, ↓reduceIte]
  cases hKL : c.dst.knownLeak.find? fun p => p.1 == tag with
  | some pL =>
      rcases pL with ⟨tL, dkL⟩
      have htLEq : tL = tag := by simpa using List.find?_some hKL
      subst tL
      have hTM : tag ∈ c.dst.prfTags := (c.hInv.leakWf (tag, dkL) (List.mem_of_find?_eq_some hKL)).1
      have hInT : c.dst.prfTags.any (· == tag) = true := List.any_eq_true.mpr ⟨tag, hTM, beq_self_eq_true tag⟩
      have hPrfKHit : (prfKnown c.secb c.dst).find? (fun p => p.1 == tag) = some (tag, dkL) := by
        unfold prfKnown; cases c.secb
        · exact hKL
        · exact find?_append_eq_of_left_some hKL
      let dst' := dstK c.dst.knownLeak
      have hInv' : DefInv P M_send dst' := hMkInv c.dst.knownLeak (fun _ h => Or.inl h)
      refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_).trans (by
        have hEqF : (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
            fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
              c.contRich (respOfDk dkL) (assembleState c.secb pm rm' dst').1 m') =
            (fill c.secb dst' >>= fun (st0, m0) => c.contRich (respOfDk dkL) st0 m0) := by
          unfold fill; simp only [dst', dstK, prfTags', hInT, ↓reduceIte, bind_assoc, pure_bind]; rfl
        rw [hEqF]; simp only [pure_bind]; exact c.hCont (respOfDk dkL) dst' hD' hInv')
      have hLk : lookupKey pm tag = dkL := lookupKey_of_find?_some (fillList_find?_of_known hpm hTM hPrfKHit)
      have hSl : ∀ rm, (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta =
          pure ((lookupKey pm tag, pm.map fun p => (p.1.1, (p.1.2, p.2))), c.dst.hmeta) := fun _ => by
        unfold richEvalSlot; simp only [assembleState]; rw [activeFindPrfCache_of_fillList_mem hpm hTM]; rfl
      simp only [hSl, pure_bind, hLk]; exact hRand c.dst.knownLeak pm dkL hLk.symm
  | none =>
      simp only [bind_assoc, pure_bind]
      have hPrfKNone : (prfKnown c.secb c.dst).find? (fun p => p.1 == tag) = none := by
        unfold prfKnown; cases c.secb
        · simp only [Bool.false_eq_true, ↓reduceIte, hKL]
        · simp only [↓reduceIte, find?_append_eq_of_left_none hKL, hNotTR hKL]
      have hConsKnown : ∀ dk, (tag, dk) :: prfKnown c.secb c.dst =
          prfKnown c.secb (dstK ((tag, dk) :: c.dst.knownLeak)) := fun _ => by
        unfold prfKnown; cases c.secb <;> rfl
      have hInvCons : ∀ dk, DefInv P M_send (dstK ((tag, dk) :: c.dst.knownLeak)) := fun dk =>
        hMkInv _ fun p hp => (List.mem_cons.mp hp).elim (fun h => Or.inr (congrArg Prod.fst h)) Or.inl
      cases hInT : c.dst.prfTags.any (· == tag) with
      | true =>
          have hTM := mem_of_any_beq_true hInT
          have hPull :
              (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
                fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
                  (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta >>= fun ((dk, cache'), m0) =>
                    bodyRich pm rm dk cache' m0 (respOfDk dk)) =ᵈ
              ((fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm => pure (lookupKey pm tag, pm)) >>= fun (dk, pm) =>
                fillList (randKnown c.secb (dstK ((tag, dk) :: c.dst.knownLeak))) randKeys' >>= fun rm' =>
                  c.contRich (respOfDk dk) (assembleState c.secb pm rm' (dstK ((tag, dk) :: c.dst.knownLeak))).1 m') := by
            simp only [bind_assoc, pure_bind]
            refine evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_
            have hSl : ∀ rm, (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta =
                pure ((lookupKey pm tag, pm.map fun p => (p.1.1, (p.1.2, p.2))), c.dst.hmeta) := fun _ => by
              unfold richEvalSlot; simp only [assembleState]; rw [activeFindPrfCache_of_fillList_mem hpm hTM]; rfl
            simp only [hSl, pure_bind]
            exact hRand ((tag, lookupKey pm tag) :: c.dst.knownLeak) pm (lookupKey pm tag) rfl
          refine hPull.trans (((fillList_update_known (prfKnown c.secb c.dst) c.dst.prfTags
            c.hInv.prfTagsNd tag hTM hPrfKNone).bind_left _).trans ?_)
          simp only [bind_assoc, pure_bind]; peel_binds dk
          let dst' := dstK ((tag, dk) :: c.dst.knownLeak)
          have hEqF : (fillList ((tag, dk) :: prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
              fillList (randKnown c.secb dst') randKeys' >>= fun rm' =>
                c.contRich (respOfDk dk) (assembleState c.secb pm rm' dst').1 m') =
              (fill c.secb dst' >>= fun (st0, m0) => c.contRich (respOfDk dk) st0 m0) := by
            unfold fill; rw [hConsKnown dk]; simp only [dst', dstK, prfTags', hInT, ↓reduceIte, bind_assoc, pure_bind]; rfl
          rw [hEqF]; exact c.hCont (respOfDk dk) dst' hD' (hInvCons dk)
      | false =>
          have hTNm := not_mem_of_any_beq_false hInT
          have hSwap1 :
              (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
                fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
                  (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta >>= fun ((dk, cache'), m0) =>
                    bodyRich pm rm dk cache' m0 (respOfDk dk)) =ᵈ
              (sampleDRKey96 >>= fun dk =>
                (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm => pure ((tag, dk) :: pm)) >>= fun pm' =>
                  fillList (randKnown c.secb (dstK ((tag, dk) :: c.dst.knownLeak))) randKeys' >>= fun rm' =>
                    c.contRich (respOfDk dk) (assembleState c.secb pm' rm' (dstK ((tag, dk) :: c.dst.knownLeak))).1 m') := by
            refine EvalDistEq.trans
              (my := fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
                sampleDRKey96 >>= fun dk =>
                  fillList (randKnown c.secb (dstK ((tag, dk) :: c.dst.knownLeak))) randKeys' >>= fun rm' =>
                    c.contRich (respOfDk dk) (assembleState c.secb ((tag, dk) :: pm) rm' (dstK ((tag, dk) :: c.dst.knownLeak))).1 m')
              (evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_) ?_
            · have hSl : ∀ rm, (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta =
                  (sampleDRKey96 >>= fun dk =>
                    pure ((dk, ((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))), c.dst.hmeta)) := fun _ => by
                unfold richEvalSlot; simp only [assembleState]; rw [activeFindPrfCache_of_fillList_not_mem hpm hTNm]; rfl
              simp only [hSl, bind_assoc, pure_bind]
              refine (by pmf_swap : _ =ᵈ (sampleDRKey96 >>= fun dk =>
                fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
                  bodyRich pm rm dk (((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta (respOfDk dk))).trans ?_
              peel_binds dk; simp only [hConsPrf hTNm pm _ dk]
              have hLk := (lookupKey_cons_self pm tag dk).symm
              simpa only [← hLk] using hRand ((tag, dk) :: c.dst.knownLeak) ((tag, dk) :: pm) dk hLk
            · refine (by pmf_swap : _ =ᵈ (sampleDRKey96 >>= fun dk =>
                fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
                  fillList (randKnown c.secb (dstK ((tag, dk) :: c.dst.knownLeak))) randKeys' >>= fun rm' =>
                    c.contRich (respOfDk dk) (assembleState c.secb ((tag, dk) :: pm) rm' (dstK ((tag, dk) :: c.dst.knownLeak))).1 m')).trans ?_
              simp only [bind_assoc, pure_bind]; rfl
          refine hSwap1.trans ?_
          peel_binds dk
          refine ((fillList_cons_known (prfKnown c.secb c.dst) tag dk c.dst.prfTags hTNm).symm.bind_left _).trans ?_
          let dst' := dstK ((tag, dk) :: c.dst.knownLeak)
          have hEqF : (fillList ((tag, dk) :: prfKnown c.secb c.dst) (tag :: c.dst.prfTags) >>= fun pm' =>
              fillList (randKnown c.secb dst') randKeys' >>= fun rm' =>
                c.contRich (respOfDk dk) (assembleState c.secb pm' rm' dst').1 m') =
              (fill c.secb dst' >>= fun (st0, m0) => c.contRich (respOfDk dk) st0 m0) := by
            unfold fill; rw [hConsKnown dk]; simp only [dst', dstK, prfTags', hInT, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl
          rw [hEqF]; exact c.hCont (respOfDk dk) dst' hD' (hInvCons dk)

private theorem FillCtx.test_key_hit {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    {st' : ActiveCoreState S} {t : ActiveTag} {pk : ActivePKeys} {dkHit : DRKey}
    (htMem : t ∈ c.dst.prfTags) (hPKMem : pk ∈ c.dst.randKeys)
    (hNotLeak : c.dst.knownLeak.find? (fun p => p.1 == t) = none)
    (hKRealHit : c.dst.knownTestReal.find? (fun p => p.1 == t) = some (t, dkHit))
    (hKR : c.dst.knownTestRand.find? (fun p => p.1 == pk) = some (pk, dkHit))
    (hInv' : DefInv P M_send { c.dst with stBase := st' }) :
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        c.contRich (.drKeyResp (if c.secb then lookupKey pm t else lookupKey rm pk))
          (assembleState c.secb pm rm { c.dst with stBase := st' }).1 c.dst.hmeta) =ᵈ
      c.contDef (.drKeyResp dkHit) { c.dst with stBase := st' } := by
  refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm =>
    evalDistEq_bind_right_of_mem_support _ fun rm hrm => ?_).trans
    (c.nochange (fun _ => hInv') ⟨rfl, rfl, rfl, rfl⟩)
  cases hc : c.secb with
  | true =>
      have hHit : (prfKnown true c.dst).find? (fun p => p.1 == t) = some (t, dkHit) := by
        unfold prfKnown; simp only [↓reduceIte, find?_append_eq_of_left_none hNotLeak, hKRealHit]
      simp only [↓reduceIte, lookupKey_of_find?_some (fillList_find?_of_known (hc ▸ hpm) htMem hHit)]; rfl
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte,
        lookupKey_of_find?_some (fillList_find?_of_known (hc ▸ hrm) hPKMem hKR)]; rfl

private theorem FillCtx.test_key_miss {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    {st' : ActiveCoreState S} {t : ActiveTag} {pk : ActivePKeys}
    (hD' : isDeadRich st' c.dst.hmeta = false) (htMem : t ∈ c.dst.prfTags) (hPKMem : pk ∈ c.dst.randKeys)
    (hNotLeak : c.dst.knownLeak.find? (fun p => p.1 == t) = none)
    (hKRealNone : c.dst.knownTestReal.find? (fun p => p.1 == t) = none)
    (hKR : c.dst.knownTestRand.find? (fun p => p.1 == pk) = none)
    (hInvOfDk : ∀ dk, DefInv P M_send
      { c.dst with
        stBase := st', knownTestReal := (t, dk) :: c.dst.knownTestReal,
        knownTestRand := (pk, dk) :: c.dst.knownTestRand }) :
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        c.contRich (.drKeyResp (if c.secb then lookupKey pm t else lookupKey rm pk))
          (assembleState c.secb pm rm { c.dst with stBase := st' }).1 c.dst.hmeta) =ᵈ
    (sampleDRKey96 >>= fun dk => c.contDef (.drKeyResp dk)
      { c.dst with
        stBase := st', knownTestReal := (t, dk) :: c.dst.knownTestReal,
        knownTestRand := (pk, dk) :: c.dst.knownTestRand }) := by
  cases hc : c.secb with
  | true =>
      simp only [↓reduceIte]
      have hPrfNone : (prfKnown true c.dst).find? (fun p => p.1 == t) = none := by
        unfold prfKnown; simp only [↓reduceIte, find?_append_eq_of_left_none hNotLeak, hKRealNone]
      rw [show (fillList (prfKnown true c.dst) c.dst.prfTags >>= fun pm =>
            fillList (randKnown true c.dst) c.dst.randKeys >>= fun rm =>
              c.contRich (.drKeyResp (lookupKey pm t)) (assembleState true pm rm { c.dst with stBase := st' }).1 c.dst.hmeta) =
          ((fillList (prfKnown true c.dst) c.dst.prfTags >>= fun pm => pure (lookupKey pm t, pm)) >>= fun (dk, pm) =>
            fillList (randKnown true c.dst) c.dst.randKeys >>= fun rm =>
              c.contRich (.drKeyResp dk) (assembleState true pm rm { c.dst with stBase := st' }).1 c.dst.hmeta) from by simp]
      refine ((fillList_update_known (prfKnown true c.dst) c.dst.prfTags
        c.hInv.prfTagsNd t htMem hPrfNone).bind_left _).trans ?_
      simp only [bind_assoc, pure_bind]; peel_binds dk
      let dst' := { c.dst with
        stBase := st', knownTestReal := (t, dk) :: c.dst.knownTestReal,
        knownTestRand := (pk, dk) :: c.dst.knownTestRand }
      have hCongr : fillList ((t, dk) :: prfKnown true c.dst) c.dst.prfTags = fillList (prfKnown true dst') c.dst.prfTags := by
        refine fillList_congr_known _ _ c.dst.prfTags fun x _ => ?_
        unfold prfKnown; simp only [↓reduceIte, dst']
        by_cases hx : t = x
        · subst hx; simp [find?_append_eq_of_left_none hNotLeak]
        · simp only [List.find?_cons, beq_false_of_ne hx]
          cases hLx : c.dst.knownLeak.find? fun p => p.1 == x with
          | some _ => simp [find?_append_eq_of_left_some hLx]
          | none => simp [find?_append_eq_of_left_none hLx, beq_false_of_ne hx]
      rw [hCongr]
      simpa only [fill, prfKnown, randKnown, dst', assembleState, hc, ↓reduceIte, bind_assoc, pure_bind] using
        c.hCont (.drKeyResp dk) dst' hD' (hInvOfDk dk)
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hSwap :
          (fillList (prfKnown false c.dst) c.dst.prfTags >>= fun pm =>
            fillList (randKnown false c.dst) c.dst.randKeys >>= fun rm =>
              c.contRich (.drKeyResp (lookupKey rm pk)) (assembleState false pm rm { c.dst with stBase := st' }).1 c.dst.hmeta) =ᵈ
          ((fillList (randKnown false c.dst) c.dst.randKeys >>= fun rm => pure (lookupKey rm pk, rm)) >>= fun (dk, rm) =>
            fillList (prfKnown false c.dst) c.dst.prfTags >>= fun pm =>
              c.contRich (.drKeyResp dk) (assembleState false pm rm { c.dst with stBase := st' }).1 c.dst.hmeta) :=
        (by pmf_swap : _ =ᵈ (fillList (randKnown false c.dst) c.dst.randKeys >>= fun rm =>
          fillList (prfKnown false c.dst) c.dst.prfTags >>= fun pm =>
            c.contRich (.drKeyResp (lookupKey rm pk)) (assembleState false pm rm { c.dst with stBase := st' }).1 c.dst.hmeta)).trans
          (by simp)
      refine hSwap.trans (((fillList_update_known (randKnown false c.dst) c.dst.randKeys
        c.hInv.randKeysNd pk hPKMem hKR).bind_left _).trans ?_)
      simp only [bind_assoc, pure_bind]; peel_binds dk
      let dst' := { c.dst with
        stBase := st', knownTestReal := (t, dk) :: c.dst.knownTestReal,
        knownTestRand := (pk, dk) :: c.dst.knownTestRand }
      refine (by pmf_swap : _ =ᵈ (fillList (prfKnown false c.dst) c.dst.prfTags >>= fun pm =>
        fillList ((pk, dk) :: randKnown false c.dst) c.dst.randKeys >>= fun rm =>
          c.contRich (.drKeyResp dk) (assembleState false pm rm { c.dst with stBase := st' }).1 c.dst.hmeta)).trans ?_
      simpa only [fill, prfKnown, randKnown, dst', assembleState, hc, Bool.false_eq_true, ↓reduceIte,
        bind_assoc, pure_bind] using c.hCont (.drKeyResp dk) dst' hD' (hInvOfDk dk)

private theorem FillCtx.reveal_key {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    {st' : ActiveCoreState S} {t : ActiveTag}
    (hD' : isDeadRich st' c.dst.hmeta = false) (htMem : t ∈ c.dst.prfTags)
    (hNotTR : c.dst.knownLeak.find? (fun p => p.1 == t) = none →
      c.dst.knownTestReal.find? (fun p => p.1 == t) = none)
    (hMkRevInv : ∀ kl', (∀ p ∈ kl', p ∈ c.dst.knownLeak ∨ p.1 = t) →
      DefInv P M_send { c.dst with stBase := st', knownLeak := kl' }) :
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        c.contRich (.drKeyResp (lookupKey pm t))
          (assembleState c.secb pm rm { c.dst with stBase := st' }).1 c.dst.hmeta) =ᵈ
    ((match c.dst.knownLeak.find? fun p => p.1 == t with
      | some (_, dk) => pure (KeyIndResponse.drKeyResp dk, { c.dst with stBase := st' })
      | none => sampleDRKey96 >>= fun dk =>
          pure (KeyIndResponse.drKeyResp dk, { c.dst with stBase := st', knownLeak := (t, dk) :: c.dst.knownLeak })) >>=
      fun x => c.contDef x.1 x.2) := by
  have hInT : c.dst.prfTags.any (· == t) = true := List.any_eq_true.mpr ⟨t, htMem, beq_self_eq_true t⟩
  have hStep := c.prfSlot_leak t st' c.dst.hmeta c.dst.randKeys .drKeyResp hD'
    (fun pm rm _ _ _ resp => c.contRich resp (assembleState c.secb pm rm { c.dst with stBase := st' }).1 c.dst.hmeta)
    hNotTR (fun kl' hSub => by simpa only [hInT, ↓reduceIte] using hMkRevInv kl' hSub)
    (fun hNm => absurd htMem hNm)
    (fun kl' pm' dk _ => by
      have hRK : randKnown c.secb { c.dst with stBase := st', knownLeak := kl' } = randKnown c.secb c.dst := by
        cases c.secb <;> rfl
      simp only [hInT, ↓reduceIte, hRK, assembleState]; rfl)
  simp only [activeDefLeakKey, hD', hInT, Bool.false_eq_true, ↓reduceIte] at hStep
  refine (evalDistEq_bind_right_of_mem_support _ fun pm hpm => ?_).trans hStep
  have hSl : ∀ rm, (richEvalSlot (assembleState c.secb pm rm c.dst).1 t).run c.dst.hmeta =
      pure ((lookupKey pm t, pm.map fun p => (p.1.1, (p.1.2, p.2))), c.dst.hmeta) := fun _ => by
    unfold richEvalSlot; simp only [assembleState]; rw [activeFindPrfCache_of_fillList_mem hpm htMem]; rfl
  simp only [hSl, pure_bind]; rfl

private theorem FillCtx.killDead_prf_rand {S : Setup} {P : Primitives} {M_send : Nat}
    (c : FillCtx S P M_send) (tag : ActiveTag) (m' : Hop4Meta S)
    (pick : List (ActiveTag × DRKey) → List (ActivePKeys × DRKey) → ProbComp DRKey)
    (mkResp : DRKey → KeyIndResponse)
    (mkSt : List (ActiveTag × DRKey) → List (ActivePKeys × DRKey) → DRKey → DRKey →
      List ActivePrfEntry → ActiveCoreState S)
    (mkM : Hop4Meta S → Hop4Meta S) (hM : mkM c.dst.hmeta = m')
    (hDead : ∀ pm rm dk drk cache', isDeadRich (mkSt pm rm dk drk cache') m' = true) :
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        (richEvalSlot (assembleState c.secb pm rm c.dst).1 tag).run c.dst.hmeta >>= fun ((dk, cache'), m0) =>
          pick pm rm >>= fun drk => c.contRich (mkResp dk) (mkSt pm rm dk drk cache') (mkM m0)) =ᵈ
      (pure none : ProbComp (Option Bool)) :=
  evalDistEq_bind_const_of_mem _ _ _ fun pm _ =>
    evalDistEq_bind_const_of_mem _ _ _ fun rm _ =>
      evalDistEq_bind_const_of_mem _ _ _ fun ((dk, cache'), m0) hm0 =>
        evalDistEq_bind_const_of_mem _ _ _ fun drk _ => by
          rw [richEvalSlot_meta_eq _ _ hm0, hM, c.hDeadRich _ _ _ (hDead pm rm dk drk cache')]

/-! ### Shared `randPick` witnesses & `DefInv` cons helpers (used by both `init` & `acc`) -/

private theorem randPick_witness_core {S : Setup} {P : Primitives} {M_send : Nat}
    {dst : ActiveDefState S} (hInv : DefInv P M_send dst) (pKeys : ActivePKeys)
    (pm0 pm' : List (ActiveTag × DRKey)) (rm0 : List (ActivePKeys × DRKey))
    (pick : ProbComp DRKey) (isHit : Bool)
    (hHit : isHit = true → pick = pure (lookupKey rm0 pKeys))
    (hMiss : isHit = false → pick = sampleDRKey96 ∧ pKeys ∉ dst.randKeys)
    (hOldI : ∀ s ∈ dst.stBase.sessions, assembleInit dst.hmeta pm' rm0 s = assembleInit dst.hmeta pm0 rm0 s)
    (hOldR : ∀ r ∈ dst.stBase.respSessions, assembleResp dst.hmeta pm' rm0 r = assembleResp dst.hmeta pm0 rm0 r) :
    ∃ drk rm', drk ∈ support pick ∧ drk = lookupKey rm' pKeys ∧
      dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm') = dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0) ∧
      dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm') = dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0) := by
  cases isHit with
  | true =>
      refine ⟨lookupKey rm0 pKeys, rm0, by rw [hHit rfl]; simp, rfl,
        List.map_congr_left hOldI, List.map_congr_left hOldR⟩
  | false =>
      obtain ⟨hPick, hPKNm⟩ := hMiss rfl
      obtain ⟨drk, hdrk⟩ := support_sampleDRKey96_nonempty
      have hNoI : ∀ s ∈ dst.stBase.sessions, pKeys ≠ s.pKeys := fun s hs hEq => hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inl ⟨s, hs, hEq.symm⟩))
      have hNoR : ∀ r ∈ dst.stBase.respSessions, pKeys ≠ r.pKeys := fun r hr hEq => hPKNm ((hInv.randKeysMem pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
      refine ⟨drk, (pKeys, drk) :: rm0, hPick ▸ hdrk, (lookupKey_cons_self rm0 pKeys drk).symm, ?_, ?_⟩
      · rw [map_assembleInit_cons_rand dst.hmeta pKeys drk pm' rm0 _ hNoI]; exact List.map_congr_left hOldI
      · rw [map_assembleResp_cons_rand dst.hmeta pKeys drk pm' rm0 _ hNoR]; exact List.map_congr_left hOldR

private theorem randPick_init_witness {S : Setup} {P : Primitives} {M_send : Nat}
    {dst : ActiveDefState S} (hInv : DefInv P M_send dst) (pKeys : ActivePKeys)
    (hNoOldInit : ∀ s0 ∈ dst.stBase.sessions, s0.pKeys ≠ pKeys)
    (pm0 pm' : List (ActiveTag × DRKey)) (rm0 : List (ActivePKeys × DRKey))
    (hOldI : ∀ s ∈ dst.stBase.sessions, assembleInit dst.hmeta pm' rm0 s = assembleInit dst.hmeta pm0 rm0 s)
    (hOldR : ∀ r ∈ dst.stBase.respSessions, assembleResp dst.hmeta pm' rm0 r = assembleResp dst.hmeta pm0 rm0 r) :
    ∃ drk rm',
      drk ∈ support (match (dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0)).find? fun r => pKeys == r.pKeys with
        | none => sampleDRKey96 | some r => pure r.drKeyRand) ∧
      drk = lookupKey rm' pKeys ∧
      dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm') = dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0) ∧
      dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm') = dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0) := by
  rw [find?_map_assembleResp_pKeys]
  cases hFR : dst.stBase.respSessions.find? fun r => pKeys == r.pKeys with
  | some rHit =>
      have hPK : pKeys = rHit.pKeys := by simpa using List.find?_some hFR
      exact randPick_witness_core hInv pKeys pm0 pm' rm0 _ true (fun _ => by simp [assembleResp, ← hPK]) (fun h => by cases h) hOldI hOldR
  | none =>
      refine randPick_witness_core hInv pKeys pm0 pm' rm0 _ false (fun h => by cases h) (fun _ => ⟨rfl, fun hPKM => ?_⟩) hOldI hOldR
      rcases (hInv.randKeysMem pKeys).mp hPKM with ⟨s0, hs0, hEq⟩ | ⟨r0, hr0, hEq⟩
      · exact hNoOldInit s0 hs0 hEq
      · exact absurd (beq_iff_eq.mpr hEq.symm) (by simpa using List.find?_eq_none.mp hFR r0 hr0)

private theorem randPick_acc_witness {S : Setup} {P : Primitives} {M_send : Nat}
    {dst : ActiveDefState S} (hInv : DefInv P M_send dst) (pKeys : ActivePKeys)
    (hNoOldResp : ∀ r0 ∈ dst.stBase.respSessions, r0.pKeys ≠ pKeys)
    (pm0 pm' : List (ActiveTag × DRKey)) (rm0 : List (ActivePKeys × DRKey))
    (hOldI : ∀ s ∈ dst.stBase.sessions, assembleInit dst.hmeta pm' rm0 s = assembleInit dst.hmeta pm0 rm0 s)
    (hOldR : ∀ r ∈ dst.stBase.respSessions, assembleResp dst.hmeta pm' rm0 r = assembleResp dst.hmeta pm0 rm0 r) :
    ∃ drk rm',
      drk ∈ support (match (dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0)).find? fun s => s.pKeys == pKeys with
        | none => sampleDRKey96 | some s => pure s.drKeyRand) ∧
      drk = lookupKey rm' pKeys ∧
      dst.stBase.sessions.map (assembleInit dst.hmeta pm' rm') = dst.stBase.sessions.map (assembleInit dst.hmeta pm0 rm0) ∧
      dst.stBase.respSessions.map (assembleResp dst.hmeta pm' rm') = dst.stBase.respSessions.map (assembleResp dst.hmeta pm0 rm0) := by
  rw [find?_map_assembleInit_pKeys]
  cases hFS : dst.stBase.sessions.find? fun s => s.pKeys == pKeys with
  | some sHit =>
      have hPK : sHit.pKeys = pKeys := by simpa using List.find?_some hFS
      exact randPick_witness_core hInv pKeys pm0 pm' rm0 _ true (fun _ => by simp [assembleInit, hPK]) (fun h => by cases h) hOldI hOldR
  | none =>
      refine randPick_witness_core hInv pKeys pm0 pm' rm0 _ false (fun h => by cases h) (fun _ => ⟨rfl, fun hPKM => ?_⟩) hOldI hOldR
      rcases (hInv.randKeysMem pKeys).mp hPKM with ⟨s0, hs0, hEq⟩ | ⟨r0, hr0, hEq⟩
      · exact absurd (beq_iff_eq.mpr hEq) (by simpa using List.find?_eq_none.mp hFS s0 hs0)
      · exact hNoOldResp r0 hr0 hEq

private theorem randPick_comm_core {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (pKeys : ActivePKeys) (dst' : ActiveDefState S) (pm' : List (ActiveTag × DRKey))
    (resp : KeyIndResponse) (pick : List (ActivePKeys × DRKey) → ProbComp DRKey)
    (mkSt : List (ActivePKeys × DRKey) → DRKey → ActiveCoreState S)
    (hRKDef : dst'.randKeys = if c.dst.randKeys.any (· == pKeys) then c.dst.randKeys else pKeys :: c.dst.randKeys)
    (hRKEq : randKnown c.secb dst' = randKnown c.secb c.dst)
    (hHit : pKeys ∈ c.dst.randKeys → ∀ rm,
      pick rm = pure (lookupKey rm pKeys) ∧ mkSt rm (lookupKey rm pKeys) = (assembleState c.secb pm' rm dst').1)
    (hMiss : pKeys ∉ c.dst.randKeys → ∀ rm,
      pick rm = sampleDRKey96 ∧ ∀ drk, mkSt rm drk = (assembleState c.secb pm' ((pKeys, drk) :: rm) dst').1) :
    (fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
      pick rm >>= fun drk => c.contRich resp (mkSt rm drk) dst'.hmeta) =ᵈ
    (fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
      c.contRich resp (assembleState c.secb pm' rm' dst').1 dst'.hmeta) := by
  rw [hRKEq, hRKDef]
  cases hInRK : c.dst.randKeys.any (· == pKeys) with
  | true =>
      simp only [↓reduceIte]
      have hH := hHit (mem_of_any_beq_true hInRK)
      refine evalDistEq_bind_right_of_mem_support _ fun rm _ => by rw [(hH rm).1, pure_bind, (hH rm).2]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hPKNm := not_mem_of_any_beq_false hInRK
      have hM := hMiss hPKNm
      convert (fillList_cons_fresh (randKnown c.secb c.dst) pKeys c.dst.randKeys
        (randKnown_find?_eq_none_of_not_mem c.hInv hPKNm)).symm.bind_left
        (fun rm' => c.contRich resp (assembleState c.secb pm' rm' dst').1 dst'.hmeta) using 1
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun rm => by rw [(hM rm).1]; exact bind_congr fun drk => by rw [(hM rm).2 drk]

private abbrev initConsDst {S : Setup} (dst : ActiveDefState S) (sess : ActiveInitSess S)
    (dh2 : Bytes) (tag? : Option ActiveTag) (prfTags' : List ActiveTag) (knownLeak' : List (ActiveTag × DRKey)) :
    ActiveDefState S :=
  { dst with
    stBase := { dst.stBase with sessions := sess :: dst.stBase.sessions, sendCnt := dst.stBase.sendCnt + 1 },
    hmeta := { dst.hmeta with
      initMeta := (sess.sid, dh2, tag?) :: dst.hmeta.initMeta,
      badDh2 := dst.hmeta.badDh2 || dst.hmeta.initMeta.any fun x => x.2.1 == dh2 },
    prfTags := prfTags',
    randKeys := if dst.randKeys.any (· == sess.pKeys) then dst.randKeys else sess.pKeys :: dst.randKeys,
    knownLeak := knownLeak' }

private abbrev respConsDst {S : Setup} (dst : ActiveDefState S) (respEntry : ActiveRespSess S)
    (opks' : List ((Nat × Nat × Nat) × ActiveOpk)) (uOpk' uNoOpk' : List (Nat × Nat × Nat))
    (triple' : Nat × UInt32 × UInt32 × Bytes) (tag? : Option ActiveTag)
    (prfTags' : List ActiveTag) (knownLeak' : List (ActiveTag × DRKey)) :
    ActiveDefState S :=
  { dst with
    stBase := { dst.stBase with
      opkEntries := opks', respSessions := respEntry :: dst.stBase.respSessions,
      usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: dst.stBase.seenTriples,
      recvCnt := dst.stBase.recvCnt + 1 },
    hmeta := { dst.hmeta with respMeta := (respEntry.sid, tag?) :: dst.hmeta.respMeta },
    prfTags := prfTags',
    randKeys := if dst.randKeys.any (· == respEntry.pKeys) then dst.randKeys else respEntry.pKeys :: dst.randKeys,
    knownLeak := knownLeak' }

private theorem randPick_init_comm {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (sess : ActiveInitSess S) (dh2 : Bytes) (tag? : Option ActiveTag)
    (prfTags' : List ActiveTag) (knownLeak' : List (ActiveTag × DRKey))
    (pm' : List (ActiveTag × DRKey)) (dk : DRKey) (resp : KeyIndResponse)
    (hSidNotIn : ∀ s ∈ c.dst.stBase.sessions, sess.sid ≠ s.sid)
    (hNoOldInit : ∀ s0 ∈ c.dst.stBase.sessions, s0.pKeys ≠ sess.pKeys)
    (hDkMatch : match tag? with | some t => dk = lookupKey pm' t | none => dk = sess.drKeyReal) :
    let dst' := initConsDst c.dst sess dh2 tag? prfTags' knownLeak'
    (fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
      (match (c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm' rm)).find? fun r => sess.pKeys == r.pKeys with
       | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
        c.contRich resp { c.dst.stBase with
          secb := c.secb,
          sessions := { sess with drKeyReal := dk, drKeyRand := drk } :: c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm' rm),
          respSessions := c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm' rm),
          sendCnt := c.dst.stBase.sendCnt + 1, prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } dst'.hmeta) =ᵈ
      (fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
        c.contRich resp (assembleState c.secb pm' rm' dst').1 dst'.hmeta) := by
  intro dst'
  have hFst : dst'.hmeta.findInitTag sess.sid = tag? := by simp [dst', Hop4Meta.findInitTag]
  have hMapResp : assembleResp dst'.hmeta = assembleResp c.dst.hmeta := rfl
  refine randPick_comm_core c sess.pKeys dst' pm' resp _ _ rfl (by cases c.secb <;> rfl) (fun hIn rm => ?_) (fun hNm rm => ?_)
  · rcases ((c.hInv.randKeysMem sess.pKeys).mp hIn).resolve_left (fun ⟨s0, hs0, hEq⟩ => hNoOldInit s0 hs0 hEq) with ⟨r0, hr0, hR0PK⟩
    cases hFR : c.dst.stBase.respSessions.find? fun r => sess.pKeys == r.pKeys with
    | none => exact absurd (beq_iff_eq.mpr hR0PK.symm) (by simpa using List.find?_eq_none.mp hFR r0 hr0)
    | some rHit =>
        have hRHitPK : sess.pKeys = rHit.pKeys := by simpa using List.find?_some hFR
        refine ⟨by rw [find?_map_assembleResp_pKeys, hFR]; simp [assembleResp, ← hRHitPK], ?_⟩
        simp only [assembleState, dst', List.map_cons, assembleInit, hFst, hMapResp]
        rw [map_assembleInit_cons_meta_dh2 pm' rm c.dst.stBase.sessions hSidNotIn]
        cases hT : tag? <;> simp [hT] at hDkMatch <;> simp [hDkMatch]
  · have hFR : c.dst.stBase.respSessions.find? (fun r => sess.pKeys == r.pKeys) = none := by
      rw [List.find?_eq_none]; intro r hr; simp only [beq_iff_eq]; intro hEq
      exact hNm ((c.hInv.randKeysMem sess.pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
    have hNoI : ∀ s ∈ c.dst.stBase.sessions, sess.pKeys ≠ s.pKeys := fun s hs hEq => hNm ((c.hInv.randKeysMem sess.pKeys).mpr (Or.inl ⟨s, hs, hEq.symm⟩))
    have hNoR : ∀ r ∈ c.dst.stBase.respSessions, sess.pKeys ≠ r.pKeys := fun r hr hEq => hNm ((c.hInv.randKeysMem sess.pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
    refine ⟨by rw [find?_map_assembleResp_pKeys, hFR]; rfl, fun drk => ?_⟩
    simp only [assembleState, dst', List.map_cons, assembleInit, hFst, hMapResp, lookupKey_cons_self]
    rw [map_assembleInit_cons_meta_dh2 pm' ((sess.pKeys, drk) :: rm) c.dst.stBase.sessions hSidNotIn,
      map_assembleInit_cons_rand c.dst.hmeta sess.pKeys drk pm' rm c.dst.stBase.sessions hNoI,
      map_assembleResp_cons_rand c.dst.hmeta sess.pKeys drk pm' rm c.dst.stBase.respSessions hNoR]
    cases hT : tag? <;> simp [hT] at hDkMatch <;> simp [hDkMatch]

private theorem randPick_acc_comm {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (respEntry : ActiveRespSess S) (opks' : List ((Nat × Nat × Nat) × ActiveOpk))
    (uOpk' uNoOpk' : List (Nat × Nat × Nat)) (triple' : Nat × UInt32 × UInt32 × Bytes)
    (tag? : Option ActiveTag) (prfTags' : List ActiveTag) (knownLeak' : List (ActiveTag × DRKey))
    (pm' : List (ActiveTag × DRKey)) (dk : DRKey) (resp : KeyIndResponse)
    (hSidNotIn : ∀ r ∈ c.dst.stBase.respSessions, respEntry.sid ≠ r.sid)
    (hNoOldResp : ∀ r0 ∈ c.dst.stBase.respSessions, r0.pKeys ≠ respEntry.pKeys)
    (hDkMatch : match tag? with | some t => dk = lookupKey pm' t | none => dk = respEntry.drKeyReal) :
    let dst' := respConsDst c.dst respEntry opks' uOpk' uNoOpk' triple' tag? prfTags' knownLeak'
    (fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
      (match (c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm' rm)).find? fun s => s.pKeys == respEntry.pKeys with
       | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
        c.contRich resp { c.dst.stBase with
          secb := c.secb, opkEntries := opks',
          sessions := c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm' rm),
          respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
            c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm' rm),
          usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: c.dst.stBase.seenTriples,
          recvCnt := c.dst.stBase.recvCnt + 1, prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } dst'.hmeta) =ᵈ
      (fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
        c.contRich resp (assembleState c.secb pm' rm' dst').1 dst'.hmeta) := by
  intro dst'
  have hFst : dst'.hmeta.findRespTag respEntry.sid = tag? := by simp [dst', Hop4Meta.findRespTag]
  have hMapInit : assembleInit dst'.hmeta = assembleInit c.dst.hmeta := rfl
  refine randPick_comm_core c respEntry.pKeys dst' pm' resp _ _ rfl (by cases c.secb <;> rfl) (fun hIn rm => ?_) (fun hNm rm => ?_)
  · rcases ((c.hInv.randKeysMem respEntry.pKeys).mp hIn).resolve_right (fun ⟨r0, hr0, hEq⟩ => hNoOldResp r0 hr0 hEq) with ⟨s0, hs0, hS0PK⟩
    cases hFS : c.dst.stBase.sessions.find? fun s => s.pKeys == respEntry.pKeys with
    | none => exact absurd (beq_iff_eq.mpr hS0PK) (by simpa using List.find?_eq_none.mp hFS s0 hs0)
    | some sHit =>
        have hSHitPK : sHit.pKeys = respEntry.pKeys := by simpa using List.find?_some hFS
        refine ⟨by rw [find?_map_assembleInit_pKeys, hFS]; simp [assembleInit, hSHitPK], ?_⟩
        simp only [assembleState, dst', List.map_cons, assembleResp, hFst, hMapInit]
        rw [map_assembleResp_cons_meta pm' rm c.dst.stBase.respSessions hSidNotIn]
        cases hT : tag? <;> simp [hT] at hDkMatch <;> simp [hDkMatch]
  · have hFS : c.dst.stBase.sessions.find? (fun s => s.pKeys == respEntry.pKeys) = none := by
      rw [List.find?_eq_none]; intro s hs; simp only [beq_iff_eq]; intro hEq
      exact hNm ((c.hInv.randKeysMem respEntry.pKeys).mpr (Or.inl ⟨s, hs, hEq⟩))
    have hNoI : ∀ s ∈ c.dst.stBase.sessions, respEntry.pKeys ≠ s.pKeys := fun s hs hEq => hNm ((c.hInv.randKeysMem respEntry.pKeys).mpr (Or.inl ⟨s, hs, hEq.symm⟩))
    have hNoR : ∀ r ∈ c.dst.stBase.respSessions, respEntry.pKeys ≠ r.pKeys := fun r hr hEq => hNm ((c.hInv.randKeysMem respEntry.pKeys).mpr (Or.inr ⟨r, hr, hEq.symm⟩))
    refine ⟨by rw [find?_map_assembleInit_pKeys, hFS]; rfl, fun drk => ?_⟩
    simp only [assembleState, dst', List.map_cons, assembleResp, hFst, hMapInit, lookupKey_cons_self]
    rw [map_assembleResp_cons_meta pm' ((respEntry.pKeys, drk) :: rm) c.dst.stBase.respSessions hSidNotIn,
      map_assembleInit_cons_rand c.dst.hmeta respEntry.pKeys drk pm' rm c.dst.stBase.sessions hNoI,
      map_assembleResp_cons_rand c.dst.hmeta respEntry.pKeys drk pm' rm c.dst.stBase.respSessions hNoR]
    cases hT : tag? <;> simp [hT] at hDkMatch <;> simp [hDkMatch]

private theorem FillCtx.defInv_cons_init {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (sess : ActiveInitSess S) (hUntest : sess.tested = false) (dh2 : Bytes) (tag? : Option ActiveTag)
    (prfTags' : List ActiveTag) (knownLeak' : List (ActiveTag × DRKey))
    (hSidNotIn : ∀ s ∈ c.dst.stBase.sessions, sess.sid ≠ s.sid)
    (hTagsNd' : prfTags'.Nodup) (hTagsSub : ∀ t ∈ c.dst.prfTags, t ∈ prfTags')
    (hTagIn' : ∀ t, tag? = some t → t ∈ prfTags')
    (hLeakWf' : ∀ p ∈ knownLeak', p.1 ∈ prfTags' ∧
      (p ∈ c.dst.knownLeak ∨ (tag? = some p.1 ∧ sess.fresh = false)))
    (hStep : ∀ pm0 rm0, pm0 ∈ support (fillList (prfKnown false c.dst) c.dst.prfTags) →
      rm0 ∈ support (fillList (randKnown false c.dst) c.dst.randKeys) →
      ∃ pm' rm', pm'.map Prod.fst = prfTags' ∧
        ∃ r0, ((r0, (assembleState false pm' rm' (initConsDst c.dst sess dh2 tag? prfTags' knownLeak')).1),
          (initConsDst c.dst sess dh2 tag? prfTags' knownLeak').hmeta) ∈
          support ((activePrfRichStep P M_send c.roMode c.allowRevealDh c.q
            (assembleState false pm0 rm0 c.dst).1).run c.dst.hmeta)) :
    DefInv P M_send (initConsDst c.dst sess dh2 tag? prfTags' knownLeak') := by
  let dst' := initConsDst c.dst sess dh2 tag? prfTags' knownLeak'
  have hOldTag : ∀ s ∈ c.dst.stBase.sessions, dst'.hmeta.findInitTag s.sid = c.dst.hmeta.findInitTag s.sid := fun s hs => by
    unfold Hop4Meta.findInitTag; simp [dst', beq_false_of_ne (hSidNotIn s hs)]
  have hInitTagsIn : ∀ s ∈ dst'.stBase.sessions, ∀ t, dst'.hmeta.findInitTag s.sid = some t → t ∈ prfTags' := fun s hs t ht => by
    rcases List.mem_cons.mp hs with rfl | hsOld
    · exact hTagIn' t (by simpa [dst', initConsDst, Hop4Meta.findInitTag] using ht)
    · exact hTagsSub t (c.hInv.initTagsIn s hsOld t ((hOldTag s hsOld).symm.trans ht))
  have hRespTagsIn : ∀ r ∈ dst'.stBase.respSessions, ∀ t, dst'.hmeta.findRespTag r.sid = some t → t ∈ prfTags' := fun r hr t ht =>
    hTagsSub t (c.hInv.respTagsIn r hr t ht)
  exact {
    rich := c.mkRich dst' hTagsNd' hInitTagsIn hRespTagsIn (by
      obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := c.hInv.baseRich
      obtain ⟨pm1, rm1, hK1, r0, hSt1⟩ := hStep pm0 rm0 hpm0 hrm0
      exact ⟨pm0, rm0, pm1, rm1, hpm0, hrm0, hK1, r0, hSt1⟩),
    prfTagsNd := hTagsNd', randKeysNd := nodup_insertIfAbsent c.hInv.randKeysNd sess.pKeys,
    initTagsIn := hInitTagsIn, respTagsIn := hRespTagsIn,
    randKeysMem := randKeysMem_cons_init c.hInv.randKeysMem sess,
    leakWf := fun p hp => by
      obtain ⟨h1, h2⟩ := hLeakWf' p hp; refine ⟨h1, ?_⟩
      rcases h2 with hOld | ⟨hTEq, hUnf⟩
      · rcases (c.hInv.leakWf p hOld).2 with ⟨s, hs, hT, hB⟩ | hR
        · exact Or.inl ⟨s, List.mem_cons_of_mem _ hs, (hOldTag s hs).trans hT, hB⟩
        · exact Or.inr hR
      · exact Or.inl ⟨sess, List.mem_cons_self, by simp [Hop4Meta.findInitTag, hTEq], Or.inr hUnf⟩,
    testRealWf := fun p hp => by
      obtain ⟨h1, h2⟩ := c.hInv.testRealWf p hp; refine ⟨hTagsSub p.1 h1, ?_⟩
      rcases h2 with ⟨s, hs, hTe, hT⟩ | hR
      · exact Or.inl ⟨s, List.mem_cons_of_mem _ hs, hTe, (hOldTag s hs).trans hT⟩
      · exact Or.inr hR,
    testRandWf := fun p hp => (c.hInv.testRandWf p hp).imp (fun ⟨s, hs, hTe, hPK⟩ => ⟨s, List.mem_cons_of_mem _ hs, hTe, hPK⟩) id,
    testedSync := ⟨fun s hs hTe => by
      rcases List.mem_cons.mp hs with rfl | hsOld
      · rw [hUntest] at hTe; cases hTe
      · obtain ⟨t, dk, hT, h1, h2⟩ := c.hInv.testedSync.1 s hsOld hTe
        exact ⟨t, dk, (hOldTag s hsOld).trans hT, h1, h2⟩, c.hInv.testedSync.2⟩ }

private theorem FillCtx.defInv_cons_resp {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (respEntry : ActiveRespSess S) (hUntest : respEntry.tested = false)
    (opks' : List ((Nat × Nat × Nat) × ActiveOpk))
    (uOpk' uNoOpk' : List (Nat × Nat × Nat)) (triple' : Nat × UInt32 × UInt32 × Bytes)
    (tag? : Option ActiveTag) (prfTags' : List ActiveTag) (knownLeak' : List (ActiveTag × DRKey))
    (hSidNotIn : ∀ r ∈ c.dst.stBase.respSessions, respEntry.sid ≠ r.sid)
    (hTagsNd' : prfTags'.Nodup) (hTagsSub : ∀ t ∈ c.dst.prfTags, t ∈ prfTags')
    (hTagIn' : ∀ t, tag? = some t → t ∈ prfTags')
    (hLeakWf' : ∀ p ∈ knownLeak', p.1 ∈ prfTags' ∧
      (p ∈ c.dst.knownLeak ∨ (tag? = some p.1 ∧ respEntry.senderHon = false)))
    (hStep : ∀ pm0 rm0, pm0 ∈ support (fillList (prfKnown false c.dst) c.dst.prfTags) →
      rm0 ∈ support (fillList (randKnown false c.dst) c.dst.randKeys) →
      ∃ pm' rm', pm'.map Prod.fst = prfTags' ∧
        ∃ r0, ((r0, (assembleState false pm' rm' (respConsDst c.dst respEntry opks' uOpk' uNoOpk' triple' tag? prfTags' knownLeak')).1),
          (respConsDst c.dst respEntry opks' uOpk' uNoOpk' triple' tag? prfTags' knownLeak').hmeta) ∈
          support ((activePrfRichStep P M_send c.roMode c.allowRevealDh c.q
            (assembleState false pm0 rm0 c.dst).1).run c.dst.hmeta)) :
    DefInv P M_send (respConsDst c.dst respEntry opks' uOpk' uNoOpk' triple' tag? prfTags' knownLeak') := by
  let dst' := respConsDst c.dst respEntry opks' uOpk' uNoOpk' triple' tag? prfTags' knownLeak'
  have hOldTag : ∀ r ∈ c.dst.stBase.respSessions, dst'.hmeta.findRespTag r.sid = c.dst.hmeta.findRespTag r.sid := fun r hr => by
    unfold Hop4Meta.findRespTag; simp [dst', beq_false_of_ne (hSidNotIn r hr)]
  have hInitTagsIn : ∀ s ∈ dst'.stBase.sessions, ∀ t, dst'.hmeta.findInitTag s.sid = some t → t ∈ prfTags' := fun s hs t ht =>
    hTagsSub t (c.hInv.initTagsIn s hs t ht)
  have hRespTagsIn : ∀ r ∈ dst'.stBase.respSessions, ∀ t, dst'.hmeta.findRespTag r.sid = some t → t ∈ prfTags' := fun r hr t ht => by
    rcases List.mem_cons.mp hr with rfl | hrOld
    · exact hTagIn' t (by simpa [dst', respConsDst, Hop4Meta.findRespTag] using ht)
    · exact hTagsSub t (c.hInv.respTagsIn r hrOld t ((hOldTag r hrOld).symm.trans ht))
  exact {
    rich := c.mkRich dst' hTagsNd' hInitTagsIn hRespTagsIn (by
      obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := c.hInv.baseRich
      obtain ⟨pm1, rm1, hK1, r0, hSt1⟩ := hStep pm0 rm0 hpm0 hrm0
      exact ⟨pm0, rm0, pm1, rm1, hpm0, hrm0, hK1, r0, hSt1⟩),
    prfTagsNd := hTagsNd', randKeysNd := nodup_insertIfAbsent c.hInv.randKeysNd respEntry.pKeys,
    initTagsIn := hInitTagsIn, respTagsIn := hRespTagsIn,
    randKeysMem := randKeysMem_cons_resp c.hInv.randKeysMem respEntry,
    leakWf := fun p hp => by
      obtain ⟨h1, h2⟩ := hLeakWf' p hp; refine ⟨h1, ?_⟩
      rcases h2 with hOld | ⟨hTEq, hShF⟩
      · rcases (c.hInv.leakWf p hOld).2 with hS | ⟨r, hr, hT, hB⟩
        · exact Or.inl hS
        · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, (hOldTag r hr).trans hT, hB⟩
      · exact Or.inr ⟨respEntry, List.mem_cons_self, by simp [Hop4Meta.findRespTag, hTEq], Or.inr hShF⟩,
    testRealWf := fun p hp => by
      obtain ⟨h1, h2⟩ := c.hInv.testRealWf p hp; refine ⟨hTagsSub p.1 h1, ?_⟩
      rcases h2 with hS | ⟨r, hr, hTe, hT⟩
      · exact Or.inl hS
      · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hTe, (hOldTag r hr).trans hT⟩,
    testRandWf := fun p hp => (c.hInv.testRandWf p hp).imp id (fun ⟨r, hr, hTe, hPK⟩ => ⟨r, List.mem_cons_of_mem _ hr, hTe, hPK⟩),
    testedSync := ⟨c.hInv.testedSync.1, fun r hr hTe => by
      rcases List.mem_cons.mp hr with rfl | hrOld
      · rw [hUntest] at hTe; cases hTe
      · obtain ⟨t, dk, hT, h1, h2⟩ := c.hInv.testedSync.2 r hrOld hTe
        exact ⟨t, dk, (hOldTag r hrOld).trans hT, h1, h2⟩⟩ }

/-! ### Modular Single-Step Commutation Lemmas (`init`, `acc`, `test`, `reveal`, `commute`) -/

private theorem fill_step_init {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput)
    (hRichDef : ∀ st m, (activePrfRichStep P M_send c.roMode c.allowRevealDh c.q st).run m =
      (activeInitiateCore P isOpk sid u bu (richInitPlug P (some sid)) st).run m)
    (hDefDef : activeDefStep P M_send c.roMode c.allowRevealDh c.q c.dst =
      activeDefInit P isOpk sid u bu c.dst) : c.Goal := by
  rw [FillCtx.Goal, hDefDef]; unfold activeDefInit
  simp only [hRichDef, fill, activeInitiateCore, assembleState, stateT_run_ite,
    StateT.run_pure, bind_assoc, pure_bind]
  have hAnySid : ∀ pm rm, ((c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm)).any fun s => s.sid == sid) =
      c.dst.stBase.sessions.any fun s => s.sid == sid := fun _ _ => by simp [List.any_map, Function.comp_def, assembleInit]
  simp only [hAnySid]
  by_cases hPre : (!((if isOpk then bu.opkB?.isSome else bu.opkB?.isNone) &&
      ((bu.ikB.length == 32) && (bu.spkB.length == 32) && (bu.pqspkB.length == SignalPqxdh.kyberPkLen) &&
        bu.opkB?.elim true (fun p => p.2.length == 32)) &&
      !(c.dst.stBase.sessions.any fun s => s.sid == sid))) = true
  · simp only [hPre, ↓reduceIte, pure_bind]
    conv_lhs =>
      arg 2; intro pm; arg 2; intro rm; arg 1
      rw [ite_eq_left_iff.mpr (fun hF => absurd (by cases hB : bu.opkB? <;> simpa [hB] using hPre) hF)]
    simp only [pure_bind]; exact c.nochangeSame
  simp only [eq_false hPre, ↓reduceIte]
  conv_lhs =>
    arg 2; intro pm; arg 2; intro rm; arg 1
    rw [ite_eq_right_iff.mpr (fun hT => absurd (by cases hB : bu.opkB? <;> simpa [hB] using hT) hPre)]
  have hSidNotIn : ∀ s ∈ c.dst.stBase.sessions, sid ≠ s.sid := fun s hs hEq => by
    have hA : (c.dst.stBase.sessions.any fun x => x.sid == sid) = true := List.any_eq_true.mpr ⟨s, hs, beq_iff_eq.mpr hEq.symm⟩
    simp [hA] at hPre
  cases hFU : c.dst.stBase.principals.find? fun p => p.1 == u.val with
  | none => simp only [pure_bind]; exact c.nochangeSame
  | some uPair =>
      rcases uPair with ⟨uIdx, uEntry⟩
      by_cases hKosk : (!activeKoskBundleOk c.dst.stBase.principals c.dst.stBase.spkBundles
          c.dst.stBase.opkEntries c.dst.stBase.advKeysP8 (P.pow8 bu.ikB) (P.pow8 bu.spkB)
          (bu.opkB?.map fun (_, opk) => P.pow8 opk)) = true
      · simp only [hKosk, ↓reduceIte, pure_bind]; exact c.nochangeSame
      simp only [eq_false hKosk, ↓reduceIte]
      by_cases hSig : (!(P.sigVerify (activeResolveSigPk c.dst.stBase.principals bu.ikB (P.pow8 bu.ikB))
          (SignalPqxdh.encodeEC bu.spkB) bu.spkSig &&
          P.sigVerify (activeResolveSigPk c.dst.stBase.principals bu.ikB (P.pow8 bu.ikB))
            (SignalPqxdh.encodeKEM bu.pqspkB) bu.pqspkSig)) = true
      · simp only [hSig, ↓reduceIte, pure_bind]; exact c.nochangeSame
      simp only [eq_false hSig, ↓reduceIte, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine (evalDistEq_swap_fill2 _ _ sampleBytes32 _).trans ?_
      refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun ekASk hEk => ?_
      let dh1 := P.x25519 uEntry.secIKA0 bu.spkB; let dh2 := P.x25519 ekASk bu.ikB
      let dh3 := P.x25519 ekASk bu.spkB; let dh4? := bu.opkB?.map fun p => P.x25519 ekASk p.2
      have hNoOldInitPK : ∀ (kemCt : Bytes),
          (c.dst.hmeta.badDh2 || c.dst.hmeta.initMeta.any fun x => x.2.1 == dh2) = false →
          let pKeys : ActivePKeys := ⟨uEntry.ikAPkP8, P.pow8 bu.ikB, P.pow8 bu.spkB,
            bu.opkB?.map fun (_, opk) => P.pow8 opk, P.x25519Base ekASk, bu.pqspkB, kemCt⟩
          ∀ s0 ∈ c.dst.stBase.sessions, s0.pKeys ≠ pKeys := fun kemCt hNoDh2' s0 hs0 hEqPK => by
        let pKeys : ActivePKeys := ⟨uEntry.ikAPkP8, P.pow8 bu.ikB, P.pow8 bu.spkB,
          bu.opkB?.map fun (_, opk) => P.pow8 opk, P.x25519Base ekASk, bu.pqspkB, kemCt⟩
        obtain ⟨pm0, rm0, _, _, hR0⟩ := c.hInv.baseRich
        rcases hR0.initWf _ (List.mem_map_of_mem hs0) with ⟨_, ikB0, _, _, _, hM0, _, hBase0, _, _, hIk0Len, hIk0P8, ⟨skB, _, hSkBP8⟩, _⟩
        have hIkBLen : bu.ikB.length = 32 := by
          have hPreF := Bool.eq_false_iff.mpr hPre; simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hPreF; tauto
        have hDh2Eq : P.x25519 s0.ekASk ikB0 = dh2 := by
          simp only [assembleInit] at hBase0
          have h1 : P.x25519 s0.ekASk ikB0 = P.x25519 skB pKeys.ekAPk := by
            rw [c.hP.x25519_pow8_congr s0.ekASk ikB0 (P.x25519Base skB) hIk0Len (c.hP.x25519Base_len skB)
              (hIk0P8.symm.trans hSkBP8), c.hP.x25519_comm, ← hBase0, hEqPK]
          have h2 : dh2 = P.x25519 skB pKeys.ekAPk := by
            have hP8B : P.pow8 bu.ikB = P.pow8 (P.x25519Base skB) := (congrArg ActivePKeys.peerIkP8 hEqPK).symm.trans hSkBP8
            dsimp only [dh2, pKeys]
            rw [c.hP.x25519_pow8_congr ekASk bu.ikB (P.x25519Base skB) hIkBLen (c.hP.x25519Base_len skB) hP8B, c.hP.x25519_comm]
          exact h1.trans h2.symm
        have hDupT : (c.dst.hmeta.initMeta.any fun x => x.2.1 == dh2) = true := List.any_eq_true.mpr ⟨_, hM0, beq_iff_eq.mpr hDh2Eq⟩
        simp [hDupT] at hNoDh2'
      cases hFB : c.dst.stBase.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none =>
          simp only [richInitPlug, hFB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          refine (evalDistEq_swap_fill2 _ _ sampleBytes32 _).trans ?_
          refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hCoins => ?_
          cases hEnc : P.kemEncaps bu.pqspkB coins with
          | none => simp only [StateT.run_pure, pure_bind]; exact c.nochangeSame
          | some sc =>
              rcases sc with ⟨ss, kemCt⟩
              simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, StateT.run_get, StateT.run_set, bind_assoc, pure_bind]
              let detDk := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
              let pKeys : ActivePKeys := ⟨uEntry.ikAPkP8, P.pow8 bu.ikB, P.pow8 bu.spkB,
                bu.opkB?.map fun (_, opk) => P.pow8 opk, P.x25519Base ekASk, bu.pqspkB, kemCt⟩
              let prov := activeCheckBundleProv c.dst.stBase.principals c.dst.stBase.spkBundles
                c.dst.stBase.opkEntries (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB
              let sess : ActiveInitSess S := ⟨sid, activeIsHonestUncorrupted c.dst.stBase.principals (P.pow8 bu.ikB),
                prov.1, prov.2.1, prov.2.2, false, false, pKeys, ekASk, detDk, default⟩
              let st' := { c.dst.stBase with sessions := sess :: c.dst.stBase.sessions, sendCnt := c.dst.stBase.sendCnt + 1 }
              let m' := { c.dst.hmeta with
                initMeta := (sid, dh2, none) :: c.dst.hmeta.initMeta,
                badDh2 := c.dst.hmeta.badDh2 || c.dst.hmeta.initMeta.any fun x => x.2.1 == dh2 }
              let randKeys' := if c.dst.randKeys.any (· == pKeys) then c.dst.randKeys else pKeys :: c.dst.randKeys
              let dst' := { c.dst with stBase := st', hmeta := m', randKeys := randKeys' }
              let hdr : HandshakeHdr := ⟨uEntry.ikAPk, P.x25519Base ekASk, bu.spkId, bu.opkB?.map Prod.fst, bu.pqspkId, kemCt⟩
              cases hD' : isDeadRich st' m' with
              | true =>
                  cases activeFindHonestPrin c.dst.stBase.principals (P.pow8 bu.ikB) <;>
                    (simp only [StateT.run_pure, pure_bind]; rw [c.hDeadDef _ dst' hD']
                     exact evalDistEq_bind_const_of_mem _ _ _ fun pm _ =>
                       evalDistEq_bind_const_of_mem _ _ _ fun rm _ =>
                         evalDistEq_bind_const_of_mem _ _ _ fun drk _ => by
                           rw [c.hDeadRich _ _ _ (by
                             have : isDeadRich { c.dst.stBase with
                               secb := c.secb,
                               sessions := { sess with drKeyRand := drk } :: c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm),
                               respSessions := c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm rm),
                               sendCnt := c.dst.stBase.sendCnt + 1, prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } m' = isDeadRich st' m' := by
                               simp only [isDeadRich, st', sess, List.any_cons, List.any_map, Function.comp_def, assembleInit, assembleResp]
                             rw [this]; exact hD')])
              | false =>
                  have hNoDh2' : m'.badDh2 = false := by unfold isDeadRich at hD'; cases h : m'.badDh2 <;> simp [h] at hD' ⊢
                  have hNoOld := hNoOldInitPK kemCt hNoDh2'
                  have hInv' : DefInv P M_send dst' := c.defInv_cons_init sess rfl dh2 none c.dst.prfTags c.dst.knownLeak
                    hSidNotIn c.hInv.prfTagsNd (fun _ h => h) (fun _ h => by cases h)
                    (fun p hp => ⟨(c.hInv.leakWf p hp).1, Or.inl hp⟩)
                    (fun pm0 rm0 hpm0 _ => by
                      obtain ⟨drk, rm', hdrk, hLk, hOldI, hOldR⟩ := randPick_init_witness c.hInv pKeys hNoOld pm0 pm0 rm0 (fun _ _ => rfl) (fun _ _ => rfl)
                      refine ⟨pm0, rm', fillList_keys hpm0,
                        match activeFindHonestPrin c.dst.stBase.principals (P.pow8 bu.ikB) with
                        | some _ => .hdrResp hdr | none => .initUnfreshResp detDk hdr, ?_⟩
                      rw [hRichDef]; unfold activeInitiateCore
                      simp only [assembleState, hAnySid, stateT_run_ite]
                      rw [ite_eq_right_iff.mpr (fun hT => absurd (by cases hB : bu.opkB? <;> simpa [hB] using hT) hPre)]
                      simp only [hFU, eq_false hKosk, eq_false hSig,
                        ↓reduceIte, richInitPlug, hFB, StateT.run_bind, StateT.run_lift,
                        bind_assoc, pure_bind, mem_support_bind_iff]
                      refine ⟨ekASk, hEk, coins, hCoins, ?_⟩
                      simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
                      refine ⟨((some (kemCt, detDk, pm0.map fun p => (p.1.1, (p.1.2, p.2)))), m'), ?_, ?_⟩
                      · simp only [mem_support_pure_iff, m', detDk, dh1, dh2, dh3, dh4?]
                      simp only [StateT.run_bind, StateT.run_lift,
                        bind_assoc, pure_bind, mem_support_bind_iff]
                      refine ⟨drk, hdrk, ?_⟩
                      have hStEq : ({ c.dst.stBase with
                          secb := false,
                          sessions := { sess with drKeyRand := drk } :: c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm0 rm0),
                          respSessions := c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm0 rm0),
                          sendCnt := c.dst.stBase.sendCnt + 1, prfCache := pm0.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                          (assembleState false pm0 rm' dst').1 := by
                        have hMapR : assembleResp m' = assembleResp c.dst.hmeta := rfl
                        simp only [assembleState, dst', st', m', sess, List.map_cons, assembleInit,
                          Hop4Meta.findInitTag, List.find?_cons, beq_self_eq_true, Option.bind_some, hMapR, ← hLk]
                        rw [map_assembleInit_cons_meta_dh2 pm0 rm' c.dst.stBase.sessions hSidNotIn, hOldI, hOldR]
                      cases activeFindHonestPrin c.dst.stBase.principals (P.pow8 bu.ikB) <;>
                        exact congrArg (fun x => ((_, x), m')) hStEq.symm)
                  cases activeFindHonestPrin c.dst.stBase.principals (P.pow8 bu.ikB) <;>
                    (simp only [StateT.run_pure, pure_bind]
                     refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                       randPick_init_comm c sess dh2 none c.dst.prfTags c.dst.knownLeak pm detDk _ hSidNotIn hNoOld rfl).trans ?_
                     have hEqF : ∀ resp, (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
                         fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
                           c.contRich resp (assembleState c.secb pm rm' dst').1 m') =
                         (fill c.secb dst' >>= fun (st0, m0) => c.contRich resp st0 m0) := fun _ => by
                       unfold fill; simp only [dst', prfKnown, bind_assoc, pure_bind]; rfl
                     rw [hEqF]; exact c.hCont _ dst' hD' hInv')
      | some bPair =>
          rcases bPair with ⟨bKey, bE⟩
          simp only [richInitPlug, hFB]
          cases hFSl : bE.revSlots.find? fun sl => sl.sIdx == c.dst.stBase.sendCnt with
          | none => simp only [StateT.run_pure, pure_bind]; exact c.nochangeSame
          | some slot =>
              dsimp only
              cases hFirst : activeFirstSlot bE.revSlots slot.ct with
              | none => simp only [StateT.run_pure, pure_bind]; exact c.nochangeSame
              | some slotMin =>
                  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                  let kemCt := slot.ct; let tag : ActiveTag := ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                  let pKeys : ActivePKeys := ⟨uEntry.ikAPkP8, P.pow8 bu.ikB, P.pow8 bu.spkB,
                    bu.opkB?.map fun (_, opk) => P.pow8 opk, P.x25519Base ekASk, bu.pqspkB, kemCt⟩
                  let prov := activeCheckBundleProv c.dst.stBase.principals c.dst.stBase.spkBundles
                    c.dst.stBase.opkEntries (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB
                  let sess : ActiveInitSess S := ⟨sid, activeIsHonestUncorrupted c.dst.stBase.principals (P.pow8 bu.ikB),
                    prov.1, prov.2.1, prov.2.2, false, false, pKeys, ekASk, default, default⟩
                  let st' := { c.dst.stBase with sessions := sess :: c.dst.stBase.sessions, sendCnt := c.dst.stBase.sendCnt + 1 }
                  let m' := { c.dst.hmeta with
                    initMeta := (sid, dh2, some tag) :: c.dst.hmeta.initMeta,
                    badDh2 := c.dst.hmeta.badDh2 || c.dst.hmeta.initMeta.any fun x => x.2.1 == dh2 }
                  let prfTags' := if c.dst.prfTags.any (· == tag) then c.dst.prfTags else tag :: c.dst.prfTags
                  let randKeys' := if c.dst.randKeys.any (· == pKeys) then c.dst.randKeys else pKeys :: c.dst.randKeys
                  let hdr : HandshakeHdr := ⟨uEntry.ikAPk, P.x25519Base ekASk, bu.spkId, bu.opkB?.map Prod.fst, bu.pqspkId, kemCt⟩
                  cases hD' : isDeadRich st' m' with
                  | true =>
                      have hKill : ∀ (respF : DRKey → KeyIndResponse), _ =ᵈ pure none := fun respF =>
                        c.killDead_prf_rand tag m'
                          (fun pm rm => match (c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm rm)).find? fun r => pKeys == r.pKeys with
                            | none => sampleDRKey96 | some r => pure r.drKeyRand) respF
                          (fun pm rm dk drk cache' => { c.dst.stBase with
                            secb := c.secb,
                            sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                              c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm),
                            respSessions := c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm rm),
                            sendCnt := c.dst.stBase.sendCnt + 1, prfCache := cache' })
                          (fun m0 => { m0 with
                            initMeta := (sid, dh2, some tag) :: m0.initMeta,
                            badDh2 := m0.badDh2 || m0.initMeta.any fun x => x.2.1 == dh2 }) rfl
                          (fun pm rm dk drk cache' => by
                            have : isDeadRich { c.dst.stBase with
                              secb := c.secb,
                              sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm),
                              respSessions := c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm rm),
                              sendCnt := c.dst.stBase.sendCnt + 1, prfCache := cache' } m' = isDeadRich st' m' := by
                              simp only [isDeadRich, st', sess, List.any_cons, List.any_map, Function.comp_def, assembleInit, assembleResp]
                            rw [this]; exact hD')
                      cases activeFindHonestPrin c.dst.stBase.principals (P.pow8 bu.ikB) with
                      | some _ =>
                          simp only [StateT.run_pure, pure_bind]
                          rw [c.hDeadDef (.hdrResp hdr) { c.dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' } hD']
                          exact hKill (fun _ => .hdrResp hdr)
                      | none =>
                          have hD's := hD'
                          dsimp only [st', m', sess, pKeys, prov, tag, kemCt, dh1, dh2, dh3, dh4?] at hD's
                          unfold activeDefLeakKey; simp only [hD's, ↓reduceIte, StateT.run_pure, pure_bind]
                          rw [c.hDeadDef (.initUnfreshResp default hdr) { c.dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys' } hD']
                          exact hKill (fun dk => .initUnfreshResp dk hdr)
                  | false =>
                      have hNoDh2' : m'.badDh2 = false := by unfold isDeadRich at hD'; cases h : m'.badDh2 <;> simp [h] at hD' ⊢
                      have hNoOld := hNoOldInitPK kemCt hNoDh2'
                      have hTagsNd' := nodup_insertIfAbsent c.hInv.prfTagsNd tag
                      have hTagsSub : ∀ t ∈ c.dst.prfTags, t ∈ prfTags' := fun _ => mem_insertIfAbsent_of_mem
                      have hTagIn' : tag ∈ prfTags' := mem_insertIfAbsent_self c.dst.prfTags tag
                      have hMkInv : ∀ (kl' : List (ActiveTag × DRKey)),
                          (∀ p ∈ kl', p.1 ∈ prfTags' ∧ (p ∈ c.dst.knownLeak ∨ (tag = p.1 ∧ sess.fresh = false))) →
                          DefInv P M_send { c.dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys', knownLeak := kl' } :=
                        fun kl' hL => c.defInv_cons_init sess rfl dh2 (some tag) prfTags' kl' hSidNotIn hTagsNd' hTagsSub
                          (fun t ht => by cases ht; exact hTagIn')
                          (fun p hp => let ⟨h1, h2⟩ := hL p hp; ⟨h1, h2.imp id fun ⟨he, hf⟩ => ⟨congrArg some he, hf⟩⟩)
                          (fun pm0 rm0 hpm0 _ => by
                            obtain ⟨dk0, pm', hK', hDk0, hRichSl, hOldI0, hOldR0⟩ := richEvalSlot_support_witness c.hInv tag hpm0
                            obtain ⟨drk, rm', hdrk, hLk, hOldI, hOldR⟩ := randPick_init_witness c.hInv pKeys hNoOld pm0 pm' rm0 hOldI0 hOldR0
                            refine ⟨pm', rm', hK', match activeFindHonestPrin c.dst.stBase.principals (P.pow8 bu.ikB) with
                              | some _ => .hdrResp hdr | none => .initUnfreshResp dk0 hdr, ?_⟩
                            rw [hRichDef]; unfold activeInitiateCore
                            simp only [assembleState, hAnySid, stateT_run_ite]
                            rw [ite_eq_right_iff.mpr (fun hT => absurd (by cases hB : bu.opkB? <;> simpa [hB] using hT) hPre)]
                            simp only [hFU, eq_false hKosk, eq_false hSig,
                              ↓reduceIte, richInitPlug, hFB, hFSl, hFirst, StateT.run_bind, StateT.run_lift, StateT.run_get,
                              StateT.run_set, bind_assoc, pure_bind, mem_support_bind_iff]
                            refine ⟨ekASk, hEk, ((dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), c.dst.hmeta),
                              by simpa only [assembleState, tag, dh1, dh2, dh3, dh4?] using hRichSl, drk, hdrk, ?_⟩
                            have hStEq : ({ c.dst.stBase with
                                secb := false,
                                sessions := { sess with drKeyReal := dk0, drKeyRand := drk } ::
                                  c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm0 rm0),
                                respSessions := c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm0 rm0),
                                sendCnt := c.dst.stBase.sendCnt + 1, prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                (assembleState false pm' rm' { c.dst with
                                  stBase := st', hmeta := m', prfTags := prfTags',
                                  randKeys := randKeys', knownLeak := kl' }).1 := by
                              have hMapR : assembleResp m' = assembleResp c.dst.hmeta := rfl
                              simp only [assembleState, st', m', sess, List.map_cons, assembleInit,
                                Hop4Meta.findInitTag, List.find?_cons, beq_self_eq_true, Option.bind_some, hMapR, ← hLk, hDk0]
                              rw [map_assembleInit_cons_meta_dh2 pm' rm' c.dst.stBase.sessions hSidNotIn, hOldI, hOldR]
                            cases activeFindHonestPrin c.dst.stBase.principals (P.pow8 bu.ikB) <;>
                              (simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq]; exact ⟨⟨rfl, hStEq.symm⟩, rfl⟩))
                      let bodyInit : List (ActiveTag × DRKey) → List (ActivePKeys × DRKey) → DRKey →
                          List ActivePrfEntry → Hop4Meta S → KeyIndResponse → ProbComp (Option Bool) :=
                        fun pm rm dk cache' m0 resp =>
                          (match (c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm rm)).find? fun r => pKeys == r.pKeys with
                           | none => sampleDRKey96 | some r => pure r.drKeyRand) >>= fun drk =>
                            c.contRich resp { c.dst.stBase with
                              secb := c.secb,
                              sessions := { sess with drKeyReal := dk, drKeyRand := drk } ::
                                c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm),
                              respSessions := c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm rm),
                              sendCnt := c.dst.stBase.sendCnt + 1, prfCache := cache' }
                              { m0 with
                                initMeta := (sid, dh2, some tag) :: m0.initMeta,
                                badDh2 := m0.badDh2 || m0.initMeta.any fun x => x.2.1 == dh2 }
                      have hConsInit : tag ∉ c.dst.prfTags → ∀ pm rm dk resp,
                          bodyInit pm rm dk (((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta resp =
                          bodyInit ((tag, dk) :: pm) rm (lookupKey ((tag, dk) :: pm) tag)
                            (((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta resp := fun hTNm pm rm dk _ => by
                        dsimp only [bodyInit]
                        rw [lookupKey_cons_self,
                          map_assembleInit_cons_prf c.dst.hmeta tag dk pm rm _ fun s hs t' hF hEq => hTNm (hEq ▸ c.hInv.initTagsIn s hs t' hF),
                          map_assembleResp_cons_prf c.dst.hmeta tag dk pm rm _ fun r hr t' hF hEq => hTNm (hEq ▸ c.hInv.respTagsIn r hr t' hF)]
                      cases hFH : activeFindHonestPrin c.dst.stBase.principals (P.pow8 bu.ikB) with
                      | some _ =>
                          simp only [StateT.run_pure, pure_bind]
                          exact c.prfSlot_noleak tag st' m' randKeys' (.hdrResp hdr) hD' bodyInit
                            (hMkInv c.dst.knownLeak fun p hp => ⟨hTagsSub p.1 (c.hInv.leakWf p hp).1, Or.inl hp⟩)
                            (fun hTNm pm rm dk => hConsInit hTNm pm rm dk (.hdrResp hdr))
                            (fun pm' => randPick_init_comm c sess dh2 (some tag) prfTags' c.dst.knownLeak pm' (lookupKey pm' tag) (.hdrResp hdr) hSidNotIn hNoOld rfl)
                      | none =>
                          have hUnf : sess.fresh = false := by simp only [sess, activeIsHonestUncorrupted, hFH]
                          simp only [StateT.run_pure, pure_bind]
                          exact c.prfSlot_leak tag st' m' randKeys' (fun dk => .initUnfreshResp dk hdr) hD' bodyInit
                            (fun _ => by
                              rw [List.find?_eq_none]; rintro ⟨pt, pdk⟩ hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                              rcases (c.hInv.testRealWf (tag, pdk) hp).2 with ⟨sT, hsT, _, hTagST⟩ | ⟨rT, hrT, hTestRT, hTagRT⟩
                              · obtain ⟨pm0, rm0, _, _, hR'⟩ := (hMkInv c.dst.knownLeak fun p hp => ⟨hTagsSub p.1 (c.hInv.leakWf p hp).1, Or.inl hp⟩).baseRich
                                have hTagST' : m'.findInitTag sT.sid = some tag := by
                                  unfold Hop4Meta.findInitTag; simp [m', beq_false_of_ne (hSidNotIn sT hsT)]; exact hTagST
                                have hEqS := init_tag_inj hR' hNoDh2'
                                  (s₁ := assembleInit m' pm0 rm0 sT) (s₂ := assembleInit m' pm0 rm0 sess)
                                  (by simpa [assembleState, st'] using List.mem_cons_of_mem (assembleInit m' pm0 rm0 sess) (List.mem_map_of_mem (f := assembleInit m' pm0 rm0) hsT))
                                  (by simp [assembleState, st']) (by simpa [assembleInit] using hTagST') (by simp [assembleInit, sess, m', Hop4Meta.findInitTag])
                                exact hSidNotIn sT hsT (congrArg ActiveInitSess.sid hEqS).symm
                              · have hK := (isDeadRich_false_resp hD' (by simpa [st'] using hrT) hTestRT).2.2.2 sess (by simp [st']) (by
                                  have hRT : m'.findRespTag rT.sid = some tag := hTagRT
                                  simp [sess, m', Hop4Meta.findInitTag, hRT])
                                rw [hUnf] at hK; cases hK.2.1)
                            (fun kl' hSub => hMkInv kl' fun p hp => (hSub p hp).elim
                              (fun hOld => ⟨hTagsSub p.1 (c.hInv.leakWf p hOld).1, Or.inl hOld⟩)
                              (fun hEq => ⟨hEq ▸ hTagIn', Or.inr ⟨hEq.symm, hUnf⟩⟩))
                            (fun hTNm pm rm dk => hConsInit hTNm pm rm dk (.initUnfreshResp dk hdr))
                            (fun kl' pm' dk hDk => randPick_init_comm c sess dh2 (some tag) prfTags' kl' pm' dk (.initUnfreshResp dk hdr) hSidNotIn hNoOld hDk)

private theorem fill_step_acc {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (isOpk : Bool) (sid : SessionId S) (kB : Fin S.N_id) (jB : Fin S.N_recv) (ol : Nat) (hdr : HandshakeHdr)
    (hUsedOrNm : sid ∉ c.dst.stBase.respSessions.map (·.sid) ∨
      (if isOpk then c.dst.stBase.usedRecvOPK.any fun t => t == (kB.val, jB.val, ol)
       else c.dst.stBase.usedRecvNoOPK.any fun t => t == (kB.val, jB.val, ol)) = true)
    (hRichDef : ∀ st m, (activePrfRichStep P M_send c.roMode c.allowRevealDh c.q st).run m =
      (activeAcceptCore P isOpk sid kB jB ol hdr (richAccPlug P (some sid)) st).run m)
    (hDefDef : activeDefStep P M_send c.roMode c.allowRevealDh c.q c.dst =
      activeDefAcc P isOpk sid kB jB ol hdr c.dst) : c.Goal := by
  rw [FillCtx.Goal, hDefDef]; unfold activeDefAcc
  simp only [hRichDef, fill, activeAcceptCore, assembleState, stateT_run_ite, StateT.run_pure, bind_assoc, pure_bind]
  by_cases hHdrUsed : (!(((hdr.spkId == UInt32.ofNat jB.val) && (hdr.pqspkId == UInt32.ofNat jB.val) &&
      (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
      (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) && (hdr.kemCt.length == SignalPqxdh.kyberCtLen)) &&
      (if isOpk then !c.dst.stBase.usedRecvOPK.any fun t => t == (kB.val, jB.val, ol)
       else !c.dst.stBase.usedRecvNoOPK.any fun t => t == (kB.val, jB.val, ol)))) = true
  · simp only [hHdrUsed, ↓reduceIte, pure_bind]; exact c.nochangeSame
  simp only [eq_false hHdrUsed, ↓reduceIte]
  have hHdrTrue : (((hdr.spkId == UInt32.ofNat jB.val) && (hdr.pqspkId == UInt32.ofNat jB.val) &&
      (if isOpk then hdr.opkId? == some (UInt32.ofNat ol) else hdr.opkId? == none) &&
      (hdr.ikAPk.length == 32) && (hdr.ekAPk.length == 32) && (hdr.kemCt.length == SignalPqxdh.kyberCtLen)) &&
      (if isOpk then !c.dst.stBase.usedRecvOPK.any fun t => t == (kB.val, jB.val, ol)
       else !c.dst.stBase.usedRecvNoOPK.any fun t => t == (kB.val, jB.val, ol))) = true :=
    Bool.eq_true_of_not_eq_false (fun hF => hHdrUsed (by rw [hF]; rfl))
  have hSidNotIn : ∀ r ∈ c.dst.stBase.respSessions, sid ≠ r.sid := fun r hr hEq => by
    rcases hUsedOrNm with hNm | hUsed
    · exact hNm (List.mem_map.mpr ⟨r, hr, hEq.symm⟩)
    · have hU := (Bool.and_eq_true _ _ |>.mp hHdrTrue).2
      cases isOpk <;> simp only [↓reduceIte, Bool.false_eq_true] at hUsed hU <;> rw [hUsed] at hU <;> cases hU
  have hHdrT : hdr.spkId = UInt32.ofNat jB.val ∧ hdr.pqspkId = UInt32.ofNat jB.val := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hHdrTrue; exact ⟨hHdrTrue.1.1.1.1.1.1, hHdrTrue.1.1.1.1.1.2⟩
  by_cases hKosk : (!activeKoskSenderOk c.dst.stBase.principals c.dst.stBase.advKeysP8 (P.pow8 hdr.ikAPk)) = true
  · simp only [hKosk, ↓reduceIte, pure_bind]; exact c.nochangeSame
  simp only [eq_false hKosk, ↓reduceIte]
  cases hFK : c.dst.stBase.principals.find? fun p => p.1 == kB.val with
  | none => simp only [pure_bind]; exact c.nochangeSame
  | some kPair =>
      rcases kPair with ⟨kIdx, kEntry⟩
      have hkEq : kIdx = kB.val := by simpa using List.find?_some hFK
      subst hkEq
      cases hFB : c.dst.stBase.spkBundles.find? fun p => p.1 == (kB.val, jB.val) with
      | none => simp only [pure_bind]; exact c.nochangeSame
      | some bPair =>
          rcases bPair with ⟨bKey, bEntry⟩
          have hbKeyEq : bKey = (kB.val, jB.val) := by have h := List.find?_some hFB; simpa [Prod.ext_iff] using h
          subst hbKeyEq; dsimp only
          cases hO : (if isOpk then
              (c.dst.stBase.opkEntries.find? fun p => p.1 == (kB.val, jB.val, ol)).bind
                (fun p => if p.2.consumed then none else some p.2)
            else some { opkSk := [], opkPk := [], opkPkP8 := [], consumed := false }) with
          | none =>
              simp only [pure_bind]
              have hIsT : isOpk = true := by cases isOpk <;> simp_all
              subst hIsT
              cases hFO : c.dst.stBase.opkEntries.find? fun p => p.1 == (kB.val, jB.val, ol) with
              | none => exact c.nochangeSame
              | some p =>
                  rcases p with ⟨_, o⟩
                  have hC : o.consumed = true := by
                    simp only [hFO, Option.bind_some, ↓reduceIte] at hO
                    cases hc : o.consumed <;> simp_all
                  simp only [hC]; exact c.nochangeSame
          | some oEntry =>
              have hOpkCase : (isOpk = false ∧ oEntry = ⟨[], [], [], false⟩) ∨
                  (isOpk = true ∧ ∃ kO, c.dst.stBase.opkEntries.find? (fun p => p.1 == (kB.val, jB.val, ol)) = some (kO, oEntry) ∧
                    oEntry.consumed = false) := by
                cases isOpk
                · exact Or.inl ⟨rfl, by simpa using hO.symm⟩
                · simp only [↓reduceIte] at hO
                  cases hFO : c.dst.stBase.opkEntries.find? fun p => p.1 == (kB.val, jB.val, ol) with
                  | none => rw [hFO] at hO; cases hO
                  | some p =>
                      rcases p with ⟨kO, o⟩; rw [hFO] at hO
                      cases hC : o.consumed with
                      | true => simp [hC] at hO
                      | false => simp only [Option.bind_some, hC, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hO; subst hO; exact Or.inr ⟨rfl, kO, rfl, hC⟩
              conv_lhs =>
                pattern (if isOpk = true then _ else some { opkSk := [], opkPk := [], opkPkP8 := [], consumed := false })
                tactic =>
                  refine (?_ : _ = some oEntry)
                  rcases hOpkCase with ⟨rfl, rfl⟩ | ⟨rfl, _, hFO, hNC⟩
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                  · simp only [↓reduceIte, hFO, hNC, Bool.false_eq_true]
              simp only [stateT_run_ite]
              by_cases hRepNeg : (!(!c.dst.stBase.seenTriples.any fun t =>
                  t.1 == kB.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2)) = true
              · simp only [hRepNeg, ↓reduceIte, StateT.run_pure, pure_bind]; exact c.nochangeSame
              simp only [eq_false hRepNeg, ↓reduceIte]
              have hTripleNm : (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ c.dst.stBase.seenTriples := fun hM => by
                have hA : (c.dst.stBase.seenTriples.any fun t =>
                  t.1 == kB.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId && hdr.ekAPk == t.2.2.2) = true :=
                  List.any_eq_true.mpr ⟨_, hM, by simp⟩
                simp [hA] at hRepNeg
              by_cases hCan : (!P.isCanonical hdr.ekAPk) = true
              · simp only [hCan, ↓reduceIte, StateT.run_pure, pure_bind]; exact c.nochangeSame
              simp only [eq_false hCan, ↓reduceIte]
              by_cases hDhOk : (!((P.x25519 bEntry.spkSk hdr.ikAPk != List.replicate 32 (0 : UInt8)) &&
                  (P.x25519 kEntry.secIKA0 hdr.ekAPk != List.replicate 32 (0 : UInt8)) &&
                  (P.x25519 bEntry.spkSk hdr.ekAPk != List.replicate 32 (0 : UInt8)) &&
                  (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none).elim true
                    (fun d4 => d4 != List.replicate 32 (0 : UInt8)))) = true
              · simp only [hDhOk, ↓reduceIte, StateT.run_pure, pure_bind]; exact c.nochangeSame
              simp only [eq_false hDhOk, ↓reduceIte, StateT.run_bind, bind_assoc]
              let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk; let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
              let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
              let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
              let opkP8? := if isOpk then some oEntry.opkPkP8 else none
              let pKeys : ActivePKeys := ⟨P.pow8 hdr.ikAPk, kEntry.ikAPkP8, bEntry.spkPkP8, opkP8?, hdr.ekAPk, bEntry.pqPk, hdr.kemCt⟩
              let senderHon := (activeFindHonestPrin c.dst.stBase.principals (P.pow8 hdr.ikAPk)).isSome
              let opks' := if isOpk then c.dst.stBase.opkEntries.map fun (idx, o) =>
                  if idx == (kB.val, jB.val, ol) then (idx, { o with consumed := true }) else (idx, o)
                else c.dst.stBase.opkEntries
              let uOpk' := if isOpk then (kB.val, jB.val, ol) :: c.dst.stBase.usedRecvOPK else c.dst.stBase.usedRecvOPK
              let uNoOpk' := if isOpk then c.dst.stBase.usedRecvNoOPK else (kB.val, jB.val, ol) :: c.dst.stBase.usedRecvNoOPK
              let triple' := (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
              let randKeys' := if c.dst.randKeys.any (· == pKeys) then c.dst.randKeys else pKeys :: c.dst.randKeys
              have hNoOldRespPK : ∀ r ∈ c.dst.stBase.respSessions, r.pKeys ≠ pKeys := fun r hr hEqPK => by
                obtain ⟨pm0, rm0, _, _, hR0⟩ := c.hInv.baseRich
                rcases List.getElem_of_mem hr with ⟨idx, hIdx, rfl⟩
                rcases hR0.respWf idx (by simpa [assembleState] using hIdx) with
                  ⟨k0, j0, e0, b0, _, _, _, _, hTr0, _, _, hSpk0, _, hPq0, _, _, _, _, _, _, _⟩
                have hPqEq : b0.pqPk = bEntry.pqPk :=
                  (by simpa [assembleState, assembleResp] using hPq0 : c.dst.stBase.respSessions[idx].pKeys.peerPqspk = b0.pqPk).symm.trans
                    (congrArg ActivePKeys.peerPqspk hEqPK)
                have hSpkEq := mem_unique_of_map_nodup (hR0.spksPqPkNodup c.hNoPk) hSpk0
                  (List.mem_of_find?_eq_some hFB : ((kB.val, jB.val), bEntry) ∈ (assembleState false pm0 rm0 c.dst).1.spkBundles) hPqEq
                have hLenTr : idx < c.dst.stBase.seenTriples.length := by
                  have hL := hR0.seenTriplesLen; simp only [assembleState, List.length_map] at hL; omega
                have hk0 : k0 = kB.val := congrArg (fun x => x.1.1) hSpkEq
                have hj0 : j0 = jB.val := congrArg (fun x => x.1.2) hSpkEq
                have hek : c.dst.stBase.respSessions[idx].pKeys.ekAPk = hdr.ekAPk :=
                  congrArg ActivePKeys.ekAPk hEqPK
                have hEqTr : c.dst.stBase.seenTriples[idx]'hLenTr = triple' := by
                  simpa [assembleState, assembleResp, hk0, hj0, hek, hHdrT.1, hHdrT.2, triple'] using hTr0
                exact hTripleNm (by simpa [hEqTr, triple'] using List.getElem_mem hLenTr)
              cases hFirst : activeFirstSlot bEntry.revSlots hdr.kemCt with
              | none =>
                  simp only [richAccPlug, hFirst]
                  cases hDec : P.kemDecaps bEntry.pqSk hdr.kemCt with
                  | none => simp only [StateT.run_pure, pure_bind]; exact c.nochangeSame
                  | some ss =>
                      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                      let detDk := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
                      let respEntry : ActiveRespSess S := ⟨sid, senderHon, false, false, pKeys, detDk, default⟩
                      let st' := { c.dst.stBase with
                        opkEntries := opks', respSessions := respEntry :: c.dst.stBase.respSessions,
                        usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: c.dst.stBase.seenTriples,
                        recvCnt := c.dst.stBase.recvCnt + 1 }
                      let m' := { c.dst.hmeta with respMeta := (sid, none) :: c.dst.hmeta.respMeta }
                      let dst' := { c.dst with stBase := st', hmeta := m', randKeys := randKeys' }
                      cases hD' : isDeadRich st' m' with
                      | true =>
                          rw [c.hDeadDef _ dst' hD']
                          exact evalDistEq_bind_const_of_mem _ _ _ fun pm _ =>
                            evalDistEq_bind_const_of_mem _ _ _ fun rm _ =>
                              evalDistEq_bind_const_of_mem _ _ _ fun drk _ => by
                                rw [c.hDeadRich _ _ _ (by
                                  have : isDeadRich { c.dst.stBase with
                                    secb := c.secb, opkEntries := opks',
                                    sessions := c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm),
                                    respSessions := { respEntry with drKeyRand := drk } :: c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm rm),
                                    usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: c.dst.stBase.seenTriples,
                                    recvCnt := c.dst.stBase.recvCnt + 1, prfCache := pm.map fun p => (p.1.1, (p.1.2, p.2)) } m' = isDeadRich st' m' := by
                                    simp only [isDeadRich, st', respEntry, List.any_cons, List.any_map, Function.comp_def, assembleInit, assembleResp]
                                  rw [this]; exact hD')]
                      | false =>
                          have hInv' : DefInv P M_send dst' := c.defInv_cons_resp respEntry rfl opks' uOpk' uNoOpk' triple'
                            none c.dst.prfTags c.dst.knownLeak hSidNotIn c.hInv.prfTagsNd (fun _ h => h) (fun _ h => by cases h)
                            (fun p hp => ⟨(c.hInv.leakWf p hp).1, Or.inl hp⟩)
                            (fun pm0 rm0 hpm0 _ => by
                              obtain ⟨drk, rm', hdrk, hLk, hOldI, hOldR⟩ := randPick_acc_witness c.hInv pKeys hNoOldRespPK pm0 pm0 rm0 (fun _ _ => rfl) (fun _ _ => rfl)
                              refine ⟨pm0, rm', fillList_keys hpm0, if senderHon then .acceptFreshResp else .drKeyResp detDk, ?_⟩
                              rw [hRichDef]; unfold activeAcceptCore
                              simp only [assembleState, eq_false hHdrUsed, eq_false hKosk, ↓reduceIte, hFK, hFB]
                              conv =>
                                pattern (if isOpk = true then _ else some { opkSk := [], opkPk := [], opkPkP8 := [], consumed := false })
                                tactic =>
                                  refine (?_ : _ = some oEntry)
                                  rcases hOpkCase with ⟨rfl, rfl⟩ | ⟨rfl, _, hFO, hNC⟩
                                  · simp only [Bool.false_eq_true, ↓reduceIte]
                                  · simp only [↓reduceIte, hFO, hNC, Bool.false_eq_true]
                              simp only [eq_false hRepNeg, eq_false hCan, ↓reduceIte, eq_false hDhOk, richAccPlug, hFirst, hDec,
                                StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
                                bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff]
                              have hStEq : ({ c.dst.stBase with
                                  secb := false, opkEntries := opks',
                                  sessions := c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm0 rm0),
                                  respSessions := { respEntry with drKeyRand := drk } :: c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm0 rm0),
                                  usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: c.dst.stBase.seenTriples,
                                  recvCnt := c.dst.stBase.recvCnt + 1, prfCache := pm0.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                  (assembleState false pm0 rm' dst').1 := by
                                have hMapI : assembleInit m' = assembleInit c.dst.hmeta := rfl
                                simp only [assembleState, dst', st', m', respEntry, List.map_cons, assembleResp,
                                  Hop4Meta.findRespTag, List.find?_cons, beq_self_eq_true, Option.bind_some, hMapI, ← hLk]
                                rw [map_assembleResp_cons_meta pm0 rm' c.dst.stBase.respSessions hSidNotIn, hOldI, hOldR]
                              exact ⟨drk, hdrk, congrArg (fun x => ((_, x), m')) hStEq.symm⟩)
                          refine (evalDistEq_bind_right_of_mem_support _ fun pm _ =>
                            randPick_acc_comm c respEntry opks' uOpk' uNoOpk' triple' none c.dst.prfTags c.dst.knownLeak pm detDk
                              (if senderHon then .acceptFreshResp else .drKeyResp detDk) hSidNotIn hNoOldRespPK rfl).trans ?_
                          have hEqF : ∀ resp, (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
                              fillList (randKnown c.secb dst') dst'.randKeys >>= fun rm' =>
                                c.contRich resp (assembleState c.secb pm rm' dst').1 m') =
                              (fill c.secb dst' >>= fun (st0, m0) => c.contRich resp st0 m0) := fun _ => by
                            unfold fill; simp only [dst', prfKnown, bind_assoc, pure_bind]; rfl
                          rw [hEqF]; exact c.hCont _ dst' hD' hInv'
              | some slotMin =>
                  simp only [richAccPlug, hFirst, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                  let tag : ActiveTag := ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                  let respEntry : ActiveRespSess S := ⟨sid, senderHon, false, false, pKeys, default, default⟩
                  let st' := { c.dst.stBase with
                    opkEntries := opks', respSessions := respEntry :: c.dst.stBase.respSessions,
                    usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: c.dst.stBase.seenTriples,
                    recvCnt := c.dst.stBase.recvCnt + 1 }
                  let m' := { c.dst.hmeta with respMeta := (sid, some tag) :: c.dst.hmeta.respMeta }
                  let prfTags' := if c.dst.prfTags.any (· == tag) then c.dst.prfTags else tag :: c.dst.prfTags
                  cases hD' : isDeadRich st' m' with
                  | true =>
                      have hKill : ∀ (respF : DRKey → KeyIndResponse), _ =ᵈ pure none := fun respF =>
                        c.killDead_prf_rand tag m'
                          (fun pm rm => match (c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                            | none => sampleDRKey96 | some s => pure s.drKeyRand) respF
                          (fun pm rm dk drk cache' => { c.dst.stBase with
                            secb := c.secb, opkEntries := opks',
                            sessions := c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm),
                            respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                              c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm rm),
                            usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: c.dst.stBase.seenTriples,
                            recvCnt := c.dst.stBase.recvCnt + 1, prfCache := cache' })
                          (fun m0 => { m0 with respMeta := (sid, some tag) :: m0.respMeta }) rfl
                          (fun pm rm dk drk cache' => by
                            have : isDeadRich { c.dst.stBase with
                              secb := c.secb, opkEntries := opks',
                              sessions := c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm),
                              respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm rm),
                              usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: c.dst.stBase.seenTriples,
                              recvCnt := c.dst.stBase.recvCnt + 1, prfCache := cache' } m' = isDeadRich st' m' := by
                              simp only [isDeadRich, st', respEntry, List.any_cons, List.any_map, Function.comp_def, assembleInit, assembleResp]
                            rw [this]; exact hD')
                      cases hSH : senderHon with
                      | true =>
                          have hD's : isDeadRich st' m' = true := hD'
                          have hKill' := hKill (fun _ => .acceptFreshResp)
                          dsimp only [senderHon] at hSH
                          simp only [st', m', respEntry, pKeys, opks', uOpk', uNoOpk', triple', tag, dh1, dh2, dh3, dh4?, opkP8?, senderHon, hSH, assembleState] at hD's hKill'
                          simp only [hSH, ↓reduceIte, pure_bind]
                          rw [c.hDeadDef]
                          · convert hKill'; split <;> rename_i heq <;> simp only [heq]
                          · exact hD's
                      | false =>
                          have hD's : isDeadRich st' m' = true := hD'
                          have hKill' := hKill .drKeyResp
                          dsimp only [senderHon] at hSH
                          simp only [st', m', respEntry, pKeys, opks', uOpk', uNoOpk', triple', tag, dh1, dh2, dh3, dh4?, opkP8?, senderHon, hSH, assembleState] at hD's hKill'
                          unfold activeDefLeakKey
                          simp only [hSH, hD's, Bool.false_eq_true, ↓reduceIte, pure_bind]
                          rw [c.hDeadDef]
                          · convert hKill'; split <;> rename_i heq <;> simp only [heq]
                          · exact hD's
                  | false =>
                      have hTagsNd' := nodup_insertIfAbsent c.hInv.prfTagsNd tag
                      have hTagsSub : ∀ t ∈ c.dst.prfTags, t ∈ prfTags' := fun _ => mem_insertIfAbsent_of_mem
                      have hTagIn' : tag ∈ prfTags' := mem_insertIfAbsent_self c.dst.prfTags tag
                      have hMkInv : ∀ (kl' : List (ActiveTag × DRKey)),
                          (∀ p ∈ kl', p.1 ∈ prfTags' ∧ (p ∈ c.dst.knownLeak ∨ (tag = p.1 ∧ senderHon = false))) →
                          DefInv P M_send { c.dst with stBase := st', hmeta := m', prfTags := prfTags', randKeys := randKeys', knownLeak := kl' } :=
                        fun kl' hL => c.defInv_cons_resp respEntry rfl opks' uOpk' uNoOpk' triple' (some tag) prfTags' kl'
                          hSidNotIn hTagsNd' hTagsSub (fun t ht => by cases ht; exact hTagIn')
                          (fun p hp => let ⟨h1, h2⟩ := hL p hp; ⟨h1, h2.imp id fun ⟨he, hf⟩ => ⟨congrArg some he, hf⟩⟩)
                          (fun pm0 rm0 hpm0 _ => by
                            obtain ⟨dk0, pm', hK', hDk0, hRichSl, hOldI0, hOldR0⟩ := richEvalSlot_support_witness c.hInv tag hpm0
                            obtain ⟨drk, rm', hdrk, hLk, hOldI, hOldR⟩ := randPick_acc_witness c.hInv pKeys hNoOldRespPK pm0 pm' rm0 hOldI0 hOldR0
                            refine ⟨pm', rm', hK', if senderHon then .acceptFreshResp else .drKeyResp dk0, ?_⟩
                            rw [hRichDef]; unfold activeAcceptCore
                            simp only [assembleState, eq_false hHdrUsed, eq_false hKosk, ↓reduceIte, hFK, hFB]
                            conv =>
                              pattern (if isOpk = true then _ else some { opkSk := [], opkPk := [], opkPkP8 := [], consumed := false })
                              tactic =>
                                refine (?_ : _ = some oEntry)
                                rcases hOpkCase with ⟨rfl, rfl⟩ | ⟨rfl, _, hFO, hNC⟩
                                · simp only [Bool.false_eq_true, ↓reduceIte]
                                · simp only [↓reduceIte, hFO, hNC, Bool.false_eq_true]
                            simp only [eq_false hRepNeg, eq_false hCan, ↓reduceIte, eq_false hDhOk, richAccPlug, hFirst,
                              StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
                              bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff]
                            have hStEq : ({ c.dst.stBase with
                                secb := false, opkEntries := opks',
                                sessions := c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm0 rm0),
                                respSessions := { respEntry with drKeyReal := dk0, drKeyRand := drk } ::
                                  c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm0 rm0),
                                usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: c.dst.stBase.seenTriples,
                                recvCnt := c.dst.stBase.recvCnt + 1, prfCache := pm'.map fun p => (p.1.1, (p.1.2, p.2)) } : ActiveCoreState S) =
                                (assembleState false pm' rm' { c.dst with
                                  stBase := st', hmeta := m', prfTags := prfTags',
                                  randKeys := randKeys', knownLeak := kl' }).1 := by
                              have hMapI : assembleInit m' = assembleInit c.dst.hmeta := rfl
                              simp only [assembleState, st', m', respEntry, List.map_cons, assembleResp,
                                Hop4Meta.findRespTag, List.find?_cons, beq_self_eq_true, Option.bind_some, hMapI, ← hLk, hDk0]
                              rw [map_assembleResp_cons_meta pm' rm' c.dst.stBase.respSessions hSidNotIn, hOldI, hOldR]
                            refine ⟨((dk0, pm'.map fun p => (p.1.1, (p.1.2, p.2))), c.dst.hmeta),
                              by simpa only [assembleState, tag, dh1, dh2, dh3, dh4?] using hRichSl, drk, hdrk, ?_⟩
                            dsimp only
                            exact Prod.ext (Prod.ext rfl hStEq.symm) rfl)
                      let bodyAcc : List (ActiveTag × DRKey) → List (ActivePKeys × DRKey) → DRKey →
                          List ActivePrfEntry → Hop4Meta S → KeyIndResponse → ProbComp (Option Bool) :=
                        fun pm rm dk cache' m0 resp =>
                          (match (c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm)).find? fun s => s.pKeys == pKeys with
                           | none => sampleDRKey96 | some s => pure s.drKeyRand) >>= fun drk =>
                            c.contRich resp { c.dst.stBase with
                              secb := c.secb, opkEntries := opks',
                              sessions := c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm),
                              respSessions := { respEntry with drKeyReal := dk, drKeyRand := drk } ::
                                c.dst.stBase.respSessions.map (assembleResp c.dst.hmeta pm rm),
                              usedRecvOPK := uOpk', usedRecvNoOPK := uNoOpk', seenTriples := triple' :: c.dst.stBase.seenTriples,
                              recvCnt := c.dst.stBase.recvCnt + 1, prfCache := cache' }
                              { m0 with respMeta := (sid, some tag) :: m0.respMeta }
                      have hConsAcc : tag ∉ c.dst.prfTags → ∀ pm rm dk resp,
                          bodyAcc pm rm dk (((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta resp =
                          bodyAcc ((tag, dk) :: pm) rm (lookupKey ((tag, dk) :: pm) tag)
                            (((tag, dk) :: pm).map fun p => (p.1.1, (p.1.2, p.2))) c.dst.hmeta resp := fun hTNm pm rm dk _ => by
                        dsimp only [bodyAcc]
                        rw [lookupKey_cons_self,
                          map_assembleInit_cons_prf c.dst.hmeta tag dk pm rm _ fun s hs t' hF hEq => hTNm (hEq ▸ c.hInv.initTagsIn s hs t' hF),
                          map_assembleResp_cons_prf c.dst.hmeta tag dk pm rm _ fun r hr t' hF hEq => hTNm (hEq ▸ c.hInv.respTagsIn r hr t' hF)]
                      cases hSH : senderHon with
                      | true =>
                          have hStep := c.prfSlot_noleak tag st' m' randKeys' .acceptFreshResp hD' bodyAcc
                            (hMkInv c.dst.knownLeak fun p hp => ⟨hTagsSub p.1 (c.hInv.leakWf p hp).1, Or.inl hp⟩)
                            (fun hTNm pm rm dk => hConsAcc hTNm pm rm dk .acceptFreshResp)
                            (fun pm' => randPick_acc_comm c respEntry opks' uOpk' uNoOpk' triple' (some tag) prfTags' c.dst.knownLeak pm' (lookupKey pm' tag) .acceptFreshResp hSidNotIn hNoOldRespPK rfl)
                          dsimp only [senderHon] at hSH; simp only [hSH, ↓reduceIte, pure_bind]
                          simp only [bodyAcc, st', respEntry, opks', uOpk', uNoOpk', triple', pKeys, opkP8?, m', tag,
                            dh1, dh2, dh3, dh4?, randKeys', senderHon, hSH, assembleState] at hStep
                          convert hStep; option_match_to_elim; rfl
                      | false =>
                          have hNotTR : c.dst.knownTestReal.find? (fun p => p.1 == tag) = none := by
                            rw [List.find?_eq_none]; rintro ⟨pt, pdk⟩ hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                            rcases (c.hInv.testRealWf (tag, pdk) hp).2 with ⟨sT, hsT, hTestST, hTagST⟩ | ⟨rT, hrT, _, hTagRT⟩
                            · have hK := (isDeadRich_false_init hD' (by simpa [st'] using hsT) hTestST).2.2.2.2 respEntry (by simp [st']) (by
                                have hIT : m'.findInitTag sT.sid = some tag := hTagST
                                simp [respEntry, m', Hop4Meta.findRespTag, hIT])
                              dsimp only [respEntry] at hK; rw [hSH] at hK; cases hK.2
                            · obtain ⟨pm0, rm0, _, _, hR'⟩ := (hMkInv c.dst.knownLeak fun p hp => ⟨hTagsSub p.1 (c.hInv.leakWf p hp).1, Or.inl hp⟩).baseRich
                              have hTagRT' : m'.findRespTag rT.sid = some tag := by
                                unfold Hop4Meta.findRespTag; simp [m', beq_false_of_ne (hSidNotIn rT hrT)]; exact hTagRT
                              have hEqR := resp_tag_inj c.hP hR'
                                (r₁ := assembleResp m' pm0 rm0 rT) (r₂ := assembleResp m' pm0 rm0 respEntry)
                                (by simpa [assembleState, st'] using List.mem_cons_of_mem (assembleResp m' pm0 rm0 respEntry) (List.mem_map_of_mem (f := assembleResp m' pm0 rm0) hrT))
                                (by simp [assembleState, st']) (by simpa [assembleResp] using hTagRT') (by simp [assembleResp, respEntry, m', Hop4Meta.findRespTag])
                              exact hSidNotIn rT hrT (by simpa [assembleResp, respEntry] using (congrArg ActiveRespSess.sid hEqR).symm)
                          have hStep := c.prfSlot_leak tag st' m' randKeys' .drKeyResp hD' bodyAcc (fun _ => hNotTR)
                            (fun kl' hSub => hMkInv kl' fun p hp => (hSub p hp).elim
                              (fun hOld => ⟨hTagsSub p.1 (c.hInv.leakWf p hOld).1, Or.inl hOld⟩)
                              (fun hEq => ⟨hEq ▸ hTagIn', Or.inr ⟨hEq.symm, hSH⟩⟩))
                            (fun hTNm pm rm dk => hConsAcc hTNm pm rm dk (.drKeyResp dk))
                            (fun kl' pm' dk hDk => randPick_acc_comm c respEntry opks' uOpk' uNoOpk' triple' (some tag) prfTags' kl' pm' dk (.drKeyResp dk) hSidNotIn hNoOldRespPK hDk)
                          dsimp only [senderHon] at hSH; simp only [hSH, Bool.false_eq_true, ↓reduceIte]
                          simp only [bodyAcc, st', respEntry, opks', uOpk', uNoOpk', triple', pKeys, opkP8?, m', tag,
                            dh1, dh2, dh3, dh4?, randKeys', senderHon, hSH, assembleState] at hStep
                          convert hStep; option_match_to_elim; rfl

/-- Shared `testSession` key-extraction & invariant dispatch (for both initiator & responder hits). -/
private theorem fill_step_test_core {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (st' : ActiveCoreState S) (t : ActiveTag) (pk : ActivePKeys)
    (hD' : isDeadRich st' c.dst.hmeta = false) (htMem : t ∈ c.dst.prfTags) (hPKMem : pk ∈ c.dst.randKeys)
    (hNotLeak : c.dst.knownLeak.find? (fun p => p.1 == t) = none)
    (hHitReal : ∀ dkHit, c.dst.knownTestRand.find? (fun p => p.1 == pk) = some (pk, dkHit) →
      c.dst.knownTestReal.find? (fun p => p.1 == t) = some (t, dkHit))
    (hMissReal : c.dst.knownTestRand.find? (fun p => p.1 == pk) = none →
      c.dst.knownTestReal.find? (fun p => p.1 == t) = none)
    (hInvHit : ∀ dkHit, c.dst.knownTestReal.find? (fun p => p.1 == t) = some (t, dkHit) →
      c.dst.knownTestRand.find? (fun p => p.1 == pk) = some (pk, dkHit) →
      DefInv P M_send { c.dst with stBase := st' })
    (hInvMiss : c.dst.knownTestReal.find? (fun p => p.1 == t) = none →
      c.dst.knownTestRand.find? (fun p => p.1 == pk) = none →
      ∀ dk, DefInv P M_send { c.dst with
        stBase := st',
        knownTestReal := (t, dk) :: c.dst.knownTestReal, knownTestRand := (pk, dk) :: c.dst.knownTestRand }) :
    (fillList (prfKnown c.secb c.dst) c.dst.prfTags >>= fun pm =>
      fillList (randKnown c.secb c.dst) c.dst.randKeys >>= fun rm =>
        c.contRich (.drKeyResp (if c.secb then lookupKey pm t else lookupKey rm pk))
          (assembleState c.secb pm rm { c.dst with stBase := st' }).1 c.dst.hmeta) =ᵈ
    (activeDefTestKey c.dst st' (some t) pk >>= fun x => c.contDef x.1 x.2) := by
  unfold activeDefTestKey; simp only [hD', Bool.false_eq_true, ↓reduceIte]
  cases hKR : c.dst.knownTestRand.find? fun p => p.1 == pk with
  | some pK =>
      rcases pK with ⟨pkHit, dkHit⟩
      have hpkEq : pkHit = pk := by simpa using List.find?_some hKR
      subst hpkEq
      have hKRealHit := hHitReal dkHit hKR
      simp only [pure_bind]
      exact c.test_key_hit htMem hPKMem hNotLeak hKRealHit hKR (hInvHit dkHit hKRealHit hKR)
  | none =>
      have hKRealNone := hMissReal hKR
      simp only [bind_assoc, pure_bind]
      exact c.test_key_miss hD' htMem hPKMem hNotLeak hKRealNone hKR (hInvMiss hKRealNone hKR)

private theorem find?_cons_of_none {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)}
    {a b : α} {w v : β} (hN : l.find? (fun p => p.1 == a) = none)
    (hF : l.find? (fun p => p.1 == b) = some (b, v)) :
    ((a, w) :: l).find? (fun p => p.1 == b) = some (b, v) := by
  have hNe : a ≠ b := fun h => by subst h; rw [hN] at hF; cases hF
  simp [beq_false_of_ne hNe, hF]

private abbrev markInit {S : Setup} (sid : SessionId S) (isTest : Bool)
    (s : ActiveInitSess S) : ActiveInitSess S :=
  if s.sid == sid then (if isTest then { s with tested := true } else { s with revealed := true }) else s

private abbrev markResp {S : Setup} (sid : SessionId S) (isTest : Bool)
    (r : ActiveRespSess S) : ActiveRespSess S :=
  if r.sid == sid then (if isTest then { r with tested := true } else { r with revealed := true }) else r

private theorem FillCtx.defInv_map_init {S : Setup} {P : Primitives} {M_send : Nat}
    (c : FillCtx S P M_send) (sid : SessionId S) (isTest : Bool)
    (kl' ktr' : List (ActiveTag × DRKey)) (kr' : List (ActivePKeys × DRKey))
    (hRich : ∀ pm0 rm0, pm0 ∈ support (fillList (prfKnown false c.dst) c.dst.prfTags) →
      rm0 ∈ support (fillList (randKnown false c.dst) c.dst.randKeys) →
      ∃ resp, ((resp, (assembleState false pm0 rm0 { c.dst with
        stBase := { c.dst.stBase with sessions := c.dst.stBase.sessions.map (markInit sid isTest) },
        knownLeak := kl', knownTestReal := ktr', knownTestRand := kr' }).1), c.dst.hmeta) ∈
        support ((activePrfRichStep P M_send c.roMode c.allowRevealDh c.q
          (assembleState false pm0 rm0 c.dst).1).run c.dst.hmeta))
    (hLeak : ∀ p ∈ kl', p ∈ c.dst.knownLeak ∨
      (p.1 ∈ c.dst.prfTags ∧ ∃ s ∈ c.dst.stBase.sessions.map (markInit sid isTest),
        c.dst.hmeta.findInitTag s.sid = some p.1 ∧ (s.revealed = true ∨ s.fresh = false)))
    (hTReal : ∀ p ∈ ktr', p ∈ c.dst.knownTestReal ∨
      (p.1 ∈ c.dst.prfTags ∧ ∃ s ∈ c.dst.stBase.sessions.map (markInit sid isTest),
        s.tested = true ∧ c.dst.hmeta.findInitTag s.sid = some p.1))
    (hTRand : ∀ p ∈ kr', p ∈ c.dst.knownTestRand ∨
      ∃ s ∈ c.dst.stBase.sessions.map (markInit sid isTest), s.tested = true ∧ s.pKeys = p.1)
    (hSyncI : ∀ s ∈ c.dst.stBase.sessions.map (markInit sid isTest), s.tested = true →
      ∃ t0 dk0, c.dst.hmeta.findInitTag s.sid = some t0 ∧
        ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧ kr'.find? (fun p => p.1 == s.pKeys) = some (s.pKeys, dk0))
    (hSyncR : ∀ r ∈ c.dst.stBase.respSessions, r.tested = true →
      ∃ t0 dk0, c.dst.hmeta.findRespTag r.sid = some t0 ∧
        ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧ kr'.find? (fun p => p.1 == r.pKeys) = some (r.pKeys, dk0)) :
    DefInv P M_send { c.dst with
      stBase := { c.dst.stBase with sessions := c.dst.stBase.sessions.map (markInit sid isTest) },
      knownLeak := kl', knownTestReal := ktr', knownTestRand := kr' } := by
  have hF : ∀ s, (markInit sid isTest s).sid = s.sid ∧ (markInit sid isTest s).pKeys = s.pKeys ∧
      (markInit sid isTest s).fresh = s.fresh ∧ (s.tested = true → (markInit sid isTest s).tested = true) ∧
      (s.revealed = true → (markInit sid isTest s).revealed = true) := fun s => by
    unfold markInit; cases isTest <;> split_ifs <;> simp_all
  let dst' := { c.dst with
    stBase := { c.dst.stBase with sessions := c.dst.stBase.sessions.map (markInit sid isTest) },
    knownLeak := kl', knownTestReal := ktr', knownTestRand := kr' }
  have hTagsI : ∀ s ∈ dst'.stBase.sessions, ∀ t0, c.dst.hmeta.findInitTag s.sid = some t0 → t0 ∈ c.dst.prfTags := by
    intro s hs t0 ht0; rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    exact c.hInv.initTagsIn s0 hs0 t0 ((hF s0).1 ▸ ht0)
  exact { c.hInv with
    rich := c.mkRich dst' c.hInv.prfTagsNd hTagsI c.hInv.respTagsIn (by
      obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := c.hInv.baseRich
      obtain ⟨resp, hSup⟩ := hRich pm0 rm0 hpm0 hrm0
      exact ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, resp, hSup⟩),
    initTagsIn := hTagsI,
    randKeysMem := fun pk => by
      rw [c.hInv.randKeysMem]; constructor
      · rintro (⟨s0, hs0, hP0⟩ | hR)
        · exact Or.inl ⟨markInit sid isTest s0, List.mem_map_of_mem hs0, (hF s0).2.1.trans hP0⟩
        · exact Or.inr hR
      · rintro (⟨s, hs, hP0⟩ | hR)
        · rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; exact Or.inl ⟨s0, hs0, (hF s0).2.1.symm.trans hP0⟩
        · exact Or.inr hR,
    leakWf := fun p hp => (hLeak p hp).elim
      (fun hOld => let ⟨h1, h2⟩ := c.hInv.leakWf p hOld
        ⟨h1, h2.imp (fun ⟨s0, hs0, hT, hB⟩ =>
          ⟨markInit sid isTest s0, List.mem_map_of_mem hs0, (hF s0).1.symm ▸ hT,
            hB.elim (Or.inl ∘ (hF s0).2.2.2.2) (fun h => Or.inr ((hF s0).2.2.1.trans h))⟩) id⟩)
      (fun ⟨h1, s, hs, hT, hB⟩ => ⟨h1, Or.inl ⟨s, hs, hT, hB⟩⟩),
    testRealWf := fun p hp => (hTReal p hp).elim
      (fun hOld => let ⟨h1, h2⟩ := c.hInv.testRealWf p hOld
        ⟨h1, h2.imp (fun ⟨s0, hs0, hT0, hTg⟩ =>
          ⟨markInit sid isTest s0, List.mem_map_of_mem hs0, (hF s0).2.2.2.1 hT0, (hF s0).1.symm ▸ hTg⟩) id⟩)
      (fun ⟨h1, s, hs, hT0, hTg⟩ => ⟨h1, Or.inl ⟨s, hs, hT0, hTg⟩⟩),
    testRandWf := fun p hp => (hTRand p hp).elim
      (fun hOld => (c.hInv.testRandWf p hOld).imp (fun ⟨s0, hs0, hT0, hP0⟩ =>
        ⟨markInit sid isTest s0, List.mem_map_of_mem hs0, (hF s0).2.2.2.1 hT0, (hF s0).2.1.trans hP0⟩) id)
      Or.inl,
    testedSync := ⟨hSyncI, hSyncR⟩ }

private theorem FillCtx.defInv_map_resp {S : Setup} {P : Primitives} {M_send : Nat}
    (c : FillCtx S P M_send) (sid : SessionId S) (isTest : Bool)
    (kl' ktr' : List (ActiveTag × DRKey)) (kr' : List (ActivePKeys × DRKey))
    (hRich : ∀ pm0 rm0, pm0 ∈ support (fillList (prfKnown false c.dst) c.dst.prfTags) →
      rm0 ∈ support (fillList (randKnown false c.dst) c.dst.randKeys) →
      ∃ resp, ((resp, (assembleState false pm0 rm0 { c.dst with
        stBase := { c.dst.stBase with respSessions := c.dst.stBase.respSessions.map (markResp sid isTest) },
        knownLeak := kl', knownTestReal := ktr', knownTestRand := kr' }).1), c.dst.hmeta) ∈
        support ((activePrfRichStep P M_send c.roMode c.allowRevealDh c.q
          (assembleState false pm0 rm0 c.dst).1).run c.dst.hmeta))
    (hLeak : ∀ p ∈ kl', p ∈ c.dst.knownLeak ∨
      (p.1 ∈ c.dst.prfTags ∧ ∃ r ∈ c.dst.stBase.respSessions.map (markResp sid isTest),
        c.dst.hmeta.findRespTag r.sid = some p.1 ∧ (r.revealed = true ∨ r.senderHon = false)))
    (hTReal : ∀ p ∈ ktr', p ∈ c.dst.knownTestReal ∨
      (p.1 ∈ c.dst.prfTags ∧ ∃ r ∈ c.dst.stBase.respSessions.map (markResp sid isTest),
        r.tested = true ∧ c.dst.hmeta.findRespTag r.sid = some p.1))
    (hTRand : ∀ p ∈ kr', p ∈ c.dst.knownTestRand ∨
      ∃ r ∈ c.dst.stBase.respSessions.map (markResp sid isTest), r.tested = true ∧ r.pKeys = p.1)
    (hSyncI : ∀ s ∈ c.dst.stBase.sessions, s.tested = true →
      ∃ t0 dk0, c.dst.hmeta.findInitTag s.sid = some t0 ∧
        ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧ kr'.find? (fun p => p.1 == s.pKeys) = some (s.pKeys, dk0))
    (hSyncR : ∀ r ∈ c.dst.stBase.respSessions.map (markResp sid isTest), r.tested = true →
      ∃ t0 dk0, c.dst.hmeta.findRespTag r.sid = some t0 ∧
        ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧ kr'.find? (fun p => p.1 == r.pKeys) = some (r.pKeys, dk0)) :
    DefInv P M_send { c.dst with
      stBase := { c.dst.stBase with respSessions := c.dst.stBase.respSessions.map (markResp sid isTest) },
      knownLeak := kl', knownTestReal := ktr', knownTestRand := kr' } := by
  have hF : ∀ r, (markResp sid isTest r).sid = r.sid ∧ (markResp sid isTest r).pKeys = r.pKeys ∧
      (markResp sid isTest r).senderHon = r.senderHon ∧ (r.tested = true → (markResp sid isTest r).tested = true) ∧
      (r.revealed = true → (markResp sid isTest r).revealed = true) := fun r => by
    unfold markResp; cases isTest <;> split_ifs <;> simp_all
  let dst' := { c.dst with
    stBase := { c.dst.stBase with respSessions := c.dst.stBase.respSessions.map (markResp sid isTest) },
    knownLeak := kl', knownTestReal := ktr', knownTestRand := kr' }
  have hTagsR : ∀ r ∈ dst'.stBase.respSessions, ∀ t0, c.dst.hmeta.findRespTag r.sid = some t0 → t0 ∈ c.dst.prfTags := by
    intro r hr t0 ht0; rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
    exact c.hInv.respTagsIn r0 hr0 t0 ((hF r0).1 ▸ ht0)
  exact { c.hInv with
    rich := c.mkRich dst' c.hInv.prfTagsNd c.hInv.initTagsIn hTagsR (by
      obtain ⟨pm0, rm0, hpm0, hrm0, _⟩ := c.hInv.baseRich
      obtain ⟨resp, hSup⟩ := hRich pm0 rm0 hpm0 hrm0
      exact ⟨pm0, rm0, pm0, rm0, hpm0, hrm0, fillList_keys hpm0, resp, hSup⟩),
    respTagsIn := hTagsR,
    randKeysMem := fun pk => by
      rw [c.hInv.randKeysMem]; constructor
      · rintro (hS | ⟨r0, hr0, hP0⟩)
        · exact Or.inl hS
        · exact Or.inr ⟨markResp sid isTest r0, List.mem_map_of_mem hr0, (hF r0).2.1.trans hP0⟩
      · rintro (hS | ⟨r, hr, hP0⟩)
        · exact Or.inl hS
        · rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩; exact Or.inr ⟨r0, hr0, (hF r0).2.1.symm.trans hP0⟩,
    leakWf := fun p hp => (hLeak p hp).elim
      (fun hOld => let ⟨h1, h2⟩ := c.hInv.leakWf p hOld
        ⟨h1, h2.imp id fun ⟨r0, hr0, hT, hB⟩ =>
          ⟨markResp sid isTest r0, List.mem_map_of_mem hr0, (hF r0).1.symm ▸ hT,
            hB.elim (Or.inl ∘ (hF r0).2.2.2.2) (fun h => Or.inr ((hF r0).2.2.1.trans h))⟩⟩)
      (fun ⟨h1, r, hr, hT, hB⟩ => ⟨h1, Or.inr ⟨r, hr, hT, hB⟩⟩),
    testRealWf := fun p hp => (hTReal p hp).elim
      (fun hOld => let ⟨h1, h2⟩ := c.hInv.testRealWf p hOld
        ⟨h1, h2.imp id fun ⟨r0, hr0, hT0, hTg⟩ =>
          ⟨markResp sid isTest r0, List.mem_map_of_mem hr0, (hF r0).2.2.2.1 hT0, (hF r0).1.symm ▸ hTg⟩⟩)
      (fun ⟨h1, r, hr, hT0, hTg⟩ => ⟨h1, Or.inr ⟨r, hr, hT0, hTg⟩⟩),
    testRandWf := fun p hp => (hTRand p hp).elim
      (fun hOld => (c.hInv.testRandWf p hOld).imp id fun ⟨r0, hr0, hT0, hP0⟩ =>
        ⟨markResp sid isTest r0, List.mem_map_of_mem hr0, (hF r0).2.2.2.1 hT0, (hF r0).2.1.trans hP0⟩)
      Or.inr,
    testedSync := ⟨hSyncI, hSyncR⟩ }

private theorem fill_step_test {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (sid : SessionId S) (hq : c.q = .testSession sid) : c.Goal := by
  rcases c with ⟨hP, roMode, allowRevealDh, _, secb, dst, hInv, hAlive, contRich, contDef, hCont, hDeadRich, hDeadDef⟩
  subst hq
  let c : FillCtx S P M_send := ⟨hP, roMode, allowRevealDh, .testSession sid, secb, dst, hInv, hAlive, contRich, contDef, hCont, hDeadRich, hDeadDef⟩
  change c.Goal; rw [FillCtx.Goal]
  simp only [c, fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
    bind_assoc, pure_bind, find?_map_assembleInit_sid, find?_map_assembleResp_sid]
  cases hFI : dst.stBase.sessions.find? fun s => s.sid == sid with
  | some e =>
      have heMem := List.mem_of_find?_eq_some hFI
      have heSid : e.sid = sid := by simpa using List.find?_some hFI
      simp only [Option.map_some, assembleInit, stateT_run_ite, StateT.run_pure]
      by_cases hCond : (e.fresh && !e.tested && !e.revealed) = true
      · simp only [hCond, ↓reduceIte, pure_bind]
        have hCondT : e.fresh = true ∧ e.tested = false ∧ e.revealed = false := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond; exact ⟨hCond.1.1, hCond.1.2, hCond.2⟩
        let st' := { dst.stBase with
          sessions := dst.stBase.sessions.map fun (s : ActiveInitSess S) =>
            if s.sid == sid then { s with tested := true } else s }
        have hMapEq : ∀ pm rm, (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).map (fun s => if s.sid == sid then { s with tested := true } else s) =
            st'.sessions.map (assembleInit dst.hmeta pm rm) := fun _ _ => by
          rw [List.map_map, List.map_map]; congr 1; funext s; simp only [Function.comp_def, assembleInit]; by_cases hS : s.sid == sid <;> simp [hS]
        simp only [hMapEq]
        cases hD' : isDeadRich st' dst.hmeta with
        | true => have hD's := hD'; dsimp only [st'] at hD's; unfold activeDefTestKey; simp only [hD's, ↓reduceIte, pure_bind]; exact c.killDead hD'
        | false =>
            have heIn : { e with tested := true } ∈ st'.sessions := List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩
            obtain ⟨_, hEPqHon, _, ⟨t, ht⟩, hRespClean⟩ := isDeadRich_false_init hD' heIn rfl
            have htMem := hInv.initTagsIn e heMem t ht
            have hPKMem := (hInv.randKeysMem e.pKeys).mpr (Or.inl ⟨e, heMem, rfl⟩)
            have hNotLeak : dst.knownLeak.find? (fun p => p.1 == t) = none := by
              rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
              obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
              rcases (hInv.leakWf p hp).2 with ⟨sL, hsL, hTagSL, hBadSL⟩ | ⟨rL, hrL, hTagRL, hBadRL⟩
              · have hEqS := init_tag_inj hR0 c.hNoDh2 (List.mem_map_of_mem hsL) (List.mem_map_of_mem heMem) hTagSL ht
                have hFr : sL.fresh = e.fresh := by simpa [assembleInit] using congrArg ActiveInitSess.fresh hEqS
                have hRv : sL.revealed = e.revealed := by simpa [assembleInit] using congrArg ActiveInitSess.revealed hEqS
                rcases hBadSL with hB | hB <;> simp [hCondT.1, hCondT.2.2, hFr, hRv] at hB
              · have hK := hRespClean rL hrL (by simp [hTagRL, ht])
                rcases hBadRL with hB | hB <;> simp [hK.1, hK.2] at hB
            have hUniq : ∀ s0 ∈ dst.stBase.sessions, (s0.sid == sid) = true → s0 = e := fun s0 hs0 hEq => by
              obtain ⟨_, _, _, _, hR0⟩ := hInv.baseRich
              exact mem_unique_of_map_nodup (by simpa [assembleState, List.map_map, Function.comp_def, assembleInit] using hR0.initSidNodup)
                hs0 heMem ((beq_iff_eq.mp hEq).trans heSid.symm)
            have hMkTestInv : ∀ (ktr' : List (ActiveTag × DRKey)) (kr' : List (ActivePKeys × DRKey)) (dk : DRKey),
                (∀ p ∈ ktr', p ∈ dst.knownTestReal ∨ p = (t, dk)) →
                (∀ p ∈ kr', p ∈ dst.knownTestRand ∨ p = (e.pKeys, dk)) →
                (∀ s ∈ st'.sessions, s.tested = true → ∃ t0 dk0, dst.hmeta.findInitTag s.sid = some t0 ∧
                  ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧ kr'.find? (fun p => p.1 == s.pKeys) = some (s.pKeys, dk0)) →
                (∀ r ∈ st'.respSessions, r.tested = true → ∃ t0 dk0, dst.hmeta.findRespTag r.sid = some t0 ∧
                  ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧ kr'.find? (fun p => p.1 == r.pKeys) = some (r.pKeys, dk0)) →
                DefInv P M_send { dst with stBase := st', knownTestReal := ktr', knownTestRand := kr' } := fun ktr' kr' dk hSubTr hSubKr hSyncI hSyncR =>
              c.defInv_map_init sid true dst.knownLeak ktr' kr'
                (fun pm0 rm0 _ _ => ⟨.drKeyResp (lookupKey rm0 e.pKeys), by
                  simp only [c, activePrfRichStep, activeDispatch, assembleState, find?_map_assembleInit_sid,
                    hFI, Option.map_some, assembleInit, hCond, ↓reduceIte, StateT.run_pure, mem_support_pure_iff, hMapEq]; rfl⟩)
                (fun _ => Or.inl)
                (fun p hp => (hSubTr p hp).elim Or.inl fun h => Or.inr (h ▸ ⟨htMem, _, heIn, rfl, ht⟩))
                (fun p hp => (hSubKr p hp).elim Or.inl fun h => Or.inr (h ▸ ⟨_, heIn, rfl, rfl⟩))
                hSyncI hSyncR
            simp only [ht]
            exact fill_step_test_core c st' t e.pKeys hD' htMem hPKMem hNotLeak
              (fun dkHit hKR => by
                obtain ⟨_, _, _, _, hR0⟩ := hInv.baseRich
                rcases hInv.testRandWf (e.pKeys, dkHit) (List.mem_of_find?_eq_some hKR) with ⟨sT, hsT, hTeS, hPKS⟩ | ⟨rT, hrT, hTeR, hPKR⟩
                · have hTF : sT.tested = e.tested := by simpa [assembleInit] using congrArg ActiveInitSess.tested (init_pKeys_inj hP hR0 c.hNoDh2 (List.mem_map_of_mem hsT) (List.mem_map_of_mem heMem) hPKS)
                  rw [hTeS, hCondT.2.1] at hTF; cases hTF
                · have hTagR := forward_partner_tag_of_tag hP hR0 c.hNoPk (List.mem_map_of_mem heMem) (List.mem_map_of_mem hrT) hPKR.symm ht
                  obtain ⟨tR, dkR, hTR, hF1, hF2⟩ := hInv.testedSync.2 rT hrT hTeR
                  have htEq : tR = t := Option.some.inj (hTR.symm.trans hTagR); subst htEq
                  rw [hPKR, hKR] at hF2; cases hF2; exact hF1)
              (fun hKR => by
                rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                obtain ⟨_, _, _, _, hR0⟩ := hInv.baseRich
                rcases (hInv.testRealWf p hp).2 with ⟨sT, hsT, hTeS, hTagS⟩ | ⟨rT, hrT, hTeR, hTagR⟩
                · have hTF : sT.tested = e.tested := by simpa [assembleInit] using congrArg ActiveInitSess.tested (init_tag_inj hR0 c.hNoDh2 (List.mem_map_of_mem hsT) (List.mem_map_of_mem heMem) hTagS ht)
                  rw [hTeS, hCondT.2.1] at hTF; cases hTF
                · have hPart' : e.pKeys = rT.pKeys := by simpa [assembleInit, assembleResp] using backward_partner_tag hP hR0 c.hNoPk (List.mem_map_of_mem heMem) hEPqHon (List.mem_map_of_mem hrT) ht hTagR
                  obtain ⟨_, _, _, _, hF2⟩ := hInv.testedSync.2 rT hrT hTeR; rw [← hPart', hKR] at hF2; cases hF2)
              (fun dkHit hKRealHit hKR => hMkTestInv dst.knownTestReal dst.knownTestRand dkHit (fun _ => Or.inl) (fun _ => Or.inl)
                (fun s hs hTe => by
                  rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
                  by_cases hEq : s0.sid == sid
                  · have hEqS := hUniq s0 hs0 hEq; subst hEqS; exact ⟨t, dkHit, by simp [hEq, ht], hKRealHit, by simpa [hEq] using hKR⟩
                  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hTe ⊢; exact hInv.testedSync.1 s0 hs0 hTe)
                hInv.testedSync.2)
              (fun hKRealNone hKR dk => hMkTestInv ((t, dk) :: dst.knownTestReal) ((e.pKeys, dk) :: dst.knownTestRand) dk
                (fun _ h => (List.mem_cons.mp h).symm) (fun _ h => (List.mem_cons.mp h).symm)
                (fun s hs hTe => by
                  rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
                  by_cases hEq : s0.sid == sid
                  · have hEqS := hUniq s0 hs0 hEq; subst hEqS; simp [hEq, ht]
                  · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hTe ⊢
                    obtain ⟨t0, dk0, hT0, hF1, hF2⟩ := hInv.testedSync.1 s0 hs0 hTe
                    exact ⟨t0, dk0, hT0, find?_cons_of_none hKRealNone hF1, find?_cons_of_none hKR hF2⟩)
                (fun r hr hTe => by
                  obtain ⟨t0, dk0, hT0, hF1, hF2⟩ := hInv.testedSync.2 r hr hTe
                  exact ⟨t0, dk0, hT0, find?_cons_of_none hKRealNone hF1, find?_cons_of_none hKR hF2⟩))
      · simp only [eq_false hCond, ↓reduceIte, pure_bind]; exact c.nochangeSame
  | none =>
      simp only [Option.map_none]
      cases hFR : dst.stBase.respSessions.find? fun r => r.sid == sid with
      | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact c.nochangeSame
      | some r =>
          have hrMem := List.mem_of_find?_eq_some hFR
          have hrSid : r.sid = sid := by simpa using List.find?_some hFR
          simp only [Option.map_some, assembleResp, stateT_run_ite, StateT.run_pure]
          by_cases hCond : (r.senderHon && !r.tested && !r.revealed) = true
          · simp only [hCond, ↓reduceIte, pure_bind]
            have hCondT : r.senderHon = true ∧ r.tested = false ∧ r.revealed = false := by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond; exact ⟨hCond.1.1, hCond.1.2, hCond.2⟩
            let st' := { dst.stBase with
              respSessions := dst.stBase.respSessions.map fun (x : ActiveRespSess S) =>
                if x.sid == sid then { x with tested := true } else x }
            have hMapEq : ∀ pm rm, (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).map (fun x => if x.sid == sid then { x with tested := true } else x) =
                st'.respSessions.map (assembleResp dst.hmeta pm rm) := fun _ _ => by
              rw [List.map_map, List.map_map]; congr 1; funext x; simp only [Function.comp_def, assembleResp]; by_cases hS : x.sid == sid <;> simp [hS]
            simp only [hMapEq]
            cases hD' : isDeadRich st' dst.hmeta with
            | true => have hD's := hD'; dsimp only [st'] at hD's; unfold activeDefTestKey; simp only [hD's, ↓reduceIte, pure_bind]; exact c.killDead hD'
            | false =>
                have hrIn : { r with tested := true } ∈ st'.respSessions := List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩
                obtain ⟨_, _, ⟨t, ht⟩, hInitClean⟩ := isDeadRich_false_resp hD' hrIn rfl
                have htMem := hInv.respTagsIn r hrMem t ht
                have hPKMem := (hInv.randKeysMem r.pKeys).mpr (Or.inr ⟨r, hrMem, rfl⟩)
                have hNotLeak : dst.knownLeak.find? (fun p => p.1 == t) = none := by
                  rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                  obtain ⟨pm0, rm0, _, _, hR0⟩ := hInv.baseRich
                  rcases (hInv.leakWf p hp).2 with ⟨sL, hsL, hTagSL, hBadSL⟩ | ⟨rL, hrL, hTagRL, hBadRL⟩
                  · have hK := hInitClean sL hsL (by simp [hTagSL, ht])
                    rcases hBadSL with hB | hB <;> simp [hK.1, hK.2.1] at hB
                  · have hEqR := resp_tag_inj hP hR0 (List.mem_map_of_mem hrL) (List.mem_map_of_mem hrMem) hTagRL ht
                    have hSH : rL.senderHon = r.senderHon := by simpa [assembleResp] using congrArg ActiveRespSess.senderHon hEqR
                    have hRv : rL.revealed = r.revealed := by simpa [assembleResp] using congrArg ActiveRespSess.revealed hEqR
                    rcases hBadRL with hB | hB <;> simp [hCondT.1, hCondT.2.2, hSH, hRv] at hB
                have hUniq : ∀ x0 ∈ dst.stBase.respSessions, (x0.sid == sid) = true → x0 = r := fun x0 hx0 hEq => by
                  obtain ⟨_, _, _, _, hR0⟩ := hInv.baseRich
                  exact mem_unique_of_map_nodup (by simpa [assembleState, List.map_map, Function.comp_def, assembleResp] using hR0.respSidNodup)
                    hx0 hrMem ((beq_iff_eq.mp hEq).trans hrSid.symm)
                have hMkTestInv : ∀ (ktr' : List (ActiveTag × DRKey)) (kr' : List (ActivePKeys × DRKey)) (dk : DRKey),
                    (∀ p ∈ ktr', p ∈ dst.knownTestReal ∨ p = (t, dk)) →
                    (∀ p ∈ kr', p ∈ dst.knownTestRand ∨ p = (r.pKeys, dk)) →
                    (∀ s ∈ st'.sessions, s.tested = true → ∃ t0 dk0, dst.hmeta.findInitTag s.sid = some t0 ∧
                      ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧ kr'.find? (fun p => p.1 == s.pKeys) = some (s.pKeys, dk0)) →
                    (∀ x ∈ st'.respSessions, x.tested = true → ∃ t0 dk0, dst.hmeta.findRespTag x.sid = some t0 ∧
                      ktr'.find? (fun p => p.1 == t0) = some (t0, dk0) ∧ kr'.find? (fun p => p.1 == x.pKeys) = some (x.pKeys, dk0)) →
                    DefInv P M_send { dst with stBase := st', knownTestReal := ktr', knownTestRand := kr' } := fun ktr' kr' dk hSubTr hSubKr hSyncI hSyncR =>
                  c.defInv_map_resp sid true dst.knownLeak ktr' kr'
                    (fun pm0 rm0 _ _ => ⟨.drKeyResp (lookupKey rm0 r.pKeys), by
                      simp only [c, activePrfRichStep, activeDispatch, assembleState, find?_map_assembleInit_sid,
                        find?_map_assembleResp_sid, hFI, hFR, Option.map_none, Option.map_some, assembleResp,
                        hCond, ↓reduceIte, StateT.run_pure, mem_support_pure_iff, hMapEq]; rfl⟩)
                    (fun _ => Or.inl)
                    (fun p hp => (hSubTr p hp).elim Or.inl fun h => Or.inr (h ▸ ⟨htMem, _, hrIn, rfl, ht⟩))
                    (fun p hp => (hSubKr p hp).elim Or.inl fun h => Or.inr (h ▸ ⟨_, hrIn, rfl, rfl⟩))
                    hSyncI hSyncR
                simp only [ht]
                exact fill_step_test_core c st' t r.pKeys hD' htMem hPKMem hNotLeak
                  (fun dkHit hKR => by
                    obtain ⟨_, _, _, _, hR0⟩ := hInv.baseRich
                    rcases hInv.testRandWf (r.pKeys, dkHit) (List.mem_of_find?_eq_some hKR) with ⟨sT, hsT, hTeS, hPKS⟩ | ⟨rT, hrT, hTeR, hPKR⟩
                    · obtain ⟨tS, dkS, hTS, hF1, hF2⟩ := hInv.testedSync.1 sT hsT hTeS
                      have hTagR := forward_partner_tag_of_tag hP hR0 c.hNoPk (List.mem_map_of_mem hsT) (List.mem_map_of_mem hrMem) hPKS hTS
                      have htEq : tS = t := Option.some.inj (hTagR.symm.trans ht); subst htEq
                      rw [hPKS, hKR] at hF2; cases hF2; exact hF1
                    · have hTF : rT.tested = r.tested := by simpa [assembleResp] using congrArg ActiveRespSess.tested (resp_pKeys_inj hR0 c.hNoPk (List.mem_map_of_mem hrT) (List.mem_map_of_mem hrMem) hPKR)
                      rw [hTeR, hCondT.2.1] at hTF; cases hTF)
                  (fun hKR => by
                    rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                    obtain ⟨_, _, _, _, hR0⟩ := hInv.baseRich
                    rcases (hInv.testRealWf p hp).2 with ⟨sT, hsT, hTeS, hTagS⟩ | ⟨rT, hrT, hTeR, hTagR⟩
                    · have hPqHon := (isDeadRich_false_init hD' hsT hTeS).2.1
                      have hPart' : sT.pKeys = r.pKeys := by simpa [assembleInit, assembleResp] using backward_partner_tag hP hR0 c.hNoPk (List.mem_map_of_mem hsT) hPqHon (List.mem_map_of_mem hrMem) hTagS ht
                      obtain ⟨_, _, _, _, hF2⟩ := hInv.testedSync.1 sT hsT hTeS; rw [hPart', hKR] at hF2; cases hF2
                    · have hTF : rT.tested = r.tested := by simpa [assembleResp] using congrArg ActiveRespSess.tested (resp_tag_inj hP hR0 (List.mem_map_of_mem hrT) (List.mem_map_of_mem hrMem) hTagR ht)
                      rw [hTeR, hCondT.2.1] at hTF; cases hTF)
                  (fun dkHit hKRealHit hKR => hMkTestInv dst.knownTestReal dst.knownTestRand dkHit (fun _ => Or.inl) (fun _ => Or.inl)
                    hInv.testedSync.1
                    (fun x hx hTe => by
                      rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                      by_cases hEq : x0.sid == sid
                      · have hEqR := hUniq x0 hx0 hEq; subst hEqR; exact ⟨t, dkHit, by simp [hEq, ht], hKRealHit, by simpa [hEq] using hKR⟩
                      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hTe ⊢; exact hInv.testedSync.2 x0 hx0 hTe))
                  (fun hKRealNone hKR dk => hMkTestInv ((t, dk) :: dst.knownTestReal) ((r.pKeys, dk) :: dst.knownTestRand) dk
                    (fun _ h => (List.mem_cons.mp h).symm) (fun _ h => (List.mem_cons.mp h).symm)
                    (fun s hs hTe => by
                      obtain ⟨t0, dk0, hT0, hF1, hF2⟩ := hInv.testedSync.1 s hs hTe
                      exact ⟨t0, dk0, hT0, find?_cons_of_none hKRealNone hF1, find?_cons_of_none hKR hF2⟩)
                    (fun x hx hTe => by
                      rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                      by_cases hEq : x0.sid == sid
                      · have hEqR := hUniq x0 hx0 hEq; subst hEqR; simp [hEq, ht]
                      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hTe ⊢
                        obtain ⟨t0, dk0, hT0, hF1, hF2⟩ := hInv.testedSync.2 x0 hx0 hTe
                        exact ⟨t0, dk0, hT0, find?_cons_of_none hKRealNone hF1, find?_cons_of_none hKR hF2⟩))
          · simp only [eq_false hCond, ↓reduceIte, pure_bind]; exact c.nochangeSame

private theorem fill_step_reveal {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send)
    (sid : SessionId S) (hq : c.q = .revealSessionKey sid) : c.Goal := by
  rcases c with ⟨hP, roMode, allowRevealDh, _, secb, dst, hInv, hAlive, contRich, contDef, hCont, hDeadRich, hDeadDef⟩
  subst hq
  let c : FillCtx S P M_send := ⟨hP, roMode, allowRevealDh, .revealSessionKey sid, secb, dst, hInv, hAlive, contRich, contDef, hCont, hDeadRich, hDeadDef⟩
  change c.Goal; rw [FillCtx.Goal]
  simp only [c, fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
    bind_assoc, pure_bind, find?_map_assembleInit_sid, find?_map_assembleResp_sid]
  cases hFI : dst.stBase.sessions.find? fun s => s.sid == sid with
  | some e =>
      have heMem := List.mem_of_find?_eq_some hFI
      have heSid : e.sid = sid := by simpa using List.find?_some hFI
      simp only [Option.map_some, assembleInit, stateT_run_ite, StateT.run_pure]
      cases hET : e.tested with
      | true => simp only [↓reduceIte, pure_bind]; exact c.nochangeSame
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
          let st' := { dst.stBase with
            sessions := dst.stBase.sessions.map fun (s : ActiveInitSess S) =>
              if s.sid == sid then { s with revealed := true } else s }
          have hMapEq : ∀ pm rm, (dst.stBase.sessions.map (assembleInit dst.hmeta pm rm)).map (fun s => if s.sid == sid then { s with revealed := true } else s) =
              st'.sessions.map (assembleInit dst.hmeta pm rm) := fun _ _ => by
            rw [List.map_map, List.map_map]; congr 1; funext s; simp only [Function.comp_def, assembleInit]; by_cases hS : s.sid == sid <;> simp [hS]
          simp only [hMapEq]
          cases hD' : isDeadRich st' dst.hmeta with
          | true => have hD's := hD'; dsimp only [st'] at hD's; unfold activeDefRevKey; simp only [hD's, ↓reduceIte, pure_bind]; exact c.killDead hD'
          | false =>
              have hMkRevInv : ∀ kl', (∀ p ∈ kl', p ∈ dst.knownLeak ∨ dst.hmeta.findInitTag e.sid = some p.1) →
                  DefInv P M_send { dst with stBase := st', knownLeak := kl' } := fun kl' hSubL =>
                c.defInv_map_init sid false kl' dst.knownTestReal dst.knownTestRand
                  (fun pm0 _ _ _ => ⟨.drKeyResp (match dst.hmeta.findInitTag e.sid with | some t => lookupKey pm0 t | none => e.drKeyReal), by
                    simp only [c, activePrfRichStep, activeDispatch, assembleState, find?_map_assembleInit_sid,
                      hFI, Option.map_some, assembleInit, hET, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, mem_support_pure_iff, hMapEq]; rfl⟩)
                  (fun p hp => (hSubL p hp).elim Or.inl fun hTagE =>
                    Or.inr ⟨hInv.initTagsIn e heMem p.1 hTagE, { e with revealed := true },
                      List.mem_map.mpr ⟨e, heMem, by simp [markInit, heSid]⟩, hTagE, Or.inl rfl⟩)
                  (fun _ => Or.inl) (fun _ => Or.inl)
                  (fun s hs hTe => by
                    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
                    by_cases hEq : s0.sid == sid <;> simp only [markInit, hEq, ↓reduceIte, Bool.false_eq_true] at hTe ⊢ <;>
                      exact hInv.testedSync.1 s0 hs0 hTe)
                  hInv.testedSync.2
              have hD's := hD'; dsimp only [st'] at hD's; unfold activeDefRevKey; simp only [hD's, Bool.false_eq_true, ↓reduceIte]
              cases hTag : dst.hmeta.findInitTag e.sid with
              | none => simp only [pure_bind]; exact c.nochange (fun _ => hMkRevInv dst.knownLeak (fun _ => Or.inl)) ⟨rfl, rfl, rfl, rfl⟩
              | some t =>
                  exact c.reveal_key hD' (hInv.initTagsIn e heMem t hTag)
                    (fun _ => by
                      rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                      obtain ⟨_, _, _, _, hR0⟩ := hInv.baseRich
                      rcases (hInv.testRealWf p hp).2 with ⟨sT, hsT, hTeS, hTagS⟩ | ⟨rT, hrT, hTeR, hTagR⟩
                      · have hTF : sT.tested = e.tested := by simpa [assembleInit] using congrArg ActiveInitSess.tested (init_tag_inj hR0 c.hNoDh2 (List.mem_map_of_mem hsT) (List.mem_map_of_mem heMem) hTagS hTag)
                        rw [hTeS, hET] at hTF; cases hTF
                      · have heIn : { e with revealed := true } ∈ st'.sessions := List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩
                        have hK := (isDeadRich_false_resp hD' hrT hTeR).2.2.2 _ heIn (by simp [hTag, hTagR])
                        cases hK.1)
                    (fun kl' hSub => hMkRevInv kl' fun p hp => (hSub p hp).elim Or.inl (fun h => Or.inr (h ▸ hTag)))
  | none =>
      simp only [Option.map_none]
      cases hFR : dst.stBase.respSessions.find? fun r => r.sid == sid with
      | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact c.nochangeSame
      | some r =>
          have hrMem := List.mem_of_find?_eq_some hFR
          have hrSid : r.sid = sid := by simpa using List.find?_some hFR
          simp only [Option.map_some, assembleResp, stateT_run_ite, StateT.run_pure]
          cases hRT : r.tested with
          | true => simp only [↓reduceIte, pure_bind]; exact c.nochangeSame
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
              let st' := { dst.stBase with
              respSessions := dst.stBase.respSessions.map fun (x : ActiveRespSess S) =>
                if x.sid == sid then { x with revealed := true } else x }
              have hMapEq : ∀ pm rm, (dst.stBase.respSessions.map (assembleResp dst.hmeta pm rm)).map (fun x => if x.sid == sid then { x with revealed := true } else x) =
                  st'.respSessions.map (assembleResp dst.hmeta pm rm) := fun _ _ => by
                rw [List.map_map, List.map_map]; congr 1; funext x; simp only [Function.comp_def, assembleResp]; by_cases hS : x.sid == sid <;> simp [hS]
              simp only [hMapEq]
              cases hD' : isDeadRich st' dst.hmeta with
              | true => have hD's := hD'; dsimp only [st'] at hD's; unfold activeDefRevKey; simp only [hD's, ↓reduceIte, pure_bind]; exact c.killDead hD'
              | false =>
                  have hMkRevInv : ∀ kl', (∀ p ∈ kl', p ∈ dst.knownLeak ∨ dst.hmeta.findRespTag r.sid = some p.1) →
                      DefInv P M_send { dst with stBase := st', knownLeak := kl' } := fun kl' hSubL =>
                    c.defInv_map_resp sid false kl' dst.knownTestReal dst.knownTestRand
                      (fun pm0 _ _ _ => ⟨.drKeyResp (match dst.hmeta.findRespTag r.sid with | some t => lookupKey pm0 t | none => r.drKeyReal), by
                        simp only [c, activePrfRichStep, activeDispatch, assembleState, find?_map_assembleInit_sid,
                          find?_map_assembleResp_sid, hFI, hFR, Option.map_none, Option.map_some, assembleResp,
                          hRT, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, mem_support_pure_iff, hMapEq]; rfl⟩)
                      (fun p hp => (hSubL p hp).elim Or.inl fun hTagR =>
                        Or.inr ⟨hInv.respTagsIn r hrMem p.1 hTagR, { r with revealed := true },
                          List.mem_map.mpr ⟨r, hrMem, by simp [markResp, hrSid]⟩, hTagR, Or.inl rfl⟩)
                      (fun _ => Or.inl) (fun _ => Or.inl)
                      hInv.testedSync.1
                      (fun x hx hTe => by
                        rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
                        by_cases hEq : x0.sid == sid <;> simp only [markResp, hEq, ↓reduceIte, Bool.false_eq_true] at hTe ⊢ <;>
                          exact hInv.testedSync.2 x0 hx0 hTe)
                  have hD's := hD'; dsimp only [st'] at hD's; unfold activeDefRevKey; simp only [hD's, Bool.false_eq_true, ↓reduceIte]
                  cases hTag : dst.hmeta.findRespTag r.sid with
                  | none => simp only [pure_bind]; exact c.nochange (fun _ => hMkRevInv dst.knownLeak (fun _ => Or.inl)) ⟨rfl, rfl, rfl, rfl⟩
                  | some t =>
                      exact c.reveal_key hD' (hInv.respTagsIn r hrMem t hTag)
                        (fun _ => by
                          rw [List.find?_eq_none]; intro p hp; simp only [beq_iff_eq]; intro hEq; subst hEq
                          obtain ⟨_, _, _, _, hR0⟩ := hInv.baseRich
                          rcases (hInv.testRealWf p hp).2 with ⟨sT, hsT, hTeS, hTagS⟩ | ⟨rT, hrT, hTeR, hTagR⟩
                          · have hrIn : { r with revealed := true } ∈ st'.respSessions := List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩
                            have hK := (isDeadRich_false_init hD' hsT hTeS).2.2.2.2 _ hrIn (by simp [hTag, hTagS])
                            cases hK.1
                          · have hTF : rT.tested = r.tested := by simpa [assembleResp] using congrArg ActiveRespSess.tested (resp_tag_inj hP hR0 (List.mem_map_of_mem hrT) (List.mem_map_of_mem hrMem) hTagR hTag)
                            rw [hTeR, hRT] at hTF; cases hTF)
                        (fun kl' hSub => hMkRevInv kl' fun p hp => (hSub p hp).elim Or.inl (fun h => Or.inr (h ▸ hTag)))

/-- Single-step commutation between `fill secb dst >>= activePrfRichStep` and `activeDefStep dst`
modulo early-abort (`isDeadRich`). -/
private theorem fill_step_commute {S : Setup} {P : Primitives} {M_send : Nat} (c : FillCtx S P M_send) : c.Goal := by
  rcases hQ : c.q with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, bu⟩ | ⟨u, i, bu⟩ | ⟨k, j, o, hdr⟩ | ⟨k, j, l, hdr⟩ | sid | sec | _ | sid | sk | ⟨u, j⟩
  · -- initPrin
    rw [FillCtx.Goal, hQ]; simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
      stateT_run_ite, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
    split_ifs with hDup
    · simp only [pure_bind]; exact c.nochangeSame
    · simp only [bind_assoc, pure_bind]
      refine (evalDistEq_swap_fill2 _ _ sampleBytes32 _).trans (evalDistEq_bind_right_of_mem_support _ fun sk hSk => ?_)
      let st' := { c.dst.stBase with
        principals := (u.val, ⟨sk, P.x25519Base sk, P.pow8 (P.x25519Base sk), false⟩) :: c.dst.stBase.principals }
      exact c.closeSameMeta (st' := st') (m' := c.dst.hmeta) (fun pm0 rm0 _ _ => by
        rw [hQ]; simp only [activePrfRichStep, activeDispatch, assembleState, st', hDup, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff]
        exact ⟨sk, hSk, rfl⟩) rfl rfl rfl rfl
  · -- corruptIK
    rw [FillCtx.Goal, hQ]; simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState, bind_assoc, pure_bind]
    cases hFU : c.dst.stBase.principals.find? fun p => p.1 == u.val with
    | none => simp only [StateT.run_pure, pure_bind]; exact c.nochangeSame
    | some hit =>
        simp only [StateT.run_pure, pure_bind]
        let st' := { c.dst.stBase with
          principals := c.dst.stBase.principals.map fun (p : Nat × ActiveEval.ActivePrin) =>
            if p.1 == u.val then (p.1, { p.2 with corrupted := true }) else p }
        exact c.closeSameMeta (st' := st') (m' := c.dst.hmeta) (fun pm0 rm0 _ _ => by
          rw [hQ]; simp [activePrfRichStep, activeDispatch, assembleState, st', hFU]) rfl rfl rfl rfl
  · -- genSPK
    rw [FillCtx.Goal, hQ]; simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, richGenKem, assembleState,
      stateT_run_ite, StateT.run_pure, bind_assoc, pure_bind]
    split_ifs with hDup
    · simp only [pure_bind]; exact c.nochangeSame
    · cases hFU : c.dst.stBase.principals.find? fun p => p.1 == u.val with
      | none => simp only [StateT.run_pure, pure_bind]; exact c.nochangeSame
      | some uPair =>
          rcases uPair with ⟨uIdx, uEntry⟩
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
          refine (evalDistEq_swap_fill2 _ _ sampleBytes32 _).trans (evalDistEq_bind_right_of_mem_support _ fun spkSk hSpkSk => ?_)
          refine (evalDistEq_swap_fill2 _ _ sampleRandom64 _).trans (evalDistEq_bind_right_of_mem_support _ fun rSpk hRSpk => ?_)
          refine (evalDistEq_swap_fill2 _ _ (sampleKemKeyGen P) _).trans (evalDistEq_bind_right_of_mem_support _ fun (pqPk, pqSk) hPq => ?_)
          refine (evalDistEq_swap_fill2 _ _ (genNormalSlotsLean P M_send pqPk) _).trans (evalDistEq_bind_right_of_mem_support _ fun slots hSl => ?_)
          refine (evalDistEq_swap_fill2 _ _ sampleRandom64 _).trans (evalDistEq_bind_right_of_mem_support _ fun rPq hRPq => ?_)
          let bEntry : ActiveSpk := ⟨c.dst.stBase.spkCnt, spkSk, P.x25519Base spkSk, P.pow8 (P.x25519Base spkSk), pqSk, pqPk, false, slots⟩
          let st' := { c.dst.stBase with spkBundles := ((u.val, j.val), bEntry) :: c.dst.stBase.spkBundles, spkCnt := c.dst.stBase.spkCnt + 1 }
          let m' := { c.dst.hmeta with badPk := c.dst.hmeta.badPk || c.dst.stBase.spkBundles.any fun p => p.2.pqPk == pqPk }
          exact c.closeSameMeta (st' := st') (m' := m') (fun pm0 rm0 _ _ => by
            rw [hQ]; simp only [activePrfRichStep, activeDispatch, richGenKem, assembleState, st', m', bEntry, hDup, Bool.false_eq_true, ↓reduceIte,
              hFU, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure, bind_assoc,
              pure_bind, mem_support_bind_iff, mem_support_pure_iff]
            exact ⟨spkSk, hSpkSk, rSpk, hRSpk, (pqPk, pqSk), hPq, slots, hSl, rPq, hRPq, rfl⟩) rfl rfl rfl rfl
  · -- genOPK
    rw [FillCtx.Goal, hQ]; simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
      stateT_run_ite, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
    split_ifs with hDup
    · simp only [pure_bind]; exact c.nochangeSame
    · simp only [bind_assoc, pure_bind]
      refine (evalDistEq_swap_fill2 _ _ sampleBytes32 _).trans (evalDistEq_bind_right_of_mem_support _ fun sk hSk => ?_)
      let st' := { c.dst.stBase with
        opkEntries := ((u.val, j.val, o.val), ⟨sk, P.x25519Base sk, P.pow8 (P.x25519Base sk), false⟩) :: c.dst.stBase.opkEntries }
      exact c.closeSameMeta (st' := st') (m' := c.dst.hmeta) (fun pm0 rm0 _ _ => by
        rw [hQ]; simp only [activePrfRichStep, activeDispatch, assembleState, st', hDup, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff]
        exact ⟨sk, hSk, rfl⟩) rfl rfl rfl rfl
  · exact fill_step_init c true (.sendOPK u i) u bu (fun _ _ => by rw [hQ]; rfl) (by rw [hQ]; rfl)
  · exact fill_step_init c false (.sendNoOPK u i) u bu (fun _ _ => by rw [hQ]; rfl) (by rw [hQ]; rfl)
  · refine fill_step_acc c true (.recvOPK k j o) k j o.val hdr ?_ (fun _ _ => by rw [hQ]; rfl) (by rw [hQ]; rfl)
    by_cases hM : SessionId.recvOPK k j o ∈ c.dst.stBase.respSessions.map (·.sid)
    · right; obtain ⟨_, _, _, _, hR0⟩ := c.hInv.baseRich; rcases List.mem_map.mp hM with ⟨r, hr, hEq⟩
      exact List.any_eq_true.mpr ⟨(k.val, j.val, o.val), (hR0.respUsed _ (List.mem_map_of_mem hr)).1 k j o hEq, by simp⟩
    · exact Or.inl hM
  · refine fill_step_acc c false (.recvNoOPK k j l) k j l.val hdr ?_ (fun _ _ => by rw [hQ]; rfl) (by rw [hQ]; rfl)
    by_cases hM : SessionId.recvNoOPK k j l ∈ c.dst.stBase.respSessions.map (·.sid)
    · right; obtain ⟨_, _, _, _, hR0⟩ := c.hInv.baseRich; rcases List.mem_map.mp hM with ⟨r, hr, hEq⟩
      exact List.any_eq_true.mpr ⟨(k.val, j.val, l.val), (hR0.respUsed _ (List.mem_map_of_mem hr)).2 k j l hEq, by simp⟩
    · exact Or.inl hM
  · exact fill_step_test c sid hQ
  · -- roQuery
    rw [FillCtx.Goal, hQ]; simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState, bind_assoc, pure_bind]
    cases c.roMode <;> exact c.nochangeSame
  · -- revealDhSecrets
    rw [FillCtx.Goal, hQ]; simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState, bind_assoc, pure_bind]
    have hEk : ∀ pm rm, (c.dst.stBase.sessions.map (assembleInit c.dst.hmeta pm rm)).map (fun s => s.ekASk) =
        c.dst.stBase.sessions.map (fun s => s.ekASk) := fun _ _ => by rw [List.map_map]; rfl
    simp only [hEk]; cases c.allowRevealDh <;> exact c.nochangeSame
  · exact fill_step_reveal c sid hQ
  · -- registerKey
    rw [FillCtx.Goal, hQ]; simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState,
      stateT_run_ite, StateT.run_pure, bind_assoc, pure_bind]
    split_ifs with hLen
    · simp only [pure_bind]
      let st' := { c.dst.stBase with advKeysP8 := P.pow8 (P.x25519Base sk) :: c.dst.stBase.advKeysP8 }
      exact c.closeSameMeta (st' := st') (m' := c.dst.hmeta) (fun pm0 rm0 _ _ => by
        rw [hQ]; simp [activePrfRichStep, activeDispatch, assembleState, st', hLen]) rfl rfl rfl rfl
    · simp only [pure_bind]; exact c.nochangeSame
  · -- revealSpkSk
    rw [FillCtx.Goal, hQ]; simp only [fill, activePrfRichStep, activeDefStep, activeDispatch, assembleState, bind_assoc, pure_bind]
    cases hFB : c.dst.stBase.spkBundles.find? fun p => p.1 == (u.val, j.val) with
    | none => simp only [StateT.run_pure, pure_bind]; exact c.nochangeSame
    | some hit =>
        simp only [StateT.run_pure, pure_bind]
        let st' := { c.dst.stBase with
          spkBundles := c.dst.stBase.spkBundles.map fun (p : (Nat × Nat) × ActiveSpk) =>
            if p.1 == (u.val, j.val) then (p.1, { p.2 with revealed := true }) else p }
        exact c.closeSameMeta (st' := st') (m' := c.dst.hmeta) (fun pm0 rm0 _ _ => by
          rw [hQ]; simp only [activePrfRichStep, activeDispatch, assembleState, st', hFB, StateT.run_pure, mem_support_pure_iff]) rfl rfl rfl rfl

private theorem evalDistEq_simAbortRich_eq_simAbortDef {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (secb : Bool) (dst : ActiveDefState S)
    (hInv : DefInv P M_send dst) (hAlive : isDeadRich dst.stBase dst.hmeta = false) :
    (fill secb dst >>= fun (st, m) => simAbortRich P M_send roMode allowRevealDh hybridCheck oa st m) =ᵈ
      simAbortDef P M_send roMode allowRevealDh hybridCheck oa dst := by
  induction oa using OracleComp.inductionOn generalizing dst with
  | pure b' =>
      unfold fill; simp only [bind_assoc, pure_bind]
      exact evalDistEq_bind_const_of_mem _ _ _ fun pm _ => evalDistEq_bind_const_of_mem _ _ _ fun rm _ => by
        change (if isDeadRich (assembleState secb pm rm dst).1 (assembleState secb pm rm dst).2 ||
            !activeAllTestedClean hybridCheck (assembleState secb pm rm dst).1 then pure none else pure (some b')) =ᵈ
          (if isDeadRich dst.stBase dst.hmeta || !activeAllTestedClean hybridCheck dst.stBase then pure none else pure (some b'))
        rw [isDeadRich_assembleState, activeAllTestedClean_assembleState]
  | query_bind q k ih =>
      rcases q with u | kq
      · unfold simAbortRich simAbortDef
        exact (evalDistEq_bind_bind_swap (fill secb dst) _ _).trans
          (evalDistEq_bind_right_of_mem_support _ fun v _ => ih v dst hInv hAlive)
      · unfold simAbortRich simAbortDef
        exact fill_step_commute
          ⟨hP, roMode, allowRevealDh, kq, secb, dst, hInv, hAlive,
            fun r st' m' => if isDeadRich st' m' then pure none else simAbortRich P M_send roMode allowRevealDh hybridCheck (k r) st' m',
            fun r dst' => if isDeadRich dst'.stBase dst'.hmeta then pure none else simAbortDef P M_send roMode allowRevealDh hybridCheck (k r) dst',
            fun r dst' hA' hI' => by
              simp only [hA', Bool.false_eq_true, ↓reduceIte]
              have hEqA : (fill secb dst' >>= fun (st', m') =>
                  if isDeadRich st' m' then pure none else simAbortRich P M_send roMode allowRevealDh hybridCheck (k r) st' m') =
                  (fill secb dst' >>= fun (st', m') => simAbortRich P M_send roMode allowRevealDh hybridCheck (k r) st' m') := by
                unfold fill; simp only [bind_assoc, pure_bind]
                exact bind_congr fun pm => bind_congr fun rm => by rw [isDeadRich_assembleState, hA']; rfl
              rw [hEqA]; exact ih r dst' hI' hA',
            fun _ _ _ hD => by simp [hD], fun _ _ hD => by simp [hD]⟩

/-! ## §3. Hop 4 Zero-Bias on Good Runs & Final `F_M` Advantage Bound -/

private theorem active_hop4_noBad_boolBias_eq_zero {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (A : KeyIndAdversary S) :
    𝒟[activePrfRichRun P b roMode allowRevealDh A >>= fun (secb, b', finalSt, finalMeta) =>
      if finalMeta.badPk || finalMeta.badDh2 then $ᵗ Bool
      else if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool].boolBias = 0 := by
  have hOutIndep : ∀ secb : Bool,
      richOutcome P b roMode allowRevealDh hybridCheck A secb =ᵈ
        simAbortDef P (activeMSend S b) roMode allowRevealDh hybridCheck A.run (ActiveDefState.empty S) := fun secb => by
    refine (evalDistEq_richOutcome_eq_simAbortRich hP roMode allowRevealDh hybridCheck A secb).trans ?_
    have hFill0 : fill secb (ActiveDefState.empty S) = pure (ActiveCoreState.empty S secb, Hop4Meta.empty S) := by
      simp [fill, ActiveDefState.empty, fillList, assembleState, ActiveCoreState.empty]
    simpa [hFill0] using evalDistEq_simAbortRich_eq_simAbortDef hP roMode allowRevealDh hybridCheck A.run secb
      (ActiveDefState.empty S) (defInv_empty P (activeMSend S b)) (isDeadRich_empty false)
  have hExpEq :
      (activePrfRichRun P b roMode allowRevealDh A >>= fun (secb, b', finalSt, finalMeta) =>
        if finalMeta.badPk || finalMeta.badDh2 then $ᵗ Bool
        else if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool) =ᵈ
      ($ᵗ Bool : ProbComp Bool) := by
    have hRewrite : (activePrfRichRun P b roMode allowRevealDh A >>= fun (secb, b', finalSt, finalMeta) =>
        if finalMeta.badPk || finalMeta.badDh2 then $ᵗ Bool
        else if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool) =
      ($ᵗ Bool >>= fun secb =>
        richOutcome P b roMode allowRevealDh hybridCheck A secb >>= fun ob =>
          match ob with | none => $ᵗ Bool | some b' => pure (b' == secb)) := by
      unfold activePrfRichRun richOutcome; simp only [bind_assoc, pure_bind]
      exact bind_congr fun secb => bind_congr fun ⟨b', finalSt, finalMeta⟩ => by
        cases finalMeta.badPk <;> cases finalMeta.badDh2 <;> cases activeAllTestedClean hybridCheck finalSt <;> simp
    rw [hRewrite]
    refine (evalDistEq_bind_right_of_mem_support ($ᵗ Bool) fun secb _ => (hOutIndep secb).bind_left _).trans ?_
    refine (evalDistEq_bind_bind_swap ($ᵗ Bool) _ _).trans ?_
    refine (evalDistEq_bind_right_of_mem_support _ fun ob _ => ?_).trans (evalDistEq_bind_const _ _)
    cases ob with
    | none => exact evalDistEq_bind_const ($ᵗ Bool) ($ᵗ Bool)
    | some b' =>
        have hBeq : (do let a ← ($ᵗ Bool : ProbComp Bool); pure (b' == a)) = (fun a => a == b') <$> ($ᵗ Bool : ProbComp Bool) := by
          rw [map_eq_bind_pure_comp]; congr 1; funext a; cases a <;> cases b' <;> rfl
        rw [hBeq]; exact evalDistEq_uniformBool_beq b'
  rw [hExpEq.evalDist_eq, boolBias_uniformBool]

/-- **Hop 4 (`F_M` final bound):**
`𝒟[F_M].boolBias ≤ (M_spk * (M_spk - 1)) / 2^256 + (M_send * (M_send - 1)) / 2^251`
(exact factor `1`, zero `badCt`, zero `InSecKemShCr`). -/
theorem active_hop4_prf_final_bound {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    let M := activeMSpk S b * activeMSend S b
    𝒟[activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 M].boolBias ≤
      ((activeMSpk S b * (activeMSpk S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
      ((activeMSend S b * (activeMSend S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 := by
  dsimp only
  have hRich := evalDist_activePrfHybridM_eq_rich hP roMode allowRevealDh hybridCheck A
  dsimp only at hRich; rw [hRich.evalDist_eq]
  refine (boolBias_le_pr_bad_of_aborted_zero (activePrfRichRun P b roMode allowRevealDh A.1)
    (fun p => p.2.2.2.badPk || p.2.2.2.badDh2)
    (fun (secb, b', finalSt, _) => if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool)
    (active_hop4_noBad_boolBias_eq_zero hP roMode allowRevealDh hybridCheck A.1)).trans ?_
  calc 𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun p => pure (p.2.2.2.badPk || p.2.2.2.badDh2)] {true}
      ≤ 𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (_, _, _, m) => pure m.badPk] {true} +
        𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (_, _, _, m) => pure m.badDh2] {true} :=
        pr_or_le_add _ (fun (p : Bool × Bool × ActiveCoreState S × Hop4Meta S) => p.2.2.2.badPk) (fun p => p.2.2.2.badDh2)
    _ ≤ ((activeMSpk S b * (activeMSpk S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ((activeMSend S b * (activeMSend S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 :=
        add_le_add (pr_rich_badPk_le hP roMode allowRevealDh A) (pr_rich_badDh2_le hP roMode allowRevealDh A)

/-! ## §4. Master 3-Mode Active Security Theorem & Mode Corollaries -/

/-- **Master 3-mode active creation-order HNDL security theorem:**
for every `roMode allowRevealDh hybridCheck : Bool` and every bounded adversary
`A : BoundedAdv (KeyIndAdversary S) b`, the real-HKDF handshake advantage `𝒟[hndlModeExp ...].boolBias`
is bounded verbatim by `pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ` evaluated at the native
`pqAtomicOps` DSL reductions `dslKemCcaAdv` and `dslHkdfPrfAdv` (with `epsKemShCr = 0`). -/
theorem hndlMode_security_active {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[hndlModeExp S P roMode allowRevealDh hybridCheck A.1].boolBias ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
        (KemIndCca P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1))
        (HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1))
        0 := by
  by_cases hM0 : activeMSpk S b * activeMSend S b = 0
  · rw [hndlMode_boolBias_eq_zero_of_M_eq_zero roMode allowRevealDh hybridCheck hM0 A]; exact bot_le
  · have hSpkPos : 0 < activeMSpk S b := Nat.pos_of_ne_zero (fun h => hM0 (by simp [h]))
    have hSendPos : 0 < activeMSend S b := Nat.pos_of_ne_zero (fun h => hM0 (by simp [h]))
    set M_spk := activeMSpk S b; set M_send := activeMSend S b; set M := M_spk * M_send
    set epsKem := KemIndCca P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1)
    set epsPrf := HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1)
    have hHop0 := evalDist_hndlModeExp_eq_activeKemHybrid0 hP roMode allowRevealDh hybridCheck A
    have hHop2 := active_hop2_kemCca_bound hP hδ roMode allowRevealDh hybridCheck A hSpkPos hSendPos
    have hBridge := evalDist_activeKemHybridM_eq_activePrfHybrid0 hP roMode allowRevealDh hybridCheck A
    have hHop3 := active_hop3_hkdfPrf_bound hP roMode allowRevealDh hybridCheck A hSpkPos hSendPos
    have hHop4 := active_hop4_prf_final_bound hP roMode allowRevealDh hybridCheck A
    have hStep1 : 𝒟[hndlModeExp S P roMode allowRevealDh hybridCheck A.1].boolBias ≤
        𝒟[activeKemHybridExp S P b roMode allowRevealDh hybridCheck A.1 M].boolBias +
          2 * ((M : ℝ≥0∞) * epsKem + (M : ℝ≥0∞) * δ) := by
      rw [hHop0.evalDist_eq]; exact (boolBias_le_add_two_mul_boolDist _ _).trans (add_le_add le_rfl (mul_le_mul' le_rfl hHop2))
    have hStep2 : 𝒟[activeKemHybridExp S P b roMode allowRevealDh hybridCheck A.1 M].boolBias ≤
        𝒟[activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 M].boolBias + 2 * ((M : ℝ≥0∞) * epsPrf) := by
      rw [hBridge.evalDist_eq]; exact (boolBias_le_add_two_mul_boolDist _ _).trans (add_le_add le_rfl (mul_le_mul' le_rfl hHop3))
    have hSpkLe : M_spk ≤ activeSpkCount S b.q_on := by unfold M_spk activeMSpk ActiveProgs.activeMOn activeSpkCount; omega
    have hSendLe : M_send ≤ activeSendCount S b.q_on := by unfold M_send activeMSend ActiveProgs.activeMOn activeSendCount; omega
    have hMLeAct : (M : ℝ≥0∞) ≤ (activeSpkCount S b.q_on : ℝ≥0∞) * (activeSendCount S b.q_on : ℝ≥0∞) := by
      simp only [M, Nat.cast_mul]; exact mul_le_mul' (Nat.cast_le.mpr hSpkLe) (Nat.cast_le.mpr hSendLe)
    have hMLeTot : (M : ℝ≥0∞) ≤ (S.N_send_tot : ℝ≥0∞) * (S.N_spk_tot : ℝ≥0∞) := by
      simp only [M, Nat.cast_mul, mul_comm (M_spk : ℝ≥0∞)]
      exact mul_le_mul' (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.cast_le.mpr (Nat.min_le_right _ _))
    have hPkLe : ((M_spk * (M_spk - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 ≤
        ((activeSpkCount S b.q_on * (activeSpkCount S b.q_on - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 := by gcongr
    have hDh2Le : ((M_send * (M_send - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 ≤
        ((activeSendCount S b.q_on * (activeSendCount S b.q_on - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 := by gcongr
    calc 𝒟[hndlModeExp S P roMode allowRevealDh hybridCheck A.1].boolBias
        ≤ 𝒟[activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 M].boolBias +
            2 * ((M : ℝ≥0∞) * epsPrf) + 2 * ((M : ℝ≥0∞) * epsKem + (M : ℝ≥0∞) * δ) :=
          hStep1.trans (add_le_add hStep2 le_rfl)
      _ ≤ (((M_spk * (M_spk - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
            ((M_send * (M_send - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251) +
            2 * ((M : ℝ≥0∞) * epsPrf) + 2 * ((M : ℝ≥0∞) * epsKem + (M : ℝ≥0∞) * δ) :=
          add_le_add (add_le_add hHop4 le_rfl) le_rfl
      _ = 2 * (M : ℝ≥0∞) * epsKem + 2 * (M : ℝ≥0∞) * epsPrf +
            ((M_spk * (M_spk - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
            ((M_send * (M_send - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 + 2 * (M : ℝ≥0∞) * δ := by ring
      _ ≤ 2 * ((activeSpkCount S b.q_on : ℝ≥0∞) * (activeSendCount S b.q_on : ℝ≥0∞)) * epsKem +
            2 * ((activeSpkCount S b.q_on : ℝ≥0∞) * (activeSendCount S b.q_on : ℝ≥0∞)) * epsPrf +
            ((activeSpkCount S b.q_on * (activeSpkCount S b.q_on - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
            ((activeSendCount S b.q_on * (activeSendCount S b.q_on - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
            2 * ((S.N_send_tot : ℝ≥0∞) * (S.N_spk_tot : ℝ≥0∞)) * δ := by gcongr
      _ = pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ epsKem epsPrf 0 := by
          unfold pqxdhHndlKeyIndAdvantageBoundActiveδ pqxdhHndlKeyIndBoundActive kemDecapsFailureTerm
          simp only [mul_zero, add_zero]; ring

/-- Mode 1 corollary (`KeyInd1KeyHndl`: `roMode = false`, `allowRevealDh = true`, `hybridCheck = false`). -/
theorem keyInd1KeyHndl_le_active {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    KeyInd1KeyHndl S P A.1 ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
        (KemIndCca P (dslKemCcaAdv S b false true false A.1))
        (HkdfPrf P (dslHkdfPrfAdv S b false true false A.1))
        0 := by
  unfold KeyInd1KeyHndl; rw [← hndlModeExp_eq_keyInd1KeyHndl]
  exact hndlMode_security_active hP hδ false true false A

/-- Mode 2 corollary (`KeyInd1KeyHybrid`: `roMode = true`, `allowRevealDh = false`, `hybridCheck = true`). -/
theorem keyInd1KeyHybrid_le_active {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    KeyInd1KeyHybrid S P A.1 ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
        (KemIndCca P (dslKemCcaAdv S b true false true A.1))
        (HkdfPrf P (dslHkdfPrfAdv S b true false true A.1))
        0 := by
  unfold KeyInd1KeyHybrid; rw [← hndlModeExp_eq_keyInd1KeyHybrid]
  exact hndlMode_security_active hP hδ true false true A

/-- Mode 3 corollary (`CompCli` HNDL: `roMode = true`, `allowRevealDh = true`, `hybridCheck = false`). -/
theorem compCliHndl_le_active {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyInd1KeyHndlExp S P A.1].boolBias ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
        (KemIndCca P (dslKemCcaAdv S b true true false A.1))
        (HkdfPrf P (dslHkdfPrfAdv S b true true false A.1))
        0 := by
  rw [← hndlModeExp_eq_compCliHndl]; exact hndlMode_security_active hP hδ true true false A

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4
