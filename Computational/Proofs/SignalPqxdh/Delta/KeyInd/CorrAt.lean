/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KeyIndDefs
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# PQXDH δ key indistinguishability: per-index reduction to KEM correctness

Proves `kiCorrAt` (`KICorrAtStmt`, DEV-PQ21), reducing each flat index of the KEM correctness bad
event in `runKeyIndShCrSim` to the single-key experiment `kemCorrExpProb`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security.PqxdhDelta

namespace KICorrAt

private structure CorrStepCtx {S : Setup} {Base ι : Type} {QSpec : OracleSpec.{0, 0} ι}
    (P : Primitives) (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry))
    (implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp))
    (tryPause : Nat → (q : ι) → (QSpec.Range q → OracleComp (unifSpec + QSpec) Bool) →
      ShCrState S Base → Option (PausedShCrKem S Base))
    (idx : Nat) (pk sk : Bytes) : Prop where
  hValidStep : ∀ (q : ι) (hst : ShCrState S Base),
    ValidTargetRecv getBundles (idx / S.N_send_tot) pk sk hst →
    ∀ x ∈ support ((implTrue q).run hst), ValidTargetRecv getBundles (idx / S.N_send_tot) pk sk x.2
  hSendStep : ∀ (q : ι) (hst : ShCrState S Base),
    ∀ x ∈ support ((implTrue q).run hst),
    hst.sendCount ≤ x.2.sendCount ∧
    (∀ i ∈ x.2.initKemRecs, i ∈ hst.initKemRecs ∨
      (i.sendIdx = hst.sendCount ∧ hst.sendCount < x.2.sendCount))
  hPauseNone : ∀ (gq : ι) (cont : QSpec.Range gq → OracleComp (unifSpec + QSpec) Bool)
    (hst : ShCrState S Base),
    hst.sendCount ≤ idx % S.N_send_tot →
    tryPause (idx % S.N_send_tot) gq cont hst = none →
    ∀ x ∈ support ((implTrue gq).run hst), x.2.sendCount ≤ idx % S.N_send_tot
  hPauseSome : ∀ (gq : ι) (cont : QSpec.Range gq → OracleComp (unifSpec + QSpec) Bool)
    (hst : ShCrState S Base) (paused : PausedShCrKem S Base),
    ValidTargetRecv getBundles (idx / S.N_send_tot) pk sk hst →
    tryPause (idx % S.N_send_tot) gq cont hst = some paused →
    ∃ (noneOut : QSpec.Range gq)
      (postKem : Bytes → Bytes → ProbComp (QSpec.Range gq × ShCrState S Base)),
      (∀ ss ct, paused.resume ss ct =
        (postKem ss ct >>= fun y =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (ShCrState S Base) ProbComp) + implTrue) (cont y.1)).run y.2)) ∧
      (∀ obs : QSpec.Range gq × ShCrState S Base → ProbComp Bool,
        𝒟[(implTrue gq).run hst >>= obs] =
        𝒟[sampleCoins32 >>= fun r =>
          match P.kemEncaps paused.bundle.pqspkB r with
          | none => obs (noneOut, { hst with sendCount := idx % S.N_send_tot + 1 })
          | some (ss, ct) => postKem ss ct >>= obs]) ∧
      (∀ ss ct, ∀ y ∈ support (postKem ss ct),
        ValidTargetRecv getBundles (idx / S.N_send_tot) pk sk y.2 ∧
        idx % S.N_send_tot < y.2.sendCount ∧
        (∀ i ∈ y.2.initKemRecs, i ∈ hst.initKemRecs ∨
          (i.sendIdx = idx % S.N_send_tot ∧
           i.pqspkPk = paused.bundle.pqspkB ∧ i.kemCt = ct ∧ i.kemSs = ss)))

private theorem hasBadKemCorrRecordsAt_eq_false_of_forall_ne (S : Setup) (P : Primitives)
    (idx : Nat) (initRecs : List (InitKemRecord S)) (recvRecs : List RecvKemRecord)
    (hne : ∀ i ∈ initRecs, i.sendIdx ≠ idx % S.N_send_tot) :
    hasBadKemCorrRecordsAt S P idx initRecs recvRecs = false := by
  unfold hasBadKemCorrRecordsAt
  rw [List.any_eq_false]
  intro i hi htrue
  simp only [Bool.and_eq_true, beq_iff_eq] at htrue
  exact hne i hi htrue.1

private theorem hasBadKemCorrRecordsAt_imp_corrWin (S : Setup) (P : Primitives) (idx : Nat)
    (pk sk chosenPk ct ss : Bytes)
    (initRecs : List (InitKemRecord S)) (recvRecs : List RecvKemRecord)
    (hRec : ∀ i ∈ initRecs, i.sendIdx = idx % S.N_send_tot →
      i.pqspkPk = chosenPk ∧ i.kemCt = ct ∧ i.kemSs = ss)
    (hRecv : ∀ r ∈ recvRecs, (r.bIdx == idx / S.N_send_tot) = true →
      r.pqspkPk = pk ∧ r.pqspkSk = sk)
    (hBad : hasBadKemCorrRecordsAt S P idx initRecs recvRecs = true) :
    (decide (chosenPk = pk) && decide (P.kemDecaps sk ct ≠ some ss)) = true := by
  unfold hasBadKemCorrRecordsAt at hBad
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hBad
  rcases hBad with ⟨i, hi_mem, hi_idx, r, hr_mem, hr_bidx, hpair⟩
  rcases hRec i hi_mem hi_idx with ⟨hi_pk, hi_ct, hi_ss⟩
  rcases hRecv r hr_mem (beq_iff_eq.mpr hr_bidx) with ⟨hr_pk, hr_sk⟩
  unfold isKemCorrPair at hpair
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
  rcases hpair with ⟨⟨hpk_eq, hct_eq⟩, hdec_ne⟩
  have h1 : chosenPk = pk := by rw [← hi_pk, ← hpk_eq, hr_pk]
  have h2 : P.kemDecaps sk ct ≠ some ss := by
    rw [← hr_sk, ← hi_ct, ← hct_eq, ← hi_ss]
    exact hdec_ne
  simp [h1, h2]

private theorem evalDist_stepUntilShCr_corr_le {S : Setup} {Base ι : Type}
    {QSpec : OracleSpec.{0, 0} ι} {P : Primitives}
    {getBundles : Base → List ((Nat × Nat) × SpkBundleEntry)}
    {implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp)}
    {tryPause : Nat → (q : ι) → (QSpec.Range q → OracleComp (unifSpec + QSpec) Bool) →
      ShCrState S Base → Option (PausedShCrKem S Base)}
    {idx : Nat} {pk sk : Bytes}
    (ctx : CorrStepCtx P getBundles implTrue tryPause idx pk sk)
    (oa : OracleComp (unifSpec + QSpec) Bool) (hst : ShCrState S Base)
    (hV : ValidTargetRecv getBundles (idx / S.N_send_tot) pk sk hst)
    (hLe : hst.sendCount ≤ idx % S.N_send_tot)
    (hInitLt : ∀ i ∈ hst.initKemRecs, i.sendIdx < hst.sendCount) :
    let fullTrue := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (ShCrState S Base) ProbComp) + implTrue
    𝒟[(simulateQ fullTrue oa).run hst >>= fun x =>
      pure (hasBadKemCorrRecordsAt S P idx x.2.initKemRecs x.2.recvKemRecs)] {true} ≤
    𝒟[stepUntilShCr implTrue (tryPause (idx % S.N_send_tot)) oa hst >>= fun res =>
      let chosenPk := match res with
        | Sum.inl _      => pk
        | Sum.inr paused => paused.bundle.pqspkB
      sampleCoins32 >>= fun r =>
      match P.kemEncaps chosenPk r with
      | none => pure false
      | some (ss, ct) =>
        (match res with
         | Sum.inl done   => pure done
         | Sum.inr paused => paused.resume ss ct) >>= fun _ =>
        pure (decide (chosenPk = pk) && decide (P.kemDecaps sk ct ≠ some ss))] {true} := by
  intro fullTrue
  induction oa using OracleComp.inductionOn generalizing hst with
  | pure b' =>
    have hne : ∀ i ∈ hst.initKemRecs, i.sendIdx ≠ idx % S.N_send_tot := fun i hi => by
      have := hInitLt i hi; omega
    simp [StateT.run_pure, hasBadKemCorrRecordsAt_eq_false_of_forall_ne S P idx _ _ hne,
      evalDist_pure]
  | query_bind q oa ih =>
    cases q with
    | inl uq =>
      dsimp only [fullTrue]
      rw [simulateQ_run_query_inl, stepUntilShCr_query_inl, bind_assoc, bind_assoc]
      exact OracleComp.evalDist_bind_apply_mono_of_support _ _ _ MeasurableSet.of_discrete
        (fun u _ => ih u hst hV hLe hInitLt)
    | inr gq =>
      dsimp only [fullTrue]
      rw [simulateQ_run_query_inr, stepUntilShCr_query_inr, bind_assoc]
      cases hPause : tryPause (idx % S.N_send_tot) gq oa hst with
      | none =>
        dsimp only; rw [bind_assoc]
        refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ MeasurableSet.of_discrete
          (fun x hx => ?_)
        rcases ctx.hSendStep gq hst x hx with ⟨hSendLe, hInit⟩
        exact ih x.1 x.2 (ctx.hValidStep gq hst hV x hx) (ctx.hPauseNone gq oa hst hLe hPause x hx)
          (fun i hi => (hInit i hi).elim (fun h => Nat.lt_of_lt_of_le (hInitLt i h) hSendLe)
            fun ⟨heq, hlt⟩ => by omega)
      | some paused =>
        rcases ctx.hPauseSome gq oa hst paused hV hPause with
          ⟨noneOut, postKem, hResume, hDist, hPostSupp⟩
        dsimp only
        rw [pure_bind, hDist (fun x => (simulateQ fullTrue (oa x.1)).run x.2 >>= fun y =>
          pure (hasBadKemCorrRecordsAt S P idx y.2.initKemRecs y.2.recvKemRecs))]
        refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ MeasurableSet.of_discrete
          (fun r _ => ?_)
        cases P.kemEncaps paused.bundle.pqspkB r with
        | none =>
          have hPost := simulateQ_post_sIdx_invariant getBundles implTrue
            (idx / S.N_send_tot) (idx % S.N_send_tot) pk sk ctx.hValidStep ctx.hSendStep
            (fun _ => False) (oa noneOut) { hst with sendCount := idx % S.N_send_tot + 1 }
            hV (Nat.lt_succ_self _) (fun i hi heq => by have := hInitLt i hi; omega)
          have hCongr :
              𝒟[(simulateQ fullTrue (oa noneOut)).run { hst with sendCount := idx % S.N_send_tot + 1 }
                >>= fun x => pure (hasBadKemCorrRecordsAt S P idx x.2.initKemRecs x.2.recvKemRecs)] =
              𝒟[(simulateQ fullTrue (oa noneOut)).run { hst with sendCount := idx % S.N_send_tot + 1 }
                >>= fun _ => (pure false : ProbComp Bool)] :=
            OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => by
              rw [hasBadKemCorrRecordsAt_eq_false_of_forall_ne S P idx _ _
                (fun i hi heq => (hPost x hx).2.2 i hi heq)]
          rw [hCongr, OracleComp.evalDist_bind_const]
        | some kemPair =>
          rcases kemPair with ⟨ss, ct⟩
          dsimp only; rw [hResume ss ct, bind_assoc]
          refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ MeasurableSet.of_discrete
            (fun y hy => ?_)
          rcases hPostSupp ss ct y hy with ⟨hVy, hLty, hInity⟩
          have hRecy : ∀ i ∈ y.2.initKemRecs, i.sendIdx = idx % S.N_send_tot →
              i.pqspkPk = paused.bundle.pqspkB ∧ i.kemCt = ct ∧ i.kemSs = ss :=
            fun i hi his => (hInity i hi).elim (fun h => by have := hInitLt i h; omega)
              fun ⟨_, hpk, hct, hss⟩ => ⟨hpk, hct, hss⟩
          have hPost := simulateQ_post_sIdx_invariant getBundles implTrue
            (idx / S.N_send_tot) (idx % S.N_send_tot) pk sk ctx.hValidStep ctx.hSendStep
            (fun i => i.pqspkPk = paused.bundle.pqspkB ∧ i.kemCt = ct ∧ i.kemSs = ss)
            (oa y.1) y.2 hVy hLty hRecy
          refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ MeasurableSet.of_discrete
            (fun x hx => ?_)
          rcases hPost x hx with ⟨hVx, _, hRecx⟩
          cases hbad : hasBadKemCorrRecordsAt S P idx x.2.initKemRecs x.2.recvKemRecs
          · simp [evalDist_pure]
          · have hwin := hasBadKemCorrRecordsAt_imp_corrWin S P idx pk sk paused.bundle.pqspkB ct ss
              _ _ hRecx hVx.2.2.2.2 hbad
            simp only [hwin, le_rfl]

theorem badKemCorrProbGenericAt_le_kemCorr {S : Setup} {Base ι : Type}
    {QSpec : OracleSpec.{0, 0} ι} (P : Primitives)
    (initBaseComp : ProbComp Base)
    (getBundles : Base → List ((Nat × Nat) × SpkBundleEntry))
    (implFalse implTrue : QueryImpl QSpec (StateT (ShCrState S Base) ProbComp))
    (tryPause : Nat → (q : ι) → (QSpec.Range q → OracleComp (unifSpec + QSpec) Bool) →
      ShCrState S Base → Option (PausedShCrKem S Base))
    (idx : Nat)
    (hInitBundles : ∀ b0 ∈ support initBaseComp, getBundles b0 = [])
    (hClearFalse : ∀ (q : ι) (hst : ShCrState S Base),
      clearShCrTarget hst = hst →
      ∀ x ∈ support ((implFalse q).run hst), clearShCrTarget x.2 = x.2)
    (hAfterGen : ∀ (q : ι) (hst : ShCrState S Base),
      clearShCrTarget hst = hst →
      hasGeneratedTargetBundle S (idx / S.N_send_tot) (getBundles hst.base) →
      (∀ pk sk, (implTrue q).run (setShCrTarget hst (idx / S.N_send_tot) pk sk) =
        Prod.map id (fun s' => setShCrTarget s' (idx / S.N_send_tot) pk sk) <$>
        (implFalse q).run hst) ∧
      (∀ x ∈ support ((implFalse q).run hst),
        hasGeneratedTargetBundle S (idx / S.N_send_tot) (getBundles x.2.base)))
    (hBeforeGen : ∀ (q : ι) (hst : ShCrState S Base),
      clearShCrTarget hst = hst →
      ¬ hasGeneratedTargetBundle S (idx / S.N_send_tot) (getBundles hst.base) →
      (∀ pk sk, (implTrue q).run (setShCrTarget hst (idx / S.N_send_tot) pk sk) =
        Prod.map id (fun s' => setShCrTarget s' (idx / S.N_send_tot) pk sk) <$>
        (implFalse q).run hst) ∨
      ((∀ obs : QSpec.Range q × ShCrState S Base → ProbComp Bool,
        𝒟[sampleKemKeyGen P >>= fun pair =>
          (implTrue q).run (setShCrTarget hst (idx / S.N_send_tot) pair.1 pair.2) >>= fun x =>
          obs (x.1, clearShCrTarget x.2)] =
        𝒟[(implFalse q).run hst >>= obs]) ∧
       (∀ pk sk, ∀ x ∈ support ((implTrue q).run (setShCrTarget hst (idx / S.N_send_tot) pk sk)),
        x.2 = setShCrTarget (clearShCrTarget x.2) (idx / S.N_send_tot) pk sk ∧
        hasGeneratedTargetBundle S (idx / S.N_send_tot) (getBundles (clearShCrTarget x.2).base))))
    (hValidStep : ∀ (pk sk : Bytes) (q : ι) (hst : ShCrState S Base),
      ValidTargetRecv getBundles (idx / S.N_send_tot) pk sk hst →
      ∀ x ∈ support ((implTrue q).run hst), ValidTargetRecv getBundles
      (idx / S.N_send_tot) pk sk x.2)
    (hSendStep : ∀ (q : ι) (hst : ShCrState S Base),
      ∀ x ∈ support ((implTrue q).run hst),
      hst.sendCount ≤ x.2.sendCount ∧
      (∀ i ∈ x.2.initKemRecs, i ∈ hst.initKemRecs ∨
        (i.sendIdx = hst.sendCount ∧ hst.sendCount < x.2.sendCount)))
    (hPauseNone : ∀ (gq : ι) (cont : QSpec.Range gq → OracleComp (unifSpec + QSpec) Bool)
      (hst : ShCrState S Base),
      hst.sendCount ≤ idx % S.N_send_tot →
      tryPause (idx % S.N_send_tot) gq cont hst = none →
      ∀ x ∈ support ((implTrue gq).run hst), x.2.sendCount ≤ idx % S.N_send_tot)
    (hPauseSome : ∀ (pk sk : Bytes) (gq : ι) (cont : QSpec.Range gq →
      OracleComp (unifSpec + QSpec) Bool)
      (hst : ShCrState S Base) (paused : PausedShCrKem S Base),
      ValidTargetRecv getBundles (idx / S.N_send_tot) pk sk hst →
      tryPause (idx % S.N_send_tot) gq cont hst = some paused →
      ∃ (noneOut : QSpec.Range gq)
        (postKem : Bytes → Bytes → ProbComp (QSpec.Range gq × ShCrState S Base)),
        (∀ ss ct, paused.resume ss ct =
          (postKem ss ct >>= fun y =>
            (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (ShCrState S Base) ProbComp) + implTrue) (cont y.1)).run y.2)) ∧
        (∀ obs : QSpec.Range gq × ShCrState S Base → ProbComp Bool,
          𝒟[(implTrue gq).run hst >>= obs] =
          𝒟[sampleCoins32 >>= fun r =>
            match P.kemEncaps paused.bundle.pqspkB r with
            | none => obs (noneOut, { hst with sendCount := idx % S.N_send_tot + 1 })
            | some (ss, ct) => postKem ss ct >>= obs]) ∧
        (∀ ss ct, ∀ y ∈ support (postKem ss ct),
          ValidTargetRecv getBundles (idx / S.N_send_tot) pk sk y.2 ∧
          idx % S.N_send_tot < y.2.sendCount ∧
          (∀ i ∈ y.2.initKemRecs, i ∈ hst.initKemRecs ∨
            (i.sendIdx = idx % S.N_send_tot ∧
             i.pqspkPk = paused.bundle.pqspkB ∧ i.kemCt = ct ∧ i.kemSs = ss))))
    (oa : OracleComp (unifSpec + QSpec) Bool) :
    let fullFalse := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (ShCrState S Base) ProbComp) + implFalse
    𝒟[initBaseComp >>= fun b0 =>
      (simulateQ fullFalse oa).run { base := b0 } >>= fun x =>
      pure (hasBadKemCorrRecordsAt S P idx x.2.initKemRecs x.2.recvKemRecs)] {true} ≤
    𝒟[kemCorrExpProb P (fun pk sk =>
      Prod.fst <$> shcrChoosePkGenericAt P initBaseComp implTrue tryPause
        (idx / S.N_send_tot) (idx % S.N_send_tot) oa pk sk)] {true} := by
  intro fullFalse
  let fullTrue := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (ShCrState S Base) ProbComp) + implTrue
  have hEmbed :
      𝒟[initBaseComp >>= fun b0 =>
        (simulateQ fullFalse oa).run { base := b0 } >>= fun x =>
        pure (hasBadKemCorrRecordsAt S P idx x.2.initKemRecs x.2.recvKemRecs)] =
      𝒟[initBaseComp >>= fun b0 =>
        sampleKemKeyGen P >>= fun pair =>
        (simulateQ fullTrue oa).run (setShCrTarget { base := b0 }
          (idx / S.N_send_tot) pair.1 pair.2) >>= fun x =>
        pure (hasBadKemCorrRecordsAt S P idx x.2.initKemRecs x.2.recvKemRecs)] :=
    OracleComp.evalDist_bind_congr_of_support _ _ _ fun b0 _ =>
      (evalDist_simulateQ_embedTarget_eq P getBundles implFalse implTrue (idx / S.N_send_tot)
        hClearFalse hAfterGen hBeforeGen oa { base := b0 } rfl
        (fun x => pure (hasBadKemCorrRecordsAt S P idx x.2.initKemRecs x.2.recvKemRecs))).symm
  rw [hEmbed, OracleComp.evalDist_bind_bind_swap]
  unfold kemCorrExpProb shcrChoosePkGenericAt
  simp only [map_bind, map_pure, bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ MeasurableSet.of_discrete
    fun ⟨pk, sk⟩ _ =>
    OracleComp.evalDist_bind_apply_mono_of_support _ _ _ MeasurableSet.of_discrete fun b0 hb0 => ?_
  have hV0 : ValidTargetRecv getBundles (idx / S.N_send_tot) pk sk
      (setShCrTarget ({ base := b0 } : ShCrState S Base) (idx / S.N_send_tot) pk sk) :=
    ⟨rfl, rfl, rfl, fun _ hp => by simp [setShCrTarget, hInitBundles b0 hb0] at hp,
      fun _ hr => by simp [setShCrTarget] at hr⟩
  have hStep := evalDist_stepUntilShCr_corr_le
    (⟨hValidStep pk sk, hSendStep, hPauseNone, hPauseSome pk sk⟩ :
      CorrStepCtx P getBundles implTrue tryPause idx pk sk)
    oa (setShCrTarget ({ base := b0 } : ShCrState S Base) (idx / S.N_send_tot) pk sk)
    hV0 (Nat.zero_le _) (fun _ hi => by simp [setShCrTarget] at hi)
  refine le_trans hStep ?_
  refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ MeasurableSet.of_discrete
    fun res _ =>
    OracleComp.evalDist_bind_apply_mono_of_support _ _ _ MeasurableSet.of_discrete fun r _ => ?_
  cases res with
  | inl _ =>
    cases P.kemEncaps pk r with
    | none => exact le_rfl
    | some p => rcases p with ⟨_, _⟩; simp only [pure_bind, le_rfl]
  | inr paused =>
    cases P.kemEncaps paused.bundle.pqspkB r with
    | none => exact le_rfl
    | some p => rcases p with ⟨_, _⟩; dsimp only; rw [OracleComp.evalDist_bind_const]

end KICorrAt

end Proofs.SignalPqxdh.Security.PqxdhDelta
