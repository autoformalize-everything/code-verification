/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.HndlInSec
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle  -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveCollisions
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhEval
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhHop
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLeg4Alt
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrEval
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigEval
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigHop
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyGapDh
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyStop
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhEq
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrEq
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigEq
import Computational.Proofs.SignalPqxdh.Delta.KeyInd.Coupling
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingD
import Computational.Proofs.SignalPqxdh.Security.RoKemHop1Key
import Computational.Proofs.SignalPqxdh.Security.SigHop1Key
import Computational.Proofs.SignalPqxdh.Security.SigHop1KeyA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.Measure

/-!
# Classical DH Security Half for the Hybrid `min` Companion (`KeyInd1KeyHybridRo`)

Proves `keyInd1KeyHybridRo_le_classical`: `KeyInd1KeyHybridRo S P A.1` satisfies the same
activity-bounded classical inequality as `KeyInd1KeyRoAdvantage`, evaluated at the kind-split
compiled reductions `(pqxdhKeyInd1KeyKindCostedSims S).eval.{sig, shcr, gdh}`.
-/

public section

set_option autoImplicit false

open scoped MeasureTheory ENNReal BigOperators
open OracleComp OracleSpec
open Proofs.SignalPqxdh.Security (KeyIndAdvCutoffState KeyIndLazyState LazyTagCacheAgree
  badKemShCrProbKeyInd1Key badKeyIndFgAny4
  badKeyIndFgAny_runKeyIndAdvG3Sim1Key_eq_runKeyIndFgSim1Key
  evalDist_simulateQ_pqxdhKeyIndAdvTagImpl1Key_true_true_eq_false_false
  evalDist_simulateQ_testImpl1Key_badKeyIndFgAny_eq_tagImpl1Key_false_false
  evalDist_simulateQ_testImpl1Key_eq_tagImpl1Key_true_true hasBadKemShCrRecords isKeyIndG3Abort
  lazyStop lazyStop_mono_pqxdhKeyIndAdvTagImpl1Key_false_false lazyTagCacheAgree_empty
  map_base_fullKeyInd1KeyShCrImpl_false map_proj_simulateQ pqxdhKeyInd1KeyShCrImpl
  pqxdhKeyIndAdvG3Impl1Key pqxdhKeyIndAdvTagImpl1Key pqxdhKeyIndAdvTestImpl1Key
  pqxdhKeyIndShCrImpl1Key randLens relCoupled_pqxdhKeyIndAdvTagImpl1Key_false_false_step
  relEagerTag_empty resolveLazyBase resolveLazyShCr roLens
  runKeyInd1KeyShCrSim runKeyIndAdvG3Sim1Key runKeyIndAdvG3Sim1Key_shCr runKeyIndShCrSim1Key
  simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv simulateQ_relCoupled_or_stop
  two_mul_toReal_uniformBool_bind_eq_add_fg validTagState_of_mem_support_simulateQ1Key
  withSecbAdv withShCrRoCache)
open Proofs.SignalPqxdh.Security.FgGapDh1Key (runKeyIndFgSim1Key)
open Proofs.SignalPqxdh.Security.PqxdhDelta
  (evalDist_simulateQ_testImpl1Key_hasBadKemCorrRecords_eq_tagImpl1Key_false_false
   hasBadKemCorrRecords hasBadKemCorrRecords_runKeyIndAdvG3Sim1Key_eq_runKeyIndShCrSim1Key
   ki1KeyStop)
open SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignReal
  GapDhWithSign_ne_top GapSigEufCma GapSigEufCmaReal GapSigEufCma_ne_top KemDeltaCorrect
  KemShCr KemShCrReal KemShCr_ne_top KeyIndAdversary KeyIndState Primitives
  QueryBudget Setup activeDhCount activeIdCount activeOpkCount activeSendCount activeSendOpkCount
  activeSpkCount isKeyIndInitStillFresh isKeyIndRespStillFresh keyIndSpec pqxdhKeyIndBoundActiveReal
  pqxdhKeyIndImpl1KeyRo)
open SignalPqxdh.Security (abs_sub_boolBias_abort_or_le allHonestEcPksKeyInd allInitDh2sKeyInd
  badSigNoCollProbKeyInd1Key ecCollProbKeyInd1Key hasBadSigKeyInd hasDuplicateBytes
  hasDuplicateBytes_append_of_left hasEcPkCollisionKeyInd hasKemPkCollisionKeyInd
  kemCollProbKeyInd1Key kemDecapsFailureTermActiveReal keyInd1KeyAllTestedClean noPrinPkColl
  ofReal_pqxdhKeyIndAdvantageBoundActiveδReal pqxdhKeyIndAdvantageBoundActiveδ
  pqxdhKeyIndAdvantageBoundActiveδReal pqxdhKeyIndAdvantageBoundActiveδ_mono_δ runKeyInd1KeySim)
open SignalPqxdh.Security.Abstract (KeyInd1KeyHybridRo pqxdhKeyInd1KeyHybridExpForHandshake)
open SignalPqxdh.Security.RoKem (KeyIndShCrState)

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.HybridClassical

open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveCollisions
  (ecCollProbKeyInd1Key_active_le kemCollProbKeyInd1Key_active_le)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhHop
  (prob_badKeyIndFgDh1OrdAt_1Key_le_gapDhWithSign_active
   prob_badKeyIndFgDh3OrdAt_1Key_le_gapDhWithSign_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLeg4Alt
  (prob_badKeyIndFgDh4OrdAt_1Key_le_gapDhWithSign_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs
  (prob_badKeyIndFgDh2OrdAt_1Key_le_gapDhWithSign_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion
  (prob_badKeyIndFgAny4_1Key_le_gapDhWithSign_active_of_four_legs)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths
  (keyIndActiveLengths_of_runKeyIndFgSim1Key)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (fgActiveTotalIndexCount)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrEval
  (kemShCrReal_shcrKeyInd1KeyActiveAtomicProg_eq)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop
  (badKemShCrProbKeyInd1Key_le_kemShCr_active prob_hasBadKemCorrRecords_1Key_le_active)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigEval
  (gapSigEufCmaReal_sigKeyInd1KeyActiveAtomicProg_eq)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveSigHop
  (badSigNoCollProbKeyInd1Key_le_gapSigEufCma_active)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhEq
  (gapDhWithSignReal_keyInd1KeyKind_eq)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindShcrEq
  (kemShCrReal_keyInd1KeyKind_eq)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigEq
  (gapSigEufCmaReal_keyInd1KeyKind_eq)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhEval
  (gapDhWithSignReal_fgKeyInd1KeyGapDhActiveAtomicProg_eq)

/-! ## §1. Hybrid G0 → G3 Experiments & Abort Hops -/

private abbrev liftU (σ : Type) : QueryImpl unifSpec (StateT σ ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp)

private abbrev cutU (S : Setup) := liftU (KeyIndAdvCutoffState S)
private abbrev lazyU (S : Setup) := liftU (KeyIndLazyState S)

private abbrev initCut (S : Setup) (sb : Bool) : KeyIndAdvCutoffState S :=
  { shCr := { base := SignalPqxdh.KeyIndState.empty S sb }, advRoLog := [] }

private def allTestedFresh {S : Setup} (P : Primitives) (useRo : Bool) (st : KeyIndState S) : Bool :=
  st.sessions.all (fun s =>
    !s.tested || isKeyIndInitStillFresh P useRo st.principals st.spkBundles st.respSessions s) &&
  st.respSessions.all (fun r =>
    !r.tested || isKeyIndRespStillFresh P useRo st.principals st.spkBundles st.sessions r)

private def hybridClean {S : Setup} (P : Primitives) (st : KeyIndState S) : Bool :=
  keyInd1KeyAllTestedClean P st && allTestedFresh P false st

private def abortExp {α : Type} (sim : ProbComp (Bool × Bool × α)) (ab : α → Bool) :
    ProbComp Bool :=
  sim >>= fun (secb, b', st) => if ab st then $ᵗ Bool else pure (b' == secb)

private noncomputable def abortAdv {α : Type} (sim : ProbComp (Bool × Bool × α)) (ab : α → Bool) :
    ℝ :=
  (𝒟[abortExp sim ab].boolBias).toReal

private def finalizeKeyIndHybridG3 (S : Setup) (P : Primitives)
    (secb b' : Bool) (hst : KeyIndShCrState S) : ProbComp Bool :=
  if isKeyIndG3Abort P hst || !allTestedFresh P false hst.base then $ᵗ Bool else pure (b' == secb)

private def hybridExp3 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  runKeyInd1KeyShCrSim S P A >>= fun (secb, b', hst) => finalizeKeyIndHybridG3 S P secb b' hst

private noncomputable def hybridAdv3 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[hybridExp3 S P A].boolBias).toReal

private theorem hybridExp0_eq (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    abortExp (runKeyInd1KeySim S P A) (fun st => !hybridClean P st) =
      pqxdhKeyInd1KeyHybridExpForHandshake S P (pqxdhKeyIndImpl1KeyRo S P) A := by
  simp [abortExp, pqxdhKeyInd1KeyHybridExpForHandshake, runKeyInd1KeySim, hybridClean,
    keyInd1KeyAllTestedClean, allTestedFresh, bind_assoc]

private theorem hybrid_hop_G0_G3_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    let n_id := activeIdCount S b.q_on
    let n_spk := activeSpkCount S b.q_on
    let n_send := activeSendCount S b.q_on
    let n_dh := activeDhCount S b.q_on
    |abortAdv (runKeyInd1KeySim S P A.1) (fun st => !hybridClean P st) - hybridAdv3 S P A.1| ≤
      (n_id : ℝ) * GapSigEufCmaReal P P.isValidDhTriple
        ((pqxdhKeyInd1KeyKindCostedSims S).eval.sig b A) +
      ((n_dh * (n_dh - 1) + n_send * (n_send - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 +
      (n_spk : ℝ) * (n_send : ℝ) * KemShCrReal P
        ((pqxdhKeyInd1KeyKindCostedSims S).eval.shcr b A) +
      ((n_spk * (n_spk - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 256 := by
  dsimp only
  let sim := runKeyInd1KeySim S P A.1
  let simS := runKeyInd1KeyShCrSim S P A.1
  let ab0 := fun st : KeyIndState S => !hybridClean P st
  let ab1 := fun st : KeyIndState S => ab0 st || hasEcPkCollisionKeyInd P st
  let ab2 := fun st : KeyIndState S => ab1 st || hasBadSigKeyInd st
  let ab3 := fun st : KeyIndState S => ab2 st || hasKemPkCollisionKeyInd st
  have hStep : ∀ {α : Type} (s : ProbComp (Bool × Bool × α)) (p q : α → Bool),
      |abortAdv s p - abortAdv s (fun x => p x || q x)| ≤
        (𝒟[s >>= fun (_, _, st) => pure (q st)] {true}).toReal := fun s p q =>
    abs_sub_boolBias_abort_or_le s (fun (_, _, st) => p st) (fun (_, _, st) => q st)
      (fun (secb, b', _) => pure (b' == secb))
  have h01 : |abortAdv sim ab0 - abortAdv sim ab1| ≤ ecCollProbKeyInd1Key S P A.1 :=
    hStep sim ab0 (hasEcPkCollisionKeyInd P)
  have h12 : |abortAdv sim ab1 - abortAdv sim ab2| ≤ badSigNoCollProbKeyInd1Key S P A.1 := by
    have h2eq : abortExp sim ab2 =
        abortExp sim (fun st => ab1 st || (hasBadSigKeyInd st && noPrinPkColl P st.principals)) := by
      refine congrArg (sim >>= ·) (funext fun ⟨_, _, st⟩ => ?_)
      have hOr : ab2 st = (ab1 st || (hasBadSigKeyInd st && noPrinPkColl P st.principals)) := by
        dsimp only [ab2, ab1]
        cases hnp : noPrinPkColl P st.principals
        · have hdup : hasDuplicateBytes (st.principals.map (fun (_, e) => P.pow8 e.ikAPk)) = true := by
            unfold noPrinPkColl at hnp; simpa using hnp
          have hec : hasEcPkCollisionKeyInd P st = true := by
            unfold hasEcPkCollisionKeyInd allHonestEcPksKeyInd
            simp only [SignalPqxdh.Security.HasKeyIndState.toKeyIndState, List.append_assoc,
              hasDuplicateBytes_append_of_left _ _ hdup, Bool.true_or]
          simp [hec]
        · simp
      dsimp only; rw [hOr]
    unfold abortAdv badSigNoCollProbKeyInd1Key; rw [h2eq]
    exact hStep sim ab1 (fun st => hasBadSigKeyInd st && noPrinPkColl P st.principals)
  have h2_21 : |abortAdv sim ab2 - abortAdv sim ab3| ≤ kemCollProbKeyInd1Key S P A.1 :=
    hStep sim ab2 hasKemPkCollisionKeyInd
  have h21_3 : |abortAdv sim ab3 - hybridAdv3 S P A.1| ≤ badKemShCrProbKeyInd1Key S P A.1 := by
    have hLift : abortExp simS (fun hst => ab3 hst.base) = abortExp sim ab3 := by
      unfold abortExp; dsimp only [simS, sim]; unfold runKeyInd1KeyShCrSim runKeyInd1KeySim
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun secb => ?_
      have hsim := map_proj_simulateQ
        (SignalPqxdh.Security.RoKem.ShCrState.base (S := S) (Base := KeyIndState S))
        (liftU (KeyIndShCrState S) + pqxdhKeyInd1KeyShCrImpl false S P)
        (liftU (KeyIndState S) + pqxdhKeyIndImpl1KeyRo S P)
        (map_base_fullKeyInd1KeyShCrImpl_false S P)
        A.1.run { base := SignalPqxdh.KeyIndState.empty S secb }
      rw [← hsim, bind_map_left]; rfl
    have hExp3 : hybridExp3 S P A.1 =
        abortExp simS (fun hst => ab3 hst.base || hasBadKemShCrRecords S P hst.initKemRecs hst.recvKemRecs) := by
      have hCond : ∀ a b c d e f : Bool,
          ((!a || c || d || e || f) || !b) = ((((!(a && b) || c) || d) || e) || f) := by decide
      unfold hybridExp3 finalizeKeyIndHybridG3 isKeyIndG3Abort abortExp
      refine congrArg (simS >>= ·) (funext fun ⟨_, _, hst⟩ => ?_)
      dsimp only [ab3, ab2, ab1, ab0, hybridClean, keyInd1KeyAllTestedClean]; rw [hCond]; rfl
    unfold abortAdv hybridAdv3 badKemShCrProbKeyInd1Key; rw [← hLift, hExp3]
    exact hStep simS (fun hst => ab3 hst.base)
      (fun hst => hasBadKemShCrRecords S P hst.initKemRecs hst.recvKemRecs)
  have hEc := ecCollProbKeyInd1Key_active_le S P hP b A
  have hSig := badSigNoCollProbKeyInd1Key_le_gapSigEufCma_active S P hP b A
  have hKem := kemCollProbKeyInd1Key_active_le S P hP b A
  have hShcr := badKemShCrProbKeyInd1Key_le_kemShCr_active S P hP b A
  dsimp only at hEc hSig hKem hShcr
  rw [gapSigEufCmaReal_keyInd1KeyKind_eq P S b A, gapSigEufCmaReal_sigKeyInd1KeyActiveAtomicProg_eq,
    kemShCrReal_keyInd1KeyKind_eq P S b A, kemShCrReal_shcrKeyInd1KeyActiveAtomicProg_eq]
  rw [show ((activeSpkCount S b.q_on * activeSendCount S b.q_on : ℕ) : ℝ) =
      (activeSpkCount S b.q_on : ℝ) * (activeSendCount S b.q_on : ℝ) by push_cast; rfl] at hShcr
  have := abs_sub_le (abortAdv sim ab0) (abortAdv sim ab1) (abortAdv sim ab2)
  have := abs_sub_le (abortAdv sim ab0) (abortAdv sim ab2) (abortAdv sim ab3)
  have := abs_sub_le (abortAdv sim ab0) (abortAdv sim ab3) (hybridAdv3 S P A.1)
  set_option exponentiation.threshold 512 in linarith

/-! ## §2. Hybrid G3 → G3.5 Coupling & Active Gap-DH Bound -/

private theorem allTestedFresh_resolveLazyBase {S : Setup} (P : Primitives) (useRo : Bool)
    (randCache : List (Bytes × SignalPqxdh.DRKey)) (st : KeyIndState S) :
    allTestedFresh P useRo (resolveLazyBase randCache st) = allTestedFresh P useRo st := by
  unfold allTestedFresh resolveLazyBase
  simp only [List.all_map, Function.comp_def]
  congr 1 <;>
    (congr 1; funext _; simp only [isKeyIndInitStillFresh, isKeyIndRespStillFresh, List.all_map, List.any_map]; rfl)

private theorem finalizeKeyIndHybridG3_resolveLazyShCr (S : Setup) (P : Primitives)
    (secb b' : Bool) (randCache : List (Bytes × SignalPqxdh.DRKey)) (hst : KeyIndShCrState S) :
    finalizeKeyIndHybridG3 S P secb b' (resolveLazyShCr randCache hst) =
      finalizeKeyIndHybridG3 S P secb b' hst := by
  have hEc : hasEcPkCollisionKeyInd P (resolveLazyBase randCache hst.base) =
      hasEcPkCollisionKeyInd P hst.base := by
    unfold hasEcPkCollisionKeyInd allHonestEcPksKeyInd allInitDh2sKeyInd resolveLazyBase
    simp only [SignalPqxdh.Security.HasKeyIndState.toKeyIndState, List.map_map]; rfl
  have hSig : hasBadSigKeyInd (resolveLazyBase randCache hst.base) =
      hasBadSigKeyInd hst.base := by
    unfold hasBadSigKeyInd resolveLazyBase
    simp only [SignalPqxdh.Security.HasKeyIndState.toKeyIndState, List.any_map]; rfl
  have hG3 : isKeyIndG3Abort P (resolveLazyShCr randCache hst) = isKeyIndG3Abort P hst := by
    have hCl := allTestedFresh_resolveLazyBase P true randCache hst.base
    unfold allTestedFresh at hCl
    unfold isKeyIndG3Abort resolveLazyShCr; dsimp only
    simp only [hEc, hSig, hCl]; rfl
  unfold finalizeKeyIndHybridG3
  rw [hG3, show (resolveLazyShCr randCache hst).base = resolveLazyBase randCache hst.base from rfl,
    allTestedFresh_resolveLazyBase]

private theorem finalizeKeyIndHybridG3_eq_of_lazyTagCacheAgree {S : Setup} (P : Primitives)
    (b : Bool) (lst5 lst6 : KeyIndLazyState S) (hAg : LazyTagCacheAgree lst5 lst6) :
    finalizeKeyIndHybridG3 S P true b lst5.adv.shCr =
      finalizeKeyIndHybridG3 S P true b lst6.adv.shCr := by
  have hView : withShCrRoCache [] lst5.adv.shCr = withShCrRoCache [] lst6.adv.shCr :=
    congrArg KeyIndAdvCutoffState.shCr hAg.1
  change finalizeKeyIndHybridG3 S P true b (withShCrRoCache [] lst5.adv.shCr) =
    finalizeKeyIndHybridG3 S P true b (withShCrRoCache [] lst6.adv.shCr)
  rw [hView]

private theorem evalDist_simulateQ_testImpl1Key_hybridG3_eq_tagImpl1Key_false_false
    {S : Setup} (testReal : Bool) (P : Primitives) (secb : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    𝒟[(simulateQ (cutU S + pqxdhKeyIndAdvTestImpl1Key testReal S P) oa).run (initCut S true) >>=
        fun p => finalizeKeyIndHybridG3 S P secb p.1 p.2.shCr] =
      𝒟[(simulateQ (lazyU S + pqxdhKeyIndAdvTagImpl1Key false false testReal S P) oa).run
          (KeyIndLazyState.empty S) >>=
        fun p => finalizeKeyIndHybridG3 S P secb p.1 p.2.adv.shCr] := by
  rw [evalDist_simulateQ_testImpl1Key_eq_tagImpl1Key_true_true testReal P
    (fun p => finalizeKeyIndHybridG3 S P secb p.1 p.2.shCr)
    (fun p => finalizeKeyIndHybridG3 S P secb p.1 p.2.adv.shCr)
    (fun _ _ _ ⟨hEq, _⟩ => by
      subst hEq; exact congrArg evalDist (finalizeKeyIndHybridG3_resolveLazyShCr S P secb _ _ _))
    oa (initCut S true) (KeyIndLazyState.empty S) (relEagerTag_empty S)]
  exact evalDist_simulateQ_pqxdhKeyIndAdvTagImpl1Key_true_true_eq_false_false testReal P oa
    (Proofs.SignalPqxdh.Security.CacheLens.IsInvariant.of_cache_indep (randLens S) _ (fun _ _ _ => rfl))
    (Proofs.SignalPqxdh.Security.CacheLens.IsInvariant.of_cache_indep (roLens S) _ (fun _ _ _ => rfl))
    (KeyIndLazyState.empty S)

private def hybridBranch (secb : Bool) (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ProbComp Bool :=
  (simulateQ (cutU S + pqxdhKeyIndAdvG3Impl1Key S P) A.run).run (initCut S secb) >>=
    fun p => finalizeKeyIndHybridG3 S P true p.1 p.2.shCr

private theorem hybridAdv3_eq_abs_sub_branch (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) :
    hybridAdv3 S P A =
      |(𝒟[hybridBranch true S P A] {true}).toReal -
       (𝒟[hybridBranch false S P A] {true}).toReal| := by
  have hRun : runKeyInd1KeyShCrSim S P A = runKeyIndShCrSim1Key S P A := by
    unfold runKeyInd1KeyShCrSim runKeyIndShCrSim1Key
    rw [show pqxdhKeyInd1KeyShCrImpl false S P = pqxdhKeyIndShCrImpl1Key false S P from
      funext fun q => by cases q <;> rfl]
  have hExp : hybridExp3 S P A =
      ($ᵗ Bool >>= fun secb =>
        (simulateQ (cutU S + pqxdhKeyIndAdvG3Impl1Key S P) A.run).run (initCut S secb) >>=
          fun p => finalizeKeyIndHybridG3 S P secb p.1 p.2.shCr) := by
    unfold hybridExp3
    rw [hRun, ← runKeyIndAdvG3Sim1Key_shCr S P A, bind_map_left]
    unfold runKeyIndAdvG3Sim1Key; simp only [bind_assoc, pure_bind, Prod.map, id_eq]
  have hDist :
      𝒟[hybridExp3 S P A] =
      𝒟[do
        let secb ← ($ᵗ Bool : ProbComp Bool)
        let z ← if secb then hybridBranch true S P A else hybridBranch false S P A
        return (secb == z)] := by
    rw [hExp]
    have hArm : ∀ sb : Bool,
        𝒟[(simulateQ (cutU S + pqxdhKeyIndAdvG3Impl1Key S P) A.run).run (initCut S sb) >>=
            fun p => finalizeKeyIndHybridG3 S P sb p.1 p.2.shCr] =
        𝒟[hybridBranch sb S P A >>= fun z => pure (sb == z)] := fun sb => by
      unfold hybridBranch; simp only [bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨b', _⟩ _ => ?_
      unfold finalizeKeyIndHybridG3; split_ifs
      · have hSwap : (($ᵗ Bool : ProbComp Bool) >>= fun z => pure (z == sb)) =
            (($ᵗ Bool : ProbComp Bool) >>= fun z => pure (sb == z)) := by
          congr 1; funext z; cases z <;> cases sb <;> rfl
        exact ((congrArg evalDist hSwap).symm.trans
          (Computational.Proofs.GameHop.Rnd.evalDistEq_uniformBool_beq sb).evalDist_eq).symm
      · cases sb <;> cases b' <;> simp
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun secb _ => ?_
    cases secb <;> (simp only [Bool.false_eq_true, ↓reduceIte]; exact hArm _)
  unfold hybridAdv3
  rw [hDist, evalDist_boolBias_bind_uniformBool, MeasureTheory.Measure.toReal_boolDist]

private theorem hybridCoupling (S : Setup) (P : Primitives) (maxLen : ℕ)
    (A : KeyIndAdversary S)
    (hStop :
      ∀ (testReal : Bool),
        ∀ p ∈ support ((simulateQ (lazyU S + pqxdhKeyIndAdvTagImpl1Key false false testReal S P) A.run).run
          (KeyIndLazyState.empty S)),
          lazyStop p.2.adv = true →
          badKeyIndFgAny4 P maxLen p.2.adv.shCr.base p.2.adv.advRoLog = true ∨
          isKeyIndG3Abort P p.2.adv.shCr = true ∨
          hasBadKemCorrRecords S P p.2.adv.shCr.initKemRecs p.2.adv.shCr.recvKemRecs = true) :
    hybridAdv3 S P A ≤
      2 * (𝒟[runKeyIndFgSim1Key S P A >>= fun x =>
        pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)] {true}).toReal +
      (𝒟[runKeyIndShCrSim1Key S P A >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal := by
  let impl := cutU S + pqxdhKeyIndAdvG3Impl1Key S P
  let implTest := fun sb => cutU S + pqxdhKeyIndAdvTestImpl1Key sb S P
  let runTag := fun sb =>
    (simulateQ (lazyU S + pqxdhKeyIndAdvTagImpl1Key false false sb S P) A.run).run (KeyIndLazyState.empty S)
  let fgP : KeyIndAdvCutoffState S → Bool := fun st => badKeyIndFgAny4 P maxLen st.shCr.base st.advRoLog
  let crP : KeyIndAdvCutoffState S → Bool := fun st => hasBadKemCorrRecords S P st.shCr.initKemRecs st.shCr.recvKemRecs
  have hRel := (simulateQ_relCoupled_or_stop
      (pqxdhKeyIndAdvTagImpl1Key false false false S P)
      (pqxdhKeyIndAdvTagImpl1Key false false true S P)
      LazyTagCacheAgree (fun s => lazyStop s.adv) (fun s => lazyStop s.adv)
      (fun q s5 hStop5 _ hy => lazyStop_mono_pqxdhKeyIndAdvTagImpl1Key_false_false false P q s5 hStop5 hy)
      (fun q s6 hStop6 _ hy => lazyStop_mono_pqxdhKeyIndAdvTagImpl1Key_false_false true P q s6 hStop6 hy)
      (relCoupled_pqxdhKeyIndAdvTagImpl1Key_false_false_step P)
      A.run (KeyIndLazyState.empty S) (KeyIndLazyState.empty S)
      (lazyTagCacheAgree_empty S)).and_support
  have hStop1 : ∀ (sb : Bool) (p : Bool × KeyIndLazyState S),
      p ∈ support (runTag sb) → lazyStop p.2.adv = true →
      (fgP p.2.adv || crP p.2.adv) = true ∨
        𝒟[finalizeKeyIndHybridG3 S P true p.1 p.2.adv.shCr] {true} = (1 / 2 : ℝ≥0∞) := by
    intro sb p hp hs
    rcases hStop sb p hp hs with hb | ha | hc
    · exact Or.inl (by simp [fgP, hb])
    · exact Or.inr (by simp [finalizeKeyIndHybridG3, ha])
    · exact Or.inl (by simp [crP, hc])
  have hSym := hRel.evalDist_bind_le_sym_half
    (fun p => fgP p.2.adv || crP p.2.adv) (fun p => fgP p.2.adv || crP p.2.adv)
    (fun p => finalizeKeyIndHybridG3 S P true p.1 p.2.adv.shCr)
    (fun p => finalizeKeyIndHybridG3 S P true p.1 p.2.adv.shCr)
    (by
      rintro p5 p6 ⟨⟨hEq, hAg⟩ | ⟨hs5, hs6⟩, hp5, hp6⟩
      · left; rw [hEq, finalizeKeyIndHybridG3_eq_of_lazyTagCacheAgree P p6.1 p5.2 p6.2 hAg]
      · exact Or.inr ⟨hStop1 false p5 hp5 hs5, hStop1 true p6 hp6 hs6⟩)
  have hOr : ∀ sb, 𝒟[runTag sb >>= fun p => pure (fgP p.2.adv || crP p.2.adv)] {true} ≤
      𝒟[runTag sb >>= fun p => pure (fgP p.2.adv)] {true} +
      𝒟[runTag sb >>= fun p => pure (crP p.2.adv)] {true} := fun sb =>
    Proofs.SignalPqxdh.Security.PqxdhDelta.KICoupling.evalDist_bind_pure_or_le (runTag sb)
      (fun p => fgP p.2.adv) (fun p => crP p.2.adv)
  have hCombine : ∀ {a b : ℝ≥0∞},
      a ≤ b + (1 / 2 : ℝ≥0∞) * 𝒟[runTag false >>= fun p => pure (fgP p.2.adv || crP p.2.adv)] {true} +
          (1 / 2 : ℝ≥0∞) * 𝒟[runTag true >>= fun p => pure (fgP p.2.adv || crP p.2.adv)] {true} →
      a ≤ b + (1 / 2 : ℝ≥0∞) *
        ((𝒟[runTag false >>= fun p => pure (fgP p.2.adv)] {true} +
          𝒟[runTag true >>= fun p => pure (fgP p.2.adv)] {true}) +
         (𝒟[runTag false >>= fun p => pure (crP p.2.adv)] {true} +
          𝒟[runTag true >>= fun p => pure (crP p.2.adv)] {true})) := fun h =>
    h.trans <| (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (hOr false) zero_le) _)
      (mul_le_mul_of_nonneg_left (hOr true) zero_le)).trans_eq (by ring)
  have hSym1 := hCombine hSym.1; have hSym2 := hCombine hSym.2
  dsimp only [runTag, fgP, crP] at hSym1 hSym2
  rw [← evalDist_simulateQ_testImpl1Key_hybridG3_eq_tagImpl1Key_false_false false P true A.run,
      ← evalDist_simulateQ_testImpl1Key_hybridG3_eq_tagImpl1Key_false_false true P true A.run,
      ← evalDist_simulateQ_testImpl1Key_badKeyIndFgAny_eq_tagImpl1Key_false_false false P maxLen A.run,
      ← evalDist_simulateQ_testImpl1Key_badKeyIndFgAny_eq_tagImpl1Key_false_false true P maxLen A.run,
      ← evalDist_simulateQ_testImpl1Key_hasBadKemCorrRecords_eq_tagImpl1Key_false_false false P A.run,
      ← evalDist_simulateQ_testImpl1Key_hasBadKemCorrRecords_eq_tagImpl1Key_false_false true P A.run]
    at hSym1 hSym2
  have hSecb : ∀ (sb : Bool) {β : Type} (f : Bool × KeyIndAdvCutoffState S → ProbComp β),
      (∀ p, f (p.1, withSecbAdv sb p.2) = f p) →
      ((simulateQ (implTest sb) A.run).run (initCut S true) >>= f) =
        ((simulateQ impl A.run).run (initCut S sb) >>= f) := by
    intro sb β f hf
    have hInit : initCut S sb = withSecbAdv sb (initCut S true) := by cases sb <;> rfl
    conv_rhs => rw [hInit]
    rw [simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv sb P A.run (initCut S true), bind_map_left]
    exact congrArg (_ >>= ·) (funext fun p => (hf p).symm)
  have hBr : ∀ sb, ((simulateQ (implTest sb) A.run).run (initCut S true) >>=
      fun p => finalizeKeyIndHybridG3 S P true p.1 p.2.shCr) = hybridBranch sb S P A := fun sb =>
    hSecb sb _ (fun _ => rfl)
  have hBad : ∀ sb, ((simulateQ (implTest sb) A.run).run (initCut S true) >>= fun p => pure (fgP p.2)) =
      ((simulateQ impl A.run).run (initCut S sb) >>= fun p => pure (fgP p.2)) := fun sb =>
    hSecb sb _ (fun _ => rfl)
  have hCorr : ∀ sb, ((simulateQ (implTest sb) A.run).run (initCut S true) >>= fun p => pure (crP p.2)) =
      ((simulateQ impl A.run).run (initCut S sb) >>= fun p => pure (crP p.2)) := fun sb =>
    hSecb sb _ (fun _ => rfl)
  change _ ≤ _ at hSym1 hSym2
  rw [hBr false, hBr true, hBad false, hBad true, hCorr false, hCorr true] at hSym1 hSym2
  have hBadSum :
      2 * (𝒟[runKeyIndFgSim1Key S P A >>= fun x =>
        pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)] {true}).toReal =
      (𝒟[(simulateQ impl A.run).run (initCut S false) >>= fun p => pure (fgP p.2)] {true}).toReal +
      (𝒟[(simulateQ impl A.run).run (initCut S true) >>= fun p => pure (fgP p.2)] {true}).toReal := by
    rw [← badKeyIndFgAny_runKeyIndAdvG3Sim1Key_eq_runKeyIndFgSim1Key]
    unfold runKeyIndAdvG3Sim1Key; simp only [bind_assoc, pure_bind]
    exact two_mul_toReal_uniformBool_bind_eq_add_fg (fun sb =>
      (simulateQ impl A.run).run (initCut S sb) >>= fun p => pure (fgP p.2))
  have hCorrSum :
      2 * (𝒟[runKeyIndShCrSim1Key S P A >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal =
      (𝒟[(simulateQ impl A.run).run (initCut S false) >>= fun p => pure (crP p.2)] {true}).toReal +
      (𝒟[(simulateQ impl A.run).run (initCut S true) >>= fun p => pure (crP p.2)] {true}).toReal := by
    rw [← hasBadKemCorrRecords_runKeyIndAdvG3Sim1Key_eq_runKeyIndShCrSim1Key]
    unfold runKeyIndAdvG3Sim1Key; simp only [bind_assoc, pure_bind]
    exact two_mul_toReal_uniformBool_bind_eq_add_fg (fun sb =>
      (simulateQ impl A.run).run (initCut S sb) >>= fun p => pure (crP p.2))
  have hToR : ∀ {x y bf bt cf ct : ProbComp Bool},
      𝒟[x] {true} ≤ 𝒟[y] {true} + (1 / 2 : ℝ≥0∞) * ((𝒟[bf] {true} + 𝒟[bt] {true}) + (𝒟[cf] {true} + 𝒟[ct] {true})) →
      (𝒟[x] {true}).toReal ≤ (𝒟[y] {true}).toReal + (1 / 2 : ℝ) *
        (((𝒟[bf] {true}).toReal + (𝒟[bt] {true}).toReal) + ((𝒟[cf] {true}).toReal + (𝒟[ct] {true}).toReal)) := by
    intro x y bf bt cf ct h
    have hx := MeasureTheory.measure_ne_top 𝒟[x] {true}; have hy := MeasureTheory.measure_ne_top 𝒟[y] {true}
    have hbf := MeasureTheory.measure_ne_top 𝒟[bf] {true}; have hbt := MeasureTheory.measure_ne_top 𝒟[bt] {true}
    have hcf := MeasureTheory.measure_ne_top 𝒟[cf] {true}; have hct := MeasureTheory.measure_ne_top 𝒟[ct] {true}
    have h1 := ENNReal.add_ne_top.mpr ⟨hbf, hbt⟩; have h2 := ENNReal.add_ne_top.mpr ⟨hcf, hct⟩
    have hh := ENNReal.mul_ne_top (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤) (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    have hr := (ENNReal.toReal_le_toReal hx (ENNReal.add_ne_top.mpr ⟨hy, hh⟩)).mpr h
    rw [ENNReal.toReal_add hy hh, ENNReal.toReal_mul, (by norm_num : (1 / 2 : ℝ≥0∞).toReal = 1 / 2),
      ENNReal.toReal_add h1 h2, ENNReal.toReal_add hbf hbt, ENNReal.toReal_add hcf hct] at hr
    exact hr
  have h1r := hToR hSym1; have h2r := hToR hSym2
  have hFgNonneg : 0 ≤ (𝒟[runKeyIndFgSim1Key S P A >>= fun x =>
      pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)] {true}).toReal := ENNReal.toReal_nonneg
  rw [hybridAdv3_eq_abs_sub_branch]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-! ## §3. Headline Classical Security Bound for `KeyInd1KeyHybridRo` -/

/-- **Classical DH security half for the hybrid `min` companion (`KeyInd1KeyHybridRo`):**
bounds `KeyInd1KeyHybridRo S P A.1` by the exact same activity-bounded classical bound as
`KeyInd1KeyRoAdvantage`, evaluated on the exact same compiled kind-split reductions
`(pqxdhKeyInd1KeyKindCostedSims S).eval.{sig, shcr, gdh}`. -/
theorem keyInd1KeyHybridRo_le_classical (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    KeyInd1KeyHybridRo S P A.1 ≤
      pqxdhKeyIndAdvantageBoundActiveδ S b.q_on δ
        (GapSigEufCma P P.isValidDhTriple ((pqxdhKeyInd1KeyKindCostedSims S).eval.sig b A))
        (KemShCr P ((pqxdhKeyInd1KeyKindCostedSims S).eval.shcr b A))
        (GapDhWithSign P P.isValidDhTriple P.pow8 ((pqxdhKeyInd1KeyKindCostedSims S).eval.gdh b A)) := by
  let δR := (min δ 1).toReal
  have h03 := hybrid_hop_G0_G3_le S P hP b A
  have hC := hybridCoupling S P b.q_ro A.1 fun testReal p hp hS =>
    ki1KeyStop S P hP b.q_ro p.2.adv
      (validTagState_of_mem_support_simulateQ1Key P false false testReal b A p hp) hS
  have hG := prob_badKeyIndFgAny4_1Key_le_gapDhWithSign_active_of_four_legs S P b A
    (fun x hx => let h := keyIndActiveLengths_of_runKeyIndFgSim1Key S P b A x hx
      ⟨h.principals_le, h.spkBundles_le, h.opkEntries_le, h.sessions_le, h.sessionsOpk_le⟩)
    (fun pOrd hpOrd spkOrd hspkOrd =>
      prob_badKeyIndFgDh1OrdAt_1Key_le_gapDhWithSign_active S b P hP A pOrd hpOrd spkOrd hspkOrd)
    (fun sOrd hsOrd spkOrd hspkOrd =>
      prob_badKeyIndFgDh3OrdAt_1Key_le_gapDhWithSign_active S b P hP A sOrd hsOrd spkOrd hspkOrd)
    (fun _ hsOrd _ hpOrd => prob_badKeyIndFgDh2OrdAt_1Key_le_gapDhWithSign_active S P hP b A hsOrd hpOrd)
    (fun _ hsOrd _ hoOrd => prob_badKeyIndFgDh4OrdAt_1Key_le_gapDhWithSign_active S b P hP A hsOrd hoOrd)
  have hCorr : (𝒟[runKeyIndShCrSim1Key S P A.1 >>= fun x =>
      pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal ≤
      (activeSendCount S b.q_on : ℝ) * (activeSpkCount S b.q_on : ℝ) * δR :=
    prob_hasBadKemCorrRecords_1Key_le_active S P δR hδ.min_one_real b A
  rw [← gapDhWithSignReal_fgKeyInd1KeyGapDhActiveAtomicProg_eq,
    ← gapDhWithSignReal_keyInd1KeyKind_eq P S b A] at hG
  rw [show (fgActiveTotalIndexCount S b.q_on : ℝ) =
      (activeSpkCount S b.q_on : ℝ) * ((activeIdCount S b.q_on : ℝ) + (activeSendCount S b.q_on : ℝ)) +
      (activeIdCount S b.q_on : ℝ) * (activeSendCount S b.q_on : ℝ) +
      (activeOpkCount S b.q_on : ℝ) * (activeSendOpkCount S b.q_on : ℝ) by
    unfold fgActiveTotalIndexCount; push_cast; ring] at hG
  have hNonneg0 : 0 ≤ abortAdv (runKeyInd1KeySim S P A.1) (fun st => !hybridClean P st) :=
    ENNReal.toReal_nonneg
  have hNonneg3 : 0 ≤ hybridAdv3 S P A.1 := ENNReal.toReal_nonneg
  have htri := abs_sub_le (abortAdv (runKeyInd1KeySim S P A.1) (fun st => !hybridClean P st))
    (hybridAdv3 S P A.1) 0
  rw [sub_zero, abs_of_nonneg hNonneg0, sub_zero, abs_of_nonneg hNonneg3] at htri
  have hReal : (KeyInd1KeyHybridRo S P A.1).toReal ≤
      pqxdhKeyIndAdvantageBoundActiveδReal S b.q_on δR
        (GapSigEufCma P P.isValidDhTriple ((pqxdhKeyInd1KeyKindCostedSims S).eval.sig b A)).toReal
        (KemShCr P ((pqxdhKeyInd1KeyKindCostedSims S).eval.shcr b A)).toReal
        (GapDhWithSign P P.isValidDhTriple P.pow8 ((pqxdhKeyInd1KeyKindCostedSims S).eval.gdh b A)).toReal := by
    have h0eq : abortAdv (runKeyInd1KeySim S P A.1) (fun st => !hybridClean P st) =
        (KeyInd1KeyHybridRo S P A.1).toReal := by
      unfold abortAdv KeyInd1KeyHybridRo; rw [hybridExp0_eq]
    rw [h0eq] at h03 htri
    simp only [GapSigEufCmaReal, KemShCrReal, GapDhWithSignReal] at h03 hG
    unfold pqxdhKeyIndAdvantageBoundActiveδReal pqxdhKeyIndBoundActiveReal kemDecapsFailureTermActiveReal
    dsimp only at h03 ⊢
    set_option exponentiation.threshold 512 in linarith
  have hd : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
  have hHybridNeTop : KeyInd1KeyHybridRo S P A.1 ≠ ⊤ := MeasureTheory.Measure.boolBias_ne_top _
  have hOfReal := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_toReal hHybridNeTop,
    ofReal_pqxdhKeyIndAdvantageBoundActiveδReal S b.q_on hd
      (GapSigEufCma_ne_top P P.isValidDhTriple _) (KemShCr_ne_top P _)
      (GapDhWithSign_ne_top P P.isValidDhTriple P.pow8 _)] at hOfReal
  exact hOfReal.trans (pqxdhKeyIndAdvantageBoundActiveδ_mono_δ (min_le_left δ 1))

end Computational.Proofs.Hndl.WordRAM.Pqxdh.HybridClassical
