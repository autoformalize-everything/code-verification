/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.RoKemHop -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.SigHop1Key
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SigHop1KeyA -- proof-setup: allow-public-import
import ProofLib.Solvers

/-!
# One-Key `KeyInd` Hop `G2 -> G3` (`KemShCr`) and Combined `G0 -> G3` Bound

Lifts the semi-honest KEM collision-resistance hop (`G2 → G3`) to `pqxdhKeyIndImpl1KeyRo`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory ProbabilityTheory ENNReal
open scoped BigOperators
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.RoKem

namespace Proofs.SignalPqxdh.Security

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure
  Set.mem_singleton_iff pure_bind bind_assoc

/-! ## One-key `KeyIndShCrState` implementations -/

@[expose] def pqxdhKeyInd1KeyShCrImpl (checkG2 : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndShCrState S) ProbComp)
  | .initPrin u => liftKeyIndShCrBase (pqxdhKeyIndImpl1KeyRo S P (.initPrin u))
  | q           => pqxdhKeyIndShCrImpl checkG2 S P q

@[expose] def pqxdhKeyInd1KeyShCrCachedImpl (checkG2 : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndShCrState S) ProbComp)
  | .initPrin u => liftKeyIndShCrBase (pqxdhKeyIndImpl1KeyRo S P (.initPrin u))
  | q           => pqxdhKeyIndShCrCachedImpl checkG2 S P q

section KeyInd1Key

variable (S : Setup) (P : Primitives)

theorem pqxdhKeyIndImpl1KeyRo_initPrin_preserves_spkBundles (u : Fin S.N_id) (st : KeyIndState S) :
    ∀ y ∈ support ((pqxdhKeyIndImpl1KeyRo S P (.initPrin u)).run st),
      y.2.spkBundles = st.spkBundles := by
  intro y hy
  unfold pqxdhKeyIndImpl1KeyRo pqxdhKeyIndImpl1KeyReal at hy
  dsimp only at hy; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  cases h : st.principals.any (fun (idx, _) => idx == u.val) <;>
    (rw [h] at hy; supp_norm)

theorem pqxdhKeyIndImpl1KeyRo_initPrin_commutes_cache (u : Fin S.N_id) (st : KeyIndState S) :
    CommutesRel (cacheKeyIndAdvKeys S P) st
      (pqxdhKeyIndImpl1KeyRo S P (.initPrin u))
      (pqxdhKeyIndImpl1KeyRo S P (.initPrin u)) := by
  unfold CommutesRel pqxdhKeyIndImpl1KeyRo pqxdhKeyIndImpl1KeyReal
  dsimp only [cacheKeyIndAdvKeys]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases st.principals.any (fun (idx, _) => idx == u.val)
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun _ => by simp [Prod.map, cacheKeyIndAdvKeys]
  · simp [Prod.map, cacheKeyIndAdvKeys]

theorem pqxdhKeyIndImpl1KeyRo_initPrin_validKeyIndEcC (u : Fin S.N_id) (st : KeyIndState S)
    (hV : ValidKeyIndEcC S P st) :
    ∀ y ∈ support ((pqxdhKeyIndImpl1KeyRo S P (.initPrin u)).run st),
      ValidKeyIndEcC S P y.2 := by
  rcases hV with ⟨⟨hVP, hVS, hVO, hVSess⟩, hAdv, hR⟩
  intro y hy
  unfold pqxdhKeyIndImpl1KeyRo pqxdhKeyIndImpl1KeyReal at hy
  dsimp only at hy; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  cases hFresh : st.principals.any (fun (idx, _) => idx == u.val)
  · rw [hFresh] at hy; supp_norm
    exact ⟨⟨(validPrincipals_cons S u _ st.principals hVP hFresh).1, hVS, hVO, hVSess⟩, hAdv, hR⟩
  · rw [hFresh] at hy; supp_norm
    exact ⟨⟨hVP, hVS, hVO, hVSess⟩, hAdv, hR⟩

theorem pqxdhKeyInd1KeyShCrCachedImpl_false_commutes_cache (q : KeyIndQuery S) (hst : KeyIndShCrState S) :
    CommutesRel (cacheShCrAdvKeys S P) hst
      (pqxdhKeyInd1KeyShCrCachedImpl false S P q)
      (pqxdhKeyInd1KeyShCrImpl false S P q) := by
  cases q with
  | initPrin u =>
    exact CommutesRel.liftKeyIndShCrBase_cache S P hst _ _
      (pqxdhKeyIndImpl1KeyRo_initPrin_commutes_cache S P u hst.base)
  | _ =>
    dsimp only [pqxdhKeyInd1KeyShCrCachedImpl, pqxdhKeyInd1KeyShCrImpl]
    exact pqxdhKeyIndShCrCachedImpl_false_commutes_cache S P _ hst

@[expose] def runKeyInd1KeyShCrSim (A : KeyIndAdversary S) : ProbComp (Bool × Bool × KeyIndShCrState S) := do
  let secb ← $ᵗ Bool
  let (b', finalHst) ← (simulateQ (liftUnifImpl (pqxdhKeyInd1KeyShCrImpl false S P)) A.run).run
    { base := KeyIndState.empty S secb }
  return (secb, b', finalHst)

theorem pqxdhKeyInd1KeyShCrCachedImpl_clearFalse (q : KeyIndQuery S) (hst : KeyIndShCrState S)
    (hClear : clearShCrTarget hst = hst) :
    ∀ x ∈ support ((pqxdhKeyInd1KeyShCrCachedImpl false S P q).run hst),
      clearShCrTarget x.2 = x.2 := by
  cases q with
  | initPrin u =>
    exact liftShCrBase_clearFalse (pqxdhKeyIndImpl1KeyRo S P (.initPrin u)) hst hClear
  | _ => exact pqxdhKeyIndShCrCachedImpl_clearFalse S P _ hst hClear

theorem pqxdhKeyInd1KeyShCrCachedImpl_sendStep (q : KeyIndQuery S) (hst : KeyIndShCrState S) :
    ∀ x ∈ support ((pqxdhKeyInd1KeyShCrCachedImpl true S P q).run hst), ShCrSendPost hst x := by
  cases q with
  | initPrin u => exact liftShCrBase_sendStep (pqxdhKeyIndImpl1KeyRo S P (.initPrin u)) hst
  | _ => exact pqxdhKeyIndShCrCachedImpl_sendStep S P _ hst

theorem map_base_pqxdhKeyInd1KeyShCrImpl_false (q : KeyIndQuery S) (hst : KeyIndShCrState S) :
    (Prod.map id ShCrState.base <$> (pqxdhKeyInd1KeyShCrImpl false S P q).run hst) =
      (pqxdhKeyIndImpl1KeyRo S P q).run hst.base := by
  cases q with
  | initPrin u => exact map_base_liftShCrBase (pqxdhKeyIndImpl1KeyRo S P (.initPrin u)) hst
  | _ => exact map_base_pqxdhKeyIndShCrImpl_false S P _ hst

theorem map_base_fullKeyInd1KeyShCrImpl_false (q : (unifSpec + keyIndSpec S).Domain) (hst : KeyIndShCrState S) :
    (Prod.map id ShCrState.base <$>
      ((liftUnifImpl (pqxdhKeyInd1KeyShCrImpl false S P)) q).run hst) =
      ((liftUnifImpl (pqxdhKeyIndImpl1KeyRo S P)) q).run hst.base := by
  cases q with
  | inl uq => simp [QueryImpl.liftTarget, StateT.run_monadLift]
  | inr kq => exact map_base_pqxdhKeyInd1KeyShCrImpl_false S P kq hst

@[expose] noncomputable def badKemShCrProbKeyInd1Key (A : KeyIndAdversary S) : ℝ :=
  (𝒟[runKeyInd1KeyShCrSim S P A >>= fun (_, _, finalHst) =>
    pure (hasBadKemShCrRecords S P finalHst.initKemRecs finalHst.recvKemRecs)] {true}).toReal

abbrev keyInd1KeyExpG2_5 (A : KeyIndAdversary S) : ProbComp Bool :=
  _root_.SignalPqxdh.Security.keyInd1KeyExpG2_1 S P A

noncomputable abbrev keyInd1KeyAdvG2_5 (A : KeyIndAdversary S) : ℝ :=
  _root_.SignalPqxdh.Security.keyInd1KeyAdvG2_1 S P A

def keyInd1KeyExpG2_5ShCr (A : KeyIndAdversary S) : ProbComp Bool := do
  let (secb, b', finalHst) ← runKeyInd1KeyShCrSim S P A
  let finalSt := finalHst.base
  if ((!keyInd1KeyAllTestedClean P finalSt || hasEcPkCollisionKeyInd P finalSt) ||
      hasBadSigKeyInd finalSt) || hasKemPkCollisionKeyInd finalSt then $ᵗ Bool
  else return (b' == secb)

noncomputable def keyInd1KeyAdvG2_5ShCr (A : KeyIndAdversary S) : ℝ :=
  (𝒟[keyInd1KeyExpG2_5ShCr S P A].boolBias).toReal

@[expose] def keyInd1KeyExpG3 (A : KeyIndAdversary S) : ProbComp Bool := do
  let (secb, b', finalHst) ← runKeyInd1KeyShCrSim S P A
  let finalSt := finalHst.base
  if (((!keyInd1KeyAllTestedClean P finalSt || hasEcPkCollisionKeyInd P finalSt) ||
       hasBadSigKeyInd finalSt) || hasKemPkCollisionKeyInd finalSt) ||
     hasBadKemShCrRecords S P finalHst.initKemRecs finalHst.recvKemRecs then $ᵗ Bool
  else return (b' == secb)

@[expose] noncomputable def keyInd1KeyAdvG3 (A : KeyIndAdversary S) : ℝ :=
  (𝒟[keyInd1KeyExpG3 S P A].boolBias).toReal

theorem keyInd1Key_hop_badKemShCr_le_prob (A : KeyIndAdversary S) :
    |keyInd1KeyAdvG2_5ShCr S P A - keyInd1KeyAdvG3 S P A| ≤ badKemShCrProbKeyInd1Key S P A :=
  abs_sub_boolBias_abort_or_le (runKeyInd1KeyShCrSim S P A)
    (fun (_, _, hst) =>
      ((!keyInd1KeyAllTestedClean P hst.base || hasEcPkCollisionKeyInd P hst.base) ||
       hasBadSigKeyInd hst.base) || hasKemPkCollisionKeyInd hst.base)
    (fun (_, _, hst) => hasBadKemShCrRecords S P hst.initKemRecs hst.recvKemRecs)
    (fun (secb, b', _) => pure (b' == secb))

theorem keyInd1KeyExpG2_5ShCr_eq (A : KeyIndAdversary S) :
    keyInd1KeyExpG2_5ShCr S P A = keyInd1KeyExpG2_5 S P A := by
  unfold keyInd1KeyExpG2_5ShCr keyInd1KeyExpG2_5 _root_.SignalPqxdh.Security.keyInd1KeyExpG2_1
    runKeyInd1KeyShCrSim runKeyInd1KeySim
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun secb => ?_
  have hsim := map_proj_simulateQ ShCrState.base
    (liftUnifImpl (pqxdhKeyInd1KeyShCrImpl false S P))
    (liftUnifImpl (pqxdhKeyIndImpl1KeyRo S P))
    (map_base_fullKeyInd1KeyShCrImpl_false S P)
    A.run { base := KeyIndState.empty S secb }
  rw [← hsim, bind_map_left]; rfl

theorem keyInd1KeyAdvG2_5_eq_ShCr (A : KeyIndAdversary S) :
    keyInd1KeyAdvG2_5 S P A = keyInd1KeyAdvG2_5ShCr S P A := by
  unfold keyInd1KeyAdvG2_5 _root_.SignalPqxdh.Security.keyInd1KeyAdvG2_1 keyInd1KeyAdvG2_5ShCr
  rw [keyInd1KeyExpG2_5ShCr_eq]

theorem simulateQ_pqxdhKeyIndImpl1KeyRoPrim_initPrin (u : Fin S.N_id) (st : KeyIndState S) :
    simulateQ (primBaseImpl P) ((pqxdhKeyIndImpl1KeyRoPrim S (.initPrin u)).run st) =
      (pqxdhKeyIndImpl1KeyRo S P (.initPrin u)).run st := by
  unfold pqxdhKeyIndImpl1KeyRoPrim pqxdhKeyIndImpl1KeyRo pqxdhKeyIndImpl1KeyReal
  dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases st.principals.any (fun (idx, _) => idx == u.val)
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
      simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]
    exact bind_congr fun _ => by rw [simulateQ_primQ_x25519Base, pure_bind]
  · simp [StateT.run_pure]

end KeyInd1Key

theorem pqxdhKeyInd1KeyShCrCachedImpl_validKeyIndEc_and_recvKemRecs (embedTarget : Bool)
    (S : Setup) (P : Primitives) (gq : KeyIndQuery S) (hst : KeyIndShCrState S) (hV : ValidKeyIndEcC S P hst.base) :
    ∀ x ∈ support ((pqxdhKeyInd1KeyShCrCachedImpl embedTarget S P gq).run hst),
      ValidKeyIndEcC S P x.2.base ∧ x.2.recvKemRecs.length ≤ hst.recvKemRecs.length + 1 := by
  cases gq with
  | initPrin u =>
    intro x hx
    dsimp only [pqxdhKeyInd1KeyShCrCachedImpl, liftKeyIndShCrBase, liftShCrBase, StateT.run] at hx
    supp_norm
    exact ⟨pqxdhKeyIndImpl1KeyRo_initPrin_validKeyIndEcC S P u hst.base hV _ ‹_›, by bound_solve⟩
  | _ => exact pqxdhKeyIndShCrCachedImpl_validKeyIndEc_and_recvKemRecs embedTarget S P _ hst hV

@[expose] def PausedShCrData.toPaused1Key {S : Setup} (P : Primitives)
    (d : PausedShCrData S) : PausedShCrKem S (KeyIndState S) where
  bundle := d.bundle
  resume := fun ss kemCt =>
    postKem2 d.sid d.bundle d.uEntry (finishKeyIndBase S P d.sid d.bundle) d.hst ss kemCt >>= fun y =>
      (simulateQ (liftUnifImpl (pqxdhKeyInd1KeyShCrCachedImpl true S P)) (d.cont y.1)).run y.2

@[simp] theorem PausedShCrData.toPaused1Key_bundle {S : Setup} (P : Primitives)
    (d : PausedShCrData S) : (PausedShCrData.toPaused1Key P d).bundle = d.bundle := rfl

end Proofs.SignalPqxdh.Security

namespace SignalPqxdh.Security

export _root_.Proofs.SignalPqxdh.Security (
  pqxdhKeyInd1KeyShCrImpl
  pqxdhKeyInd1KeyShCrCachedImpl
  runKeyInd1KeyShCrSim
  badKemShCrProbKeyInd1Key
  keyInd1KeyExpG2_5ShCr
  keyInd1KeyAdvG2_5ShCr
  keyInd1KeyExpG3
  keyInd1KeyAdvG3
)

end SignalPqxdh.Security

namespace SignalPqxdh

export _root_.Proofs.SignalPqxdh.Security (
  pqxdhKeyInd1KeyShCrImpl
  pqxdhKeyInd1KeyShCrCachedImpl
  runKeyInd1KeyShCrSim
  badKemShCrProbKeyInd1Key
  keyInd1KeyExpG2_5ShCr
  keyInd1KeyAdvG2_5ShCr
  keyInd1KeyExpG3
  keyInd1KeyAdvG3
)

end SignalPqxdh
