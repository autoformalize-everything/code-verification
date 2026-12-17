/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.KeyInd1KeyRo
public import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Collisions -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.SigHopA
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhB -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic

/-!
# One-Key `KeyInd` Collision Hops and `GapSigEufCma` Simulation Infrastructure

**Checked by Lean.** Defines hybrids `G0` through `G2_1` for the one-key random-oracle handshake
game `pqxdhKeyIndImpl1KeyRo`, proves the abort-hop and per-step collision bounds, and establishes
the `simulateQ` and `clearFgTargetSign` commutation lemmas.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security

open SignalPqxdh
open OracleSpec OracleComp ENNReal MeasureTheory BigOperators
open SignalPqxdh.Security.RoKem
open SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure
  Set.mem_singleton_iff pure_bind bind_assoc

/-! ## One-key hybrid games `G0` through `G2_1` -/

@[expose] def runKeyInd1KeySim (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ProbComp (Bool × Bool × KeyIndState S) := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
    pqxdhKeyIndImpl1KeyRo S P
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalSt)

@[expose] def keyInd1KeyAllTestedClean {S : Setup} (P : Primitives) (finalSt : KeyIndState S) : Bool :=
  finalSt.sessions.all (fun s =>
    !s.tested ||
      isKeyIndInitStillFresh P true finalSt.principals finalSt.spkBundles finalSt.respSessions s) &&
  finalSt.respSessions.all (fun r =>
    !r.tested ||
      isKeyIndRespStillFresh P true finalSt.principals finalSt.spkBundles finalSt.sessions r)

/-- One-key `KeyInd` hybrid `G0`: `pqxdhKeyInd1KeyExpForHandshake` on `pqxdhKeyIndImpl1KeyRo`. -/
@[expose] def keyInd1KeyExpG0 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  pqxdhKeyInd1KeyExpForHandshake S P (pqxdhKeyIndImpl1KeyRo S P) A

/-- One-key `KeyInd` hybrid `G0_1`: aborts with a uniform coin on `hasEcPkCollisionKeyInd`. -/
@[expose] def keyInd1KeyExpG0_1 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ProbComp Bool := do
  let (secb, b', finalSt) ← runKeyInd1KeySim S P A
  if !keyInd1KeyAllTestedClean P finalSt || hasEcPkCollisionKeyInd P finalSt then $ᵗ Bool
  else return (b' == secb)

/-- One-key `KeyInd` hybrid `G1`: additionally aborts on `hasBadSigKeyInd`. -/
@[expose] def keyInd1KeyExpG1 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ProbComp Bool := do
  let (secb, b', finalSt) ← runKeyInd1KeySim S P A
  if (!keyInd1KeyAllTestedClean P finalSt || hasEcPkCollisionKeyInd P finalSt) ||
     hasBadSigKeyInd finalSt then $ᵗ Bool
  else return (b' == secb)

/-- One-key `KeyInd` hybrid `G2`: syntactic alias of `keyInd1KeyExpG1`. -/
@[expose] def keyInd1KeyExpG2 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ProbComp Bool :=
  keyInd1KeyExpG1 S P A

/-- One-key `KeyInd` hybrid `G2_1`: additionally aborts on `hasKemPkCollisionKeyInd`. -/
@[expose] def keyInd1KeyExpG2_1 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ProbComp Bool := do
  let (secb, b', finalSt) ← runKeyInd1KeySim S P A
  if ((!keyInd1KeyAllTestedClean P finalSt || hasEcPkCollisionKeyInd P finalSt) ||
      hasBadSigKeyInd finalSt) || hasKemPkCollisionKeyInd finalSt then $ᵗ Bool
  else return (b' == secb)

@[expose] noncomputable def keyInd1KeyAdvG0 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[keyInd1KeyExpG0 S P A].boolBias).toReal

@[expose] noncomputable def keyInd1KeyAdvG0_1 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ℝ :=
  (𝒟[keyInd1KeyExpG0_1 S P A].boolBias).toReal

@[expose] noncomputable def keyInd1KeyAdvG1 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[keyInd1KeyExpG1 S P A].boolBias).toReal

@[expose] noncomputable def keyInd1KeyAdvG2 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[keyInd1KeyExpG2 S P A].boolBias).toReal

@[expose] noncomputable def keyInd1KeyAdvG2_1 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ℝ :=
  (𝒟[keyInd1KeyExpG2_1 S P A].boolBias).toReal

theorem keyInd1KeyAdvG0_eq (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    keyInd1KeyAdvG0 S P A = KeyInd1KeyRoAdvantageReal S P A := rfl

theorem keyInd1KeyAdvG1_eq_G2 (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    keyInd1KeyAdvG1 S P A = keyInd1KeyAdvG2 S P A := rfl

@[expose] noncomputable def ecCollProbKeyInd1Key (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ℝ :=
  (𝒟[runKeyInd1KeySim S P A >>= fun (_, _, finalSt) =>
    pure (hasEcPkCollisionKeyInd P finalSt)] {true}).toReal

@[expose] noncomputable def kemCollProbKeyInd1Key (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ℝ :=
  (𝒟[runKeyInd1KeySim S P A >>= fun (_, _, finalSt) =>
    pure (hasKemPkCollisionKeyInd finalSt)] {true}).toReal

theorem keyInd1Key_hop_G0_G0_1_le_prob (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    |keyInd1KeyAdvG0 S P A - keyInd1KeyAdvG0_1 S P A| ≤ ecCollProbKeyInd1Key S P A := by
  have h1 : keyInd1KeyExpG0 S P A =
      (runKeyInd1KeySim S P A >>= fun (secb, b', finalSt) =>
        if !keyInd1KeyAllTestedClean P finalSt then $ᵗ Bool else pure (b' == secb)) := by
    simp [keyInd1KeyExpG0, pqxdhKeyInd1KeyExpForHandshake, runKeyInd1KeySim,
      keyInd1KeyAllTestedClean, bind_assoc]
  unfold keyInd1KeyAdvG0 keyInd1KeyAdvG0_1 ecCollProbKeyInd1Key; rw [h1]
  exact abs_sub_boolBias_abort_or_le (runKeyInd1KeySim S P A)
    (fun (_, _, finalSt) => !keyInd1KeyAllTestedClean P finalSt)
    (fun (_, _, finalSt) => hasEcPkCollisionKeyInd P finalSt)
    (fun (secb, b', _) => pure (b' == secb))

theorem keyInd1Key_hop_G2_G2_1_le_prob (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    |keyInd1KeyAdvG2 S P A - keyInd1KeyAdvG2_1 S P A| ≤ kemCollProbKeyInd1Key S P A :=
  abs_sub_boolBias_abort_or_le (runKeyInd1KeySim S P A)
    (fun (_, _, finalSt) =>
      (!keyInd1KeyAllTestedClean P finalSt || hasEcPkCollisionKeyInd P finalSt) ||
      hasBadSigKeyInd finalSt)
    (fun (_, _, finalSt) => hasKemPkCollisionKeyInd finalSt)
    (fun (secb, b', _) => pure (b' == secb))

/-! ## One-key per-step EC / DH2 collision bounds -/

theorem pqxdhKeyIndImpl1KeyRo_ec_step (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (q : KeyIndQuery S) (st : KeyIndState S) (s1 s2 : Nat) (hV : ValidKeyIndEc S st) :
    (∀ x ∈ support ((pqxdhKeyIndImpl1KeyRo S P q).run st), ValidKeyIndEc S x.2) ∧
    probExpect ((pqxdhKeyIndImpl1KeyRo S P q).run st)
      (fun x => ecPairPotential P (ecTaggedKeyInd S P x.2) s1 s2) ≤
      ecPairPotential P (ecTaggedKeyInd S P st) s1 s2 := by
  cases q with
  | initPrin u =>
    rcases hV with ⟨hVP, hVS, hVO, hVSess⟩
    unfold pqxdhKeyIndImpl1KeyRo pqxdhKeyIndImpl1KeyReal; dsimp only
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.principals.any (fun (idx, _) => idx == u.val) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun x hx => by
          supp_norm
          exact ⟨(validPrincipals_cons S u _ st.principals hVP hFresh).1, hVS, hVO, hVSess⟩, ?_⟩
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, probExpect_bind, probExpect_pure]
      have hNotIn := (validPrincipals_cons S u
        { secIKA0 := [], ikAPk := [], secIKAsign := [], ikSignPk := [], corrupted := false }
        st.principals hVP hFresh).2
      exact probExpect_ecTaggedFromLists_cons_prin_le S P hP u
        st.principals st.spkBundles st.opkEntries (sessPksKeyInd S st) hNotIn
        (fun sk => {
          secIKA0 := sk, ikAPk := P.x25519Base sk,
          secIKAsign := sk, ikSignPk := P.x25519Base sk, corrupted := false })
        (fun _ => rfl) s1 s2
    | true =>
      simp [StateT.run_pure, probExpect_pure, ValidKeyIndEc, ValidEcLists, hVP, hVS, hVO, hVSess]
  | _ => exact pqxdhKeyIndImpl_ec_step true S P hP _ st s1 s2 hV

theorem pqxdhKeyIndImpl1KeyRo_dh2_step (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (q : KeyIndQuery S) (st : KeyIndState S) (s1 s2 : Nat) (hV : ValidKeyIndDh2 S P st) :
    (∀ x ∈ support ((pqxdhKeyIndImpl1KeyRo S P q).run st), ValidKeyIndDh2 S P x.2) ∧
    probExpect ((pqxdhKeyIndImpl1KeyRo S P q).run st)
      (fun x => dh2UpperPairPotential (dh2TaggedKeyInd S P x.2) s1 s2) ≤
      dh2UpperPairPotential (dh2TaggedKeyInd S P st) s1 s2 := by
  cases q with
  | initPrin u =>
    have hEcStep := (pqxdhKeyIndImpl1KeyRo_ec_step S P hP (.initPrin u) st 0 0 hV.1).1
    refine ⟨fun x hx => ⟨hEcStep x hx, ?_⟩, ?_⟩
    · unfold pqxdhKeyIndImpl1KeyRo pqxdhKeyIndImpl1KeyReal at hx; dsimp only at hx
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
      cases hFresh : st.principals.any (fun (idx, _) => idx == u.val) with
      | false =>
        rw [hFresh] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx; supp_norm
        exact ⟨fun e he => (List.mem_cons.mp he).elim
          (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32_coll ‹_›, rfl⟩) (hV.2.1 e), hV.2.2⟩
      | true => rw [hFresh] at hx; supp_norm; exact hV.2
    · unfold pqxdhKeyIndImpl1KeyRo pqxdhKeyIndImpl1KeyReal; dsimp only
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases st.principals.any (fun (idx, _) => idx == u.val) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
          probExpect_bind, probExpect_pure]
        exact probExpect_const_le_of_support _ _ _ (fun _ _ => le_rfl)
      | true => simp [StateT.run_pure, probExpect_pure]
  | _ => exact pqxdhKeyIndImpl_dh2_step true S P hP _ st s1 s2 hV

/-! ## `GapSigEufCma` oracle implementation and `simulateQ` lemmas -/

@[expose] def gapSigEufCmaSigImpl (P : Primitives) (sk : Bytes) :
    QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp) := fun (.sign m) => do
  let r ← liftM sampleRandom64
  let sig := P.sigSign sk m r
  modify (m :: ·)
  return sig

@[expose] def gapSigEufCmaDdhImpl (ddh : Bytes → Bytes → Bytes → Bool) :
    QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp) := fun (X, Y, Z) =>
  pure (ddh X Y Z)

@[expose] def gapSigEufCmaFullImpl (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    QueryImpl SigDdhSimSpec (StateT (List Bytes) ProbComp) :=
  (primBaseImpl P).liftTarget (StateT (List Bytes) ProbComp) +
    (gapSigEufCmaSigImpl P sk + gapSigEufCmaDdhImpl ddh)

theorem gapSigEufCmaExp_eq_fullImpl (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (A : GapSigEufCmaAdv) :
    gapSigEufCmaExp P ddh A = (do
      let sk ← sampleScalar32
      let pk := P.sigPkGen sk
      let ((mStar, sigStar), signedMsgs) ←
        (simulateQ (gapSigEufCmaFullImpl P ddh sk) (A.run pk)).run []
      return (P.sigVerify pk mStar sigStar && decide (mStar ∉ signedMsgs))) := rfl

@[simp]
theorem simulateQ_embedPrim_sigDdh_run {α : Type} (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (mx : OracleComp PrimBaseSpec α) (msgs : List Bytes) :
    (simulateQ (gapSigEufCmaFullImpl P ddh sk) (embedPrim (spec := sigAndDdhSpec) mx)).run msgs =
      (fun a => (a, msgs)) <$> simulateQ (primBaseImpl P) mx :=
  simulateQ_embedPrim_run P (gapSigEufCmaSigImpl P sk + gapSigEufCmaDdhImpl ddh) mx msgs

@[simp]
theorem simulateQ_unifSigDdh_run {α : Type} (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (mx : ProbComp α) (msgs : List Bytes) :
    (simulateQ (gapSigEufCmaFullImpl P ddh sk) (unifSigDdh mx)).run msgs =
      (fun a => (a, msgs)) <$> mx := by
  unfold unifSigDdh; rw [simulateQ_embedPrim_sigDdh_run, simulateQ_embedUnif]

@[simp]
theorem simulateQ_primSigDdhQ_run (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (q : PrimQuery) (msgs : List Bytes) :
    (simulateQ (gapSigEufCmaFullImpl P ddh sk) (primSigDdhQ q)).run msgs =
      (fun a => (a, msgs)) <$> primImpl P q := by
  unfold primSigDdhQ gapSigEufCmaFullImpl
  simp [QueryImpl.liftTarget, primBaseImpl, StateT.run_monadLift]

@[simp]
theorem simulateQ_sigChalQ_run (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (msg : Bytes) (msgs : List Bytes) :
    (simulateQ (gapSigEufCmaFullImpl P ddh sk) (sigChalQ msg)).run msgs =
      (fun r => (P.sigSign sk msg r, msg :: msgs)) <$> sampleRandom64 := by
  unfold sigChalQ gapSigEufCmaFullImpl gapSigEufCmaSigImpl
  simp [StateT.run_bind, StateT.run_monadLift, StateT.run_modify, map_eq_bind_pure_comp]

theorem embedGdhSigDdh_pure {α : Type} (x : α) : embedGdhSigDdh (pure x) = pure x := rfl

theorem embedGdhSigDdh_query_inl {α : Type} (pq : PrimBaseSpec.Domain)
    (k : PrimBaseSpec.Range pq → OracleComp GdhSimSpec α) :
    embedGdhSigDdh (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl pq)) >>= k) =
      (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl pq)) >>=
        fun u => embedGdhSigDdh (k u)) := rfl

theorem embedGdhSigDdh_query_inr {α : Type} (dq : gapDhOracleSpec.Domain)
    (k : gapDhOracleSpec.Range dq → OracleComp GdhSimSpec α) :
    embedGdhSigDdh (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inr dq)) >>= k) =
      (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inr (Sum.inr dq))) >>=
        fun b => embedGdhSigDdh (k b)) := rfl

@[simp]
theorem simulateQ_embedGdhSigDdh_run {α : Type} (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (mx : OracleComp GdhSimSpec α) (msgs : List Bytes) :
    (simulateQ (gapSigEufCmaFullImpl P ddh sk) (embedGdhSigDdh mx)).run msgs =
      (fun a => (a, msgs)) <$> simulateQ (gapDhFullImpl P ddh) mx := by
  induction mx using OracleComp.inductionOn generalizing msgs with
  | pure a => simp [embedGdhSigDdh_pure]
  | query_bind q k ih =>
    cases q with
    | inl pq =>
      rw [embedGdhSigDdh_query_inl]
      simp only [gapSigEufCmaFullImpl, gapDhFullImpl, simulateQ_bind, StateT.run_bind,
        QueryImpl.simulateQ_add_query_left, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp, bind_assoc, pure_bind]
      exact congrArg _ (funext fun u => by rw [← map_eq_bind_pure_comp]; exact ih u msgs)
    | inr dq =>
      rcases dq with ⟨X, Y, Z⟩; rw [embedGdhSigDdh_query_inr]
      have hqL :
          (simulateQ (gapSigEufCmaFullImpl P ddh sk)
            (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inr (Sum.inr (X, Y, Z)))))).run msgs =
          pure (ddh X Y Z, msgs) := rfl
      have hqR :
          simulateQ (gapDhFullImpl P ddh)
            (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inr (X, Y, Z)))) =
          pure (ddh X Y Z) := rfl
      simp only [simulateQ_bind, StateT.run_bind, hqL, hqR, pure_bind]
      exact ih (ddh X Y Z) msgs

theorem runWithSigDdhStep_pure {ιI : Type} {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp SigDdhSimSpec (GSpec.Range q × St)) (x : α) (st : St) :
    runWithSigDdhStep step (pure x) st = pure (x, st) := rfl

theorem runWithSigDdhStep_query_inl {ιI : Type} {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp SigDdhSimSpec (GSpec.Range q × St))
    (n : ℕ) (k : (unifSpec + GSpec).Range (Sum.inl n) → OracleComp (unifSpec + GSpec) α) (st : St) :
    runWithSigDdhStep step (liftM (OracleSpec.query (Sum.inl n)) >>= k) st =
      (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl (Sum.inl n))) >>=
        fun u => runWithSigDdhStep step (k u) st) := rfl

theorem runWithSigDdhStep_query_inr {ιI : Type} {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp SigDdhSimSpec (GSpec.Range q × St))
    (gq : ιI) (k : (unifSpec + GSpec).Range (Sum.inr gq) → OracleComp (unifSpec + GSpec) α)
    (st : St) :
    runWithSigDdhStep step (liftM (OracleSpec.query (Sum.inr gq)) >>= k) st =
      (step gq st >>= fun p => runWithSigDdhStep step (k p.1) p.2) := rfl

/-! ## Erasing target `secIKAsign` on `FgKeyIndSimState` -/

@[expose] def clearPrincipalsTargetSign (kIdx : ℕ) (principals : List (Nat × PrincipalEntry)) :
    List (Nat × PrincipalEntry) :=
  principals.map (fun (idx, e) =>
    if idx == kIdx then (idx, { e with secIKAsign := [] }) else (idx, e))

/-- Erase `secIKAsign := []` on target principal `kIdx` inside `FgKeyIndSimState S`. -/
@[expose] def clearFgTargetSign {S : Setup} (kIdx : ℕ) (st : FgKeyIndSimState S) :
    FgKeyIndSimState S :=
  { st with base := { st.base with principals := clearPrincipalsTargetSign kIdx st.base.principals } }

@[simp]
theorem length_clearPrincipalsTargetSign (kIdx : ℕ) (principals : List (Nat × PrincipalEntry)) :
    (clearPrincipalsTargetSign kIdx principals).length = principals.length := by
  simp [clearPrincipalsTargetSign]

theorem clearPrincipalsTargetSign_take (kIdx n : ℕ) (principals : List (Nat × PrincipalEntry)) :
    (clearPrincipalsTargetSign kIdx principals).take n =
      clearPrincipalsTargetSign kIdx (principals.take n) := by
  simp [clearPrincipalsTargetSign, List.map_take]

theorem findHonestPrincipal_clearPrincipalsTargetSign (P : Primitives) (kIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    findHonestPrincipal P (clearPrincipalsTargetSign kIdx principals) ikB =
      (findHonestPrincipal P principals ikB).map (fun (idx, e) =>
        if idx == kIdx then (idx, { e with secIKAsign := [] }) else (idx, e)) := by
  unfold findHonestPrincipal clearPrincipalsTargetSign
  rw [List.find?_map]; congr 2; funext ⟨idx, e⟩; dsimp only [Function.comp_def]; cond_solve!

@[simp]
theorem findHonestPrincipal_isSome_clearPrincipalsTargetSign (P : Primitives) (kIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    (findHonestPrincipal P (clearPrincipalsTargetSign kIdx principals) ikB).isSome =
      (findHonestPrincipal P principals ikB).isSome := by
  rw [findHonestPrincipal_clearPrincipalsTargetSign, Option.isSome_map]

@[simp]
theorem resolveSigPk_clearPrincipalsTargetSign (P : Primitives) (kIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    resolveSigPk P (clearPrincipalsTargetSign kIdx principals) ikB =
      resolveSigPk P principals ikB := by
  unfold resolveSigPk; rw [findHonestPrincipal_clearPrincipalsTargetSign]
  cases findHonestPrincipal P principals ikB with
  | none => rfl
  | some p => rcases p with ⟨idx, e⟩; simp only [Option.map_some]; cond_solve!

@[simp]
theorem isHonestUncorruptedPeer_clearPrincipalsTargetSign (P : Primitives) (kIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    isHonestUncorruptedPeer P (clearPrincipalsTargetSign kIdx principals) ikB =
      isHonestUncorruptedPeer P principals ikB := by
  unfold isHonestUncorruptedPeer; rw [findHonestPrincipal_clearPrincipalsTargetSign]
  cases findHonestPrincipal P principals ikB with
  | none => rfl
  | some p => rcases p with ⟨idx, e⟩; simp only [Option.map_some]; cond_solve!

@[simp]
theorem checkBundleProvenanceTake_clearPrincipalsTargetSign (S : Setup) (P : Primitives) (kIdx : ℕ)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (bundle : PreKeyBundleInput) :
    checkBundleProvenanceTake S P (clearPrincipalsTargetSign kIdx principals)
      spkBundles opkEntries bundle =
      checkBundleProvenanceTake S P principals spkBundles opkEntries bundle := by
  unfold checkBundleProvenanceTake
  rw [clearPrincipalsTargetSign_take, findHonestPrincipal_clearPrincipalsTargetSign]
  cases findHonestPrincipal P (principals.take S.N_dh) bundle.ikB with
  | none => rfl
  | some p => rcases p with ⟨idx, e⟩; simp only [Option.map_some]; cases idx == kIdx <;> rfl

@[simp]
theorem koskBundleOkTake_clearPrincipalsTargetSign (S : Setup) (P : Primitives) (kIdx : ℕ)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeyPows : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    koskBundleOkTake S P (clearPrincipalsTargetSign kIdx principals)
      spkBundles opkEntries advKeyPows bundle =
      koskBundleOkTake S P principals spkBundles opkEntries advKeyPows bundle := by
  unfold koskBundleOkTake
  rw [clearPrincipalsTargetSign_take, findHonestPrincipal_isSome_clearPrincipalsTargetSign]

@[simp]
theorem koskSenderOkTake_clearPrincipalsTargetSign (S : Setup) (P : Primitives) (kIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (advKeyPows : List (Bytes × Bytes)) (ikAPk : Bytes) :
    koskSenderOkTake S P (clearPrincipalsTargetSign kIdx principals) advKeyPows ikAPk =
      koskSenderOkTake S P principals advKeyPows ikAPk := by
  unfold koskSenderOkTake
  rw [clearPrincipalsTargetSign_take, findHonestPrincipal_isSome_clearPrincipalsTargetSign]

theorem find?_idx_clearPrincipalsTargetSign (kIdx u : ℕ)
    (principals : List (Nat × PrincipalEntry)) :
    (clearPrincipalsTargetSign kIdx principals).find? (fun (idx, _) => idx == u) =
      (principals.find? (fun (idx, _) => idx == u)).map (fun (idx, e) =>
        if idx == kIdx then (idx, { e with secIKAsign := [] }) else (idx, e)) := by
  unfold clearPrincipalsTargetSign
  rw [List.find?_map]; congr 2; funext ⟨idx, e⟩; dsimp only [Function.comp_def]; cond_solve!

theorem any_idx_clearPrincipalsTargetSign (kIdx u : ℕ)
    (principals : List (Nat × PrincipalEntry)) :
    (clearPrincipalsTargetSign kIdx principals).any (fun (idx, _) => idx == u) =
      principals.any (fun (idx, _) => idx == u) := by
  unfold clearPrincipalsTargetSign
  rw [List.any_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp_def]; cond_solve!

theorem initSessionSlotIdx_lt_of_isSendSessionId {S : Setup} (sid : SessionId S)
    (hSend : IsSendSessionId S sid) : initSessionSlotIdx sid < S.N_send_tot := by
  cases sid with
  | sendOPK u' i' =>
    have hu1 : u'.val + 1 ≤ S.N_id := u'.isLt
    have h1 : u'.val * S.N_send_opk + S.N_send_opk = (u'.val + 1) * S.N_send_opk := by nat_ring
    have hlt : u'.val * S.N_send_opk + i'.val < S.N_id * S.N_send_opk :=
      (Nat.add_lt_add_left i'.isLt _).trans_le (h1 ▸ by bound_solve)
    unfold initSessionSlotIdx Setup.N_send_tot Setup.N_send_opk_tot; bound_solve
  | sendNoOPK u' i' =>
    have hu1 : u'.val + 1 ≤ S.N_id := u'.isLt
    have h1 : u'.val * S.N_send_no_opk + S.N_send_no_opk = (u'.val + 1) * S.N_send_no_opk := by
      nat_ring
    have hlt : u'.val * S.N_send_no_opk + i'.val < S.N_id * S.N_send_no_opk :=
      (Nat.add_lt_add_left i'.isLt _).trans_le (h1 ▸ by bound_solve)
    unfold initSessionSlotIdx Setup.N_send_tot Setup.N_send_no_opk_tot; bound_solve
  | recvOPK _ _ _ | recvNoOPK _ _ _ => cases hSend

theorem fgRunInitiatePure_false_N_send_tot_U_irrel (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (S : Setup) (maxLen : ℕ) (U1 U2 : Bytes)
    (sid : SessionId S) (hSend : IsSendSessionId S sid)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (st : FgKeyIndSimState S) :
    fgRunInitiatePure P ddh false S.N_send_tot S maxLen U1 sid u bundle st =
      fgRunInitiatePure P ddh false S.N_send_tot S maxLen U2 sid u bundle st := by
  have hlt := initSessionSlotIdx_lt_of_isSendSessionId sid hSend
  have hne : (initSessionSlotIdx sid == S.N_send_tot) = false := by cond_solve
  unfold fgRunInitiatePure; simp [hne]

private theorem ite_comm_map {α β : Type} (c : Bool) (r : α) (st : β) (p : β → β)
    {m1 m2 : ProbComp (α × β)} (h : m1 = Prod.map id p <$> m2) :
    (if c = true then pure (r, p st) else m1) =
      Prod.map id p <$> (if c = true then pure (r, st) else m2) := by
  cases c <;> simp [h]

private theorem clearEntry_fields (kIdx idx : ℕ) (e : PrincipalEntry) :
    (if idx == kIdx then (idx, { e with secIKAsign := [] }) else (idx, e)).2.secIKA0 = e.secIKA0 ∧
    (if idx == kIdx then (idx, { e with secIKAsign := [] }) else (idx, e)).2.ikAPk = e.ikAPk := by
  cases idx == kIdx <;> exact ⟨rfl, rfl⟩

theorem fgRunInitiatePure_clearFgTargetSign (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (useDh1 : Bool) (targetIdx kIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U : Bytes) (sid : SessionId S)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (st : FgKeyIndSimState S) :
    fgRunInitiatePure P ddh useDh1 targetIdx S maxLen U sid u bundle (clearFgTargetSign kIdx st) =
      Prod.map id (clearFgTargetSign kIdx) <$>
        fgRunInitiatePure P ddh useDh1 targetIdx S maxLen U sid u bundle st := by
  unfold fgRunInitiatePure clearFgTargetSign; dsimp only
  refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
  simp only [find?_idx_clearPrincipalsTargetSign, koskBundleOkTake_clearPrincipalsTargetSign,
    clearPrincipalsTargetSign_take, resolveSigPk_clearPrincipalsTargetSign,
    isHonestUncorruptedPeer_clearPrincipalsTargetSign,
    checkBundleProvenanceTake_clearPrincipalsTargetSign,
    findHonestPrincipal_clearPrincipalsTargetSign]
  cases st.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp [clearFgTargetSign]
  | some p =>
    rcases p with ⟨idx, uEntry⟩; simp only [Option.map_some]
    rw [(clearEntry_fields kIdx idx uEntry).1, (clearEntry_fields kIdx idx uEntry).2]
    refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
    simp only [map_eq_bind_pure_comp, bind_assoc]
    congr 1; ext ekASkRaw; congr 1; ext kemCoins
    rw [← map_eq_bind_pure_comp]
    refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
    cases P.kemEncaps bundle.pqspkB kemCoins with
    | none => simp [clearFgTargetSign]
    | some sc =>
      rcases sc with ⟨ss, kemCt⟩; dsimp only
      simp only [map_eq_bind_pure_comp, bind_assoc]
      congr 1; ext ⟨drKeyReal, fgL'⟩; congr 1; ext drKeyRand
      cases findHonestPrincipal P (st.base.principals.take S.N_dh) bundle.ikB <;>
        simp [clearFgTargetSign]

theorem fgRunAcceptOPKPure_clearFgTargetSign (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (kIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : HandshakeHdr) (st : FgKeyIndSimState S) :
    fgRunAcceptOPKPure P ddh S maxLen k j o hdr (clearFgTargetSign kIdx st) =
      Prod.map id (clearFgTargetSign kIdx) <$> fgRunAcceptOPKPure P ddh S maxLen k j o hdr st := by
  unfold fgRunAcceptOPKPure clearFgTargetSign; dsimp only
  refine ite_comm_map _ _ st (clearFgTargetSign kIdx) (ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_)
  simp only [koskSenderOkTake_clearPrincipalsTargetSign, find?_idx_clearPrincipalsTargetSign]
  refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
  cases st.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => simp [clearFgTargetSign]
  | some pk =>
    rcases pk with ⟨idx, kEntry⟩; simp only [Option.map_some]
    rw [(clearEntry_fields kIdx idx kEntry).1, (clearEntry_fields kIdx idx kEntry).2]
    cases st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => simp [clearFgTargetSign]
    | some pb =>
      rcases pb with ⟨_, bEntry⟩; dsimp only
      cases st.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => simp [clearFgTargetSign]
      | some po =>
        rcases po with ⟨_, oEntry⟩; dsimp only
        refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
        rcases checkAndMarkKyberBaseKeySeen st.base.seenKyberBaseKeys k.val hdr.pqspkId
          hdr.spkId hdr.ekAPk with ⟨replayOk, usedTriples'⟩; dsimp only
        refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
        cases P.kemDecaps bEntry.pqspkSk hdr.kemCt with
        | none => simp [clearFgTargetSign]
        | some ss =>
          dsimp only
          simp only [clearPrincipalsTargetSign_take, findHonestPrincipal_clearPrincipalsTargetSign,
            Option.isSome_map, map_eq_bind_pure_comp, bind_assoc]
          congr 1; ext ⟨drKey, fgL'⟩; congr 1; ext drKeyRand
          cases findHonestPrincipal P (st.base.principals.take S.N_dh) hdr.ikAPk <;>
            simp [clearFgTargetSign]

theorem fgRunAcceptNoOPKPure_clearFgTargetSign (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (kIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (hdr : HandshakeHdr) (st : FgKeyIndSimState S) :
    fgRunAcceptNoOPKPure P ddh S maxLen k j l hdr (clearFgTargetSign kIdx st) =
      Prod.map id (clearFgTargetSign kIdx) <$> fgRunAcceptNoOPKPure P ddh S maxLen k j l hdr st := by
  unfold fgRunAcceptNoOPKPure clearFgTargetSign; dsimp only
  refine ite_comm_map _ _ st (clearFgTargetSign kIdx) (ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_)
  simp only [koskSenderOkTake_clearPrincipalsTargetSign, find?_idx_clearPrincipalsTargetSign]
  refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
  cases st.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => simp [clearFgTargetSign]
  | some pk =>
    rcases pk with ⟨idx, kEntry⟩; simp only [Option.map_some]
    rw [(clearEntry_fields kIdx idx kEntry).1, (clearEntry_fields kIdx idx kEntry).2]
    cases st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => simp [clearFgTargetSign]
    | some pb =>
      rcases pb with ⟨_, bEntry⟩; dsimp only
      rcases checkAndMarkKyberBaseKeySeen st.base.seenKyberBaseKeys k.val hdr.pqspkId
        hdr.spkId hdr.ekAPk with ⟨replayOk, usedTriples'⟩; dsimp only
      refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
      cases P.kemDecaps bEntry.pqspkSk hdr.kemCt with
      | none => simp [clearFgTargetSign]
      | some ss =>
        dsimp only
        simp only [clearPrincipalsTargetSign_take, findHonestPrincipal_clearPrincipalsTargetSign,
          Option.isSome_map, map_eq_bind_pure_comp, bind_assoc]
        congr 1; ext ⟨drKey, fgL'⟩; congr 1; ext drKeyRand
        cases findHonestPrincipal P (st.base.principals.take S.N_dh) hdr.ikAPk <;>
          simp [clearFgTargetSign]

theorem fgKeyIndStepPure_false_N_send_tot_U_irrel (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (targetSpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U1 U2 V : Bytes)
    (q : KeyIndQuery S) (st : FgKeyIndSimState S) :
    fgKeyIndStepPure P ddh false S.N_send_tot targetSpkIdx S maxLen U1 V q st =
      fgKeyIndStepPure P ddh false S.N_send_tot targetSpkIdx S maxLen U2 V q st := by
  cases q with
  | initPrin u => simp [fgKeyIndStepPure]
  | initiateOPK u i bundle =>
    unfold fgKeyIndStepPure; dsimp only; split_ifs
    · rfl
    · exact fgRunInitiatePure_false_N_send_tot_U_irrel P ddh S maxLen U1 U2 (.sendOPK u i) trivial u
        bundle st
  | initiateNoOPK u i bundle =>
    unfold fgKeyIndStepPure; dsimp only; split_ifs
    · rfl
    · exact fgRunInitiatePure_false_N_send_tot_U_irrel P ddh S maxLen U1 U2 (.sendNoOPK u i) trivial u
        bundle st
  | _ => rfl

/-- Commutation of `fgKeyIndStepPure` with `clearFgTargetSign kIdx` on every query that does not
    read the target principal's signing scalar (`q` not `.initPrin`, not target `.corruptIK`, and
    not target `.genSPK`). -/
theorem fgKeyIndStepPure_clearFgTargetSign (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (targetSpkIdx kIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyIndSimState S)
    (hNoInit : ∀ u, q ≠ .initPrin u)
    (hNoTargetCorr : ∀ u, q = .corruptIK u → (u.val == kIdx) = false)
    (hNoTargetSpk : ∀ u j, q = .genSPK u j → (u.val == kIdx) = false) :
    fgKeyIndStepPure P ddh false S.N_send_tot targetSpkIdx S maxLen U V q
        (clearFgTargetSign kIdx st) =
      Prod.map id (clearFgTargetSign kIdx) <$>
        fgKeyIndStepPure P ddh false S.N_send_tot targetSpkIdx S maxLen U V q st := by
  cases q with
  | initPrin u => exact False.elim (hNoInit u rfl)
  | corruptIK u =>
    have hne := hNoTargetCorr u rfl
    unfold fgKeyIndStepPure clearFgTargetSign; dsimp only
    rw [find?_idx_clearPrincipalsTargetSign]
    cases hfind : st.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp
    | some p =>
      rcases p with ⟨idx, entry⟩
      have hidx_eq : idx = u.val := beq_iff_eq.mp (List.find?_some
        (p := fun x : Nat × PrincipalEntry => x.1 == u.val) hfind)
      have hidx_k : (idx == kIdx) = false := hidx_eq ▸ hne
      simp only [Option.map_some, hidx_k, Bool.false_eq_true, ↓reduceIte, map_pure, Prod.map_apply,
        id_eq]
      congr 4; unfold clearPrincipalsTargetSign; simp only [List.map_map]
      exact List.map_congr_left fun ⟨idx', e'⟩ _ => by dsimp only [Function.comp_def]; cond_solve!
  | genSPK u j =>
    have hne := hNoTargetSpk u j rfl
    unfold fgKeyIndStepPure clearFgTargetSign; dsimp only
    refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
    rw [find?_idx_clearPrincipalsTargetSign]
    cases hfind : st.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp [clearFgTargetSign]
    | some p =>
      rcases p with ⟨idx, uEntry⟩
      have hidx_eq : idx = u.val := beq_iff_eq.mp (List.find?_some
        (p := fun x : Nat × PrincipalEntry => x.1 == u.val) hfind)
      have hidx_k : (idx == kIdx) = false := hidx_eq ▸ hne
      simp only [Option.map_some, hidx_k, Bool.false_eq_true, ↓reduceIte]
      simp [clearFgTargetSign, map_eq_bind_pure_comp, bind_assoc]
  | genOPK u j o =>
    unfold fgKeyIndStepPure clearFgTargetSign; dsimp only
    refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
    simp [clearFgTargetSign, map_eq_bind_pure_comp, bind_assoc]
  | initiateOPK u i bundle =>
    unfold fgKeyIndStepPure; dsimp only
    exact ite_comm_map _ _ st (clearFgTargetSign kIdx)
      (fgRunInitiatePure_clearFgTargetSign P ddh false S.N_send_tot kIdx S maxLen U (.sendOPK u i) u
        bundle st)
  | initiateNoOPK u i bundle =>
    unfold fgKeyIndStepPure; dsimp only
    exact ite_comm_map _ _ st (clearFgTargetSign kIdx)
      (fgRunInitiatePure_clearFgTargetSign P ddh false S.N_send_tot kIdx S maxLen U (.sendNoOPK u i)
        u bundle st)
  | acceptOPK k j o hdr =>
    exact fgRunAcceptOPKPure_clearFgTargetSign P ddh kIdx S maxLen k j o hdr st
  | acceptNoOPK k j l hdr =>
    exact fgRunAcceptNoOPKPure_clearFgTargetSign P ddh kIdx S maxLen k j l hdr st
  | testSession sid =>
    unfold fgKeyIndStepPure clearFgTargetSign; dsimp only
    change (if (!isKeyIndSessionTestable st.base sid) = true then _ else _) = _
    refine ite_comm_map _ _ st (clearFgTargetSign kIdx) ?_
    cases st.base.sessions.find? (fun e => e.sid == sid) with
    | some _ => simp [clearFgTargetSign]
    | none =>
      dsimp only; cases st.base.respSessions.find? (fun r => r.sid == sid) <;>
        simp [clearFgTargetSign]
  | revealSessionKey sid =>
    unfold fgKeyIndStepPure clearFgTargetSign; dsimp only
    cases st.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      dsimp only; exact ite_comm_map _ _ st (clearFgTargetSign kIdx) (by simp [clearFgTargetSign])
    | none =>
      dsimp only
      cases st.base.respSessions.find? (fun r => r.sid == sid) with
      | none => simp
      | some r =>
        dsimp only; exact ite_comm_map _ _ st (clearFgTargetSign kIdx) (by simp [clearFgTargetSign])
  | roQuery secrets =>
    unfold fgKeyIndStepPure fgRoQueryPure clearFgTargetSign; dsimp only
    cases parseRoSecrets secrets with
    | none => cases st.rawRoCache.find? (fun (s, _) => s == secrets) <;> simp [map_eq_bind_pure_comp]
    | some _ => simp [map_eq_bind_pure_comp]
  | revealDhSecrets => simp [fgKeyIndStepPure, clearFgTargetSign]
  | revealSpkSk u j =>
    unfold fgKeyIndStepPure clearFgTargetSign; dsimp only
    cases st.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) <;> simp
  | registerKey sk =>
    unfold fgKeyIndStepPure clearFgTargetSign; dsimp only
    exact ite_comm_map _ _ st (clearFgTargetSign kIdx) (by simp [clearFgTargetSign])

end SignalPqxdh.Security

namespace SignalPqxdh

export Security (
  runKeyInd1KeySim
  keyInd1KeyAllTestedClean
  keyInd1KeyExpG0
  keyInd1KeyExpG0_1
  keyInd1KeyExpG1
  keyInd1KeyExpG2
  keyInd1KeyExpG2_1
  keyInd1KeyAdvG0
  keyInd1KeyAdvG0_1
  keyInd1KeyAdvG1
  keyInd1KeyAdvG2
  keyInd1KeyAdvG2_1
  keyInd1KeyAdvG0_eq
  keyInd1KeyAdvG1_eq_G2
  ecCollProbKeyInd1Key
  kemCollProbKeyInd1Key
  keyInd1Key_hop_G0_G0_1_le_prob
  keyInd1Key_hop_G2_G2_1_le_prob
)

end SignalPqxdh
