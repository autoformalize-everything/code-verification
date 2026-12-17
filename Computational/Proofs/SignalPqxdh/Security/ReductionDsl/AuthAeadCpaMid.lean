/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.RedProg2Sim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaShallow -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaLeaves
import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.GameHop.Swap
import Computational.Proofs.SignalPqxdh.Security.AuthHopInterface
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops1to3
import Computational.Proofs.SignalPqxdh.Security.CollisionsA
import Computational.Proofs.SignalPqxdh.Security.CollisionsB
import Computational.Proofs.SignalPqxdh.Security.SigHopA

/-!
# Shallow Runner Characterization for the `AeadIndCpa` Reduction

Relates the shallow `aeadCpaReductionAuthFixed` stage runners to the generic
`TwoStageCostedReduction` runners and proves experiment-level congruence `aeadIndCpaExp_congr`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthAead

open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open SignalPqxdh.Security.ReductionDsl.AuthPrf
open OracleSpec OracleComp

@[expose] def Gcpa {S : Setup} :
    Option (Bytes × Bytes × Bytes) ×
      RedProg2State (authSpec S) Bool (AuthCpaPausePayload S) (AuthHybridStateFixed S) →
    AuthCpaPauseResult S Bool
  | (_, .done a h) => .done a h
  | (some c, .paused _ p h k) => .paused c.1 c.2.1 c.2.2 p h k
  | (none, .paused _ p h k) => .paused p.ad p.m0 p.m1 p h k

set_option hygiene false in
set_option linter.unusedSimpArgs false in
local macro "cpa_stepUntil_body" fn:ident stepMid:ident : tactic => `(tactic| (
  refine stepUntilPauseFuel_char false ($stepMid S idx) _ (fun mx fuel h => $fn idx S false mx fuel h)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ => by
      simp only [stepUntilAuthCpaChallengeFixedPrim, cpaStepUntilChallengeSlotPrim]
      rw [OracleComp.construct_query_bind]
      rfl)
    (fun _ _ _ => by
      simp only [stepUntilAuthCpaChallengeFixedPrim, cpaStepUntilChallengeSlotPrim]
      rw [OracleComp.construct_query_bind]
      rfl)
    (fun gq _ _ _ => ?_) mx fuel _
  simp only [stepUntilAuthCpaChallengeFixedPrim, cpaStepUntilChallengeSlotPrim]; rw [OracleComp.construct_query_bind]
  cases gq
  case sendOPK | sendNoOPK =>
    simp only [stepMidCpa, stepMidCpaSlot, cpaSendShOpk, cpaSendShNoOpk, cpaSendSlotShOpk, cpaSendSlotShNoOpk]; split
    · simp only [map_pure, pure_bind]; rfl
    · rw [bind_map_left]; exact bind_congr fun x => by rcases x with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> rfl
  all_goals simp only [stepMidCpa, stepMidCpaSlot]; rw [bind_map_left]))

theorem stepUntilCpa_eq (S : Setup) (idx : Nat) (mx : OracleComp (unifSpec + authSpec S) Bool)
    (fuel : Nat) (hst : AuthHybridStateFixed S) :
    stepUntilAuthCpaChallengeFixedPrim idx S false mx fuel hst =
      Gcpa <$> stepUntilPauseFuel false (stepMidCpa S idx) mx fuel hst := by
  cpa_stepUntil_body stepUntilAuthCpaChallengeFixedPrim stepMidCpa

/-- Two `AeadIndCpaAdv` adversaries whose `choose` stages are pushforwards of a common computation
    agreeing on `I`-leaves and whose `dist` stages agree on the mapped states induce equal experiments. -/
theorem aeadIndCpaExp_congr (P : Primitives) (A B : AeadIndCpaAdv) {α : Type}
    (m : OracleComp PrimBaseSpec α) (I : α → Prop) (hm : HoldsOnLeaves I m)
    (FA : α → Bytes × Bytes × Bytes × A.State) (FB : α → Bytes × Bytes × Bytes × B.State)
    (hA : A.choose = FA <$> m) (hB : B.choose = FB <$> m)
    (hOut : ∀ x, I x → (FB x).1 = (FA x).1 ∧ (FB x).2.1 = (FA x).2.1 ∧ (FB x).2.2.1 = (FA x).2.2.1)
    (hDist : ∀ x, I x → ∀ c, B.dist (FB x).2.2.2 c = A.dist (FA x).2.2.2 c) :
    aeadIndCpaExp P B = aeadIndCpaExp P A := by
  unfold aeadIndCpaExp
  refine bind_congr fun _ => bind_congr fun _ => ?_
  rw [hA, hB, simulateQ_map, simulateQ_map, bind_map_left, bind_map_left]
  refine (SignalPqxdh.Security.ReductionDsl.HoldsOnLeaves.simulateQ (primBaseImpl P) ⟨hm.bind_congr⟩).bind_congr _ _
    fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := hOut x hx
  have h4 := hDist x hx
  rcases hFA : FA x with ⟨_, _, _, _⟩
  rcases hFB : FB x with ⟨_, _, _, _⟩
  rw [hFA, hFB] at h1 h2 h3 h4
  simp only at h1 h2 h3 h4
  subst h1 h2 h3
  simp only [h4]

theorem finalizeAuthFixedPrim_true_eq (S : Setup) (b' : Bool) (st : AuthHybridState S)
    (hw : st.base.hasWonAuth = false) :
    AuthSubHops1to3.finalizeAuthFixedPrim S true b' st = finalizeAeadCpaGameNoAuthPrim S b' st := by
  simp only [AuthSubHops1to3.finalizeAuthFixedPrim, finalizeAeadCpaGameNoAuthPrim, hw,
    Bool.false_eq_true, ↓reduceIte, AuthSubHops1to3.allHonestEcPksAuthPrim, allHonestEcPksAuthPrim,
    AuthSubHops1to3.hasBadKemShCrRecordsPure, hasBadKemShCrRecordsPure,
    AuthSubHops1to3.allChallengedCleanPure, allChallengedCleanPure, beq_true, authSubHops1to3_mapMPrim_eq]; rfl

abbrev CpaSlotPI (S : Setup) (idx : Nat) :
    Nat → (Bytes × Bytes × Bytes) → AuthCpaPausePayload S → CpaSlotSt S → Prop :=
  fun n c p sh => CpaSlotPauseInv idx n c p sh

theorem cpaSlotSendResToStep_leaf (S : Setup) (idx n : Nat) (x : CpaSlotSendRes S)
    (hx : CpaSlotSendLeaf idx n x) :
    PreStepInvP (R := AuthResponse) (fun n sh => CpaSlotInv n sh) (CpaSlotPI S idx) n
      (cpaSlotSendResToStep x) := by
  rcases x with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> exact hx

theorem stepMidCpaSlot_leaves (S : Setup) (idx n : Nat) (q : AuthQuery S)
    (shst : CpaSlotSt S) (hI : CpaSlotInv n shst) :
    HoldsOnLeaves (PreStepInvP (fun n sh => CpaSlotInv n sh) (CpaSlotPI S idx) n)
      (stepMidCpaSlot S idx q shst) := by
  cases q
  case sendOPK | sendNoOPK =>
    simp only [stepMidCpaSlot, cpaSendSlotShOpk, cpaSendSlotShNoOpk]
    split
    · exact HoldsOnLeaves.pure (hI.mono (Nat.le_succ n))
    · exact HoldsOnLeaves.map _
        (cpaTryPauseSendSlotPrim_leaves S true idx n _ _ _ _ _ shst hI).toHoldsOnLeaves
        (fun x hx => cpaSlotSendResToStep_leaf S idx n x hx)
  all_goals
    exact HoldsOnLeaves.map _
      (stepAuthCpaNonSendPrim_ideal_leaves S n _ shst.2 hI.inv hI.ideal_le).toHoldsOnLeaves
      (fun _ ⟨hinv, hideal⟩ => ⟨hinv, hideal, Nat.le_trans hI.slot_le (Nat.le_succ n)⟩)

@[expose] def GcpaSlot {S : Setup} :
    Option (Bytes × Bytes × Bytes) ×
      RedProg2State (authSpec S) Bool (AuthCpaPausePayload S) (CpaSlotSt S) →
    CpaSlotPauseRes S Bool
  | (_, .done a sh) => .done a sh
  | (some c, .paused _ p sh k) => .paused c.1 c.2.1 c.2.2 p sh k
  | (none, .paused _ p sh k) => .paused p.ad p.m0 p.m1 p sh k

theorem stepUntilCpaSlot_eq (S : Setup) (idx : Nat)
    (mx : OracleComp (unifSpec + authSpec S) Bool) (fuel : Nat) (shst : CpaSlotSt S) :
    cpaStepUntilChallengeSlotPrim idx S false mx fuel shst =
      GcpaSlot <$> stepUntilPauseFuel false (stepMidCpaSlot S idx) mx fuel shst := by
  cpa_stepUntil_body cpaStepUntilChallengeSlotPrim stepMidCpaSlot

theorem runWithPrimStepFuelSlot_eq (S : Setup) (idx : Nat)
    (mx : OracleComp (unifSpec + authSpec S) Bool) (fuel : Nat) (shst : CpaSlotSt S) :
    runWithPrimStepFuel false (cpaStepCutoffSlotPrim idx S) mx fuel shst =
      runWithFuelPrim false (cpaStepCutoffSlotPrim idx S) mx fuel shst := by
  have := runWithFuelPrim_char false (cpaStepCutoffSlotPrim idx S) id
    (fun mx fuel sh => runWithPrimStepFuel false (cpaStepCutoffSlotPrim idx S) mx fuel sh)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ => by simp only [runWithPrimStepFuel]; rw [OracleComp.construct_query_bind]; rfl)
    (fun _ _ _ => by simp only [runWithPrimStepFuel]; rw [OracleComp.construct_query_bind]; rfl)
    (fun _ _ _ _ => by simp only [runWithPrimStepFuel]; rw [OracleComp.construct_query_bind])
    mx fuel shst
  rw [this, id_map]

end SignalPqxdh.Security.ReductionDsl.AuthAead
