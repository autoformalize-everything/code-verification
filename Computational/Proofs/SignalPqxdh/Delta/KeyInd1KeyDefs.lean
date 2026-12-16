/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta
public import Computational.Proofs.SignalPqxdh.Delta.KeyIndDefs
public import Computational.Proofs.SignalPqxdh.Security.RoKemHop1Key -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# One-Key PQXDH Key Indistinguishability with Imperfect KEM Correctness: Hop Statements

**Checked by Lean.** States the activity-bounded hop obligations for the one-key random-oracle
handshake game `KeyInd1KeyRoAdvantage` (DEV-CLI16, DEV-PQ21) under δ-correct KEMs and assembles
them into `PqxdhKeyIndReductionBoundδ`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security.PqxdhDelta

@[expose] def KI1KeyStopStmt (S : Setup) : Prop :=
  KIStopStmt S

/-- Activity-bounded one-key `G0 -> G3` hop bound parameterized by creation-order `sig` and `shcr`
    reductions. -/
@[expose] def KI1KeyActiveHopG0G3Stmt (S : Setup)
    (sig : (b : QueryBudget) → BoundedAdv (KeyIndAdversary S) b → GapSigEufCmaAdv)
    (shcr : (b : QueryBudget) → BoundedAdv (KeyIndAdversary S) b → KemShCrAdv) : Prop :=
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      let n_id := activeIdCount S b.q_on
      let n_spk := activeSpkCount S b.q_on
      let n_send := activeSendCount S b.q_on
      let n_dh := activeDhCount S b.q_on
      |KeyInd1KeyRoAdvantageReal S P A.1 - keyInd1KeyAdvG3 S P A.1| ≤
        (n_id : ℝ) * GapSigEufCmaReal P P.isValidDhTriple (sig b A) +
        ((n_dh * (n_dh - 1) + n_send * (n_send - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 +
        (n_spk : ℝ) * (n_send : ℝ) * KemShCrReal P (shcr b A) +
        ((n_spk * (n_spk - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 256

/-- Activity-bounded `G3` bound on `keyInd1KeyAdvG3` via `gdh` and `kemDecapsFailureTermActiveReal`. -/
@[expose] def KI1KeyActiveG3BoundStmt (S : Setup)
    (gdh : (b : QueryBudget) → BoundedAdv (KeyIndAdversary S) b → GapDhWithSignAdv) : Prop :=
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    ∀ (δ : ℝ), KemDeltaCorrectReal P δ →
    ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      let n_id := activeIdCount S b.q_on
      let n_spk := activeSpkCount S b.q_on
      let n_opk := activeOpkCount S b.q_on
      let n_send := activeSendCount S b.q_on
      let n_send_opk := activeSendOpkCount S b.q_on
      keyInd1KeyAdvG3 S P A.1 ≤
        2 * (((n_spk : ℝ) * ((n_id : ℝ) + (n_send : ℝ)) +
              (n_id : ℝ) * (n_send : ℝ) +
              (n_opk : ℝ) * (n_send_opk : ℝ)) *
              GapDhWithSignReal P P.isValidDhTriple P.pow8 (gdh b A)) +
        kemDecapsFailureTermActiveReal S b.q_on δ

/-- Assembles `KI1KeyActiveHopG0G3Stmt` and `KI1KeyActiveG3BoundStmt` into
    `PqxdhKeyIndReductionBoundδ`. -/
theorem pqxdh_1key_key_ind_active_withδ_of_hops (S : Setup)
    (sig : (b : QueryBudget) → BoundedAdv (KeyIndAdversary S) b → GapSigEufCmaAdv)
    (shcr : (b : QueryBudget) → BoundedAdv (KeyIndAdversary S) b → KemShCrAdv)
    (gdh : (b : QueryBudget) → BoundedAdv (KeyIndAdversary S) b → GapDhWithSignAdv)
    (hHop : KI1KeyActiveHopG0G3Stmt S sig shcr)
    (hG3 : KI1KeyActiveG3BoundStmt S gdh) :
    PqxdhKeyIndReductionBoundδ S { sig := sig, shcr := shcr, gdh := gdh } := by
  intro P hP δ hδ b A
  have h03 := hHop P hP b A
  have h3 := hG3 P hP (min δ 1).toReal hδ.min_one_real b A
  dsimp only at h03 h3
  have hNonneg : 0 ≤ KeyInd1KeyRoAdvantageReal S P A.1 := ENNReal.toReal_nonneg
  have hG3_nonneg : 0 ≤ keyInd1KeyAdvG3 S P A.1 := ENNReal.toReal_nonneg
  have htri := abs_sub_le (KeyInd1KeyRoAdvantageReal S P A.1) (keyInd1KeyAdvG3 S P A.1) 0
  rw [sub_zero, abs_of_nonneg hNonneg, sub_zero, abs_of_nonneg hG3_nonneg] at htri
  have hReal : (KeyInd1KeyRoAdvantage S P A.1).toReal ≤
      pqxdhKeyIndAdvantageBoundActiveδReal S b.q_on (min δ 1).toReal
        (GapSigEufCma P P.isValidDhTriple (sig b A)).toReal
        (KemShCr P (shcr b A)).toReal
        (GapDhWithSign P P.isValidDhTriple P.pow8 (gdh b A)).toReal := by
    simp only [KeyInd1KeyRoAdvantageReal, GapSigEufCmaReal, KemShCrReal, GapDhWithSignReal] at h03 h3 htri
    unfold pqxdhKeyIndAdvantageBoundActiveδReal pqxdhKeyIndBoundActiveReal
    dsimp only
    set_option exponentiation.threshold 512 in
    linarith
  have hd : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
  have hOfReal := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_toReal (KeyInd1KeyRoAdvantage_ne_top S P A.1),
    ofReal_pqxdhKeyIndAdvantageBoundActiveδReal S b.q_on hd
      (GapSigEufCma_ne_top P P.isValidDhTriple (sig b A))
      (KemShCr_ne_top P (shcr b A))
      (GapDhWithSign_ne_top P P.isValidDhTriple P.pow8 (gdh b A))] at hOfReal
  exact hOfReal.trans (pqxdhKeyIndAdvantageBoundActiveδ_mono_δ (min_le_left δ 1))

end Proofs.SignalPqxdh.Security.PqxdhDelta
