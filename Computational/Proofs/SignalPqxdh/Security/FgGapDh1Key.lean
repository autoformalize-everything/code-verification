/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyA
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhCoupling -- proof-setup: allow-public-import
public import Computational.Specifications.Assumptions.KeyInd1KeyRo
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import VCVio.CryptoFoundations.SecExp.Measure
import ProofLib.Solvers
public import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyPre -- proof-setup: allow-public-import

/-!
# One-Key Hop 4: Lazy-Cache Coupling and `GapDhWithSign` Union Bound

**Checked by Lean.** Combines the four per-slot one-key `GapDhWithSign` leg bounds (Cases A, B, C,
and D) with the one-key `G3 -> G3.5` lazy-cache coupling to bound `keyIndAdvG3_1Key`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.FgGapDh SignalPqxdh.Security.FgGapDh1Key
open Proofs.SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh.Ik
open Proofs.SignalPqxdh.Security.FgGapDh.Opk
open Proofs.SignalPqxdh.Security.FgGapDh1Key

namespace Proofs.SignalPqxdh.Security

/-! ## Index-Averaging and Four-Leg Union Bound -/

/-- Four-leg union bound on `runKeyIndFgSim1Key`. -/
theorem prob_badKeyIndFgAny4_1Key_le_gapDhWithSign (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (KeyIndAdversary S) b) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgAny4 P b.q_ro x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
      ((S.N_spk_tot : ℝ) * ((S.N_id : ℝ) + (S.N_send_tot : ℝ)) +
        (S.N_id : ℝ) * (S.N_send_tot : ℝ) +
        (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdv4 S b A) := by
  have hU := prob_badKeyIndFgAny4_le_sum P b.q_ro (runKeyIndFgSim1Key S P A.1) (fun x => x.2.2.base) (fun x => x.2.2.advRoLog)
  have h1 := Finset.sum_le_sum (s := Finset.range S.N_id) fun u hu =>
    Finset.sum_le_sum (s := Finset.range S.N_spk_tot) fun j hj =>
      prob_badKeyIndFgDh1At_1Key_le_gapDhWithSign S b P hP A u hu j hj
  have h3 := Finset.sum_le_sum (s := Finset.range S.N_send_tot) fun s hs =>
    Finset.sum_le_sum (s := Finset.range S.N_spk_tot) fun j hj =>
      prob_badKeyIndFgDh3At_1Key_le_gapDhWithSign S b P hP A s hs j hj
  have h2 := Finset.sum_le_sum (s := Finset.range S.N_send_tot) fun s hs =>
    Finset.sum_le_sum (s := Finset.range S.N_id) fun k hk =>
      prob_badKeyIndFgDh2At_1Key_le_gapDhWithSign S b P hP A s hs k hk
  have h4 := Finset.sum_le_sum (s := Finset.range S.N_send_opk_tot) fun s hs =>
    Finset.sum_le_sum (s := Finset.range S.N_opk_tot) fun o ho =>
      prob_badKeyIndFgDh4At_1Key_le_gapDhWithSign S b P hP A s
        (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.le_add_right _ _))) o ho
  have hDist : 𝒟[gapDhWithSignExp P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdv4 S b A)] =
      𝒟[FgGapDh.sampleIndexRange (fgTotalIndexCount S) >>= fun idx =>
        gapDhWithSignExp P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdvAtFlat idx S b A)] := by
    have hStep1 : gapDhWithSignExp P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdv4 S b A) =
        (sampleScalar32 >>= fun u => sampleScalar32 >>= fun v =>
          FgGapDh.sampleIndexRange (fgTotalIndexCount S) >>= fun idx =>
            simulateQ (gapDhWithSignFullImpl P u P.isValidDhTriple)
              (fgKeyInd1KeyGapDhRunAtFlat idx S b A (P.x25519Base u) (P.x25519Base v)) >>=
              fun Z => pure (P.pow8 Z == P.pow8 (P.x25519 u (P.x25519Base v)))) := by
      unfold gapDhWithSignExp fgKeyInd1KeyGapDhAdv4
      congr 1; ext u; congr 1; ext v
      change (simulateQ (gapDhWithSignFullImpl P u P.isValidDhTriple)
          (unifGdhSign (FgGapDh.sampleIndexRange (fgTotalIndexCount S)) >>= fun idx =>
            fgKeyInd1KeyGapDhRunAtFlat idx S b A (P.x25519Base u) (P.x25519Base v)) >>= _) = _
      rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_unifGdhSign, bind_assoc]
    rw [hStep1,
      OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun _ _ =>
        OracleComp.evalDist_bind_bind_swap sampleScalar32 (FgGapDh.sampleIndexRange (fgTotalIndexCount S)) _),
      OracleComp.evalDist_bind_bind_swap sampleScalar32 (FgGapDh.sampleIndexRange (fgTotalIndexCount S)) _]
    rfl
  have hSlice : ∀ m n (f : ℕ → GapDhWithSignAdv) (g : ℕ → ℕ → GapDhWithSignAdv),
      (∀ x < m * n, (f x).run = (g (x / n) (x % n)).run) →
      ∑ x ∈ Finset.range (m * n), GapDhWithSignReal P P.isValidDhTriple P.pow8 (f x) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, GapDhWithSignReal P P.isValidDhTriple P.pow8 (g i j) :=
    fun m n f g hEq => by
      rw [← sum_range_mul_div_mod]
      refine Finset.sum_congr rfl fun x hx => ?_
      unfold GapDhWithSignReal GapDhWithSign gapDhWithSignExp; rw [hEq x (Finset.mem_range.mp hx)]
  have hEq :
      (∑ u ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdvAt true u bIdx S b A)) +
      (∑ idx ∈ Finset.range S.N_send_tot, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdvAt false idx bIdx S b A)) +
      (∑ sIdx ∈ Finset.range S.N_send_tot, ∑ kIdx ∈ Finset.range S.N_id,
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdvAtIk sIdx kIdx S b A)) +
      (∑ sIdx ∈ Finset.range S.N_send_opk_tot, ∑ oIdx ∈ Finset.range S.N_opk_tot,
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdvAtOpk sIdx oIdx S b A)) =
      ((S.N_spk_tot : ℝ) * ((S.N_id : ℝ) + (S.N_send_tot : ℝ)) +
        (S.N_id : ℝ) * (S.N_send_tot : ℝ) +
        (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdv4 S b A) := by
    have hRhs :
        ((S.N_spk_tot : ℝ) * ((S.N_id : ℝ) + (S.N_send_tot : ℝ)) +
          (S.N_id : ℝ) * (S.N_send_tot : ℝ) + (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) *
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdv4 S b A) =
        ∑ idx ∈ Finset.range (fgTotalIndexCount S),
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdvAtFlat idx S b A) := by
      unfold GapDhWithSignReal GapDhWithSign
      rw [hDist, ← FgGapDh.mul_toReal_sampleIndexRange_bind_eq_sum_fg (fgTotalIndexCount S)]
      unfold fgTotalIndexCount; push_cast; ring
    rw [hRhs]; unfold fgTotalIndexCount
    set a := S.N_id * S.N_spk_tot; set b' := S.N_send_tot * S.N_spk_tot; set c := S.N_send_tot * S.N_id
    rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
      hSlice S.N_id S.N_spk_tot (fun x => fgKeyInd1KeyGapDhAdvAtFlat x S b A)
        (fun u j => fgKeyInd1KeyGapDhAdvAt true u j S b A)
        (fun x hx => funext₂ fun _ _ => by simp [fgKeyInd1KeyGapDhAdvAtFlat, fgKeyInd1KeyGapDhAdvAt, fgKeyInd1KeyGapDhRunAtFlat, hx]),
      hSlice S.N_send_tot S.N_spk_tot (fun x => fgKeyInd1KeyGapDhAdvAtFlat (a + x) S b A)
        (fun i j => fgKeyInd1KeyGapDhAdvAt false i j S b A)
        (fun x hx => funext₂ fun _ _ => by
          dsimp only [fgKeyInd1KeyGapDhAdvAtFlat, fgKeyInd1KeyGapDhAdvAt, fgKeyInd1KeyGapDhRunAtFlat]
          rw [ite_eq_right (by bound_solve), ite_eq_left (by bound_solve), Nat.add_sub_cancel_left]),
      hSlice S.N_send_tot S.N_id (fun x => fgKeyInd1KeyGapDhAdvAtFlat (a + b' + x) S b A)
        (fun i j => fgKeyInd1KeyGapDhAdvAtIk i j S b A)
        (fun x hx => funext₂ fun _ _ => by
          dsimp only [fgKeyInd1KeyGapDhAdvAtFlat, fgKeyInd1KeyGapDhAdvAtIk, fgKeyInd1KeyGapDhRunAtFlat]
          rw [ite_eq_right (by bound_solve), ite_eq_right (by bound_solve), ite_eq_left (by bound_solve), Nat.add_sub_cancel_left]),
      hSlice S.N_send_opk_tot S.N_opk_tot (fun x => fgKeyInd1KeyGapDhAdvAtFlat (a + b' + c + x) S b A)
        (fun i j => fgKeyInd1KeyGapDhAdvAtOpk i j S b A)
        (fun x _ => funext₂ fun _ _ => by
          dsimp only [fgKeyInd1KeyGapDhAdvAtFlat, fgKeyInd1KeyGapDhAdvAtOpk, fgKeyInd1KeyGapDhRunAtFlat]
          rw [ite_eq_right (by bound_solve), ite_eq_right (by bound_solve), ite_eq_right (by bound_solve), Nat.add_sub_cancel_left])]
  linarith

/-! ## One-Key `ShCr` Simulation and `G3` Game -/

private theorem query_initPrin_or_ne {S : Setup} (q : KeyIndQuery S) :
    (∃ u, q = .initPrin u) ∨ (∀ u, q ≠ .initPrin u) := by
  cases q with | initPrin u => exact Or.inl ⟨u, rfl⟩ | _ => exact Or.inr fun _ h => by cases h

private theorem simulateQ_map_state {S : Setup} {α σ₁ σ₂ : Type} (f : σ₁ → σ₂)
    (impl1 : QueryImpl (keyIndSpec S) (StateT σ₁ ProbComp))
    (impl2 : QueryImpl (keyIndSpec S) (StateT σ₂ ProbComp))
    (hStep : ∀ q st, Prod.map id f <$> (impl1 q).run st = (impl2 q).run (f st))
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (st : σ₁) :
    let uL1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₁ ProbComp)
    let uL2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp)
    Prod.map id f <$> (simulateQ (uL1 + impl1) oa).run st = (simulateQ (uL2 + impl2) oa).run (f st) := by
  intro uL1 uL2
  induction oa using OracleComp.inductionOn generalizing st with
  | pure _ => simp [simulateQ_pure, StateT.run_pure, Prod.map]
  | query_bind q oa ih =>
    cases q with
    | inl _ =>
      dsimp only [uL1, uL2]; rw [simulateQ_run_query_inl, simulateQ_run_query_inl, map_bind]
      congr 1; funext u; exact ih u st
    | inr gq =>
      dsimp only [uL1, uL2]
      rw [simulateQ_run_query_inr, simulateQ_run_query_inr, map_bind, ← hStep gq st, bind_map_left]
      congr 1; funext y; exact ih y.1 y.2

@[expose] def pqxdhKeyIndShCrImpl1Key (checkG2 : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndShCrState S) ProbComp)
  | .initPrin u => liftKeyIndShCrBase (pqxdhKeyIndImpl1KeyReal S P (.initPrin u))
  | q => pqxdhKeyIndShCrImpl checkG2 S P q

theorem pqxdhKeyIndShCrImpl1Key_eq_of_ne_initPrin (checkG2 : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (hNe : ∀ u, q ≠ .initPrin u) :
    pqxdhKeyIndShCrImpl1Key checkG2 S P q = pqxdhKeyIndShCrImpl checkG2 S P q := by
  cases q with | initPrin u => exact absurd rfl (hNe u) | _ => rfl

@[expose] def runKeyIndShCrSim1Key (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ProbComp (Bool × Bool × KeyIndShCrState S) := do
  let secb ← $ᵗ Bool
  let initSt : KeyIndShCrState S := { base := KeyIndState.empty S secb }
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndShCrState S) ProbComp) + pqxdhKeyIndShCrImpl1Key false S P
  let (b', finalHst) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalHst)

/-- One-key `G3` experiment: runs `runKeyIndShCrSim1Key` and applies `finalizeKeyIndG3`. -/
@[expose] def keyIndExpG3_1Key (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ProbComp Bool := do
  let (secb, b', finalHst) ← runKeyIndShCrSim1Key S P A
  finalizeKeyIndG3 S P secb b' finalHst

@[expose] noncomputable def keyIndAdvG3_1Key (S : Setup) (P : Primitives) (A : KeyIndAdversary S) : ℝ :=
  (𝒟[keyIndExpG3_1Key S P A].boolBias).toReal

/-! ## `advRoLog` Extension and `secb`-Branch Decomposition -/

@[expose] def pqxdhKeyIndAdvG3Impl1Key (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndAdvCutoffState S) ProbComp)
  | .roQuery sec =>
    StateT.mk fun hst => do
      let (r, shCr') ← (pqxdhKeyIndShCrImpl1Key false S P (.roQuery sec)).run hst.shCr
      return (r, { shCr := shCr', advRoLog := sec :: hst.advRoLog })
  | q => liftKeyIndAdvShCr (pqxdhKeyIndShCrImpl1Key false S P q)

private theorem pqxdhKeyIndAdvG3Impl1Key_eq_of_ne_initPrin (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (hNe : ∀ u, q ≠ .initPrin u) :
    pqxdhKeyIndAdvG3Impl1Key S P q = pqxdhKeyIndAdvG3Impl S P q := by
  cases q with | initPrin u => exact absurd rfl (hNe u) | _ => rfl

private theorem pqxdhKeyIndAdvG3Impl1Key_shCr {S : Setup} (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndAdvCutoffState S) :
    Prod.map id KeyIndAdvCutoffState.shCr <$> ((pqxdhKeyIndAdvG3Impl1Key S P q).run hst) =
      (pqxdhKeyIndShCrImpl1Key false S P q).run hst.shCr := by
  cases q with
  | roQuery _ => simp [pqxdhKeyIndAdvG3Impl1Key, StateT.run_mk, Prod.map]
  | _ => exact liftKeyIndAdvShCr_shCr _ hst

@[expose] def runKeyIndAdvG3Sim1Key (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ProbComp (Bool × Bool × KeyIndAdvCutoffState S) := do
  let secb ← $ᵗ Bool
  let initSt : KeyIndAdvCutoffState S :=
    { shCr := { base := KeyIndState.empty S secb }, advRoLog := [] }
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvG3Impl1Key S P
  let (b', finalHst) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalHst)

theorem runKeyIndAdvG3Sim1Key_shCr (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    Prod.map id (Prod.map id KeyIndAdvCutoffState.shCr) <$> runKeyIndAdvG3Sim1Key S P A =
      runKeyIndShCrSim1Key S P A := by
  unfold runKeyIndAdvG3Sim1Key runKeyIndShCrSim1Key; rw [map_bind]; congr 1; funext secb; dsimp only
  have hSim := simulateQ_map_state KeyIndAdvCutoffState.shCr
    (pqxdhKeyIndAdvG3Impl1Key S P) (pqxdhKeyIndShCrImpl1Key false S P)
    (pqxdhKeyIndAdvG3Impl1Key_shCr P) A.run
    { shCr := { base := KeyIndState.empty S secb }, advRoLog := [] }
  dsimp only at hSim; rw [← hSim, bind_map_left]
  simp [Prod.map, map_eq_bind_pure_comp, bind_assoc]

theorem runKeyIndAdvG3Sim1Key_toFg (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    Prod.map id (Prod.map id KeyIndAdvCutoffState.toFg) <$> runKeyIndAdvG3Sim1Key S P A =
      runKeyIndFgSim1Key S P A := by
  unfold runKeyIndAdvG3Sim1Key runKeyIndFgSim1Key KeyIndFgCutoffState.empty
  rw [map_bind]; congr 1; funext secb; dsimp only
  have hStep : ∀ q hst, Prod.map id KeyIndAdvCutoffState.toFg <$> ((pqxdhKeyIndAdvG3Impl1Key S P q).run hst) =
      (pqxdhKeyIndFgImpl1Key S P q).run hst.toFg := fun q hst => by
    rcases query_initPrin_or_ne q with ⟨u, rfl⟩ | hNe
    · simp [pqxdhKeyIndAdvG3Impl1Key, pqxdhKeyIndFgImpl1Key, liftKeyIndAdvShCr, pqxdhKeyIndShCrImpl1Key,
        liftKeyIndShCrBase, liftFgBase, StateT.run_mk, KeyIndAdvCutoffState.toFg, Prod.map,
        map_eq_bind_pure_comp, bind_assoc]
    · have hFg : pqxdhKeyIndFgImpl1Key S P q = pqxdhKeyIndFgImpl S P q := by
        cases q with | initPrin u => exact absurd rfl (hNe u) | _ => rfl
      rw [pqxdhKeyIndAdvG3Impl1Key_eq_of_ne_initPrin S P q hNe, hFg]
      exact pqxdhKeyIndAdvG3Impl_toFg P q hst
  have hSim := simulateQ_map_state KeyIndAdvCutoffState.toFg
    (pqxdhKeyIndAdvG3Impl1Key S P) (pqxdhKeyIndFgImpl1Key S P) hStep A.run
    { shCr := { base := KeyIndState.empty S secb }, advRoLog := [] }
  dsimp only [KeyIndAdvCutoffState.toFg] at hSim; rw [← hSim, bind_map_left]
  simp [Prod.map, KeyIndAdvCutoffState.toFg, map_eq_bind_pure_comp, bind_assoc]

theorem badKeyIndFgAny_runKeyIndAdvG3Sim1Key_eq_runKeyIndFgSim1Key
    (S : Setup) (P : Primitives) (maxLen : ℕ) (A : KeyIndAdversary S) :
    (runKeyIndAdvG3Sim1Key S P A >>= fun x =>
      pure (badKeyIndFgAny4 P maxLen x.2.2.shCr.base x.2.2.advRoLog)) =
    (runKeyIndFgSim1Key S P A >>= fun x =>
      pure (badKeyIndFgAny4 P maxLen x.2.2.base x.2.2.advRoLog)) := by
  rw [← runKeyIndAdvG3Sim1Key_toFg S P A, bind_map_left]; rfl

@[expose] def keyIndAdvG3Branch1Key (secb : Bool) (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ProbComp Bool := do
  let initSt : KeyIndAdvCutoffState S :=
    { shCr := { base := KeyIndState.empty S secb }, advRoLog := [] }
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvG3Impl1Key S P
  let (b', finalHst) ← (simulateQ impl A.run).run initSt
  finalizeKeyIndG3Post S P b' finalHst.shCr

def pqxdhKeyIndAdvTestImpl1Key (testReal : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndAdvCutoffState S) ProbComp)
  | .testSession sid =>
    liftKeyIndAdvShCr (liftKeyIndShCrBase (runKeyIndTestSession testReal S sid))
  | q => pqxdhKeyIndAdvG3Impl1Key S P q

private theorem pqxdhKeyIndAdvTestImpl1Key_eq_of_ne_initPrin (testReal : Bool) (S : Setup)
    (P : Primitives) (q : KeyIndQuery S) (hNe : ∀ u, q ≠ .initPrin u) :
    pqxdhKeyIndAdvTestImpl1Key testReal S P q = pqxdhKeyIndAdvTestImpl testReal S P q := by
  cases q with | initPrin u => exact absurd rfl (hNe u) | _ => rfl

private theorem pqxdhKeyIndImpl1KeyReal_initPrin_comm {S : Setup} (P : Primitives)
    (u : Fin S.N_id) (f : KeyIndState S → KeyIndState S) (st : KeyIndState S)
    (hPrin : (f st).principals = st.principals)
    (hCons : ∀ e, f { st with principals := (u.val, e) :: st.principals } =
      { f st with principals := (u.val, e) :: (f st).principals }) :
    (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)).run (f st) =
      Prod.map id f <$> (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)).run st := by
  unfold pqxdhKeyIndImpl1KeyReal; simp only [StateT.run_bind, StateT.run_get, pure_bind, hPrin]
  split_ifs <;> simp [StateT.run_pure, StateT.run_set, StateT.run_monadLift,
    Prod.map, map_eq_bind_pure_comp, bind_assoc, hCons, hPrin]

theorem simulateQ_pqxdhKeyIndAdvG3Impl1Key_withSecbAdv {S : Setup} {α : Type}
    (b : Bool) (P : Primitives) (oa : OracleComp (unifSpec + keyIndSpec S) α)
    (hst : KeyIndAdvCutoffState S) :
    let fullAdv := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvG3Impl1Key S P
    let fullTest := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvTestImpl1Key b S P
    ((simulateQ fullAdv oa).run (withSecbAdv b hst)) =
      Prod.map id (withSecbAdv b) <$> ((simulateQ fullTest oa).run hst) :=
  (simulateQ_map_state (withSecbAdv b) (pqxdhKeyIndAdvTestImpl1Key b S P)
    (pqxdhKeyIndAdvG3Impl1Key S P) (fun q s => by
      symm; rcases query_initPrin_or_ne q with ⟨u, rfl⟩ | hNe
      · exact liftKeyIndAdvShCr_withSecbAdv b (pqxdhKeyIndShCrImpl1Key false S P (.initPrin u)) s
          (liftShCrBase_withSecbShCr b (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)) s.shCr
            (pqxdhKeyIndImpl1KeyReal_initPrin_comm P u (withSecbBase b) s.shCr.base rfl fun _ => rfl))
      · rw [pqxdhKeyIndAdvG3Impl1Key_eq_of_ne_initPrin S P q hNe,
          pqxdhKeyIndAdvTestImpl1Key_eq_of_ne_initPrin b S P q hNe]
        exact pqxdhKeyIndAdvG3Impl_withSecbAdv_eq_testImpl b S P q s) oa hst).symm

theorem keyIndAdvG3_1Key_eq_abs_sub_branch (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    keyIndAdvG3_1Key S P A =
      |(𝒟[keyIndAdvG3Branch1Key true S P A] {true}).toReal -
       (𝒟[keyIndAdvG3Branch1Key false S P A] {true}).toReal| := by
  have hBr : 𝒟[keyIndExpG3_1Key S P A] = 𝒟[do
      let secb ← ($ᵗ Bool : ProbComp Bool)
      let z ← if secb then keyIndAdvG3Branch1Key true S P A else keyIndAdvG3Branch1Key false S P A
      return (secb == z)] := by
    unfold keyIndExpG3_1Key; rw [← runKeyIndAdvG3Sim1Key_shCr S P A, bind_map_left]
    unfold runKeyIndAdvG3Sim1Key keyIndAdvG3Branch1Key; simp only [bind_assoc, pure_bind]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun secb _ => ?_
    cases secb <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.map]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨b', finalHst⟩ _ => ?_
      exact evalDist_finalizeKeyIndG3_eq_post_beq S P _ b' finalHst.shCr
  unfold keyIndAdvG3_1Key
  rw [hBr, evalDist_boolBias_bind_uniformBool, Measure.toReal_boolDist]

/-! ## Lazy-Cache Implementation and Coupling -/

private def tagStepView1Key (testReal : Bool) (S : Setup) (P : Primitives) (q : KeyIndQuery S)
    (adv : KeyIndAdvCutoffState S) : ProbComp (LazyPost × KeyIndAdvCutoffState S) :=
  match q with
  | .initPrin u => do
    let (r, adv') ← (pqxdhKeyIndAdvG3Impl1Key S P (.initPrin u)).run adv
    return (.done r, adv')
  | q => tagStepView testReal S P q adv

private theorem tagStepView1Key_eq_of_ne_initPrin (testReal : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (hNe : ∀ u, q ≠ .initPrin u) :
    tagStepView1Key testReal S P q = tagStepView testReal S P q := by
  cases q with | initPrin u => exact absurd rfl (hNe u) | _ => rfl

/-- One-key lazy/pre-warmed tagged `KeyInd` oracle implementation on `KeyIndLazyState S`. -/
def pqxdhKeyIndAdvTagImpl1Key (eagerRoHonest eagerRand testReal : Bool)
    (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndLazyState S) ProbComp) :=
  mkLazyKeyIndImpl eagerRoHonest eagerRand S (tagStepView1Key testReal S P)

theorem evalDist_simulateQ_pqxdhKeyIndAdvTagImpl1Key_true_true_eq_false_false
    {S : Setup} {α : Type} (testReal : Bool) (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α)
    {obs : α × KeyIndLazyState S → ProbComp Bool}
    (hObsRand : (randLens S).IsInvariant obs) (hObsRo : (roLens S).IsInvariant obs)
    (lst : KeyIndLazyState S) :
    let full11 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndLazyState S) ProbComp) + pqxdhKeyIndAdvTagImpl1Key true true testReal S P
    let full00 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndLazyState S) ProbComp) + pqxdhKeyIndAdvTagImpl1Key false false testReal S P
    𝒟[(_root_.simulateQ full11 oa).run lst >>= obs] =
      𝒟[(_root_.simulateQ full00 oa).run lst >>= obs] :=
  evalDist_simulateQ_mkLazyKeyIndImpl_true_true_eq_false_false (tagStepView1Key testReal S P)
    oa hObsRand hObsRo lst

private theorem pqxdhKeyIndImpl1KeyReal_initPrin_supp_eq {S : Setup} (P : Primitives)
    (u : Fin S.N_id) (st : KeyIndState S) {y : KeyIndResponse × KeyIndState S}
    (hy : y ∈ support ((pqxdhKeyIndImpl1KeyReal S P (.initPrin u)).run st)) :
    (y.2.sessions, y.2.respSessions, y.2.roCache) = (st.sessions, st.respSessions, st.roCache) := by
  unfold pqxdhKeyIndImpl1KeyReal at hy; dsimp only at hy
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  split_ifs at hy
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
  · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hy
    rcases hy with ⟨_, _, rfl⟩; rfl

theorem evalDist_step_relEagerTag1Key {S : Setup} (testReal : Bool) (P : Primitives)
    (q : KeyIndQuery S) (adv : KeyIndAdvCutoffState S) (lst : KeyIndLazyState S)
    (hRel : RelEagerTag adv lst)
    (k1 : (keyIndSpec S).Range q × KeyIndAdvCutoffState S → ProbComp Bool)
    (k2 : (keyIndSpec S).Range q × KeyIndLazyState S → ProbComp Bool)
    (hk : ∀ r s1' s2', RelEagerTag s1' s2' → 𝒟[k1 (r, s1')] = 𝒟[k2 (r, s2')]) :
    𝒟[(pqxdhKeyIndAdvTestImpl1Key testReal S P q).run adv >>= k1] =
      𝒟[(pqxdhKeyIndAdvTagImpl1Key true true testReal S P q).run lst >>= k2] := by
  rcases query_initPrin_or_ne q with ⟨u, rfl⟩ | hNe
  · rcases hRel with ⟨rfl, hWF⟩
    have hTag : (pqxdhKeyIndAdvTagImpl1Key true true testReal S P (.initPrin u)).run lst =
        ((pqxdhKeyIndAdvG3Impl1Key S P (.initPrin u)).run lst.adv >>=
          fun p => pure (p.1, { lst with adv := p.2 })) := by
      have hCache := liftKeyIndAdvShCr_withAdvRoCache lst.adv.shCr.base.roCache _ (withAdvRoCache [] lst.adv)
        (liftShCrBase_withShCrRoCache lst.adv.shCr.base.roCache _ (withAdvRoCache [] lst.adv).shCr
          (pqxdhKeyIndImpl1KeyReal_initPrin_comm P u (withBaseRoCache lst.adv.shCr.base.roCache)
            (withAdvRoCache [] lst.adv).shCr.base rfl fun _ => rfl))
      have hId : withAdvRoCache lst.adv.shCr.base.roCache (withAdvRoCache [] lst.adv) = lst.adv := rfl
      rw [hId] at hCache
      dsimp only [pqxdhKeyIndAdvTagImpl1Key, mkLazyKeyIndImpl, tagStepView1Key, liftTagView,
        getLazyView, setLazyView, pqxdhKeyIndAdvG3Impl1Key, pqxdhKeyIndShCrImpl1Key, liftKeyIndShCrBase]
      rw [StateT.run_mk, hCache]; simp [runLazyPost, Prod.map, map_eq_bind_pure_comp, bind_assoc]
    have hAdv : (pqxdhKeyIndAdvTestImpl1Key testReal S P (.initPrin u)).run (resolveLazyAdv lst) =
        Prod.map id (fun a => { a with shCr := resolveLazyShCr lst.randCache a.shCr }) <$>
          (pqxdhKeyIndAdvG3Impl1Key S P (.initPrin u)).run lst.adv :=
      liftKeyIndAdvShCr_resolveLazyAdv lst.randCache (liftShCrBase (pqxdhKeyIndImpl1KeyReal S P (.initPrin u))) lst.adv
        (liftShCrBase_resolveLazyShCr lst.randCache _ lst.adv.shCr
          (pqxdhKeyIndImpl1KeyReal_initPrin_comm P u (resolveLazyBase lst.randCache) lst.adv.shCr.base rfl fun _ => rfl))
    rw [hTag, hAdv, bind_map_left, bind_assoc]
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
    have hzBase : (z.1, z.2.shCr.base) ∈ support ((pqxdhKeyIndImpl1KeyReal S P (.initPrin u)).run lst.adv.shCr.base) := by
      have h1 : Prod.map id ShCrState.base <$>
          (Prod.map id KeyIndAdvCutoffState.shCr <$> ((pqxdhKeyIndAdvG3Impl1Key S P (.initPrin u)).run lst.adv)) =
          (pqxdhKeyIndImpl1KeyReal S P (.initPrin u)).run lst.adv.shCr.base := by
        rw [pqxdhKeyIndAdvG3Impl1Key_shCr]
        simp [pqxdhKeyIndShCrImpl1Key, liftKeyIndShCrBase, liftShCrBase_run, Prod.map]
      rw [← h1]; simp only [Functor.map_map, support_map, Set.mem_image]; exact ⟨z, hz, rfl⟩
    have hEq := pqxdhKeyIndImpl1KeyReal_initPrin_supp_eq P u lst.adv.shCr.base hzBase
    injection hEq with hSess hRest; injection hRest with hResp hRo
    refine hk z.1 _ { lst with adv := z.2 } ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hSess, hRo]; exact hWF.sess_ro
    · dsimp only; rw [hSess]; exact hWF.sess_rand
    · dsimp only; rw [hResp, hRo]; exact hWF.resp_ro
    · dsimp only; rw [hResp]; exact hWF.resp_rand
    · dsimp only; rw [hSess, hResp]; exact hWF.rand_len
  · rw [pqxdhKeyIndAdvTestImpl1Key_eq_of_ne_initPrin testReal S P q hNe]
    have hTagEq : pqxdhKeyIndAdvTagImpl1Key true true testReal S P q =
        pqxdhKeyIndAdvTagImpl true true testReal S P q := by
      unfold pqxdhKeyIndAdvTagImpl1Key pqxdhKeyIndAdvTagImpl mkLazyKeyIndImpl
      rw [tagStepView1Key_eq_of_ne_initPrin testReal S P q hNe]
    rw [hTagEq]; exact evalDist_step_relEagerTag testReal P q adv lst hRel k1 k2 hk

theorem evalDist_simulateQ_testImpl1Key_eq_tagImpl1Key_true_true {S : Setup} {α : Type}
    (testReal : Bool) (P : Primitives)
    (obs1 : α × KeyIndAdvCutoffState S → ProbComp Bool)
    (obs2 : α × KeyIndLazyState S → ProbComp Bool)
    (hObs : ∀ a s1 s2, RelEagerTag s1 s2 → 𝒟[obs1 (a, s1)] = 𝒟[obs2 (a, s2)])
    (oa : OracleComp (unifSpec + keyIndSpec S) α)
    (adv : KeyIndAdvCutoffState S) (lst : KeyIndLazyState S) (hRel : RelEagerTag adv lst) :
    let full1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvTestImpl1Key testReal S P
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndLazyState S) ProbComp) + pqxdhKeyIndAdvTagImpl1Key true true testReal S P
    𝒟[(_root_.simulateQ full1 oa).run adv >>= obs1] =
      𝒟[(_root_.simulateQ full2 oa).run lst >>= obs2] :=
  CacheLens.evalDist_simulateQ_eq_of_rel RelEagerTag
    (pqxdhKeyIndAdvTestImpl1Key testReal S P) (pqxdhKeyIndAdvTagImpl1Key true true testReal S P)
    (fun q s1 s2 hR k1 k2 hk => evalDist_step_relEagerTag1Key testReal P q s1 s2 hR k1 k2 hk)
    obs1 obs2 hObs oa adv lst hRel

private theorem evalDist_simulateQ_testImpl1Key_obs_eq_tagImpl1Key_false_false {S : Setup}
    (testReal : Bool) (P : Primitives) (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
    (obs1 : Bool × KeyIndAdvCutoffState S → ProbComp Bool)
    (obs2 : Bool × KeyIndLazyState S → ProbComp Bool)
    (hObs : ∀ a s1 s2, RelEagerTag s1 s2 → 𝒟[obs1 (a, s1)] = 𝒟[obs2 (a, s2)])
    (hRand : (randLens S).IsInvariant obs2) (hRo : (roLens S).IsInvariant obs2) :
    let initTrue : KeyIndAdvCutoffState S :=
      { shCr := { base := KeyIndState.empty S true }, advRoLog := [] }
    let fullTest := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvTestImpl1Key testReal S P
    let full00 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndLazyState S) ProbComp) + pqxdhKeyIndAdvTagImpl1Key false false testReal S P
    𝒟[(_root_.simulateQ fullTest oa).run initTrue >>= obs1] =
      𝒟[(_root_.simulateQ full00 oa).run (KeyIndLazyState.empty S) >>= obs2] := by
  intro initTrue fullTest full00
  rw [evalDist_simulateQ_testImpl1Key_eq_tagImpl1Key_true_true testReal P obs1 obs2 hObs
    oa initTrue (KeyIndLazyState.empty S) (relEagerTag_empty S)]
  exact evalDist_simulateQ_pqxdhKeyIndAdvTagImpl1Key_true_true_eq_false_false testReal P oa
    hRand hRo (KeyIndLazyState.empty S)

theorem evalDist_simulateQ_testImpl1Key_finalizeKeyIndG3_eq_tagImpl1Key_false_false {S : Setup}
    (testReal : Bool) (P : Primitives) (secb : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    let initTrue : KeyIndAdvCutoffState S :=
      { shCr := { base := KeyIndState.empty S true }, advRoLog := [] }
    let fullTest := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvTestImpl1Key testReal S P
    let full00 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndLazyState S) ProbComp) + pqxdhKeyIndAdvTagImpl1Key false false testReal S P
    𝒟[(_root_.simulateQ fullTest oa).run initTrue >>= fun p =>
        finalizeKeyIndG3 S P secb p.1 p.2.shCr] =
      𝒟[(_root_.simulateQ full00 oa).run (KeyIndLazyState.empty S) >>=
        fun p => finalizeKeyIndG3 S P secb p.1 p.2.adv.shCr] :=
  evalDist_simulateQ_testImpl1Key_obs_eq_tagImpl1Key_false_false testReal P oa _ _
    (fun _ _ _ ⟨hEq, _⟩ => by subst hEq; dsimp only [resolveLazyAdv]; rw [finalizeKeyIndG3_resolveLazyShCr])
    (isInvariant_randLens_finalizeKeyIndG3 S P secb) (isInvariant_roLens_finalizeKeyIndG3 S P secb)

theorem evalDist_simulateQ_testImpl1Key_badKeyIndFgAny_eq_tagImpl1Key_false_false {S : Setup}
    (testReal : Bool) (P : Primitives) (maxLen : ℕ)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    let initTrue : KeyIndAdvCutoffState S :=
      { shCr := { base := KeyIndState.empty S true }, advRoLog := [] }
    let fullTest := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndAdvCutoffState S) ProbComp) + pqxdhKeyIndAdvTestImpl1Key testReal S P
    let full00 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndLazyState S) ProbComp) + pqxdhKeyIndAdvTagImpl1Key false false testReal S P
    𝒟[(_root_.simulateQ fullTest oa).run initTrue >>=
        fun p => pure (badKeyIndFgAny4 P maxLen p.2.shCr.base p.2.advRoLog)] =
      𝒟[(_root_.simulateQ full00 oa).run (KeyIndLazyState.empty S) >>=
        fun p => pure (badKeyIndFgAny4 P maxLen p.2.adv.shCr.base p.2.adv.advRoLog)] :=
  evalDist_simulateQ_testImpl1Key_obs_eq_tagImpl1Key_false_false testReal P oa _ _
    (fun _ _ _ ⟨hEq, _⟩ => by subst hEq; dsimp only [resolveLazyAdv, resolveLazyShCr]; rw [badKeyIndFgAny_resolveLazyBase])
    (isInvariant_randLens_badKeyIndFgAny S P maxLen) (isInvariant_roLens_badKeyIndFgAny S P maxLen)

private theorem pqxdhKeyIndAdvG3Impl1Key_run_initPrin {S : Setup} (P : Primitives) (u : Fin S.N_id)
    (adv : KeyIndAdvCutoffState S) :
    (pqxdhKeyIndAdvG3Impl1Key S P (.initPrin u)).run adv =
      ((pqxdhKeyIndImpl1KeyReal S P (.initPrin u)).run adv.shCr.base >>=
        fun p => pure (p.1, { adv with shCr := { adv.shCr with base := p.2 } })) := by
  simp [pqxdhKeyIndAdvG3Impl1Key, liftKeyIndAdvShCr, pqxdhKeyIndShCrImpl1Key,
    liftKeyIndShCrBase, liftShCrBase, StateT.run]; rfl

private theorem validNonTestTagStep_of_tagStepView1Key {S : Setup} (testReal : Bool) (P : Primitives)
    (q : KeyIndQuery S) (hNeTest : ∀ sid, q ≠ .testSession sid) (adv : KeyIndAdvCutoffState S)
    {y : LazyPost × KeyIndAdvCutoffState S} (hy : y ∈ support (tagStepView1Key testReal S P q adv)) :
    ValidNonTestTagStep adv y.1 y.2 := by
  rcases query_initPrin_or_ne q with ⟨u, rfl⟩ | hNe
  · dsimp only [tagStepView1Key] at hy; rw [pqxdhKeyIndAdvG3Impl1Key_run_initPrin] at hy
    simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨⟨r, base'⟩, hBase, rfl⟩
    have hEq := pqxdhKeyIndImpl1KeyReal_initPrin_supp_eq P u adv.shCr.base hBase
    injection hEq with hSess hRest; injection hRest with hResp _
    exact ValidNonTestTagStep.of_eq_lists adv _ r rfl hSess hResp
  · rw [tagStepView1Key_eq_of_ne_initPrin testReal S P q hNe] at hy
    exact validNonTestTagStep_of_tagStepView testReal P q hNeTest adv hy

theorem lazyStop_mono_pqxdhKeyIndAdvTagImpl1Key_false_false {S : Setup}
    (testReal : Bool) (P : Primitives) (q : KeyIndQuery S) (lst : KeyIndLazyState S)
    (hStop : lazyStop lst.adv = true) {y : KeyIndResponse × KeyIndLazyState S}
    (hy : y ∈ support ((pqxdhKeyIndAdvTagImpl1Key false false testReal S P q).run lst)) :
    lazyStop y.2.adv = true := by
  dsimp only [pqxdhKeyIndAdvTagImpl1Key, mkLazyKeyIndImpl, liftTagView, StateT.run_mk] at hy
  simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hy
  rcases hy with ⟨⟨post, adv'⟩, hStep, hRun⟩
  rw [lazyStop_runLazyPost_false_false post (setLazyView adv' lst) hRun]
  have hExt : ViewExtends (getLazyView lst) adv' := by
    by_cases hTest : ∃ sid, q = .testSession sid
    · rcases hTest with ⟨sid, rfl⟩; exact viewExtends_of_tagStepTestSession testReal sid _ hStep
    · exact (validNonTestTagStep_of_tagStepView1Key testReal P q (fun sid h => hTest ⟨sid, h⟩) _ hStep).1
  simpa [setLazyView] using lazyStop_mono_of_viewExtends hExt (by simpa [getLazyView] using hStop)

theorem relCoupled_pqxdhKeyIndAdvTagImpl1Key_false_false_step {S : Setup} (P : Primitives)
    (q : KeyIndQuery S) (lst5 lst6 : KeyIndLazyState S) (hAg : LazyTagCacheAgree lst5 lst6) :
    RelCoupled
      (fun y5 y6 =>
        (y5.1 = y6.1 ∧ LazyTagCacheAgree y5.2 y6.2) ∨
        (lazyStop y5.2.adv = true ∧ lazyStop y6.2.adv = true))
      ((pqxdhKeyIndAdvTagImpl1Key false false false S P q).run lst5)
      ((pqxdhKeyIndAdvTagImpl1Key false false true S P q).run lst6) := by
  by_cases hTest : ∃ sid, q = .testSession sid
  · rcases hTest with ⟨sid, rfl⟩; exact relCoupled_tagStepTestSession P sid lst5 lst6 hAg
  · have hNeTest : ∀ sid, q ≠ .testSession sid := fun sid h => hTest ⟨sid, h⟩
    have hViewEq : tagStepView1Key false S P q (getLazyView lst5) =
        tagStepView1Key true S P q (getLazyView lst5) := by
      cases q with | testSession sid => exact absurd rfl (hNeTest sid) | _ => rfl
    dsimp only [pqxdhKeyIndAdvTagImpl1Key, mkLazyKeyIndImpl, liftTagView, StateT.run_mk]
    simp only [bind_assoc, pure_bind]; rw [← hAg.1, ← hViewEq]
    refine RelCoupled.bind_same (tagStepView1Key false S P q (getLazyView lst5)) fun ⟨post, adv'⟩ hy =>
      relCoupled_runLazyPost_of_validNonTestTagStep lst5 lst6 post adv' hAg
        (validNonTestTagStep_of_tagStepView1Key false P q hNeTest (getLazyView lst5) hy)

/-! ## `ValidTagState` Preservation -/

private theorem validTagStateCore_of_pqxdhKeyIndAdvTagImpl1Key {S : Setup} (P : Primitives)
    (eagerRoHonest eagerRand testReal : Bool) (q : KeyIndQuery S)
    (lst : KeyIndLazyState S) (hCore : ValidTagStateCore P lst.adv)
    {y : KeyIndResponse × KeyIndLazyState S}
    (hy : y ∈ support ((pqxdhKeyIndAdvTagImpl1Key eagerRoHonest eagerRand testReal S P q).run lst)) :
    ValidTagStateCore P y.2.adv ∧
    y.2.adv.advRoLog.length ≤ lst.adv.advRoLog.length + (if isKeyIndRoQuery (.inr q) then 1 else 0) ∧
    y.2.adv.shCr.sendCount ≤ lst.adv.shCr.sendCount + (if isKeyIndSendQuery (.inr q) then 1 else 0) := by
  dsimp only [pqxdhKeyIndAdvTagImpl1Key, mkLazyKeyIndImpl, liftTagView, StateT.run_mk] at hy
  simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hy
  rcases hy with ⟨⟨post, adv'⟩, hView, hyPost⟩
  have hStep : ValidTagStateCore P adv' ∧
      adv'.advRoLog.length ≤ (getLazyView lst).advRoLog.length + (if isKeyIndRoQuery (.inr q) then 1 else 0) ∧
      adv'.shCr.sendCount ≤ (getLazyView lst).shCr.sendCount + (if isKeyIndSendQuery (.inr q) then 1 else 0) := by
    have hCore0 := validTagStateCore_of_withAdvRoCache P [] hCore
    rcases query_initPrin_or_ne q with ⟨u, rfl⟩ | hNe
    · dsimp only [tagStepView1Key] at hView; rw [pqxdhKeyIndAdvG3Impl1Key_run_initPrin] at hView
      simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hView
      rcases hView with ⟨⟨_, st1⟩, hSt1, _, rfl⟩
      simp only [isKeyIndRoQuery, isKeyIndSendQuery, ↓reduceIte, Nat.add_zero]
      unfold pqxdhKeyIndImpl1KeyReal at hSt1; dsimp only at hSt1
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hSt1
      cases hFresh : (getLazyView lst).shCr.base.principals.any (fun (idx, _) => idx == u.val) <;>
        rw [hFresh] at hSt1
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hSt1
        rcases hSt1 with ⟨_, hSec0, _, rfl⟩
        rcases hCore0.1 with ⟨hVP, hVS, hVO, hPrinV, hSpkV, hOpkV, hAdvV⟩
        refine ⟨validTagStateCore_of_shCrExtends_eq_sessions P hCore0
          ⟨(validPrincipals_cons S u _ _ hVP hFresh).1, hVS, hVO,
            fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32_coll hSec0, rfl⟩) (hPrinV kv),
            fun kv hkv => let ⟨h1, h2, ⟨uE, huE⟩, h4⟩ := hSpkV kv hkv; ⟨h1, h2, ⟨uE, List.mem_cons_of_mem _ huE⟩, h4⟩,
            hOpkV, hAdvV⟩
          ⟨⟨fun _ e h => ⟨e, List.mem_cons_of_mem _ h, rfl, rfl⟩, fun _ b h => ⟨b, h, rfl, rfl, rfl, rfl⟩,
            fun _ o h => ⟨o, h, rfl, rfl⟩, fun _ h => h⟩, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h⟩
          rfl rfl (fun _ h => h) (fun _ h => h), Nat.le_refl _, Nat.le_refl _⟩
      · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hSt1
        rcases hSt1 with ⟨_, rfl⟩; exact ⟨hCore0, Nat.le_refl _, Nat.le_refl _⟩
    · rw [tagStepView1Key_eq_of_ne_initPrin testReal S P q hNe] at hView
      exact validTagStateCore_of_tagStepView P testReal q _ hCore0 hView
  rcases hStep with ⟨hCore', hLog', hSend'⟩
  rcases validTagStateCore_of_runLazyPost P eagerRoHonest eagerRand post (setLazyView adv' lst)
    (validTagStateCore_of_withAdvRoCache P _ hCore') hyPost with ⟨hCoreY, hLogY, hSendY⟩
  exact ⟨hCoreY, by simpa [hLogY, getLazyView, setLazyView, withAdvRoCache] using hLog',
    by simpa [hSendY, getLazyView, setLazyView, withAdvRoCache, withShCrRoCache] using hSend'⟩

theorem validTagState_of_mem_support_simulateQ1Key {S : Setup}
    (P : Primitives) (eagerRoHonest eagerRand testReal : Bool)
    (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (KeyIndLazyState S) ProbComp) + pqxdhKeyIndAdvTagImpl1Key eagerRoHonest eagerRand testReal S P
    ∀ p ∈ support ((simulateQ full A.1.run).run (KeyIndLazyState.empty S)),
      ValidTagState P b.q_ro p.2.adv := by
  intro full
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + keyIndSpec S) α)
      (lst : KeyIndLazyState S) (nRo nSend : Nat), ValidTagStateCore P lst.adv →
      OracleComp.IsQueryBoundP oa isKeyIndRoQuery nRo →
      OracleComp.IsQueryBoundP oa isKeyIndSendQuery nSend →
      ∀ y ∈ support ((simulateQ full oa).run lst),
        ValidTagStateCore P y.2.adv ∧
        y.2.adv.advRoLog.length ≤ lst.adv.advRoLog.length + nRo ∧
        y.2.adv.shCr.sendCount ≤ lst.adv.shCr.sendCount + nSend := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro lst _ _ hCore _ _ y hy
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact ⟨hCore, by bound_solve, by bound_solve⟩
    | query_bind t mx ih =>
      intro lst nRo nSend hCore hRo hSend y hy
      rw [isQueryBoundP_query_bind_iff] at hRo hSend
      rcases t with uq | gq <;> dsimp only [full] at hy
      · rw [simulateQ_run_query_inl] at hy; simp only [MonadAttach.mem_support_bind] at hy
        rcases hy with ⟨u, _, hy'⟩
        have hRo' := hRo.2 u; have hSend' := hSend.2 u
        simp only [isKeyIndRoQuery, isKeyIndSendQuery, ↓reduceIte] at hRo' hSend'
        exact ih u lst nRo nSend hCore hRo' hSend' y hy'
      · rw [simulateQ_run_query_inr] at hy; simp only [MonadAttach.mem_support_bind] at hy
        rcases hy with ⟨x, hstep, hy'⟩
        rcases validTagStateCore_of_pqxdhKeyIndAdvTagImpl1Key P eagerRoHonest eagerRand testReal gq lst hCore hstep
          with ⟨hCoreX, hLogX, hSendX⟩
        rcases ih x.1 x.2 (if isKeyIndRoQuery (.inr gq) then nRo - 1 else nRo)
          (if isKeyIndSendQuery (.inr gq) then nSend - 1 else nSend) hCoreX (hRo.2 x.1) (hSend.2 x.1) y hy'
          with ⟨hCoreY, hLogY, hSendY⟩
        have h1 := hRo.1; have h2 := hSend.1
        refine ⟨hCoreY, ?_, ?_⟩
        · by_cases hro : isKeyIndRoQuery (.inr gq) <;>
            simp only [hro, not_true_eq_false, false_or, ↓reduceIte] at h1 hLogX hLogY <;> bound_solve
        · by_cases hs : isKeyIndSendQuery (.inr gq) <;>
            simp only [hs, not_true_eq_false, false_or, ↓reduceIte] at h2 hSendX hSendY <;> bound_solve
  intro p hp
  rcases hSim A.1.run (KeyIndLazyState.empty S) b.q_ro S.N_send_tot
    (validTagStateCore_empty S P true) A.2.1 A.2.2.1 p hp with ⟨hCore, hLog, hSend⟩
  exact ⟨by simpa [KeyIndLazyState.empty] using hLog,
    by simpa [KeyIndLazyState.empty, KeyIndState.empty] using hSend,
    hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2⟩

end Proofs.SignalPqxdh.Security
