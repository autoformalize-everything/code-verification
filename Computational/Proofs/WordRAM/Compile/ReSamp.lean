/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SitesBudgetV  -- proof-setup: allow-public-import

/-! # Sampler re-implementation (`reSampC`), structural part (`ReSamp`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ReSamp

open OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface CostedReduction TwoStageCostedReduction GameCodec)
open CompCompileOn (QueriesIn)
open CodeSizeDepth (CompOps)
open SitesBudgetV (compOpsB)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}

/-- Sampling functions for the samplers of `I`. -/
abbrev SampFn (I : Iface S T) : Type :=
  (s : I.smp.Samp) → (I.smp.sDom s).denote → ProbComp (I.smp.sTy s).denote

/-- `I` with its sampling functions replaced by `f`. -/
@[expose] def reSampI (I : Iface S T) (f : SampFn I) : Iface S T :=
  { I with smp := { I.smp with samp := f } }

variable {I : Iface S T} (f : SampFn I)

/-- `c` read over `reSampI I f` (identity on syntax). -/
@[expose] def reSampC : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Comp O (reSampI I f) Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (reSampC c) (reSampC k)
  | _, _, .ite b c d => .ite b (reSampC c) (reSampC d)
  | _, _, .caseOpt e n s => .caseOpt e (reSampC n) (reSampC s)
  | _, _, .caseSum e l r => .caseSum e (reSampC l) (reSampC r)
  | _, _, .sample s e => .sample (I := reSampI I f) s e
  | _, _, .query g e => .query (I := reSampI I f) g e
  | _, _, .iter n e body => .iter n e (reSampC body)
  | _, _, .findM K l p => .findM K l (reSampC p)
  | _, _, .anyM K l p => .anyM K l (reSampC p)
  | _, _, .mapM K l g => .mapM K l (reSampC g)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (reSampC p) mk
  | _, _, .foldM K l z g => .foldM K l z (reSampC g)

theorem cost_reSampC {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (reSampC f c).cost = c.cost := by induction c <;> simp_all [reSampC, Comp.cost, reSampI]

theorem pureEval?_reSampC {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (reSampC f c).pureEval? = c.pureEval? := by induction c <;> simp_all [reSampC, Comp.pureEval?] <;> rfl

@[simp] theorem pureEval?_reSampC_apply {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    (reSampC f c).pureEval? ρ = c.pureEval? ρ := by rw [pureEval?_reSampC]

theorem queries_reSampC (w : I.Tag → Nat) (ws : I.smp.Samp → Nat) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) : (reSampC f c).queries (I := reSampI I f) w ws = c.queries w ws := by
  induction c <;> simp_all [reSampC, Comp.queries]

theorem size_reSampC {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (reSampC f c).size = c.size := by induction c <;> simp_all [reSampC, Comp.size] <;> rfl

theorem compOps_reSampC (P : O.Op → Prop) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    CompOps P (reSampC f c) ↔ CompOps P c := by induction c <;> simp_all [reSampC, CompOps] <;> rfl

theorem compOpsB_reSampC (p : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compOpsB p (reSampC f c) = compOpsB p c := by induction c <;> simp_all [reSampC, compOpsB] <;> rfl

theorem queriesIn_reSampC (U : I.Tag → Prop) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    QueriesIn (I := reSampI I f) U (reSampC f c) ↔ QueriesIn U c := by
  induction c <;> simp_all [reSampC, QueriesIn]

variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

@[expose] def reSampR (R : CostedReduction O I G C rIn aIn aOut out) :
    CostedReduction O (reSampI I f) G C rIn aIn aOut out :=
  ⟨R.σ, reSampC f R.init, reSampC f R.handle, reSampC f R.finish⟩

@[expose] def reSampR2 (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O (reSampI I f) G C rIn aIn aOut ch rIn2 out :=
  ⟨R.σ, R.π, reSampC f R.init, reSampC f R.handlePre, reSampC f R.chDone,
   reSampC f R.resume, reSampC f R.handlePost, reSampC f R.finish⟩

theorem totalCost_reSampR (R : CostedReduction O I G C rIn aIn aOut out) (q : Nat) :
    (reSampR f R).totalCost q = R.totalCost q := by simp only [reSampR, CostedReduction.totalCost, cost_reSampC]; rfl

theorem size_reSampR (R : CostedReduction O I G C rIn aIn aOut out) :
    (reSampR f R).size = R.size := by simp only [reSampR, CostedReduction.size, size_reSampC]

theorem totalQueries_reSampR (R : CostedReduction O I G C rIn aIn aOut out) (w : I.Tag → Nat)
    (ws : I.smp.Samp → Nat) (q : Nat) :
    (reSampR f R).totalQueries (I := reSampI I f) w ws q = R.totalQueries w ws q := by
  simp only [reSampR, CostedReduction.totalQueries, queries_reSampC]

theorem totalCost_reSampR2 (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (q : Nat) :
    (reSampR2 f R).totalCost q = R.totalCost q := by simp only [reSampR2, TwoStageCostedReduction.totalCost, cost_reSampC]; rfl

theorem size_reSampR2 (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    (reSampR2 f R).size = R.size := by simp only [reSampR2, TwoStageCostedReduction.size, size_reSampC]

theorem totalQueries_reSampR2 (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (w : I.Tag → Nat) (ws : I.smp.Samp → Nat) (q : Nat) :
    (reSampR2 f R).totalQueries (I := reSampI I f) w ws q = R.totalQueries w ws q := by
  simp only [reSampR2, TwoStageCostedReduction.totalQueries, queries_reSampC]

end Computational.Proofs.WordRAM.Compile.ReSamp
