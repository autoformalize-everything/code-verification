/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV  -- proof-setup: allow-public-import

/-! # Blob abstract interpretation leaf predicates (`BlobAI`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.BlobAI

open _root_.ReductionDsl (Sig Ty Env bits)

variable {S : Sig}

theorem bfc {W : ℕ} {Γ : List (Ty S)} {t : Ty S} {x : t.denote} {ρ : Env Γ}
    (hx : t.BaseFits W x) (hρ : Env.BaseFits W ρ) : Env.BaseFits W (Env.cons x ρ) := ⟨hx, hρ⟩

@[expose] def Ty.NatsLe (Wn Wl : ℕ) : (t : Ty S) → t.denote → Prop
  | .base _, _ | .unit, _ | .bool, _ | .tbl _, _ => True
  | .nat, n => bits n ≤ Wn
  | .opt _, none => True
  | .opt t, some a => Ty.NatsLe Wn Wl t a
  | .prod t u, x => Ty.NatsLe Wn Wl t x.1 ∧ Ty.NatsLe Wn Wl u x.2
  | .sum t _, .inl a => Ty.NatsLe Wn Wl t a
  | .sum _ u, .inr b => Ty.NatsLe Wn Wl u b
  | .list t, l => l.length ≤ Wl ∧ ∀ x ∈ l, Ty.NatsLe Wn Wl t x

end Computational.Proofs.WordRAM.Compile.BlobAI
