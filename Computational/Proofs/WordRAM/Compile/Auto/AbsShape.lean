/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`Env`, `Sig`, `Ty` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Interface

/-!
# Environment Head/Tail Projections (`Compile/Auto/AbsShape`)

Untrusted, proof-only helpers (`envHd`, `envTl`, and their `@[simp]` equations on `Env.cons`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.AbsShape

open _root_.ReductionDsl (Sig Ty Env)

variable {S : Sig}

@[expose] def envHd {a : Ty S} {Γ : List (Ty S)} : Env (a :: Γ) → a.denote
  | .cons x _ => x

@[expose] def envTl {a : Ty S} {Γ : List (Ty S)} : Env (a :: Γ) → Env Γ
  | .cons _ ρ => ρ

@[simp] theorem envHd_cons {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) :
    envHd (.cons x ρ) = x := rfl

@[simp] theorem envTl_cons {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) :
    envTl (.cons x ρ) = ρ := rfl

end Computational.Proofs.WordRAM.Compile.Auto.AbsShape
