/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.NatRangeCut

/-!
# `clampPhase1` Wire Evaluation Compatibility Export (`AuthGdhInitSplit`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Retains `wireEval_clampPhase1` for downstream `Hndl.WordRAM.Pqxdh.CanonKi*` callers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit

open OracleSpec
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE_eval clampFixedVal
  clampFixedVal_of_not_needsClamp clampPhase1 needsClamp renClamp1)

/-- `wireEval` of `clampPhase1 c` runs `c` on the clamped input. -/
theorem wireEval_clampPhase1 {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) (x : rIn.denote) :
    wireEval (clampPhase1 c) (.cons x .nil) = wireEval c (.cons (clampFixedVal rIn x) .nil) := by
  unfold clampPhase1
  by_cases hn : needsClamp rIn = true
  · simp only [hn, ↓reduceIte, wireEval, pure_bind, clampFixedE_eval, Expr.eval, Env.get]
    exact Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename c renClamp1
      (.cons (clampFixedVal rIn x) .nil) (.cons (clampFixedVal rIn x) (.cons x .nil)) fun v => by
        cases v with
        | zero => rfl
        | succ v' => cases v'
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte, clampFixedVal_of_not_needsClamp hn x]

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit
