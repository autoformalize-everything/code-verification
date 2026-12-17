/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.SigArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.ByteRange  -- proof-setup: allow-public-import

/-!
# Leaf-wise value predicate (`BlobLenReach`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.BlobLenReach

open _root_.ReductionDsl (Ty Sig)

/-- Every base leaf of `v` satisfies `P` (through options, products, sums, lists and tables). -/
@[expose] def LeafAll {S : Sig} (P : (b : S.Base) → S.den b → Prop) : (t : Ty S) → t.denote → Prop
  | .base b, x => P b x
  | .unit, _ | .bool, _ | .nat, _ | .opt _, none => True
  | .opt t, some a => LeafAll P t a
  | .prod t u, x => LeafAll P t x.1 ∧ LeafAll P u x.2
  | .sum t _, .inl a => LeafAll P t a
  | .sum _ u, .inr b => LeafAll P u b
  | .list t, l => ∀ x ∈ l, LeafAll P t x
  | .tbl t, m => ∀ i, LeafAll P t (m i)

end Computational.Proofs.WordRAM.Form1.BlobLenReach
