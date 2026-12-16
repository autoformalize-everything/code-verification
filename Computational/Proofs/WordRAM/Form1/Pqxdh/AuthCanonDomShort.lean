/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach  -- proof-setup: allow-public-import

/-!
# Exact Support Equality for `pqBaseSampFn` (`AuthCanonDomShort`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Retains `pqBaseSampFn_support_eq` and transitive canonical imports.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort

open _root_.ReductionDsl (atomicBaseSamplers)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)

theorem pqBaseSampFn_support_eq (w : ℕ) (hw : 0 < w)
    (s : (atomicBaseSamplers 0 Empty).Samp)
    (x : ((atomicBaseSamplers 0 Empty).sDom s).denote) :
    support (pqBaseSampFn w hw s x) = support ((atomicBaseSamplers 0 Empty).samp s x) :=
  OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw s x)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
