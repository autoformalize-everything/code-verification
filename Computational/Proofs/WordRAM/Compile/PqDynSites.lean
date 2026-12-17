/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMinEq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueryTight  -- proof-setup: allow-public-import

/-! # Run-local PQ site weights (`PqDynSites`, E8.4 option (c)) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqDynSites

open OracleSpec
open _root_.ReductionDsl (Iface AtomicPureOp pqAtomicSig pqAtomicOps)

@[expose] def pqSz (w : Nat) : (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → Nat
  | .bytesEq _ _, (x, y) | .pbytesEq _ _, (x, y) => min (List.length x) (List.length y) / w + 1
  | o, x => pqAtomicOps.ioW o x

@[expose] def pqQW {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) (w B : Nat) (g : I.Tag)
    (x : (I.dom g).denote) : Nat :=
  (w + 16) * ((I.dom g).wordEnc w x).length + w + B + 9 * (B / w) + 702

end Computational.Proofs.WordRAM.Compile.PqDynSites
