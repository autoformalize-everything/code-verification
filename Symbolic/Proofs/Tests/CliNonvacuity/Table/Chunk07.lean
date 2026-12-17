/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm -- proof-setup: allow-public-import
import all DY.Bytes.Basic
import all DY.ALaCarte.Basic
import all DY.ALaCarte.Ordering
import all DY.Misc.Instances
import all DY.Actions.Random
import all Init.Data.Array.Attach

/-!
# Ordering Lemmas for Concrete `tRnd` Diffie-Hellman Canonicalization

Isolates the 4 concrete `DY.Bytes` ordering facts used to match `DY.DiffieHellman.dh` terms in
`Table.Cli` against the canonical `tDh` nodes in `CliDefs`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07

open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd tDhPk tDh)

private theorem le_0_10 : tRnd 0 32 ≤ tRnd 10 32 := by decide +kernel
private theorem le_5_22 : tRnd 5 32 ≤ tRnd 22 32 := by decide +kernel
private theorem le_10_22 : tRnd 10 32 ≤ tRnd 22 32 := by decide +kernel
private theorem le_10_24 : tRnd 10 32 ≤ tRnd 24 32 := by decide +kernel

private theorem dh_of_le {a b : DY.Bytes} (h : b ≤ a) :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) b = tDh (tDhPk a) b := by
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.dhPk, tDh, tDhPk,
    DY.BytesView.view_pack, h, ↓reduceIte]

theorem dh_10_0 :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 0 32) =
      tDh (tDhPk (tRnd 10 32)) (tRnd 0 32) :=
  dh_of_le le_0_10

theorem dh_5_22 :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 5 32)) (tRnd 22 32) =
      tDh (tDhPk (tRnd 22 32)) (tRnd 5 32) := by
  rw [DY.DiffieHellman.dh_commutes]; exact dh_of_le le_5_22

theorem dh_10_22 :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 22 32) =
      tDh (tDhPk (tRnd 22 32)) (tRnd 10 32) := by
  rw [DY.DiffieHellman.dh_commutes]; exact dh_of_le le_10_22

theorem dh_10_24 :
    DY.DiffieHellman.dh (DY.DiffieHellman.dhPk (tRnd 10 32)) (tRnd 24 32) =
      tDh (tDhPk (tRnd 24 32)) (tRnd 10 32) := by
  rw [DY.DiffieHellman.dh_commutes]; exact dh_of_le le_10_24

end Symbolic.Proofs.Tests.CliNonvacuity.Table.Chunk07
