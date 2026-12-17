/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceState7003

/-!
# `symDec` Membership Helper and `pqSecrets7003` (`Dag7003States.lean`)
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States

open scoped DY.Libsignal.Composed
open DY.Libsignal.PQXDH (PQXDHState)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)

theorem symDec_symEnc_mem_eq {k iv k0 iv0 m u : DY.Bytes}
    (hu : u ∈ (DY.SymEnc.symDec k iv (DY.SymEnc.symEnc k0 iv0 m)).toList) :
    u = m := by
  simp only [DY.SymEnc.symDec, DY.SymEnc.symEnc] at hu
  split at hu <;> grind

def pqSecrets7003 : List DY.Bytes :=
  [DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState)]

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States
