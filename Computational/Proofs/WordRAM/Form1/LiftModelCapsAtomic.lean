/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.LiftModelCaps  -- proof-setup: allow-public-import ModelTblOK, modelE, liftRestRed2 and wQ appear in exported signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Assembly  -- proof-setup: allow-public-import atomicFamily and BhTargetAdvPerInstanceBounded appear in exported signatures

/-!
# Target-interface `fwdU` zero-query helper (`LiftModelCapsAtomic`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.LiftModelCapsAtomic

open CryptoVerification.E2E.RAM (SessG)
open _root_.ReductionDsl (e2eSessionTargetIface)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)

/-- `e2eSessionTargetIface.fwdU` makes zero `SM` (`wQ`) queries. -/
theorem fwdU_e2eSessionTargetIface_wQ (ℓ : ℕ) (Pt : Type) (n : ℕ) :
    ((e2eSessionTargetIface ℓ Pt).fwdU n).IsQueryBoundP (wQ (SessG ℓ).Domain) 0 := by
  simp [wQ]

end Computational.Proofs.WordRAM.Form1.LiftModelCapsAtomic
