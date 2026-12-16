/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PqResid1W`, `keyInd_stepSOKH`, `keyInd_pqResid1H` in statements)
public import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm
-- proof-setup: allow-public-import (`fgKeyInd1KeyGapDhKindAtomicProgH` in statements)
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH

/-!
# `PqResid1W` for the hoisted one-key `GapDhWithSign` kind reduction (`GdhResid1SH`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.GdhResid1SH

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (OpHooks)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm (keyInd_stepSOKH keyInd_armGlueH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH)

/-- The hoisted gdh reduction. -/
abbrev gdhRH (S : Setup) (b : QueryBudget) := fgKeyInd1KeyGapDhKindAtomicProgH S b

variable {w : Nat} {A : AnsPred pqSigAndDdhIface}

/-- **Handler step from the 14 arms.** -/
abbrev gdh_stepSOKH (H : OpHooks pqAtomicOps) (hH : H.Sound sEnc) (S : Setup) (b : QueryBudget) :=
  keyInd_stepSOKH (w := w) (A := A) (gdhRH S b) H hH

/-- **Glue for one arm.** -/
abbrev gdh_armGlueH := keyInd_armGlueH (w := w) (A := A)

end Computational.Proofs.WordRAM.Compile.GdhResid1SH
