/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.AtomicLift  -- proof-setup: allow-public-import

/-!
# KeyInd tag-lift lemma (`NatRangeKeyInd`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeKeyInd

open Computational.Proofs.SignalPqxdh.AtomicLift (aiSigDdh mapSamp mapSampCast tlSigDdhKeyInd)

theorem mapSampCast_sigDdh {Γ : List (_root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig)}
    (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    mapSampCast (Γ := Γ) tlSigDdhKeyInd s = mapSamp aiSigDdh s := rfl

end Computational.Proofs.WordRAM.Compile.NatRangeKeyInd
