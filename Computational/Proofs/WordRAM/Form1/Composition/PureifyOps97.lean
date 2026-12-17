/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit -- proof-setup: allow-public-import

/-! # Unconditional `97 / 97` Macro-Free Pure-Op Assembly (`PureifyOps97`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.PureifyOps97

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (atomicPureOps)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (atomicEncodeSessionRecordTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)

@[expose] def compExtraPureTbl97 (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTbl (atomicPureOps ℓ Pt) :=
  (atomicSpqrStateSplitTbl ℓ Pt w).orElse (atomicEncodeSessionRecordTbl ℓ Pt w)

end Computational.Proofs.WordRAM.Form1.Composition.PureifyOps97
