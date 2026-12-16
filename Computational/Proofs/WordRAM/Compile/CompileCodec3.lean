/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import

/-! # Same-code codec relation (`CompileCodec3`, untrusted) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileCodec3

open _root_.ReductionDsl (Sig)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)

/-- A codec has the same code as `cc` (same `des`, `ser`, `desLen`, `serLen`); only its fuels
`tD`, `tS` may differ. -/
structure SameCode {S : Sig} (cc cc' : CodecCode S) : Prop where
  des : cc.des = cc'.des
  ser : cc.ser = cc'.ser
  desLen : cc.desLen = cc'.desLen
  serLen : cc.serLen = cc'.serLen

end Computational.Proofs.WordRAM.Compile.CompileCodec3
