/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L2.Base
public import ProofLib.Core.V4.L2.ExplodedFlags
public import ProofLib.Core.V4.L2.PartialReg
public import ProofLib.Core.V4.L2.Algebraic
public import ProofLib.Core.V4.L2.Rodata
public import ProofLib.Core.V4.L2.StoreCoalesce
public import ProofLib.Core.V4.L2.DCE
public import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 `L2` Canonical Raising Umbrella (`ProofLib.Core.V4.L2`)

Re-exports the ISA-agnostic `L2` raising checker (`raise`, `checkRaise`, `raise_sound`) and all
six verified canonical passes (`ExplodedFlags`, `PartialReg`, `Algebraic`, `Rodata`,
`StoreCoalesce`, `DCE`) parameterized by `LeakModel` under persistent `□ ctx`.
-/
