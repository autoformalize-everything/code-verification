/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.Testing.PolyIpmTests
import ProofLib.Core.Testing.SyscallArchTests
import ProofLib.Core.Testing.V4.OriginsTests
import ProofLib.Core.Testing.V4.CiscFixture
import ProofLib.Core.Testing.V4.RefinementTests
import ProofLib.Core.Testing.V4.EvalWfTests
import ProofLib.Core.Testing.V4.WpAlgebraTests
import ProofLib.Core.Testing.V4.L1CiscMachine
import ProofLib.Core.Testing.V4.L1Tests
import ProofLib.Core.Testing.V4.ShallowTacticTests
import ProofLib.Core.Testing.V4.ErasedStepAllocaTests
import ProofLib.Core.Testing.V4.L2Tests
import ProofLib.Core.Testing.V4.AllocModelTests
import ProofLib.Core.Testing.V4.KrakenAutomationTests

/-!
# ISA-Agnostic `ProofLib/Core` Regression Test Umbrella (`ProofLib.Core.Testing`)

Aggregates zero-ISA regression tests (`PolyIpmTests`, `SyscallArchTests`, `V4.OriginsTests`,
`V4.CiscFixture`, `V4.RefinementTests`, `V4.EvalWfTests`, `V4.WpAlgebraTests`, `V4.L1CiscMachine`,
`V4.L1Tests`, `V4.ShallowTacticTests`, `V4.ErasedStepAllocaTests`, `V4.L2Tests`) inside `ProofLib/Core`.
-/
