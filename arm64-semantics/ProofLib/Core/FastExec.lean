/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.FastExec.Data
public import ProofLib.Core.FastExec.FastFs
public import ProofLib.Core.FastExec.FastMem
public import ProofLib.Core.FastExec.FastSegRegion
public import ProofLib.Core.FastExec.PartialOverlay
public import ProofLib.Core.FastExec.CkptMacro

/-!
# ISA-Agnostic Fast Concrete & Partial Execution Core (`ProofLib.Core.FastExec`)

Umbrella module re-exporting the ISA-agnostic fast-execution substrate inside `prooflib-core`:
- `Data`: WHNF forcing combinators, balanced 32-entry register trees (`R32`), sparse 64-bit
  `DirtyMap`, balanced `ByteTree`, and the `rfl_kernel` tactic.
- `FastFs`: closure-free association-list virtual filesystem matching `AsmCore.FsState`.
- `FastMem`: layered $O(1)$-VMA fast memory (`VmaLayer`, `FastRegion`, `DirtyMap`) proved sound
  against `AsmCore.Memory`.
- `FastSegRegion`: lazy 1 KiB ELF segment loading from `FastElfCore.FastElfDesc`.
- `PartialOverlay`: byte-granular provenance tags (`ByteTag`, `RegTag`, `VRegTag`), $O(1)$
  uninitialized-range stamping (`PartialMemTags`), and relocatable-`mmap` placement invariants.
- `CkptMacro`: pure runtime encoders and zero-kernel-reduction elaboration-time constructor macros
  for checkpointing `R32`, `ByteTree`, `DirtyMap`, `PartialMemTags`, and hex byte lists.
-/
