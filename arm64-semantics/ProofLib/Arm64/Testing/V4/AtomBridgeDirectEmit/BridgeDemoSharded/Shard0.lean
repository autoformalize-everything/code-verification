/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded.Meta

/-!
# ProofLib V4 AtomBridge Shard 0 (blocks 0..2) for `bridgeDemoSharded`
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms

public theorem bridgeDemoSharded_atom_shard0_ok :
    checkArm64AtomBlocksSlice (bridgeDemoAtom) bridgeDemoSharded_ccTable bridgeDemoSharded_cc bridgeDemoSharded_hints bridgeDemoSharded_l1 0 2 = true := by
  decide +kernel

/-- Sharded `NoTpidr` certificate (`checkAtomNoTpidr` slice `[0, 2)`) for `bridgeDemoSharded`. -/
public theorem bridgeDemoSharded_no_tpidr_shard0 :
    ((bridgeDemoSharded_hints.blocks.drop 0).take 2).all
      (fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns (bridgeDemoAtom) bh.insnsLen bh.off) = true := by
  decide +kernel

end ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded
