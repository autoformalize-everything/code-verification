/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64ErasedBridges
public import ProofLib.Arm64.V4.Arm64ShallowBridges
public import ProofLib.Arm64.V4.Arm64CtBridge
public import ProofLib.Arm64.V4.Arm64AllocBridge

/-!
# AArch64 ProofLib V4 Upper-Layer Umbrella (`ProofLib.Arm64.V4.Upper`)

- **Layer / Role**: AArch64 ProofLib V4 upper-layer ABI, atom-bridge, erased-bridge, &
  constant-time umbrella (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Exports**:
  - `ProofLib.Arm64.V4.Arm64Abi`: bridges `arm64V4Arch` `wpFn` and `ProofLib.V4.Shallow`
    (`Origins`, `MemState`, `CallSummary`, `InstOk`, `RegionLift`, `WorldState`, `FlatFallback`)
    to `AtomSep` / `AbiCallOk` / `FnSpecAt` contracts and `arm64DefaultCallConvTable` profiles.
  - `ProofLib.Arm64.V4.Arm64AtomBridge`: placement-generic `CodeAtom` L0 → L1 → L2 lowering
    soundness (`Arm64AbiLowerSoundTerm{NoTpidr,Tpidr}{,With,Mod16}`) and `{abiCallOk,fnSpecAt}_of_abiLowerSoundTerm*`.
    *(Note: `Arm64AtomSynth` is intentionally separate so proof files using `v4_atom_bridge = true`
    do not pull in Lean-side synthesizer definitions.)*
  - `ProofLib.Arm64.V4.Arm64ErasedBridges` (namespace `ProofLib.Arm64.V4.Bridges`): AArch64
    `.erased` ergonomic bridges (`SepNoTpidr` instances, `callConvToCallSig?_aapcs64{C,Sret}`,
    `mkV4GprSpec`, `*_noAllocas`, `*_conseq`, `*_Tpidr_ctx`, `*_tpidrPre`, `fnSpecAt_of_abiCallOk_v4`,
    `wpBlockTerm_{loop,wf_loop}_erased`, and common `Op.isaRaw` steppers).
  - `ProofLib.Arm64.V4.Arm64ShallowBridges` (namespace `ProofLib.Arm64.V4.Bridges`): bridges
    `ProofLib.V4.Shallow` (`Origins`, `MemState`, `CallSummary`, `WorldState`, `RegionLiftTerm`,
    `FlatFallback`) directly to `Arm64AtomBridge` / `.erased` `wpOps` / cyclic `wpBlockTerm`
    (`SepNoTpidr` instances, `{fnSpecAt,abiCallOk}_of_regionLiftTerm_abi*`,
    `wpOps_cons_{load,store,call}_{shallow,world}_erased`, `arm64Wp{Block,Fn}Term_of_flatFallback_*`,
    and `mkV4Gpr{Shallow,Mem}Spec`).
    *(Note: `Arm64AtomCps` and `Arm64WpSteps` are intentionally imported directly where needed
    rather than via `Upper` to keep CPS/EH bridges and `meta` pure-step tactics opt-in.)*
  - `ProofLib.Arm64.V4.Arm64CtBridge`: bridges `arm64V4Arch` under `LeakModel.traced`,
    `ProofLib.V4.Shallow.CtCallSummary`, and `PublicLayout` to `ProofLib.Effects`
    (`ElfConstantTime`, `FnSpecEffAt`, `CtFnSpecAt`, `AsmCore.ctTraceEquiv`,
    `ditOwn .discarded true`, and `memCredits` / `memAccessBytes` bounds).
  - `ProofLib.Arm64.V4.Arm64AllocBridge`: bridges `AllocModel` (`.oomAllowed`, `.monotonic B`,
    `.reclaiming B`), `AllocCallSummary`, and `Arm64AllocBackend` (`SepNoTpidr` `Heap`/`Block`,
    `V4CallSpec.ofAllocCallSummaryAt`, `Arm64AllocLeafProof`) to `FnSpecAt` and whole-binary
    `ElfRunsTo` adequacy (`elfRunsTo_oomAllowed_of_alloc`, `elfRunsTo_bounded_of_alloc`).
-/
