/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.CorePureEval
public import ProofLib.Core.V5.Helpers
public import ProofLib.Core.V5.MidProg.Semantics
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.V5.MidProg.Tactics
public import ProofLib.Core.V5.SymGrind
public import ProofLib.Core.V5.MidProg.IpmBridge
public import ProofLib.Core.V5.Tier1.FuncBuf
public import ProofLib.Core.V5.Tier1.Mem2RegAllocas
public import ProofLib.Core.V5.Tier1.Mem2Reg
public import ProofLib.Core.V5.Tier1.Tactics
public import ProofLib.Core.V5.CfgCases
public import ProofLib.Core.V5.MidProg.VCGen
public import ProofLib.Core.V5.Tier1.VCGen
public import ProofLib.Core.V5.VCGen

/-!
# ProofLib V5 Two-Tier IR & Stack Promotion (`ProofLib.Core.V5`)

- **Layer / Role**: ISA-agnostic verification core umbrella (`prooflib-core`, `Role::Proof`,
  zero `Arm64` and zero target-ISA imports).
- **Exports**:
  - `ProofLib.Core.V5.CorePureEval`: single kernel-safe proof-producing pure-op evaluator
    (`evalCorePureOpSafe` / `evalV5PureDefEq`) shared across both tiers.
  - `ProofLib.Core.V5.Helpers`: canonical pure bit-vector/byte helpers (`trunc32_zext64`,
    `bv64_add_ofNat`, `bv64_sub_ofNat`, `leBytes64_len`, `leBytes32_len`, `leBytes128_append64`)
    and `IpmLogic`-polymorphic separation-logic/memory helpers (`ptsToU64_to_uninit`,
    `ptsToU32_to_uninit`, `bupd_pair`, `bupd_sep_pair`, `ptsTo_split_prefix`, `ptsTo_split_at`).
  - `ProofLib.Core.V5.MidProg.{Semantics,Rules,Tactics,IpmBridge,VCGen}` (**Tier 0**): compositional
    multi-function `MidProg` / `wpProgCall` IR, loop induction, slice memory rules, bounded
    `prog_*` tactics, thin `ProofLib.IPM` bridge (`ipm <verb>`, `v5_ipm_do`, `v5_ipm_unpack`,
    `v5_ipm_frame`, `v5_ipm_apply`, `v5_ipm_reclaim`), and persistent `Sym.Grind`-backed `v5_vcgen`.
  - `ProofLib.Core.V5.Tier1.{FuncBuf,Mem2RegAllocas,Mem2Reg,Tactics,VCGen}` (**Tier 1**): decidable
    inter-block `AbsPtr` inference (`inferEntryAbs`), certified `mem2reg` stack-slot promotion
    (`checkMem2Reg`, `promoteFn`), pure buffer-indexed execution (`BufReaches`), `liftedCall`
    out-parameter calls, `buf_*` / `funcm_*` / `buf_load_auto` / `buf_store_auto` tactics, and
    `MidProg` bridges.
  - `ProofLib.Core.V5.{SymGrind,CfgCases,VCGen}` (**Unified V5 Automation**): persistent
    `Lean.Meta.Sym.Grind` E-graph engine, flat-CFG cutpoint splitter (`v5_cfg_cases`), and unified
    Tier-0/Tier-1 `v5_vcgen` / `v5_vcgen_block`.
-/
