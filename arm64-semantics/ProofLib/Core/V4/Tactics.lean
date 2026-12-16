/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Tactics.StateSimp
public import ProofLib.Core.V4.Tactics.Frame
public import ProofLib.Core.V4.Tactics.Call
public import ProofLib.Core.V4.Tactics.Ct
public import ProofLib.Core.V4.Tactics.Alloca
public import ProofLib.Core.V4.Tactics.ErasedStep
public import ProofLib.Core.V4.Tactics.Budget
public import ProofLib.Core.V4.Tactics.CfgCases

/-!
# ProofLib V4 Shallow, `.erased` WP, & Call-Site Tactics Umbrella (`ProofLib.Core.V4.Tactics`)

Re-exports the ISA-agnostic V4 single-pass tactic suite (`prooflib-core`, `Role::Proof`,
zero `Arm64` and zero target-ISA imports):
- `ProofLib.Core.V4.Tactics.StateSimp`: pointer-cached `Sym.Simp` state folding (`v4_state_simp`, `@[v4_state_simp_rule]`)
- `ProofLib.Core.V4.Tactics.Frame`: closed-first fuel-bounded `v4_frame` and `Sym.Simp`-accelerated `v4_origin_rw`
- `ProofLib.Core.V4.Tactics.Call`: single-pass `v4_call_with` and WP call rules
- `ProofLib.Core.V4.Tactics.Ct`: `v4_ct_call` constant-time trace and public-address discharger
- `ProofLib.Core.V4.Tactics.Alloca`: `wp_alloca_reclaim` and compositional `|==>` reclamation rules
- `ProofLib.Core.V4.Tactics.ErasedStep`: `wp_erased_*` `.erased` WP stepping tactics and `O(1)` pure-prefix rules
- `ProofLib.Core.V4.Tactics.Budget`: `origin_budget_norm` and `origin_budget_solve` live-bytes & `AllocModel` budget solver
- `ProofLib.Core.V4.Tactics.CfgCases`: flat CFG per-block case splitting (`v4_cfg_cases`) and Shallow `.erased` VCGen (`v4_vcgen`)
-/
