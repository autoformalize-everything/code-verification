/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.Eval
public import ProofLib.Core.V4.Core.WF
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.WP.Algebra
public import ProofLib.Core.V4.Traits.Arch
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Core.V4.Shallow.CallSite
public import ProofLib.Core.V4.Shallow.ShallowState
public import ProofLib.Core.V4.Shallow.FlatFallback
public import ProofLib.Core.V4.Shallow.CtCallSite
public import ProofLib.Core.V4.Shallow.AllocModel
public import ProofLib.Core.V4.Shallow.OriginsBudget
public import ProofLib.Core.V4.Tactics
public import ProofLib.Core.V4.L1.Machine
public import ProofLib.Core.V4.L1.StateRel
public import ProofLib.Core.V4.L1.Prologue
public import ProofLib.Core.V4.L1.IslandCheck
public import ProofLib.Core.V4.L1.Sim
public import ProofLib.Core.V4.L1.Cert1
public import ProofLib.Core.V4.L2

/-!
# ProofLib V4 Clean-Slate Verification Contracts (`ProofLib.Core.V4`)

- **Layer / Role**: ISA-agnostic verification core umbrella (`prooflib-core`, `Role::Proof`,
  zero `Arm64` and zero target-ISA imports).
- **Contract Version**: `4.0.0` (see `ProofLib.V4.v4ContractVersion`).
- **Exports**:
  - `ProofLib.Core.V4.Core.IR`: closed widths `W`/`MemW`/`Ty`/`Val`, exploded `bool` flags,
    fixed-polarity `adc`/`sbb`, total `CorePureOp`, `Op.assert`, `storeExcl`, pure-only
    table-driven `isaRaw`, whitelisted `Op.syscall` + `tlsBase`, and flat CFG `V4Fn`.
  - `ProofLib.Core.V4.Core.Eval`: `LawfulBEq` instances, little-endian byte-codec round-trips,
    total `BinOp`/`UnOp`/`adc`/`sbb` polarity bridges, exploded-flag comparison fusion, cast &
    `bvInsertBits`/`insertLane128` bitfield algebra, `parity8`, `select`, and bool-op laws.
  - `ProofLib.Core.V4.Core.WF`: `EnvTyped` runtime typing, static WF reflection theorems,
    `opResultTys` alignment, and dynamic typing preservation for `evalCorePureOp`.
  - `ProofLib.Core.V4.Core.CallConv`: data-driven `CallConv`, `LeakModel` (`erased`/`traced`),
    `LeakEvent`, plain `IsaIslandSpec`, 5-part `SyscallContract`, L0 `MachCFG`, multi-SP
    `PrologueShape`, and `CertSchema`.
  - `ProofLib.Core.V4.WP.Refinement`: `V4Arch`, total weakest preconditions (`wpOp`, `wpOps`,
    `wpTerm`, `wpFn`), and context-, exit-, and `LeakModel`-carrying `FnRefines`.
  - `ProofLib.Core.V4.WP.Algebra`: zero-overhead `.erased` reduction equations, operational
    introduction/elimination rules, separation-logic framing, fuel anti-monotonicity, DCE rules,
    and full `FnRefines` algebra (context elimination/splitting, context-carrying block/slice
    congruence, and `.erased` CFG block remapping).
  - `ProofLib.Core.V4.Traits.Arch`: plain-structure architecture capability traits (`ArchWpLaws`,
    `SyscallWhitelistSpec`, `RodataCtx`, `IsaBackendTraits`) and `LeakModel`-aware `Op.isDceSafe`.
  - `ProofLib.Core.V4.Shallow.Origins`: dynamic law-free `Origins`, `Resolves`, polymorphic
    `interp`, origin-generic `CallSummary` (with `ctDelta` / `CtCallSummary`), `InstOk`,
    and `rfl` framing + separation-logic soundness lemmas.
  - `ProofLib.Core.V4.Shallow.CallSite`: call-site `InstOk` constructors, aliased immutable
    borrows, `fresh`/`consumed` framing across stacked calls, and `applyCall` readback helpers.
  - `ProofLib.Core.V4.Shallow.ShallowState`: user-chosen `ShallowState`/`WorldState` combinators,
    functional stream/FD syscall transitions, and certified multi-exit `RegionView` shallow lifts.
  - `ProofLib.Core.V4.Shallow.FlatFallback`: flat byte-map `FlatMap`/`FlatSlab` fallback bridges
    for allocator internals (`malloc`/`free`/`brk`/`mmap`) interoperating with `Origins`.
  - `ProofLib.Core.V4.Shallow.CtCallSite`: constant-time `CtCallSummary` composition (`seq`,
    `seqList`, `cond`, `loop`), `PublicLayout`, and public-address offset discharge helpers.
  - `ProofLib.Core.V4.Shallow.AllocModel`: orthogonal `AllocModel` effect channel
    (`.oomAllowed`, `.monotonic B`, `.reclaiming B`), `AllocState`, `AllocDelta`,
    `AllocCallSummary`, and `AllocShallowBackend` / `AllocParametricWpFnTerm`.
  - `ProofLib.Core.V4.Shallow.OriginsBudget`: `Origins.liveBytes`/`liveCount`,
    `MemState.liveBytes`/`liveCount`, `@[origin_budget_simp, bound_simp]` transition equations,
    and `OriginsAllocSync` synchronization with `AllocState`.
  - `ProofLib.Core.V4.Tactics`: single-pass `v4_state_simp`, `v4_call_with`, `v4_frame`,
    `v4_origin_rw`, `v4_ct_call`, `wp_alloca_reclaim`, `wp_erased_*`, `origin_budget_solve`,
    `v4_cfg_cases`, and `v4_vcgen` tactics (`StateSimp`, `Frame`, `Call`, `Ct`, `Alloca`,
    `ErasedStep`, `Budget`, `CfgCases`).
  - `ProofLib.Core.V4.L1.{Machine,StateRel,Prologue,IslandCheck,Sim,Cert1}`: generic
    `L0 → L1` state-relation over `ExecAtEff`/`WpAtEff`, `CallConv` and `LeakModel` dispatch,
    block-static PC skeleton + dynamic `LeakEvent` translation (`ditOwn .discarded true` in
    persistent `□ctx`), first-class location-kill, demonic untracked `Op.undef` reads,
    multi-SP prologue & spill demotion, pure-only `isaRaw` island checking, and sharded Cert 1
    block-simulation composition.
  - `ProofLib.Core.V4.L2`: composed `L2` canonical raising checker (`raise`, `checkRaise`,
    `raise_sound`) parameterized by `LeakModel` under persistent `□ ctx`, with exploded-flag
    compare/branch/overflow fusion, cast & partial-register `insertBits` folds, algebraic
    simplifications, `.rodata` constant inlining, CT-safe `StoreCoalesce`, and CT-safe `DCE`.
-/
