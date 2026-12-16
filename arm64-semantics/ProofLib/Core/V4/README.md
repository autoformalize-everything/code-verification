# `ProofLib/Core/V4`: ISA-Agnostic Verification Contracts (Shallow V4 Deprecated — Legacy Maintenance Only)

> [!CAUTION]
> **Deprecated — Legacy Maintenance Only:** **Shallow V4** (`Origins`/`MemState`/`WorldState`/`v4_vcgen`) is **deprecated for all new proofs** (`2.00×` V2 spend and `1.31×` slower Lean builds in clean-room evals).
> - For **new ARM64 production proofs**, use **ProofLib V2** ([`ProofLib/VDec/V2/COOKBOOK.md`](../../VDec/V2/COOKBOOK.md) — ARM64 production default through V5 Iter-2).
> - For **new IR proofs** (`.erased` scalar FP raw islands, scalar loops, NEON SIMD; planned target scope includes x86-64 and `.traced` CT), use **ProofLib V5** Tier 0 (`MidProg`) + Tier 1 (`Mem2Reg` + `BufReaches`) ([`ProofLib/Arm64/V5/COOKBOOK.md`](../../Arm64/V5/COOKBOOK.md)). For current `.traced` CT proofs today, use [`ProofLib/Effects/README.md`](../../Effects/README.md) (`CtFnSpecAt` / `WpAtEff`) or [`ProofLib/Arm64/V4/Arm64CtBridge.lean`](../../Arm64/V4/Arm64CtBridge.lean) (`CtCallSummary` / `v4_ct_call`) until V5 `.traced` tactics and bridges land.
> - Existing compiled V4 proofs remain intact and compose with V2 and V5 over `FnSpecAt`/`AbiCallOk` (zero new V4 migrations); the core V4 IR, `L1`, and `L2` contracts below remain intact as the underlying certificate layer for ProofLib V5.

`ProofLib/Core/V4/` defines the **`4.0.0`** (`ProofLib.V4.v4ContractVersion`) clean-slate verification contracts inside the `prooflib-core` Lake package (`Role::Proof`). Every module in this directory has **zero `Arm64` and zero target-ISA imports**; target backends supply concrete semantics through plain data structures (`CallConv`, `IsaIslandSpec`, `SyscallContract`, `V4Arch`) rather than typeclasses.

- **Maintaining existing compiled AArch64 V4 `CodeAtom` proofs?** Consult the legacy maintenance references at `ProofLib/Arm64/V4/AGENT_MEMORY.md` and [`ProofLib/Arm64/V4/COOKBOOK.md`](../../Arm64/V4/COOKBOOK.md#recipe-1-legacy-shallow-codeatom-proof-origins--callsummary--worldstate) (`v4_atom_bridge = true` emitted into `.gitignore`d `Generated/` — never committed under `Proofs/`). For all **new** proofs, use **ProofLib V5** ([`ProofLib/Arm64/V5/COOKBOOK.md`](../../Arm64/V5/COOKBOOK.md)) or **ProofLib V2** ([`ProofLib/VDec/V2/COOKBOOK.md`](../../VDec/V2/COOKBOOK.md)) instead of `Shallow/`.

---

## Module Map

| Module | Namespace | Role |
|---|---|---|
| [`../V4.lean`](../V4.lean) | — | Public umbrella re-exporting all V4 core, WP, traits, shallow memory, and tactic modules. |
| [`Core/IR.lean`](Core/IR.lean) | `ProofLib.V4` | Closed scalar/vector types, total pure evaluator, flat block-argument CFG (`V4Fn`), and decidable static WF checker (`V4Fn.wf`). |
| [`Core/Eval.lean`](Core/Eval.lean) | `ProofLib.V4` | `LawfulBEq`, little-endian byte-codec round-trips, `BinOp`/`UnOp`/`adc`/`sbb` bridges, exploded-flag comparison fusion, cast & bitfield algebra, `parity8`, `select`, and bool-op laws. |
| [`Core/WF.lean`](Core/WF.lean) | `ProofLib.V4` | `EnvTyped`, static WF reflection theorems, `opResultTys` alignment, `checkOpsWf_append`, and dynamic typing preservation. |
| [`Core/CallConv.lean`](Core/CallConv.lean) | `ProofLib.V4` | Data-driven `CallConv`, `LeakModel`/`LeakEvent`, pure-island `IsaIslandSpec`, 5-part `SyscallContract`, L0 `MachCFG`, `PrologueShape`, and `CertSchema`. |
| [`WP/Refinement.lean`](WP/Refinement.lean) | `ProofLib.V4` | Architecture carrier `V4Arch`, total weakest preconditions (`wpOp`–`wpFn`), and context-/exit-/`LeakModel`-carrying `FnRefines`. |
| [`WP/Algebra.lean`](WP/Algebra.lean) | `ProofLib.V4` | Zero-overhead `.erased` equations, operational intro/elim rules, framing, fuel anti-monotonicity, DCE, and full `FnRefines` algebra (context elimination/splitting, context-carrying block/slice congruence, `.erased` CFG remapping). |
| [`Traits/Arch.lean`](Traits/Arch.lean) | `ProofLib.V4` | Plain-structure backend traits (`ArchWpLaws`, `SyscallWhitelistSpec`, `RodataCtx`, `IsaBackendTraits`) and `LeakModel`-aware `Op.isDceSafe`. |
| [`L1/README.md`](L1/README.md) (`L1/{Machine,StateRel,Prologue,IslandCheck,Sim,Cert1}.lean`) | `ProofLib.V4.L1` | Generic ISA-agnostic `L0 → L1` simulation framework (`L0Machine`, `IslandMachineBridge`, `L1BlockChecker`, multi-SP prologue/spill demotion, sharded Cert 1 composition). |
| [`L2.lean`](L2.lean) (`L2/{Base,ExplodedFlags,PartialReg,Algebraic,Rodata,StoreCoalesce,DCE,Raise}.lean`) | `ProofLib.V4.L2` | Composed `L2` raising checker (`raise`, `checkRaise`, `raise_sound`) and 6 verified `LeakModel`-parameterized canonical passes under persistent `□ ctx`. |
| [`Shallow/Origins.lean`](Shallow/Origins.lean) | `ProofLib.V4.Shallow` | Dynamic law-free `Origins` memory model, polymorphic `interp`, origin-generic `CallSummary`/`InstOk`, and constant-time `CtCallSummary`. |
| [`Shallow/CallSite.lean`](Shallow/CallSite.lean) | `ProofLib.V4.Shallow` | Call-site `InstOk` constructors, aliased immutable borrows, `fresh`/`consumed` origin framing across stacked calls, and `applyCall` readback helpers. |
| [`Shallow/ShallowState.lean`](Shallow/ShallowState.lean) | `ProofLib.V4.Shallow` | User-chosen `ShallowState`/`WorldState` record combinators, functional stream/FD syscall transitions (`FdTable`, `SyscallTransition`), and multi-exit `RegionView` shallow-lift bridges (`RegionLift` for fuel `wpBlockFuel`, `RegionLiftTerm` for cyclic `wpBlockTerm`). |
| [`Shallow/FlatFallback.lean`](Shallow/FlatFallback.lean) | `ProofLib.V4.Shallow` | Flat byte-map fallback (`FlatMap`, `FlatSlab`) with splitting/coalescing/carving and allocator bridges (`malloc`/`free`/`brk`/`mmap`) interoperating with `Origins`. |
| [`Shallow/CtCallSite.lean`](Shallow/CtCallSite.lean) | `ProofLib.V4.Shallow` | Constant-time `CtCallSummary` composition (`empty`, `seq`, `seqList`, `cond`, `loop`, `reparam`), `PublicLayout`, and public-address offset discharge helpers. |
| [`Tactics.lean`](Tactics.lean) | `ProofLib.V4.Tactics` | Umbrella re-exporting `Tactics/StateSimp.lean` (pointer-cached `Sym.Simp` `v4_state_simp`), `Tactics/Frame.lean` (closed-first fuel-bounded `v4_frame`, `v4_origin_rw`), `Tactics/Call.lean` (single-pass `v4_call_with`), `Tactics/Ct.lean` (`v4_ct_call`), `Tactics/Alloca.lean` (`wp_alloca_reclaim`), `Tactics/ErasedStep.lean` (`wp_erased_*`), `Tactics/Budget.lean` (`origin_budget_solve`), and `Tactics/CfgCases.lean` (`v4_cfg_cases`, `v4_vcgen`). |

Regression tests live in [`../Testing/V4/RefinementTests.lean`](../Testing/V4/RefinementTests.lean), [`../Testing/V4/OriginsTests.lean`](../Testing/V4/OriginsTests.lean), [`../Testing/V4/CiscFixture.lean`](../Testing/V4/CiscFixture.lean), [`../Testing/V4/EvalWfTests.lean`](../Testing/V4/EvalWfTests.lean), [`../Testing/V4/WpAlgebraTests.lean`](../Testing/V4/WpAlgebraTests.lean), [`../Testing/V4/ShallowTacticTests.lean`](../Testing/V4/ShallowTacticTests.lean), [`../Testing/V4/ErasedStepAllocaTests.lean`](../Testing/V4/ErasedStepAllocaTests.lean), [`../Testing/V4/AllocModelTests.lean`](../Testing/V4/AllocModelTests.lean), and [`../Testing/V4/KrakenAutomationTests.lean`](../Testing/V4/KrakenAutomationTests.lean).

---

## Frozen Contracts (`4.0.0`)

### 1. Core SSA IR & Static Well-Formedness ([`Core/IR.lean`](Core/IR.lean))
- **Closed value universe**: scalar widths `W` (`w8`, `w16`, `w32`, `w64`), memory widths `MemW` (`w8`..`w128`), SSA types `Ty` (`.int w`, `.v128`, `.bool`), runtime values `Val`, and little-endian byte codecs (`Val.encodeLE`, `Val.decodeLE`).
- **Exploded `bool` flags & fixed-polarity carry/borrow**: condition flags lower to ordinary `Ty.bool` SSA values; multi-precision arithmetic uses fixed-polarity `adc`/`adcCarry`/`adcOvf` (`c = true` adds `1`) and `sbb`/`sbbBorrow`/`sbbOvf` (`bIn = true` subtracts `1`), bridged to inverted-carry encodings by `evalSbb_not_carry`.
- **Total pure ops & sub-register bitfields**: `CorePureOp` (`evalCorePureOp`) is total across all inputs (division returns `0` on zero divisor), includes `insertBits`, `insertLane128`, `parity8`, branchless `select`, and unary bit operations (`clz`, `ctz`, `popcnt`, `bswap`, `rbit`). Static `CorePureOp.wf` checks bitfield bounds (`lo + width ≤ bits`) and cast directions (`zext`/`sext` widening, `trunc` narrowing).
- **Explicit fault & synchronization ops**:
  - `Op.assert cond` discharges machine trap preconditions (e.g., division by zero or alignment faults) explicitly as `⌜cond = true⌝ ∗ K`.
  - `Op.storeExcl w ord addr val` models LL/SC exclusive stores: consumes one unit of `V4Arch.exclFuel`, emits `.memWrite`, and pushes a `Ty.bool` commit status (`true` commits `val`, `false` preserves prior bytes or uninitialized ownership).
  - `Op.isaRaw id args` covers pure-only ISA-specific islands whose `(RawEffect, RawTiming, List Ty)` metadata lives in the ISA table (zero memory effects).
  - `Op.syscall nr args` takes a syscall number and exactly 6 `i64` arguments restricted to the whitelisted `SyscallId` subset (excluding `clone`, `vfork`, `execve`, `rt_sigreturn`, and `arch_prctl`), alongside `CorePureOp.tlsBase`.
- **Flat CFG & static checker**: `V4Fn` stores a flat list of `V4Block`s with De Bruijn block arguments, `AllocaSlot` descriptors, and `Term` (`br`, `condBr`, `switch` with optional default failing closed to `unreachable` when `none`, `ret`, `tailCall`, `tailCallInd`, `unreachable`). `V4Fn.wf` checks entry signatures, alloca alignments, op types, arities, and jump targets.

### 2. Calling Conventions, Leakage, Islands, & L0 Schema ([`Core/CallConv.lean`](Core/CallConv.lean))
- **`CallConv` / `CallConvTable`**: parameterizes `argLocs`, `retLocs`, `preservedLocs`, matching static types (`argTys`, `retTys`), `stackAlign`, and `callerReturnSlot` (link-register vs. stack return-address slot) over any location type `Loc`.
- **`LeakModel` & `LeakEvent`**: unifies functional verification (`.erased`, where `emitLeak` and `ditInv` collapse to `emp`) and constant-time verification (`.traced`, tracking `blockEntry`, `branch`, `switchArm`, `memRead`, `memWrite`, `divOp`, `indTarget`, `rawInputs`, fail-closed `rawVarTime`, and `syscallObs`).
- **`IsaIslandSpec`**: plain structure certifying an ISA's `classify` map, `rawRel` semantics, eligible location discipline, and `.ditSafe` effect purity (`IsaIslandSpec.ditSafe_ctTrace?`).
- **5-part `SyscallContract`**: specifies `(whitelist, argLocs (length = 6), retLoc, killedLocs, preservesTlsBase)` for `Op.syscall`.
- **L0 & certificate bounds**: `MachCFG`/`MachBlock`, multi-SP-adjust `PrologueShape` (`netDelta`), and `CertSchema` (`version := "4.0.0"`, `maxMaterializedCerts := 2`).

### 3. Weakest Preconditions & Refinement ([`WP/Refinement.lean`](WP/Refinement.lean))
- **`V4Arch`**: plain structure packaging an `AtomSep.IPM.IpmLogic Prop_` algebra with `symAddr`, `tlsBase`, `hasCall`/`hasCallInd`, `rawTable`/`rawRel`, `emitLeak`/`ditInv` (with `.erased` collapse laws), `exclFuel`, and monotone `wpSyscall`.
- **Total structural WP**: `wpOp`, `wpOps`, `wpTerm`, step-indexed `wpBlockFuel`, and fuel-universal `wpFn`. Non-division pure ops and `.erased` mode incur zero leakage overhead (`wpOp_pure_nonDiv_eq`, `wpOp_pure_erased_eq`); `Op.isaRaw` dispatches on `RawTiming` (`.ditSafe` emits `emp`, `.leakInputs` emits `.rawInputs`, `.varTime` emits `.rawVarTime`).
- **`FnRefines`**: persistent-context WP refinement `□ ctx ∗ wpFn fnHi ⊢ wpFn fnLo` parameterized by `LeakModel` and process-exit predicate `onExit`, closed under `FnRefines.refl`, `FnRefines.trans`, `FnRefines.weaken_ctx`, `FnRefines.of_block_equiv`, and `FnRefines.of_ops_equiv`.

### 4. Shallow Origins & Call Summaries ([`Shallow/Origins.lean`](Shallow/Origins.lean))
- **Dynamic law-free `Origins`**: `Origins := List (Option Origin)` uses `none` tombstones on `free` so surviving `OriginId`s remain stable across `alloc`/`free`. Framing untouched literal origins across stacked `writeOrigin`/`writeSlice`/`storeVal`/`alloc`/`free`/`applyCall` updates reduces by `rfl`.
- **Polymorphic `interp`**: maps `MemState` into any `[AtomSep.IPM.IpmLogic Prop_]` via iterated `ptsTo` with focusing and framing lemmas (`interp_focus_read`, `interp_focus_write`, `interp_call_write_frame*`).
- **Origin-generic summaries**: `CallSummary` parameterizes mutability masks (`params : List Bool`), slice instantiations checked by `InstOk` (allowing aliased immutable borrows while rejecting mutable overlaps), `consumed` origins, `fresh` allocations, and optional `ctDelta`; `CtCallSummary` packages `∀ pub, ∃ ctDelta, ∀ sec` constant-time noninterference (`CtCallSummary.sound`, `CtCallSummary.noninterference`).

---

## Shallow Memory Combinators & Single-Pass Tactics

### 5. Call-Site Framing & Instantiation ([`Shallow/CallSite.lean`](Shallow/CallSite.lean))
- **`InstOk` automation**: decidable `Slice.disjoint`/`Slice.disjointB`, arity-specialized constructors (`of_all_immut`, `of_params1_*`–`of_params4_*`, `of_consumed_single`), and origins-equality/update preservation (`of_origins_eq`, `preserve_write*`, `preserve_alloc`, `preserve_free_untouched`, `preserve_applyCall_untouched`).
- **Aliased immutable borrows & stacked `fresh`/`consumed` framing**: `InstOk.immut_alias_pair`, `interp_focus_read_two_{discarded,distinct,disjoint}`, `applyCall_origins_{length,untouched,consumed,fresh}`, `wellSized_applyCall`, polymorphic `interp_applyCall_{fresh,consume}_only`, `interp_call_write_frame_{ro_mut,two_mut}`, and full-origin readback lemmas (`readOrigin_applyCall_immut`, `readOrigin_applyCall_mut_full_*`).

### 6. User State Records, Stream/FD Syscalls, & `RegionView` Bridges ([`Shallow/ShallowState.lean`](Shallow/ShallowState.lean))
- **Composable user state**: `WorldState S` pairs `MemState` with a user state record `S`; `ShallowState S Prop_` supports `unit`, separating product `prod`, pullback `map`, and pure invariants `withPure` with `interpWorld_frame_{mem,user}`.
- **Functional FD table & syscalls**: `FdStream`/`FdTable` (`openFd`, `readFd`, `writeFd`, `seekFd`, `closeFd`) frame untouched literal FDs by `rfl`; `SyscallTransition` lifts `V4Arch.wpSyscall` to shallow transitions via `wpSyscall_of_shallowTransition`.
- **Multi-exit `RegionView` lifts, flat CFG tables, & ghost-update `tailrec_loop`**: `RegionLift` / `RegionLiftTerm` bridge flat-CFG `wpBlockFuel`/`wpBlockTerm` over a multi-exit `RegionView` to shallow postconditions (`regionLiftTerm_seq`, `regionLiftTerm_then{,_link}`, `regionLiftTerm_frame_user`, `regionLiftTerm_loop`, `wpFnTerm_of_regionLiftTerm`). For arbitrary-topology / multi-loop CFGs, flat CFG invariant tables (`wpBlockTerm_of_cfgTable{,_blocks,_wf,_sep}`, `wpFnTerm_of_cfgTable*`, `regionLiftTerm_of_cfgTable*`) emit one independent VC per block/cutpoint, and ghost-update `regionLiftTerm_tailrec_loop{,_wf}` / `wpBlockTerm_tailrec_loop` prove suffix-fold loops without accumulator threading (designs adopted from Kraken).

### 7. Flat Byte-Map Allocator Fallback ([`Shallow/FlatFallback.lean`](Shallow/FlatFallback.lean))
- **Contiguous slabs**: `FlatMap` and `FlatSlab` provide exact separation-logic splitting (`splitAt`), coalescing (`merge`), and carving (`carve`/`absorb`).
- **`Origins` interop**: `interp_malloc_carve` carves a fresh `.mut` `Origin` out of a `FlatSlab`; `interp_free_absorb` coalesces a tombstoned `Origin` back into its surrounding slab; `interp_brk_extend`, `interp_mmap_origin`/`interp_munmap_origin`, and scoped `interp_origin_to_flat`/`interp_flat_to_origin_wand` connect raw pointer arithmetic to `Origins` while keeping all other origins framed by `rfl`.

### 8. Constant-Time Call-Site Composition ([`Shallow/CtCallSite.lean`](Shallow/CtCallSite.lean))
- **Compositional `CtCallSummary`**: `empty`, `reparam`, `ofCleanTrace`/`ofCleanEffect`, `seq`, `seqList`, `cond`, and `loop` preserve the `∀ pub, ∃ ctDelta, ∀ sec` quantifier order and clean `AsmCore.ctTrace?` traces.
- **Public layout & address discharge**: `PublicLayout` is preserved across all `MemState` updates (`preserve_*`) and discharges concrete address, offset, `AsmCore.Effect.{memRead,memWrite}`, `LeakEvent.{memRead,memWrite}`, and `V4Arch.emitLeak` equalities (`resolves_public_addr_of_layout`, `ct_call_site_step`).

### 9. Single-Pass Tactics ([`Tactics.lean`](Tactics.lean))
- **`v4_call_with`** ([`Tactics/Call.lean`](Tactics/Call.lean)): `O(1)` goal-head dispatch with zero speculative rollback loops. Handles WP `.call`/`.callInd` goals on **both** polymorphic `IpmLogic.Entails` and concrete backend entailments such as `AtomSep.Entails` (`v4_call_with hCall [with F]`, normalizing only argument lists without descending into nested continuations, preserving concrete backend heads, and producing `case pre`/`case cont`) as well as shallow `InstOk`, `interp` call-framing, and `WellSized` call sites.
- **`v4_state_simp` (`Tactics/StateSimp.lean`)**: pointer-cached `Sym.Simp` bottom-up state-folding tactic (`@[v4_state_simp_rule]`) normalizing stacked `MemState`/`WorldState`/`FdTable`/`Val`/`Slice` and `BitVec` pointer-offset expressions in `O(N)` without unfolding `interp`/`wp*`/`V4Fn` (used automatically inside `v4_vcgen`; design adopted from Kraken's `StateSimp`).
- **`v4_cfg_cases` & `v4_vcgen` (`Tactics/CfgCases.lean`)**: flat CFG per-block/cutpoint VC splitter (`case block_<id>`) and automated Shallow `.erased` basic-block VC generator (auto-stepping Shallow `Op.load`/`Op.store` over `Shallow.interp`/`Shallow.interpWorld` + `wp_erased_*` + `condBr` split + `v4_state_simp` + CFG-table `hJump` dispatch; design adopted from Kraken's `cfg_cases` + `vcgen`).
- **`v4_frame` & `v4_origin_rw`** ([`Tactics/Frame.lean`](Tactics/Frame.lean)): `v4_frame` automatically destructures free `MemState`/`WorldState` variables before `rfl` (avoiding exponential projection expansion over stacked calls), falls back to single-pass structural framing on `readOrigin`/`readSlice`/`Writable`/`Resolves`/`WellSized`/`FdTable`/`PublicLayout`, and cancels matching `sepConj` atoms in both polymorphic `IpmLogic` and concrete backend `Entails` goals (e.g. `AtomSep.Entails`) using closed-first, fuel-bounded `matchClosedAtom (fuel := 2)` before touching metavariables (design adopted from Kraken's `SeparationTactics`). `v4_origin_rw` runs scoped `MemState`/`Slice`/`FlatSlab`/`FdTable` rewrites without unfolding `interp` or `wp*` (prefer `v4_state_simp` for new stacked-update proofs).
- **`v4_ct_call`** ([`Tactics/Ct.lean`](Tactics/Ct.lean)): single-pass discharger for `AsmCore.ctTraceEquiv` (including `++` chains via `v4_ct_call [S₁, S₂, ...]`), `CtCallSummary.sound`, `PublicLayout`, public-address/offset equalities, `CtCallStep`, and `emitLeak` collapse while failing closed on `.varTime`.
- **`wp_alloca_reclaim`** ([`Tactics/Alloca.lean`](Tactics/Alloca.lean)): ISA-agnostic `|==>` alloca and contiguous-region reclaimer (`ptsTo .full`, scalar `ptsToU*`, and `ptsToUninit`, including trailing `ptsToUninit` prefix-splitting) for `allocaRes`, `allocasUninit`, `ptsToUninit`, and `wpWritable` targets, with `wp_alloca_reclaim keep_bupd` when the remaining postcondition requires `|==>`.
- **`wp_erased_*`** ([`Tactics/ErasedStep.lean`](Tactics/ErasedStep.lean)): `O(1)` head-dispatched `.erased` WP stepping tactics (`wp_erased_enter`, `wp_erased_pure`, `wp_erased_pure1`, `wp_erased_load`, `wp_erased_store`, `wp_erased_call`, `wp_erased_term`, `wp_erased_step`, `wp_erased_steps`) with eager `O(N)` pure-prefix evaluation, auto-split `ptsToUninit` / slice / overlapping-`bupd` stores, and bounded single-block entry safe on cyclic `wpBlockTerm` CFGs.
- **Symbolic `select` reduction (`Core/Eval.lean`)**: use `evalCorePureOp_select_{int,bool,v128}` and `argAt_{zero,succ}` when simplifying symbolic `.select` expressions without unfolding `evalCorePureOp` into `Val.ty` case splits.
