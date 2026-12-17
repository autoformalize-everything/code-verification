# `VerifiedLibraries.Mallocng` Proof Map

Reusable ProofLib V4 Shallow (`ProofLib.Arm64.V4.Upper`, `ProofLib.Core.V4.Tactics`, `Arm64ShallowBridges`, `Arm64ErasedSteps`) separation-logic proofs for static `aarch64-unknown-linux-musl` `musl` `mallocng` (`malloc`, `calloc`, `realloc`, `aligned_alloc`, `posix_memalign`, `free`) under `VerifiedLibraries/Mallocng/Proofs/`.

## Pure Models (`Proofs/Pure/`)

- `Constants.lean`, `SizeClass.lean`, `Enframe.lean`, `Model.lean`, `OpenPoolPure.lean`: core `mallocng` state machine, size classes, group descriptors, and open-pool stepping.
- `TablePool.lean`, `TablePoolInv.lean`: `.gib64` table-pool budget model.
- `SlabPool.lean`, `SlabPoolBudget.lean`, `SlabPoolIds.lean`, `SlabPoolStep.lean`, `SlabPoolSlab.lean`, `SlabPoolPaid.lean`, `SlabPoolInv.lean`, `SlabPoolTransitions.lean`, `SlabPoolLiveInv.lean`, `SlabPoolLiveTransitions.lean`: generic `SlabPoolBounds`-parametric `.gib2` slab-pool pure budget, conservation, and live-allocation state invariants (`SlabPoolStateInv`, `LiveSlabPoolStateInv`, `DEFAULT_SLAB_BOUNDS`).

## ProofLib V4 Shallow Infrastructure & Lowering (`Proofs/CcTable.lean`, `Proofs/ShallowHelpers.lean`, `Proofs/V4/`)

- `CcTable.lean` (`namespace VerifiedLibraries.Mallocng.CcTable`): immutable 8-entry `mallocngCallConvs` (`ccId0_1`..`ccId2_2`, including 2-register `(x0, x1)` return for `nontrivial_free`) shared by `v4_mode = "synth"` certificates and `ShallowHelpers` so proof-helper edits never invalidate generated cert shards.
- `ShallowHelpers.lean` (`namespace VerifiedLibraries.Mallocng.ShallowHelpers`): `shallowStateOfSep`, N-origin `MemState` builders, `NoTpidr`/`NoTpidrWith`/`TpidrWith`/`exclFuel`/`effErased` `RegionLiftTerm` and `wpFnTerm` entry bridges (`abiCallOk_of_regionLiftTerm_*`, `abiCallOk_of_v4_noTpidrWith_{rb,exclFuel,exclFuel_ctx}`, `abiCallOk_of_v4_tpidrWith_eff`, `fnSpecAt_of_abiCallOk_v4_cc`, `v4CallSpec_of_abiCallOk`), offset-based `Shallow` load/store steppers, `Arm64ErasedSteps`-backed cell/uninit-load/LL-SC/0-1-2-ret call/`SYS_BRK`/`UMULH` steppers, and dead-veneer placement-transport lemmas (`codeAtomRealizes{Words,Slice}_congr`).
- `Proofs/Build/decompile.toml` & `Proofs/V4/*V4.lean`: out-of-source generated V4 IR, hints, and kernel-checked Cert 1/2 certificates under `.gitignore`d `Generated/` (`v4_no_tpidr = true` on all 11 `v4_atom_bridge` targets; `v4_mode = "synth"` on `CcTable` for the 4 large atoms, with `AllocSlotV4`, `FreeV4`, and `NontrivialFreeV4` upgraded to `Arm64AbiLowerSoundTermNoTpidrWith`), covering all 15 proved atoms:
  - `AllocMetaV4` (`__malloc_alloc_meta`, 190 insns / 37 L2 blks, 8B `localAlloca`, 3× `SVC #0` `SYS_BRK`, `Arm64AbiLowerSoundTermTpidrWith`)
  - `AllocSlotV4` (`alloc_slot`, 590 insns / 120 blks, self-recursive `BL 0x0`, `STLXR w`, 5 uninit-load bitfield RMW sites, `NoTpidrWith`)
  - `MallocImplDecomp` (`__libc_malloc_impl` 278 insns / 55 blks, `malloc` 1 insn, `__libc_malloc` 1 insn, 2 uninit-load bitfield RMW sites, `NoTpidrWith`)
  - `NontrivialFreeV4` (`nontrivial_free`, 300 insns / 82 blks, 2-reg return `ccId2_2`, self-recursive `BL 0x0`, 2× `STLXR w`, `NoTpidrWith`)
  - `FreeV4` (`__libc_free` 215 insns / 60 blks with `STLXR w`, `free` 1 insn, `NoTpidrWith`)
  - `LibcReallocDecomp` / `ReallocDecomp` (`__libc_realloc` 252 insns / 55 blks, `realloc` 1 insn, `NoTpidrWith`)
  - `MallocAllzeropDecomp` / `CallocAllzeropDecomp` (`__malloc_allzerop` 91 insns / 26 blks, `allzerop` 2 insns / 1 blk, `NoTpidr`/`NoTpidrWith`)
  - `CallocDecomp` (`calloc` 56 insns / 16 blks, `UMULH` raw op, `NoTpidrWith`)
  - `AlignedAllocDecomp` / `PosixMemalignDecomp` (`aligned_alloc` 188 insns / 43 blks, `posix_memalign` 22 insns / 6 blks, `NoTpidrWith`)

## Separation-Logic Contracts & V4 Shallow Machine Proofs (`Proofs/`)

- `Deps.lean`, `Inv.lean`, `Iface.lean`, `HeapP.lean`: core `MallocngHeapCorePAt`, `MallocngHeapPAt`, and existential `MallocngIface onExit pl (maxSingleReq := Pure.MAX_MALLOC_REQ)` (decoupling single-request ceiling from aggregate `physAvail` via `mkMallocngIfaceAt vg` up to `120 GiB`, including `.mib64` with `512 MiB` single requests and `930,800` usable slots alongside the `3,259,200` large-VMA reserve).
- `AllocMeta*.lean`, `AllocSlot*.lean`, `Malloc*.lean`, `NontrivialFree*.lean`, `Free*.lean`, `Realloc*.lean`, `Allzerop.lean`, `Calloc*.lean`, `AlignedAlloc*.lean`: per-function ProofLib V4 Shallow (`wp_erased_{enter,enter_l2,pure,load,store,term,split}`, `wp_alloca_reclaim`, `ShallowHelpers`) proofs lifted to `AbiCallOk` and registered via `@[fn_spec]`. Trimmed single-slot root-`mmap` groups (`isTrimmedSingleMmapGroup`: `sc < 48 ∧ lastIdx = 0 ∧ 0 < mapPages ∧ mapPages * 4096 - 16 < sizeClassStride sc`) preserve zero pages through `AllocSlotNewMmapPrep`/`AllocSlotFast`/`MallocImplEnframe`/`MallocImplSlottedCore`, closing `Calloc` + `CallocMmap` into full-range zeroed `calloc` contracts (`calloc_slotted_*`, `calloc_full_pq_sym_ok_at`, `calloc_pq_fullrange_sym_ok_at`, `calloc_full_ok_at`, `calloc_full_sym_ok`, `MallocngCallocIface.calloc_full_ok`, `calloc_slabPool_zeroed_sym_ok`, `calloc_liveSlabPool_zeroed_sym_ok`).
- `TablePoolBase.lean`, `TablePoolStep.lean`, `TablePool.lean`: `.gib64` table-pool adapter.
- `SlabPoolBase.lean`, `SlabPoolAlloc.lean`, `SlabPoolRealloc.lean`, `SlabPoolLive.lean`, `SlabPoolIface.lean`: canonical `.gib2` `SlabPool`, `CompactSlabPool`, zero-`γTemp` `LiveSlabPool`, and two-phase `MallocngIface` wrapper (`PrePhaseBudgetInv`, `SlabPoolWrapHeap`, `mkSlabPoolMallocngIface`) handing off cleanly to `Gib2IfacePred` (`SlabGib2IfacePred`).
- `V4/BudgetIface.lean` & `V4/OomIface.lean`: the two canonical ProofLib V4 allocator adapters implementing `ProofLib.Arm64.V4.Arm64AllocBackend` (zero `vaSlots` or `SlabPool` leakage to application proofs):
  - `MallocngBudgetIface`: wraps `LiveSlabPool` behind a scalar `liveBytes ≤ maxBytes ∧ liveAllocs ≤ maxAllocs` contract (`toArm64AllocBackend_reclaiming`, `toArm64AllocBackend_monotonic`, `MallocngBudgetIface.init`).
  - `MallocngOomIface`: hides `SlabPool`, `vaSlots`, `VaGranularity`, and `physMemAvail` behind `mkMallocngOomIface` (over any `MallocngIface onExit pl maxSingleReq`), `mkMallocngOomIfaceMib64` (`64 GiB` / `25,000` ops / `512 MiB` max request on `.mib64`), or `MallocngOomIface.ofBudgetIface`, with whole-binary `MallocngOomIface.elfRunsTo_oomAllowed` (`oom := fun _ _ => True`).

## Conventions & Tactic Lessons

- All files start with `module`, `set_option autoImplicit false`, private `import` by default, and plain `public section` (attaching `@[expose]` only on non-`private` `def`s whose bodies callers unfold).
- Pure modules under `Proofs/Pure/` import only `ProofLib.Pure` and sibling `Pure.*` modules.
- Subsystem proofs are parameterized over abstract `pl : LinkPlacement` (`MallocngPlacement pl`) and `cfg : Pure.SlabPoolBounds`.
- **`NoTpidrWith` across 14 / 15 atoms**: None of the 15 `mallocng` atoms execute `MRS TPIDR_EL0`; all 14 syscall-free atoms use `Arm64AbiLowerSoundTermNoTpidr[With]` (`v4_no_tpidr = true` or `arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls`), requiring zero `tpidrOwn` or `SepNoTpidr` obligations. `__malloc_alloc_meta` (`3× SVC #0 SYS_BRK`) uses `Arm64AbiLowerSoundTermTpidrWith` + `errnoOwn_dup_tpidr` (`abiCallOk_of_v4_tpidrWith_eff`) to stay uniformly on `arm64V4Arch`.
- **LL/SC `a_cas` retry loops**: Use `abiCallOk_of_v4_noTpidrWith_exclFuel{,_ctx}` + induction on `fuel : Nat` with `wpOps_cons_loadAtm_w32_erased` and `wpOps_cons_storeExcl_w32_erased` (`fuel = 0` closes the `STLXR` failure branch via `omega`; `fuel + 1` retries with `exclFuel fuel`).
- **Uninitialized C bitfield RMW**: Use `wpOps_cons_load_uninit_w{8,16,32,64}_erased` to materialize `ptsToUninit` directly into `ptsToU* .full v` inside V4 `Op.load`.
- **Self-recursive functions (`alloc_slot`, `nontrivial_free`)**: Include self in `callees` with `target := .atom atom.id 0`, `addend := 0`, and supply the well-founded inductive hypothesis into `envCtx.calls` via `fnSpecAt_of_abiCallOk_v4_cc` / `v4CallSpec_of_abiCallOk`.
