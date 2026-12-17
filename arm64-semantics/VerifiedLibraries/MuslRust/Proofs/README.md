# `VerifiedLibraries/MuslRust/Proofs`: ProofLib V4 `Shallow` Proof Architecture

All 49 machine-proof modules under `VerifiedLibraries/MuslRust/Proofs/{Leaves,Startup}/` are verified on **ProofLib V4 `Shallow`** (`ProofLib.Arm64.V4.Upper` + `ProofLib.Core.V4.Tactics`, `Origins`/`MemState`/`WorldState`/`RegionLiftTerm`, `Role::Proof`, `0 TCB`) with zero V1 `sym_*` tactics, `module` isolation, and private V4/certificate imports on top-level leaf and startup modules.

## Directory Layout

| Path | Role | Notes |
|---|---|---|
| [`Contracts.lean`](Contracts.lean), [`VmaContracts.lean`](VmaContracts.lean) | Shared `AbiSpec`s & allocator dependency bundles | Zero atom or V4 imports; imported publicly by downstream libraries (`Mallocng`, `RustStd`, `CaseStudies/*`). |
| `Pure/{Auxv,Mem,Mycroft,Tls}.lean` | Pure mathematical models | `auxv` scanning, overlapping byte slices, Mycroft zero-byte mask, parameterized `PT_TLS` layout (`Pure.IsTlsAlign`, `Pure.tlsTotalSize`, `Pure.copyTlsTp{,8}`). |
| [`V4/CcTable.lean`](V4/CcTable.lean) | Immutable AAPCS64 `CallConv` table | `muslCcTable` (`cc0_0`..`cc7_1`) and `callConvToCallSig?_cc*`, kept separate from `ShallowHelpers` so proof-helper edits never invalidate generated certificates. |
| [`V4/ShallowHelpers.lean`](V4/ShallowHelpers.lean) | Shared `ProofLib.V4.Shallow` bridges & steppers | `shallowStateOfSep`, `memState{Empty,SingleMut,SingleImmut,2,3,4}`, `abiCallOk_of_{regionLiftTerm_abiSpec,v4}_{noTpidr,noTpidrWith,tpidr,tpidrWith}*`, `fnSpecAt_of_abiCallOk_v4`, `errnoOwn_dup_tpidr`, offset-based `wpOps_cons_{load,store}_{shallow,world}_off_erased`, indirect/tail-call world steppers, and `regionLiftTerm_loop_erased`. |
| [`V4/MuslAtomRules.lean`](V4/MuslAtomRules.lean), [`V4/MuslAtomBridge.lean`](V4/MuslAtomBridge.lean), [`V4/MuslAtomViews.lean`](V4/MuslAtomViews.lean) | Placement-generic `CodeAtom` V4 bridge & derived atom views for musl | Layered strictly on `ProofLib.Arm64.V4.*` (0 TCB); see extensions below. |
| [`Build/decompile.toml`](Build/decompile.toml) + `V4/*V4.lean` | Out-of-source V4 cert synthesis (`Generated/*`) & lowering wrappers | All V4 hints, L1/L2 IR, and Cert 1/2 (`checkArm64Atom`/`checkMuslAtom` + `checkRaise .erased`) are emitted into `.gitignore`d `Generated/` via `ensureDecompiles` with global `v4_no_tpidr = true` (`v4_no_tpidr = false` only on `errno_location` [reads `TPIDR_EL0`] and `exit`/`exit_exit` [`SVC #0`]); `V4/*V4.lean` exports only placement-generic lowering wrappers and split-segment lemmas. |
| `Leaves/*.lean` (30 modules) | Verified leaf `@[fn_spec]` proofs | String/memory (`Memcmp`, `Memcpy*`, `Memmove*`, `Memset`, `Strlen`), fast-path (`VmWaitDummy`, `ErrnoLocation`, `SyscallRet`, `Lock`, `Sysconf`, `Getauxval`), syscalls (`SyscallCp`, `Read`, `Write`, `Poll`, `Sigaltstack`, `Mprotect`, `Munmap`, `Mremap`, `Mmap`, `VmaSyscalls`, `AllocDeps*`), signals & abort (`Abort`, `Sigaction*`). |
| `Startup/*.lean` (20 modules) | End-to-end `_start → __init_libc → .init_array → main → .fini_array → exit` | `SetThreadArea`, `InitDummy`, `CopyTls`, `InitTp`, `StaticInitTls*` (default `builtin_tls` + parameterized `StaticInitTlsParam{,Tail}` including inline `SYS_mmap` slow path), `InitLibc*` (`InitLibc{,Tail,Param}`), `StdioExit`, `LibcStartInit`, `ExitFini`, `UnderExit`, `Exit`, `LibcStartMain`, `Start`, `ExecveBridge`, `LargeTlsTests`. |

## `MuslAtomBridge` Extensions Over `Arm64AtomBridge`

`V4/MuslAtomRules.lean` and `V4/MuslAtomBridge.lean` reuse `ProofLib.Arm64.V4.Arm64Rules*` and `Arm64AtomBridge` while adding the musl-specific lowering rules needed by static AArch64 musl:

1. **Bounded stack layout (`MuslFrameChunksAbLayout`)**: exposes `sp0.toNat % 16 = 0 ∧ frameSize ≤ sp0.toNat ∧ stackNeed ≤ sp0.toNat`, yielding `MuslFrameChunksAbLayout.alloca_ne_zero` (`ab slot ≠ 0#64`) for stack buffers passed to syscalls and callees (`poll`, `sigaltstack`, `raise`, `signal`, `__libc_sigaction`).
2. **Syscalls (`MuslSvcCallDesc`)**: lowers returning `SVC #0` instructions to `Op.call` over the live register subset for arbitrary polymorphic `onExit : ProcessOutcome → Prop` (supporting symbolic syscall numbers in `__syscall_cp_c` and signal delivery in `raise`/`abort`), plus exiting `SVC #0` (`_Exit`).
3. **Relocated addressing & GOT**: standalone `.adrpHi21` (`symAddr &&& ~~~0xfff#64`), `.addLo12`, `.ldst{8,16,32,64}Lo12`, and both adjacent (`relaxableGotPairAt`) and interleaved (`.adrGotPage` + `.ld64GotLo12Nc` via persistent `GotSlotFrozen`) GOT loads.
4. **Indirect calls & tail jumps**: `BLR` → `Op.callInd` and `BR` → `Term.tailCallInd` (`close_file`, `libc_start_init`, `libc_exit_fini`, `libc_start_main_stage2`).
5. **Hardware & atomic idioms**: `MRS DCZID_EL0` (`const .w64 4#64`) + `DC ZVA` (4×16B zero stores) for `memset`, and a 4-instruction fused 32-bit LL/SC atomic-OR loop (`ldaxr/orr/stlxr/cbnz -12`) → `Op.rmwAtm .or .w32 .acqRel` (discharging the retry loop internally via `Reaches.intro_exclFuel` + induction) for `__libc_sigaction`.
6. **Polymorphic hooks & `TPIDR_EL0` initialization**: startup/teardown functions threading unconstrained polymorphic `SepProp` hooks (`Exit`, `ExitFini`, `LibcStartInit`, `LibcStartMain`, `Start`) or transitioning `tpidrOwn .full → .discarded` (`InitTp`, `StaticInitTls`, `InitLibc`) split cleanly around those call sites so polymorphic or `.full` resources frame outside `reaches_elim_tpidr_discarded`.
7. **Unified VM syscall certs (`V4/VmSyscallsV4.lean`)**: `Mprotect`, `Munmap`, `Mremap`, `Mmap`, `VmaSyscalls`, and `AllocDepsAt` share one set of Cert 1 + Cert 2 lowerings and five parameterized generic V4 WP theorems (`*_v4_generic`) instantiated per `VaGranularity` and `vmaToken` contract.

## Module Hygiene & Verification Conventions

- Every file starts with `module`, avoids `import all` and blanket `@[expose] public section`, and exports unchanged public theorem signatures and `@[fn_spec]` annotations; top-level leaf/startup proof modules keep `Generated/*`, `ShallowHelpers`, `ProofLib.Arm64.V4.Upper`, and `ProofLib.Core.V4.Tactics` private (internal base helpers `MemcpyBase`, `MemmoveBase`, `SigactionLibc`, and `StaticInitTlsTail` use `public import` only where V4 types appear in their shared helper signatures).
- Never import `ProofLib.Arm64.V4.Arm64WpSteps` alongside `ProofLib.Arm64.V4.Upper` (avoids duplicate-symbol private-closure collisions during `lean-ide axioms` / `axiom-audit --strict`).
- Build and verify: `timeout 600 lake -d VerifiedLibraries build --no-ansi --wfail VerifiedLibraries.MuslRust`
