# `VerifiedLibraries`: Reusable Verified C & Rust Static Runtime Libraries

`VerifiedLibraries` is a standalone Lake package sitting between `ProofLib` and per-campaign case studies:

```text
Arm64  <  ProofLib  <  VerifiedLibraries  <  CaseStudies/<Campaign>
```

Each subdirectory verifies position-independent `CodeAtom` / `ObjDataAtom` proofs once over abstract `pl : LinkPlacement` (zero concrete binary addresses) so downstream C and Rust binaries link static `musl`, `mallocng`, `libstd`, and CLI drivers via `elab_static_carve` with zero libc hooks and zero re-proving.

---

## 1. Building & Import Convention

### Building `VerifiedLibraries`

```bash
# Build default library targets (Musl, MuslRust, Mallocng, RustStd, CxxAbi, Libcxx):
timeout 600 lake -d VerifiedLibraries build --no-ansi

# Build a single runtime library target:
timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.Musl
timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.MuslRust
timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.Mallocng
timeout 600 lake -d VerifiedLibraries build --no-ansi VerifiedLibraries.RustStd
```

### Import Convention (Keep `.olean` Cones Small)

| Where You Are | What to Import | Why |
|---|---|---|
| **Leaf / application proofs** (`Proofs/*.lean`) | Specific interface or contract modules (`VerifiedLibraries.<Lib>.Proofs.{Interfaces,Contracts,VmaContracts,Iface}`) | Gives `AbiSpec`s and existential `*Iface` records without pulling in generated `*Atoms.lean` tables or runtime proof cones. |
| **Whole-binary linkers** (`Proofs/ExecveLink.lean`, `Proofs/Link.lean`) | Umbrella module (`VerifiedLibraries.<Lib>`) | Brings in turnkey `*Placement`, `*Ctx`, `*GlobalsInit`, `mk*Iface` constructors, and whole-process `_start → main → exit` bridges. |

All files in `VerifiedLibraries/` follow the repository's `module` isolation rules (`set_option autoImplicit false`, plain `public section`, `@[expose]` only on non-`private` `def`s whose bodies callers unfold).

---

## 2. Libraries in This Package

| Library | Umbrella Module | Guide | Scope & Key Exports |
|---|---|---|---|
| **Musl (C)** | [`Musl.lean`](Musl.lean) | [`Musl/README.md`](Musl/README.md) | Minimal static C `musl` runtime: `memset`/`memcpy`, canonical zero-relocation & relocated templates for `memmove`/`bcmp`/`memcmp`/`strlen`/`strnlen`/`memchr`/`strcmp`/`strncmp`/`strcpy`/`strncpy`/`strchr`/`__strchrnul`/`strrchr`/`strstr`/`bsearch`/`snprintf`, `ErrnoOwn`, `read`/`write` (`MuslStdioIface`), CRT startup (`_start → __init_libc → main → exit`), and turnkey `musl_crt_elfRunsTo*` adequacy bridges. |
| **MuslRust** | [`MuslRust.lean`](MuslRust.lean) | [`MuslRust/README.md`](MuslRust/README.md) | Rust-sysroot static `musl` runtime: memory/string ops (`memset`/`memcpy`/`memmove`), `mmap`/`mprotect`/`munmap`/`mremap` (including redeemable `vmaToken` & `VaGranularity` `.gib2` contracts), signals/`abort`, `poll`, `getauxval`/`sysconf`, stock `libc.a` stdio/`strtod`/`floatscan`/locale/getenv/strings/syscalls/pthread/`printf_core` & `compiler_builtins` `f128` proofs, and `PT_TLS` + `.init_array`/`.fini_array` startup (`muslRust_execve_start_reaches`). |
| **Mallocng** | [`Mallocng.lean`](Mallocng.lean) | [`Mallocng/Proofs/README.md`](Mallocng/Proofs/README.md) | Static `musl` `mallocng` allocator (`malloc`, `calloc`, `realloc`, `aligned_alloc`, `posix_memalign`, `free`): existential `MallocngIface` (with decoupled `maxSingleReq` and 3-tier 512 MiB `.mib64` VA slots), `MallocngCallocIface`, `.gib64` `TablePool`, `.gib2` `SlabPoolIface` (`mkSlabPoolMallocngIface`), canonical V4 `BudgetIface`/`OomIface` adapters, and `B = Unit` unbounded `.oomAllowed` `MallocngUnitOomIface` (`mkMallocngUnitOomIface`, `mkMallocngIfaceUnboundedOom`, `mkMallocngOomIfaceUnbounded`, incl. unbounded OOM `calloc_ok` & block bounds). |
| **RustStd** | [`RustStd.lean`](RustStd.lean) | [`RustStd/Proofs/README.md`](RustStd/Proofs/README.md) | Static Rust `libcore`/`liballoc`/`libstd`/`compiler_builtins` runtime: `RustStdIface`, `lang_start_internal`, `RawVec` (`RawVecPoolOps.ofMallocngRebudget`) & `drop_glue` templates, `Fs`/`Env`/`Fmt`/`Io` (`Stdin`/`Stdout`, `CustomError`)/`Sync`, `Str` (`CharEscape`, `StrSearcherNext`), `SwissTableAt`, `BTreeAt`/`BTreePure`/`BTreeTemplates`, `ContainerFocus`, and higher-order `Iter` rules. |
| **Libcxx** | [`Libcxx.lean`](Libcxx.lean) | [`Libcxx/Proofs/README.md`](Libcxx/Proofs/README.md) | LLVM `libc++` runtime (`__shared_count`, `basic_string<char>`, `to_string`, `StdExcept` throw helpers), parametric C++ container predicates (`CxxVecAt`, `CxxRbTreeAt`, `RbPtrTreeOwn`), canonical byte-matched V4 `std::__tree` templates (`__tree_balance_after_insert`, `__tree_remove`, leftmost removal), generic ISA-free `Pure.Introsort` theory, and canonical byte-matched ProofLib V5 `std::sort<uint16_t*>` / `std::find<uint16_t*>` templates (`__find_vectorized`, `__insertion_sort_incomplete`, `__partial_sort_impl`, `__bitset_partition`, `__introsort`, `__sort`). |

---

## 3. Quick Lookup: "I Need `AbiSpec` / `Iface` for X → Import Y"

| Need | Primary Symbols | Leaf / Interface Import | Linker / Umbrella Import |
|---|---|---|---|
| `memset`, `memcpy` (C binary) | `memsetSpec`, `memsetUninitSpec`, `memcpySpec`, `memcpyUninitSpec` | `VerifiedLibraries.Musl.Proofs.Interfaces` | `VerifiedLibraries.Musl` |
| `memmove` (C / Zig `compiler_rt` template) | `zigMemmoveUninitSpec`, `zigMemmoveSpec`, `zigMemmoveInBufSpec`, `zigMemmove_*_{codeAtom,atom,sym}_ok` | `VerifiedLibraries.Musl.Proofs.Memmove` | `VerifiedLibraries.Musl` |
| `bcmp`, `memcmp`, `strlen`, `strnlen`, `memchr` (C / Zig musl templates) | `bcmpSpec`, `memcmpSpec`, `memcmpSelfSpec`, `strlenSpec`, `strnlenSpec`, `memchrSpec`, `*_codeAtom_ok`, `*_sym_ok` | `VerifiedLibraries.Musl.Proofs.MemScan` (`Pure.MemScan`, `MemCmp`) | `VerifiedLibraries.Musl` |
| `strcmp`, `strncmp` (C / Zig musl templates) | `strcmpSpec`, `strcmpPaddedSpec`, `strcmpSameBufSpec`, `strcmpSelfSpec`, `strncmpSpec`, `strncmpPaddedSpec`, `strncmpBufSpec`, `strncmpSameBufSpec`, `strncmpBufSameBufSpec`, `strncmpSelfSpec`, `*_codeAtom_ok`, `*_sym_ok` | `VerifiedLibraries.Musl.Proofs.StrCmp` (`Pure.StrCmp`) | `VerifiedLibraries.Musl` |
| `strcpy`, `strncpy` (C / Zig musl templates) | `strcpy{,Padded,Uninit,UninitPadded}Spec`, `strncpy{,Padded,Buf,BufPadded,Uninit,UninitPadded}Spec`, `*_codeAtom_ok`, `*_atom_ok`, `*_codeAtom_sym_ok`, `*_sym_ok` | `VerifiedLibraries.Musl.Proofs.StrCopy` (`Pure.StrCopy`) | `VerifiedLibraries.Musl` |
| `strrchr`, `strstr` (C / Zig musl templates) | `strrchr{,Padded}Spec`, `memFindSret{,SameBuf}Spec`, `strstr{,Padded,SameBuf}Spec`, `*_codeAtom_ok`, `*_atom_ok`, `*_codeAtom_sym_ok`, `*_sym_ok` | `VerifiedLibraries.Musl.Proofs.StrSearch` (`Pure.StrSearch`) | `VerifiedLibraries.Musl` |
| `bsearch` (C / Zig musl higher-order comparator template) | `bsearchCmpSpec`, `bsearchSpec`, `bsearch_codeAtom_ok`, `bsearch_atom_ok`, `bsearch_sym_ok` | `VerifiedLibraries.Musl.Proofs.Bsearch` (`Pure.Bsearch`) | `VerifiedLibraries.Musl` |
| `memset`, `memcpy`, `memmove` (Rust binary) | `memsetSpec`, `memcpySpec`, `memmoveSpec`, `muslRust_memmove_ok` | `VerifiedLibraries.MuslRust.Proofs.Contracts` | `VerifiedLibraries.MuslRust` |
| `malloc`, `realloc`, `free` (existential) | `MallocngIface`, `mallocNonOomSpec`, `reallocFullSpec`, `freeBudgetSpec`, `HasBlockVaLimit`, `MallocngUnitOomIface` (`B = Unit` unbounded `.oomAllowed`) | `VerifiedLibraries.Mallocng.Proofs.Iface` (`V4.UnitOomIface`) | `VerifiedLibraries.Mallocng` (`mkMallocngIface`, `mkMallocngIfaceGib2`, `mkMallocngUnitOomIface`, `mkMallocngIfaceUnboundedOom`) |
| `calloc` / `.gib2` slab pool | `MallocngCallocIface`, `SlabPoolWrapHeap`, `mkSlabPoolMallocngIface` | `VerifiedLibraries.Mallocng.Proofs.SlabPoolIface` | `VerifiedLibraries.Mallocng` (`mkMallocngCallocIface{,Gib2}`) |
| `mmap`, `mprotect`, `munmap`, `mremap` | `mmapAnonRwSpec{,At}`, `munmapSpec`, `mremapMaymoveSpec{,At}`, `MuslAllocDepsIface{,At}` | `VerifiedLibraries.MuslRust.Proofs.Contracts` | `VerifiedLibraries.MuslRust` (`muslAllocDepsOfPlacement`, `mkMuslAllocDepsAt`) |
| Redeemable-`vmaToken` `mmap`/`munmap`/`mremap` | `mmapAnonRwVmaSpec{,At}`, `munmapVmaSpec{,At}`, `mremapMaymoveVmaSpec{,At}`, `MuslAllocVmaDepsIface{,At}` | `VerifiedLibraries.MuslRust.Proofs.VmaContracts` | `VerifiedLibraries.MuslRust` (`muslAllocVmaDepsOfPlacement`, `mkMuslAllocVmaDepsAt`) |
| `stdin` / `stdout` / `errno` (C binary) | `ErrnoOwn`, `muslStdinReadSpec`, `muslStdoutWriteSpec`, `MuslStdioIface` | `VerifiedLibraries.Musl.Proofs.Interfaces` | `VerifiedLibraries.Musl` (`muslRuntimeStdioIface`) |
| `stdin` / `stdout` / `poll` / `errno` / `getauxval` / `sysconf` (Rust) | `ErrnoOwn`, `LibcPostInitCtx`, `muslStdinReadSpec`, `muslStdoutWriteSpec`, `pollStdioSpec`, `getauxvalSpec`, `sysconfPagesizeSpec` | `VerifiedLibraries.MuslRust.Proofs.Contracts` (+ `Leaves.Poll`) | `VerifiedLibraries.MuslRust` (`MuslRustLeavesPlacement`) |
| Signals & `abort` (`signal`, `sigaction`, `sigaltstack`) | `abortSpec`, `raiseSigabrtSpec`, `muslRust_sigaction_*`, `muslRust_sigaltstack_*` | `VerifiedLibraries.MuslRust.Proofs.Contracts` (+ `Leaves.SigactionBase`) | `VerifiedLibraries.MuslRust` (`MuslRustLeavesPlacement`) |
| `lang_start_internal`, `Stdin`/`Stdout`, `RawVec` | `RustStdIface`, `mkRustStdIface`, `lang_start_internal_*_at_sym_ok` | `VerifiedLibraries.RustStd.Proofs.Iface` (+ `Alloc.RawVecOwn`) | `VerifiedLibraries.RustStd` |
| Generic Rust containers, focus, & iterators | `ContainerFocus`, `RustElemsAt`, `SwissTableAt`, `RustBTreeAt`, `RustBTreeZipperAt`, `BTreeNodeLayout`, `SliceIterAt`, `reaches_iter_try_fold` | `VerifiedLibraries.RustStd.Proofs.{Focus,Containers.ElemRep,Collections.{SwissTableAt,BTreeAt,BTreeTemplates},Pure.BTreePure,Iter.LoopRules}` | `VerifiedLibraries.RustStd` |
| C++ `libc++` `std::string`, `to_string`, `StdExcept`, `shared_ptr`, `std::__tree`, & `std::sort`/`std::find<uint16_t*>` | `LibcxxStringAt`, `CxxRbTreeAt`, `RbPtrTreeOwn`, `libcxx_tree_balance_after_insert_abi_ok`, `libcxx_tree_remove_{abi_ok,leftmost_abi_ok}`, `Pure.Introsort`, `libcxx_std_find_vectorized_u16_*`, `libcxx_std_sort_u16_bundled_*` | `VerifiedLibraries.Libcxx.Proofs.{Iface,Pure.Introsort,Containers.{RbPtrTreeAt,StdExceptAt},Runtime.{RbTreeOps,ToString,StdExcept,Sort.Top}}` | `VerifiedLibraries.Libcxx` |
| C CRT `_start → main → exit` & `ElfRunsTo` | `MuslCrtPlacement`, `musl_crt_execve_start_reaches`, `musl_crt_elfRunsTo{,_at,_brk}` | `VerifiedLibraries.Musl.Proofs.StartupStandalone` | `VerifiedLibraries.Musl` (`musl_execve_start_reaches`) |
| Rust CRT `_start → __init_libc → main → exit` | `MuslRustStartupPlacement`, `MuslRustTlsPhdrLayout`, `MuslRustExecveHooks`, `muslRust_execve_start_reaches` | `VerifiedLibraries.MuslRust.Proofs.Startup.ExecveBridge` | `VerifiedLibraries.MuslRust` |

---

## 4. Dependency Graph Between Libraries

```text
VerifiedLibraries.Musl         (standalone C musl CRT, stdio, memset/memcpy)
VerifiedLibraries.MuslRust     (standalone Rust-sysroot musl leaves + startup)
  ├──► VerifiedLibraries.Mallocng  (depends on MuslRust.Proofs.{Contracts,VmaContracts})
  │      ├──► VerifiedLibraries.RustStd  (depends on MuslRust + Mallocng)
```

---

## 5. Practical Linking Notes & Related Guides

- **Two-stage linking**: Keep layout-generic runtime wiring (`Musl*Placement`, `MallocngPlacement`, `RustStdIface`) in `Proofs/ExecveLink.lean` and import concrete `*BinPlacement` only in `Proofs/Link.lean` alongside `elab_static_carve`.
- **Granularity choice (`VaGranularity`)**: Use `.gib64` (`fullStateWorld`, `3998` VMA slots) by default (`mkMallocngIface`, `muslAllocDepsOfPlacement`); switch to `.gib2` (`fullStateWorldAt .gib2`, `2 MiB` slots) via `mkMuslAllocVmaDepsAt .gib2` + `mkSlabPoolMallocngIface` / `mkMallocngIfaceGib2` for arena-heavy heaps.
- **Signal-capable binaries**: Whenever any reachable path calls `rt_sigaction`, `rt_sigprocmask`, `sigaltstack`, or `abort()`/`rust_panic`, initialize the world with `world_init_with_sigs_of_carve_static`.
- **Related guides**: [`ProofLib/README.md`](../ProofLib/README.md), [`ProofLib/Process/README.md`](../ProofLib/Process/README.md), and `docs/dev/guides/README.md`.
