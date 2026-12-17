// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` ProofLib V4 Gate 3 instruction-weighted liftability census across real
//! compiled AArch64 ELF binaries.
//!
//! Measures exact instruction-weighted liftability (whole-function fallback counts as 0%),
//! `Op::IsaRaw` island fraction (with `RawTiming` breakdown), `Op::Assert` counts, and ranked
//! unlifted/fallback AArch64 opcode and pattern blockers — separating task-local functions from
//! shared runtime libraries (musl / mallocng / libc / CRT / libcxx / libunwind / Rust std).

use crate::atoms::{ParsedReloc, RelocKind, RodataStore, TargetRef};
use crate::fn_lift;
use anyhow::{Context, Result};
use object::{Object, ObjectSection, ObjectSymbol, SectionKind, SymbolKind};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use vdec_arm64::decode::{Instr, decode_leaf_word};
use vdec_arm64::{Arm64Loc, Arm64V4Insn, decode_v4_word, lift_arm64_v4_with_jump_tables};
use vdec_core::call_conv::{CallConvRegistry, CallConvSource, InferredCallConv};
use vdec_core::ir::{Op, RawTiming};
use vdec_core::isa::{RelocInfo, V4LiftConfig};
use vdec_core::leak::LeakModel;

/// Provenance bucket separating task-local code from shared verified runtime libraries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum FnScope {
    TaskLocal,
    SharedRuntime,
}

/// Extracted AArch64 function from an ELF `.symtab` + executable section.
#[derive(Debug, Clone)]
pub struct ElfFunction {
    pub name: String,
    pub source_file: String,
    pub va: u64,
    pub size: u64,
    pub bytes: Vec<u8>,
    pub scope: FnScope,
}

/// Aggregated liftability metrics for one cohort (task-local, shared runtime, or full binary).
#[derive(Debug, Clone, Default, Serialize)]
pub struct CohortMetrics {
    pub total_fns: usize,
    pub lifted_fns: usize,
    pub total_insns: usize,
    /// Strict whole-function lifted instruction count (any failing function contributes 0).
    pub lifted_insns: usize,
    /// `Op::IsaRaw` count in lifted L1 IR.
    pub island_ops: usize,
    pub island_dit_safe: usize,
    pub island_leak_inputs: usize,
    pub island_var_time: usize,
    pub fns_with_islands: usize,
    /// `Op::Assert` count in lifted L1 IR.
    pub assert_ops: usize,
    pub fns_with_asserts: usize,
    /// Number of recovered `Term::Switch` jump tables in lifted functions.
    pub switch_terms: usize,
    /// Island counts keyed by `raw_id` name.
    pub island_by_name: BTreeMap<String, usize>,
}

impl CohortMetrics {
    pub fn liftability_pct(&self) -> f64 {
        if self.total_insns == 0 {
            100.0
        } else {
            100.0 * (self.lifted_insns as f64) / (self.total_insns as f64)
        }
    }

    pub fn fn_liftability_pct(&self) -> f64 {
        if self.total_fns == 0 {
            100.0
        } else {
            100.0 * (self.lifted_fns as f64) / (self.total_fns as f64)
        }
    }

    pub fn island_fraction_pct(&self) -> f64 {
        if self.lifted_insns == 0 {
            0.0
        } else {
            100.0 * (self.island_ops as f64) / (self.lifted_insns as f64)
        }
    }

    pub fn merge_from(&mut self, other: &CohortMetrics) {
        self.total_fns += other.total_fns;
        self.lifted_fns += other.lifted_fns;
        self.total_insns += other.total_insns;
        self.lifted_insns += other.lifted_insns;
        self.island_ops += other.island_ops;
        self.island_dit_safe += other.island_dit_safe;
        self.island_leak_inputs += other.island_leak_inputs;
        self.island_var_time += other.island_var_time;
        self.fns_with_islands += other.fns_with_islands;
        self.assert_ops += other.assert_ops;
        self.fns_with_asserts += other.fns_with_asserts;
        self.switch_terms += other.switch_terms;
        for (k, &v) in &other.island_by_name {
            *self.island_by_name.entry(k.clone()).or_insert(0) += v;
        }
    }
}

/// Blocker entry attributing failed functions / blocked instructions to a specific cause.
#[derive(Debug, Clone, Default, Serialize)]
pub struct BlockerStats {
    pub key: String,
    pub blocked_insns: usize,
    pub blocked_fns: usize,
    pub occurrences: usize,
    pub example_fn: String,
    pub example_word: Option<u32>,
}

/// Per-binary V4 liftability census result.
#[derive(Debug, Clone, Serialize)]
pub struct BinaryCensusReport {
    pub label: String,
    pub path: String,
    pub leak_model: String,
    pub task_local: CohortMetrics,
    pub shared_runtime: CohortMetrics,
    pub full_binary: CohortMetrics,
    pub first_blockers_task: Vec<BlockerStats>,
    pub first_blockers_all: Vec<BlockerStats>,
    pub insn_blockers_task: Vec<BlockerStats>,
    pub insn_blockers_all: Vec<BlockerStats>,
    pub sole_unlock_task: Vec<BlockerStats>,
}

/// Combined multi-binary V4 liftability census report.
#[derive(Debug, Clone, Serialize)]
pub struct MultiBinaryCensusReport {
    pub leak_model: String,
    pub binaries: Vec<BinaryCensusReport>,
    pub aggregate_task_local: CohortMetrics,
    pub aggregate_shared_runtime: CohortMetrics,
    pub aggregate_full_binary: CohortMetrics,
    pub top_first_blockers_task: Vec<BlockerStats>,
    pub top_insn_blockers_task: Vec<BlockerStats>,
    pub top_sole_unlock_task: Vec<BlockerStats>,
    pub top_first_blockers_all: Vec<BlockerStats>,
}

/// Classify whether an ELF function belongs to a shared runtime library (musl / mallocng /
/// libc / CRT / libunwind / libcxx / libcxxabi / Rust std) vs. task-local code.
pub fn classify_fn_scope(sym_name: &str, source_file: &str) -> FnScope {
    let f = source_file.rsplit('/').next().unwrap_or(source_file);
    const RUNTIME_FILES: &[&str] = &[
        "crt1.c",
        "Scrt1.c",
        "rcrt1.c",
        "crti.s",
        "crtn.s",
        "__libc_start_main.c",
        "__init_tls.c",
        "__stack_chk_fail.c",
        "__errno_location.c",
        "__lock.c",
        "__stdio_close.c",
        "__stdio_exit.c",
        "__stdio_read.c",
        "__stdio_seek.c",
        "__stdio_write.c",
        "__stdout_write.c",
        "__towrite.c",
        "__toread.c",
        "__uflow.c",
        "__overflow.c",
        "__fdopen.c",
        "__fmodeflags.c",
        "__syscall_cp.c",
        "syscall_ret.c",
        "syscall_cp.c",
        "syscall.c",
        "exit.c",
        "_Exit.c",
        "abort.c",
        "atexit.c",
        "free.c",
        "malloc.c",
        "calloc.c",
        "realloc.c",
        "lite_malloc.c",
        "donate.c",
        "malloc_usable_size.c",
        "meta.c",
        "replaced.c",
        "aligned_alloc.c",
        "mmap.c",
        "munmap.c",
        "mremap.c",
        "mprotect.c",
        "madvise.c",
        "brk.c",
        "sbrk.c",
        "memcpy.c",
        "memcpy.S",
        "memmove.c",
        "memmove.S",
        "memset.c",
        "memset.S",
        "memcmp.c",
        "memchr.c",
        "strlen.c",
        "strcmp.c",
        "strncmp.c",
        "strcpy.c",
        "strncpy.c",
        "strchr.c",
        "strchrnul.c",
        "strrchr.c",
        "strstr.c",
        "strerror.c",
        "read.c",
        "write.c",
        "writev.c",
        "open.c",
        "close.c",
        "lseek.c",
        "ioctl.c",
        "fcntl.c",
        "fstat.c",
        "stat.c",
        "isatty.c",
        "stdio.c",
        "stdin.c",
        "stdout.c",
        "stderr.c",
        "printf.c",
        "fprintf.c",
        "vfprintf.c",
        "snprintf.c",
        "vsnprintf.c",
        "sprintf.c",
        "fwrite.c",
        "fread.c",
        "fflush.c",
        "fputs.c",
        "puts.c",
        "fputc.c",
        "fgetc.c",
        "fgets.c",
        "fopen.c",
        "fclose.c",
        "ungetc.c",
        "ofl.c",
        "ofl_add.c",
        "vfwprintf.c",
        "qsort.c",
        "qsort_nr.c",
        "bsearch.c",
        "strtol.c",
        "strtod.c",
        "floatscan.c",
        "intscan.c",
        "shgetc.c",
        "raise.c",
        "kill.c",
        "sigprocmask.c",
        "sigaction.c",
        "pthread_self.c",
        "pthread_mutex_lock.c",
        "pthread_mutex_unlock.c",
        "pthread_once.c",
        "pthread_key_create.c",
        "pthread_setspecific.c",
        "pthread_getspecific.c",
        "pthread_cleanup_push.c",
        "__set_thread_area.c",
        "vdsosym.c",
        "a_crash.c",
        "UnwindRegistersSave.S",
        "UnwindRegistersRestore.S",
        "UnwindLevel1.c",
        "UnwindLevel1-gcc-ext.c",
        "Unwind-EHABI.cpp",
        "libunwind.cpp",
        "cxa_exception.cpp",
        "cxa_personality.cpp",
        "cxa_handlers.cpp",
        "cxa_default_handlers.cpp",
        "cxa_guard.cpp",
        "cxa_aux_runtime.cpp",
        "cxa_demangle.cpp",
        "cxa_vector.cpp",
        "cxa_virtual.cpp",
        "cxa_exception_storage.cpp",
        "stdlib_exception.cpp",
        "stdlib_stdexcept.cpp",
        "stdlib_typeinfo.cpp",
        "private_typeinfo.cpp",
        "abort_message.cpp",
        "new.cpp",
        "new_helpers.cpp",
        "string.cpp",
        "stdexcept.cpp",
        "exception.cpp",
        "memory.cpp",
        "hash.cpp",
        "charconv.cpp",
        "ios.cpp",
        "iostream.cpp",
        "locale.cpp",
        "mutex.cpp",
        "verbose_abort.cpp",
    ];
    if RUNTIME_FILES.contains(&f) {
        return FnScope::SharedRuntime;
    }
    if f.starts_with("core.")
        || f.starts_with("alloc.")
        || f.starts_with("std.")
        || f.starts_with("compiler_builtins.")
        || f.starts_with("panic_abort.")
        || f.starts_with("panic_unwind.")
        || f.starts_with("libc.")
        || f.starts_with("hashbrown_rt")
        || f.starts_with("musl")
        || f.starts_with("mallocng")
        || f.starts_with("libunwind")
        || f.starts_with("cxa_")
    {
        return FnScope::SharedRuntime;
    }

    // Symbol-name patterns for runtime / CRT / Rust std / libcxx / libunwind / outline atomics.
    const RUNTIME_EXACT: &[&str] = &[
        "_start",
        "_start_c",
        "_init",
        "_fini",
        "__libc_start_main",
        "__libc_exit_fini",
        "__libc_malloc_impl",
        "__libc_free",
        "__libc_realloc",
        "__libc_calloc",
        "__malloc_allzerop",
        "__malloc_donate",
        "__errno_location",
        "__lock",
        "__unlock",
        "__syscall_ret",
        "__syscall_cp",
        "__syscall_cp_c",
        "__stdio_read",
        "__stdio_write",
        "__stdio_seek",
        "__stdio_close",
        "__stdio_exit",
        "__stdout_write",
        "__towrite",
        "__toread",
        "__uflow",
        "__overflow",
        "__init_tls",
        "__init_tp",
        "__copy_tls",
        "__stack_chk_fail",
        "__restore_sigs",
        "__block_all_sigs",
        "__block_app_sigs",
        "__default_termios",
        "__funcs_on_exit",
        "__simple_malloc",
        "__expand_heap",
        "__mmap",
        "__munmap",
        "__mremap",
        "__mprotect",
        "__madvise",
        "__brk",
        "malloc",
        "free",
        "calloc",
        "realloc",
        "aligned_alloc",
        "malloc_usable_size",
        "mmap",
        "munmap",
        "mremap",
        "mprotect",
        "madvise",
        "brk",
        "sbrk",
        "memcpy",
        "memmove",
        "memset",
        "memcmp",
        "memchr",
        "strlen",
        "strcmp",
        "strncmp",
        "strcpy",
        "strncpy",
        "strchr",
        "strchrnul",
        "strrchr",
        "strstr",
        "abort",
        "exit",
        "_Exit",
        "atexit",
        "raise",
        "kill",
        "read",
        "write",
        "writev",
        "open",
        "close",
        "lseek",
        "ioctl",
        "fcntl",
        "fstat",
        "stat",
        "isatty",
        "printf",
        "fprintf",
        "vfprintf",
        "snprintf",
        "vsnprintf",
        "sprintf",
        "fwrite",
        "fread",
        "fflush",
        "fputs",
        "puts",
        "fputc",
        "fgetc",
        "fgets",
        "fopen",
        "fclose",
        "qsort",
        "bsearch",
        "strtol",
        "strtoul",
        "strtoll",
        "strtoull",
        "strtod",
        "__rust_alloc",
        "__rust_dealloc",
        "__rust_realloc",
        "__rust_alloc_zeroed",
        "__rust_alloc_error_handler",
        "__rust_no_alloc_shim_is_unstable_v2",
        "rust_begin_unwind",
        "rust_panic",
        "__rdl_alloc",
        "__rdl_dealloc",
        "__rdl_realloc",
        "__rdl_alloc_zeroed",
    ];
    if RUNTIME_EXACT.contains(&sym_name) {
        return FnScope::SharedRuntime;
    }
    if sym_name.starts_with("__aarch64_")
        || sym_name.starts_with("__cxa_")
        || sym_name.starts_with("_Unwind_")
        || sym_name.starts_with("__gxx_personality")
        || sym_name.starts_with("_ZNSt3__1")
        || sym_name.starts_with("_ZNKSt3__1")
        || sym_name.starts_with("_ZN9libunwind")
        || sym_name.starts_with("_ZNK9libunwind")
        || sym_name.starts_with("_ZN10__cxxabiv1")
        || sym_name.starts_with("_ZNK10__cxxabiv1")
        || sym_name.starts_with("_Znwm")
        || sym_name.starts_with("_Znam")
        || sym_name.starts_with("_ZdlPv")
        || sym_name.starts_with("_ZdaPv")
        || sym_name.starts_with("_ZN4core")
        || sym_name.starts_with("_ZN5alloc")
        || sym_name.starts_with("_ZN3std")
        || sym_name.starts_with("_ZN17compiler_builtins")
        || sym_name.starts_with("_ZN11panic_abort")
        || sym_name.starts_with("core::")
        || sym_name.starts_with("alloc::")
        || sym_name.starts_with("std::")
        || sym_name.starts_with("unw_")
        || sym_name.starts_with("__unw_")
        || sym_name.starts_with("frexp")
        || sym_name.starts_with("ldexp")
        || sym_name.starts_with("scalbn")
        || sym_name.starts_with("copysign")
        || (sym_name.starts_with("_R")
            && (sym_name.contains("_4core")
                || sym_name.contains("_5alloc")
                || sym_name.contains("_3std")
                || sym_name.contains("_17compiler_builtins")
                || sym_name.contains("_11panic_abort")
                || sym_name.contains("_12panic_unwind")
                || sym_name.contains("_5gimli")
                || sym_name.contains("_6object")
                || sym_name.contains("_6adler2")
                || sym_name.contains("_14miniz_oxide")
                || sym_name.contains("_9addr2line")
                || sym_name.contains("_11rustc_demangle")
                || sym_name.contains("_4libc")
                || sym_name.contains("_6unwind")))
        || sym_name.starts_with("__libc_")
        || sym_name.starts_with("__pthread_")
        || sym_name.starts_with("pthread_")
        || sym_name.starts_with("alloc_group")
        || sym_name.starts_with("alloc_meta")
        || sym_name.starts_with("alloc_fwd")
        || sym_name.starts_with("alloc_rev")
        || sym_name.starts_with("enframe")
        || sym_name.starts_with("nontrivial_free")
        || sym_name.starts_with("free_group")
        || sym_name.starts_with("trylock")
        || sym_name.starts_with("step_up")
        || sym_name.starts_with("dequeue")
        || sym_name.starts_with("queue")
        || sym_name.starts_with("size_to_class")
        || sym_name.starts_with("get_meta")
        || sym_name.starts_with("get_stride")
        || sym_name.starts_with("get_slot_index")
        || sym_name.starts_with("get_nominal_size")
        || sym_name.starts_with("ib_to_sc")
        || sym_name.starts_with("okay_to_free")
        || sym_name.starts_with("get_random_secret")
        || sym_name.starts_with("__floatscan")
        || sym_name.starts_with("__intscan")
        || sym_name.starts_with("__shgetc")
        || sym_name.starts_with("__shlim")
        || sym_name.starts_with("__ofl_")
        || sym_name.starts_with("__stdio_")
        || sym_name.starts_with("dummy")
        || sym_name.starts_with("__dso_handle")
        || sym_name.starts_with("__aeabi_")
        || sym_name.starts_with("__ashl")
        || sym_name.starts_with("__lshr")
        || sym_name.starts_with("__udiv")
        || sym_name.starts_with("__umod")
        || sym_name.starts_with("__div")
        || sym_name.starts_with("__mod")
        || sym_name.starts_with("__mul")
        || sym_name.starts_with("__addtf")
        || sym_name.starts_with("__subtf")
        || sym_name.starts_with("__multf")
        || sym_name.starts_with("__divtf")
        || sym_name.starts_with("__extend")
        || sym_name.starts_with("__trunc")
        || sym_name.starts_with("__fix")
        || sym_name.starts_with("__float")
        || sym_name.starts_with("__cmptf")
        || sym_name.starts_with("__eqtf")
        || sym_name.starts_with("__netf")
        || sym_name.starts_with("__lttf")
        || sym_name.starts_with("__letf")
        || sym_name.starts_with("__gttf")
        || sym_name.starts_with("__getf")
        || sym_name.starts_with("__unord")
    {
        return FnScope::SharedRuntime;
    }
    FnScope::TaskLocal
}

fn is_likely_noreturn_sym(sym: &str) -> bool {
    sym == "abort"
        || sym == "exit"
        || sym == "_Exit"
        || sym == "__stack_chk_fail"
        || sym == "__assert_fail"
        || sym == "rust_begin_unwind"
        || sym == "rust_panic"
        || sym == "__cxa_throw"
        || sym == "__cxa_rethrow"
        || sym == "_Unwind_Resume"
        || sym.contains("abort_message")
        || sym.contains("throw_length_error")
        || sym.contains("throw_out_of_range")
        || sym.contains("throw_bad_alloc")
        || sym.contains("panic_bounds_check")
        || sym.contains("panic_const")
        || sym.contains("panic_fmt")
        || sym.contains("panic_explicit")
        || sym.contains("panic_nounwind")
        || sym.contains("begin_panic")
        || sym.contains("handle_alloc_error")
        || sym.contains("slice_end_index_len_fail")
        || sym.contains("slice_start_index_len_fail")
        || sym.contains("slice_index_order_fail")
        || sym.contains("expect_failed")
        || sym.contains("unwrap_failed")
        || sym.contains("capacity_overflow")
        || sym.contains("reserve_overflow")
}

/// Extracted ELF memory image for resolving inter-function calls and `.rodata` jump tables.
struct ElfImage {
    functions: Vec<ElfFunction>,
    /// Map VA -> symbol name (for direct BL / B call targets).
    va_to_sym: BTreeMap<u64, String>,
    /// Read-only/data sections: `(va_start, va_end, sec_ident)`.
    data_sections: Vec<(u64, u64, String)>,
    rodata: RodataStore,
}

fn load_elf_image(path: &Path) -> Result<ElfImage> {
    let raw = fs::read(path).with_context(|| format!("reading ELF {}", path.display()))?;
    let obj = object::File::parse(&*raw)
        .with_context(|| format!("parsing ELF {}", path.display()))?;

    let mut sec_bytes: BTreeMap<usize, (u64, Vec<u8>)> = BTreeMap::new();
    let mut data_sections = Vec::new();
    let mut rodata = RodataStore::default();

    for sec in obj.sections() {
        let addr = sec.address();
        let data = match sec.data() {
            Ok(d) if !d.is_empty() => d.to_vec(),
            _ => continue,
        };
        let end = addr.saturating_add(data.len() as u64);
        sec_bytes.insert(sec.index().0, (addr, data.clone()));
        let kind = sec.kind();
        let name = sec.name().unwrap_or("");
        if matches!(
            kind,
            SectionKind::ReadOnlyData
                | SectionKind::ReadOnlyDataWithRel
                | SectionKind::ReadOnlyString
                | SectionKind::Data
        ) || name.starts_with(".rodata")
        {
            let ident = format!("__elf_sec_{}", sec.index().0);
            rodata.insert_rodata(ident.clone(), data);
            data_sections.push((addr, end, ident));
        }
    }

    let mut va_to_sym: BTreeMap<u64, String> = BTreeMap::new();
    let mut current_file = String::new();
    let mut seen_ranges: BTreeMap<(u64, u64), usize> = BTreeMap::new();
    let mut functions: Vec<ElfFunction> = Vec::new();

    for sym in obj.symbols() {
        if sym.kind() == SymbolKind::File {
            if let Ok(name) = sym.name() {
                current_file = name.to_string();
            }
            continue;
        }
        let name = match sym.name() {
            Ok(n) if !n.is_empty() => n.to_string(),
            _ => continue,
        };
        if sym.kind() != SymbolKind::Text {
            continue;
        }
        let va = sym.address();
        let size = sym.size();
        va_to_sym.entry(va).or_insert_with(|| name.clone());
        if size == 0 || !size.is_multiple_of(4) {
            continue;
        }
        let Some(sec_idx) = sym.section_index() else {
            continue;
        };
        let Some((sec_addr, sec_data)) = sec_bytes.get(&sec_idx.0) else {
            continue;
        };
        if va < *sec_addr {
            continue;
        }
        let rel_off = (va - *sec_addr) as usize;
        let end_off = rel_off.saturating_add(size as usize);
        let Some(bytes) = sec_data.get(rel_off..end_off) else {
            continue;
        };

        let scope = classify_fn_scope(&name, &current_file);
        if let Some(&existing_idx) = seen_ranges.get(&(va, size)) {
            // Prefer non-empty / non-local / task-local alias name.
            if functions[existing_idx].scope == FnScope::SharedRuntime
                && scope == FnScope::TaskLocal
            {
                functions[existing_idx].name = name;
                functions[existing_idx].source_file = current_file.clone();
                functions[existing_idx].scope = scope;
            }
            continue;
        }
        seen_ranges.insert((va, size), functions.len());
        functions.push(ElfFunction {
            name,
            source_file: current_file.clone(),
            va,
            size,
            bytes: bytes.to_vec(),
            scope,
        });
    }

    Ok(ElfImage {
        functions,
        va_to_sym,
        data_sections,
        rodata,
    })
}

/// Synthesize `RelocInfo` (for `lift_arm64_v4_with_jump_tables`) and `ParsedReloc` (for
/// `recover_v4_jump_tables_at`) for a linked ELF function.
fn synthesize_elf_relocs(
    func: &ElfFunction,
    img: &ElfImage,
) -> (Vec<RelocInfo>, Vec<ParsedReloc>, CallConvRegistry<Arm64Loc>) {
    let mut relocs = Vec::new();
    let mut parsed_relocs = Vec::new();
    let mut cc_registry = CallConvRegistry::new();
    let fn_start = func.va;
    let fn_end = func.va.saturating_add(func.size);

    // Track ADRP page values per register to resolve ADRP + ADD/LDR pairs into `.rodata`.
    let mut adrp_pages: [Option<(usize, u64)>; 32] = [None; 32];

    for (idx, chunk) in func.bytes.chunks_exact(4).enumerate() {
        let off = (idx * 4) as u64;
        let pc = fn_start.wrapping_add(off);
        let word = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        let Ok(instr) = decode_leaf_word(word, off as usize) else {
            continue;
        };
        match instr {
            Instr::Bl(imm) => {
                let target_va = (pc as i64).wrapping_add(imm as i64) as u64;
                let sym_name = img
                    .va_to_sym
                    .get(&target_va)
                    .cloned()
                    .unwrap_or_else(|| format!("sub_{target_va:x}"));
                if is_likely_noreturn_sym(&sym_name) {
                    cc_registry.register(
                        sym_name.clone(),
                        InferredCallConv {
                            cc: vdec_arm64::aapcs64_call_conv("aapcs64_0_0", 0, 0, 0, 0, false),
                            source: CallConvSource::SameModule,
                            is_noreturn: true,
                        },
                    );
                }
                relocs.push(RelocInfo {
                    offset: off,
                    sym_name: sym_name.clone(),
                    addend: 0,
                    is_local_atom: false,
                    kind: vdec_core::isa::RelocKind::CallOrJump,
                });
                parsed_relocs.push(ParsedReloc {
                    offset: off as usize,
                    kind: RelocKind::Call26,
                    target: Some(TargetRef::Sym {
                        name: sym_name,
                        weak: false,
                    }),
                    addend: 0,
                });
            }
            Instr::B(imm) => {
                let target_va = (pc as i64).wrapping_add(imm as i64) as u64;
                if target_va < fn_start || target_va >= fn_end {
                    let sym_name = img
                        .va_to_sym
                        .get(&target_va)
                        .cloned()
                        .unwrap_or_else(|| format!("tail_{target_va:x}"));
                    relocs.push(RelocInfo {
                        offset: off,
                        sym_name: sym_name.clone(),
                        addend: 0,
                        is_local_atom: false,
                        kind: vdec_core::isa::RelocKind::CallOrJump,
                    });
                    parsed_relocs.push(ParsedReloc {
                        offset: off as usize,
                        kind: RelocKind::Jump26,
                        target: Some(TargetRef::Sym {
                            name: sym_name,
                            weak: false,
                        }),
                        addend: 0,
                    });
                }
            }
            Instr::Adr { is_page: true, rd, imm } => {
                let page = ((pc & !0xfff) as i64).wrapping_add(imm) as u64;
                if let vdec_arm64::decode::Reg::Gpr(r) = rd {
                    adrp_pages[r as usize] = Some((off as usize, page));
                }
            }
            Instr::AddSubImm {
                op: vdec_arm64::decode::AddSubOp::ADD,
                rd,
                rn,
                imm12,
                shift12,
                ..
            } => {
                let imm = if shift12 { (imm12 as u64) << 12 } else { imm12 as u64 };
                if let vdec_arm64::decode::Reg::Gpr(rn_idx) = rn {
                    if let Some((adrp_off, page)) = adrp_pages[rn_idx as usize] {
                        let target_va = page.wrapping_add(imm);
                        if let Some((sec_start, _, sec_ident)) = img
                            .data_sections
                            .iter()
                            .find(|(s, e, _)| target_va >= *s && target_va < *e)
                        {
                            let addend = (target_va - *sec_start) as i64;
                            parsed_relocs.push(ParsedReloc {
                                offset: adrp_off,
                                kind: RelocKind::AdrpHi21,
                                target: Some(TargetRef::Sym {
                                    name: sec_ident.clone(),
                                    weak: false,
                                }),
                                addend,
                            });
                            parsed_relocs.push(ParsedReloc {
                                offset: off as usize,
                                kind: RelocKind::AddLo12,
                                target: Some(TargetRef::Sym {
                                    name: sec_ident.clone(),
                                    weak: false,
                                }),
                                addend,
                            });
                        }
                    }
                }
                if let vdec_arm64::decode::Reg::Gpr(rd_idx) = rd {
                    adrp_pages[rd_idx as usize] = None;
                }
            }
            Instr::Adr { is_page: false, rd, imm } => {
                let target_va = (pc as i64).wrapping_add(imm) as u64;
                if let Some((sec_start, _, sec_ident)) = img
                    .data_sections
                    .iter()
                    .find(|(s, e, _)| target_va >= *s && target_va < *e)
                {
                    let addend = (target_va - *sec_start) as i64;
                    parsed_relocs.push(ParsedReloc {
                        offset: off as usize,
                        kind: RelocKind::AdrpHi21,
                        target: Some(TargetRef::Sym {
                            name: sec_ident.clone(),
                            weak: false,
                        }),
                        addend,
                    });
                }
                if let vdec_arm64::decode::Reg::Gpr(rd_idx) = rd {
                    adrp_pages[rd_idx as usize] = None;
                }
            }
            _ => {}
        }
    }

    (relocs, parsed_relocs, cc_registry)
}

/// Classify a decoded AArch64 opcode word that failed `decode_v4_word` into a stable human-readable
/// AArch64 encoding family so census blocker rankings group identical instructions cleanly.
pub fn classify_undecoded_arm64_word(word: u32) -> String {
    // Check common AArch64 instruction encodings not yet in `decode_leaf_word`.
    if (word & 0xbf00_0000) == 0x1800_0000 {
        return "decode:LDR_literal_gpr".to_string();
    }
    if (word & 0x3f00_0000) == 0x1c00_0000 {
        return "decode:LDR_literal_simd_fp".to_string();
    }
    if (word & 0xff00_0000) == 0x9800_0000 {
        return "decode:LDRSW_literal".to_string();
    }
    if (word & 0xff00_0000) == 0xd800_0000 {
        return "decode:PRFM_literal".to_string();
    }
    // Load/store register unscaled / unsigned / register offset PRFM
    if (word & 0xffc0_0000) == 0xf980_0000
        || (word & 0xffe0_0c00) == 0xf8a0_0800
        || (word & 0xffe0_0c00) == 0xf880_0000
    {
        return "decode:PRFM".to_string();
    }
    // Load/store pair non-temporal (LDNP / STNP)
    if (word & 0x3f80_0000) == 0x2800_0000 {
        return "decode:LDNP_STNP_gpr".to_string();
    }
    if (word & 0x3f80_0000) == 0x2c00_0000 {
        return "decode:LDNP_STNP_simd".to_string();
    }
    // System instructions (MRS / MSR / SYS / HINT / PAC / BTI / DMB / DSB / ISB / CLREX)
    if (word & 0xffc0_0000) == 0xd500_0000 || (word & 0xffc0_0000) == 0xd540_0000 {
        if (word & 0xfff0_0000) == 0xd530_0000 {
            return format!("decode:MRS_sys(0x{:04x})", (word >> 5) & 0x7fff);
        }
        if (word & 0xfff0_0000) == 0xd510_0000 {
            return format!("decode:MSR_sys(0x{:04x})", (word >> 5) & 0x7fff);
        }
        if (word & 0xffff_f01f) == 0xd503_201f {
            return format!("decode:HINT(0x{:02x})", (word >> 5) & 0x7f);
        }
        return format!("decode:SYS(0x{:08x})", word & 0xffff_fc00);
    }
    // LDAR / STLR / LDAXR / STLXR / LDXR / STXR / LSE atomics / CAS
    if (word & 0x3f00_0000) == 0x0800_0000 {
        if (word & 0x3fe0_8000) == 0x08a0_0000 || (word & 0x3fe0_8000) == 0x08a0_8000 {
            return "decode:CAS".to_string();
        }
        if (word & 0x3ff0_0000) == 0x08d0_0000 {
            return "decode:LDAR_LDAPR".to_string();
        }
        if (word & 0x3ff0_0000) == 0x0890_0000 {
            return "decode:STLR".to_string();
        }
        if (word & 0x3fc0_0000) == 0x0840_0000 {
            return "decode:LDXR_LDAXR".to_string();
        }
        if (word & 0x3fc0_0000) == 0x0800_0000 {
            return "decode:STXR_STLXR".to_string();
        }
        return format!("decode:atomic_excl(0x{:08x})", word & 0xffe0_fc00);
    }
    // LSE atomics (LDADD/LDCLR/LDEOR/LDSET/SWP/LDAPUR/STLUR)
    if (word & 0x3b20_0c00) == 0x3820_0000 {
        return format!("decode:LSE_atomic(0x{:04x})", (word >> 10) & 0x3fff);
    }
    // Scalar FP data processing (bits [28:24] == 11110, bit 31 == 0)
    if (word & 0x5f00_0000) == 0x1e00_0000 {
        let ftype = (word >> 22) & 3;
        let ty = match ftype {
            0 => "f32",
            1 => "f64",
            3 => "f16",
            _ => "f?",
        };
        if (word & 0x7f20_0c00) == 0x1e20_0800 {
            let op = (word >> 12) & 0xf;
            let name = match op {
                0 => "FMUL",
                1 => "FDIV",
                2 => "FADD",
                3 => "FSUB",
                4 => "FMAX",
                5 => "FMIN",
                6 => "FMAXNM",
                7 => "FMINNM",
                8 => "FNMUL",
                _ => "FP2",
            };
            return format!("decode:{name}_{ty}");
        }
        if (word & 0x7f20_fc00) == 0x1e20_2000 {
            return format!("decode:FCMP_{ty}");
        }
        if (word & 0x7f20_0c00) == 0x1e20_0c00 {
            return format!("decode:FCSEL_{ty}");
        }
        if (word & 0x7f20_0400) == 0x1e20_0400 {
            return format!("decode:FCCMP_{ty}");
        }
        if (word & 0x5f20_0000) == 0x1e20_0000 && ((word >> 10) & 0x3f) == 0x00 {
            let opcode = (word >> 16) & 7;
            let rmode = (word >> 19) & 3;
            return format!("decode:FP_INT_CVT_{ty}(rm={rmode},op={opcode})");
        }
        if (word & 0x7f20_1c00) == 0x1e20_1000 {
            return format!("decode:FMOV_imm_{ty}");
        }
        if (word & 0x7f00_0000) == 0x1f00_0000 {
            return format!("decode:FMADD_FMSUB_{ty}");
        }
        if (word & 0x7f20_7c00) == 0x1e20_4000 {
            let op = (word >> 15) & 0x3f;
            return format!("decode:FP1_{ty}(op=0x{op:02x})");
        }
        return format!("decode:FP_other_{ty}(0x{:08x})", word & 0xffff_fc00);
    }
    // Advanced SIMD (bits [28:25] == 0111)
    if (word & 0x1e00_0000) == 0x0e00_0000 {
        let top = (word >> 10) & 0x3fffff;
        // Identify common NEON families
        if (word & 0xbf20_fc00) == 0x0e20_1c00 {
            return "decode:SIMD_MOV_ORR_BIT".to_string();
        }
        if (word & 0xbfe0_0c00) == 0x0e00_0400 {
            return "decode:SIMD_DUP_INS_UMOV".to_string();
        }
        if (word & 0x9f20_0400) == 0x0e20_0400 {
            let op5 = (word >> 11) & 0x1f;
            let u = (word >> 29) & 1;
            return format!("decode:SIMD_3same(u={u},op=0x{op5:02x})");
        }
        if (word & 0x9f80_0400) == 0x0f00_0400 {
            let op5 = (word >> 11) & 0x1f;
            let u = (word >> 29) & 1;
            return format!("decode:SIMD_shift_imm(u={u},op=0x{op5:02x})");
        }
        if (word & 0x9f3e_0c00) == 0x0e20_0800 {
            let op5 = (word >> 12) & 0x1f;
            let u = (word >> 29) & 1;
            return format!("decode:SIMD_2misc(u={u},op=0x{op5:02x})");
        }
        if (word & 0xbf00_8400) == 0x0e00_0000 {
            return "decode:SIMD_TBL_TBX".to_string();
        }
        if (word & 0xbf20_8400) == 0x0e00_0800 {
            return "decode:SIMD_PERM_ZIP_UZP_TRN".to_string();
        }
        if (word & 0xbf20_8000) == 0x2e00_0000 {
            return "decode:SIMD_EXT".to_string();
        }
        if (word & 0x9f00_0400) == 0x0f00_0000 {
            return "decode:SIMD_mod_imm".to_string();
        }
        if (word & 0x9f20_0000) == 0x0e20_0000 {
            return "decode:SIMD_3diff_or_elem".to_string();
        }
        if (word & 0xbf00_0000) == 0x0c00_0000 {
            return "decode:SIMD_LDST_struct".to_string();
        }
        return format!("decode:SIMD_other(0x{:06x})", top & 0x3ffc00);
    }
    // SIMD load/store structure (LD1/ST1/LD2/LD4...)
    if (word & 0xbf00_0000) == 0x0c00_0000 || (word & 0xbf00_0000) == 0x0d00_0000 {
        return "decode:SIMD_LDST_struct".to_string();
    }
    // Data processing 3-source (SMADDL/UMADDL/SMULH/UMULH/SMSUBL/UMSUBL)
    if (word & 0x7f00_0000) == 0x1b00_0000 {
        let op31 = (word >> 21) & 7;
        let o0 = (word >> 15) & 1;
        return format!("decode:DP3(op31={op31},o0={o0})");
    }
    // Data processing 2-source (CRC32, PAC, etc.)
    if (word & 0x5fe0_0000) == 0x1ac0_0000 {
        let op6 = (word >> 10) & 0x3f;
        return format!("decode:DP2(op=0x{op6:02x})");
    }
    // Data processing 1-source (RBIT/REV/CLZ/CLS/PAC)
    if (word & 0x5fe0_0000) == 0x5ac0_0000 {
        let op6 = (word >> 10) & 0x3f;
        return format!("decode:DP1(op=0x{op6:02x})");
    }
    // Conditional compare / select
    if (word & 0x1fe0_0400) == 0x1a40_0000 {
        return "decode:CCMP_CCMN".to_string();
    }
    // Load/store register (unscaled / unsigned / reg-off / pair)
    if (word & 0x0a00_0000) == 0x0800_0000 {
        let op0 = (word >> 28) & 0xf;
        let op1 = (word >> 26) & 1;
        let op2 = (word >> 23) & 3;
        let op3 = (word >> 21) & 1;
        return format!("decode:LDST(op0={op0:x},v={op1},op2={op2},op3={op3})");
    }
    format!("decode:other(0x{:08x})", word & 0xff00_0000)
}

/// Classify a decoded `Instr` variant into a concise lowering-blocker key.
fn classify_leaf_instr(instr: &Instr) -> String {
    let dbg = format!("{instr:?}");
    let head = dbg.split(['(', '{', ' ']).next().unwrap_or("Other");
    if let Some(op_idx) = dbg.find("op: ") {
        let after = &dbg[op_idx + 4..];
        let op_name = after.split([',', ' ', '}', ')']).next().unwrap_or("");
        if !op_name.is_empty() {
            return format!("lower:{head}({op_name})");
        }
    }
    if let Some(op_idx) = dbg.find("opcode: ") {
        let after = &dbg[op_idx + 8..];
        let op_name = after.split([',', ' ', '}', ')']).next().unwrap_or("");
        if !op_name.is_empty() {
            return format!("lower:{head}(opcode={op_name})");
        }
    }
    format!("lower:{head}")
}

/// Normalize an `anyhow::Error` from `lift_arm64_v4_with_jump_tables` into a concise blocker key.
fn classify_lift_error(err: &anyhow::Error, func_bytes: &[u8]) -> (String, Option<u32>) {
    let msg = format!("{err:#}");
    if let Some(rest) = msg.strip_prefix("Arm64Frontend V4 lowering unsupported leaf instruction: ") {
        // Extract variant name (+ op if present).
        let head = rest.split(['(', '{', ' ']).next().unwrap_or(rest);
        if let Some(op_idx) = rest.find("op: ") {
            let after = &rest[op_idx + 4..];
            let op_name = after.split([',', ' ', '}', ')']).next().unwrap_or("");
            if !op_name.is_empty() {
                return (format!("lower:{head}({op_name})"), None);
            }
        }
        return (format!("lower:{head}"), None);
    }
    if msg.contains("unsupported instruction") || msg.contains("unsupported AArch64") || msg.contains("unrecognized") {
        // Extract hex word if present (e.g. `0x12345678`).
        if let Some(word) = extract_hex_word(&msg) {
            return (classify_undecoded_arm64_word(word), Some(word));
        }
        // Fallback: scan first word failing `decode_v4_word`.
        for (i, chunk) in func_bytes.chunks_exact(4).enumerate() {
            let w = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            if decode_v4_word(w, (i * 4) as u64).is_err() {
                return (classify_undecoded_arm64_word(w), Some(w));
            }
        }
        return (format!("decode:other({})", truncate_msg(&msg, 64)), None);
    }
    if msg.contains("missing target block")
        || msg.contains("missing b.cond")
        || msg.contains("missing cbz")
        || msg.contains("missing tbz")
        || msg.contains("missing switch arm")
    {
        return ("cfg:missing_target_block".to_string(), None);
    }
    if msg.contains("unsupported REV32") {
        return ("lower:DataProc1(Rev32_w64)".to_string(), None);
    }
    if msg.contains("unsupported REV16") {
        return ("lower:DataProc1(Rev16)".to_string(), None);
    }
    if msg.contains("V4Fn") || msg.contains("validate") || msg.contains("SSA") || msg.contains("type mismatch") {
        return (format!("validate:{}", truncate_msg(&msg, 72)), None);
    }
    if msg.contains("traced") || msg.contains("VarTime") {
        return ("traced:var_time_island".to_string(), None);
    }
    (format!("other:{}", truncate_msg(&msg, 72)), None)
}

fn extract_hex_word(s: &str) -> Option<u32> {
    let mut rest = s;
    while let Some(pos) = rest.find("0x") {
        let hex_start = pos + 2;
        let hex_part: String = rest[hex_start..]
            .chars()
            .take_while(|c| c.is_ascii_hexdigit())
            .collect();
        if hex_part.len() == 8 {
            if let Ok(v) = u32::from_str_radix(&hex_part, 16) {
                return Some(v);
            }
        }
        rest = &rest[hex_start..];
    }
    None
}

fn truncate_msg(s: &str, max: usize) -> String {
    let first_line = s.lines().next().unwrap_or(s);
    if first_line.len() <= max {
        first_line.to_string()
    } else {
        format!("{}...", &first_line[..max])
    }
}

/// Scan every instruction in a failed function to identify ALL unsupported opcodes/patterns
/// (both decode failures and leaf instructions known not to lower in `Arm64Frontend`).
fn scan_all_insn_blockers(bytes: &[u8]) -> BTreeMap<String, (usize, Option<u32>)> {
    let mut counts: BTreeMap<String, (usize, Option<u32>)> = BTreeMap::new();
    for (i, chunk) in bytes.chunks_exact(4).enumerate() {
        let off = (i * 4) as u64;
        let word = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        match decode_v4_word(word, off) {
            Err(_) => {
                let key = classify_undecoded_arm64_word(word);
                let entry = counts.entry(key).or_insert((0, Some(word)));
                entry.0 += 1;
            }
            Ok(Arm64V4Insn::Leaf { instr, .. }) => {
                if !is_leaf_supported_by_v4_lower(&instr) {
                    let key = classify_leaf_instr(&instr);
                    let entry = counts.entry(key).or_insert((0, Some(word)));
                    entry.0 += 1;
                }
            }
            Ok(_) => {}
        }
    }
    counts
}

/// Conservative mirror of `Arm64Frontend::lower_block` leaf-instruction support so multi-blocker
/// scans accurately identify all unlowered leaf instructions inside a failing function.
fn is_leaf_supported_by_v4_lower(instr: &Instr) -> bool {
    use vdec_arm64::decode::{DataProc1Op, Reg, RegWidth};
    use vdec_arm64::frontend::decode_simd_ldst1_single;
    use vdec_arm64::raw_islands::{
        fmov_gpr_vec_spec, simd_across_lanes_spec, simd_dup_scalar_spec, simd_ext_spec,
        simd_imm_shift_spec, simd_ins_dup_lane_info, simd_ins_dup_spec, simd_mod_imm_rmw_spec,
        simd_permute_spec, simd_three_diff_spec, simd_three_same_spec, simd_two_reg_misc_spec,
    };
    match instr {
        Instr::Nop
        | Instr::Hint { .. }
        | Instr::Barrier { .. }
        | Instr::Prfm { .. }
        | Instr::PrfmLit { .. }
        | Instr::Adr { .. }
        | Instr::AddSubImm { .. }
        | Instr::AddSubShift { .. }
        | Instr::AddSubExt { .. }
        | Instr::AddSubCarry { .. }
        | Instr::LogicalImm { .. }
        | Instr::LogicalShift { .. }
        | Instr::MoveWide { .. }
        | Instr::Bitfield { .. }
        | Instr::CondSelect { .. }
        | Instr::CondCompareImm { .. }
        | Instr::CondCompareReg { .. }
        | Instr::Extr { .. }
        | Instr::LdrSimd { .. }
        | Instr::StrSimd { .. }
        | Instr::LdpSimd { .. }
        | Instr::StpSimd { .. }
        | Instr::SimdAddpScalar { .. }
        | Instr::SimdTbl { .. }
        | Instr::DataProc2 { .. }
        | Instr::DataProc3 { .. }
        | Instr::Ldr { .. }
        | Instr::Str { .. }
        | Instr::Ldp { .. }
        | Instr::Stp { .. }
        | Instr::LdarStlr { .. }
        | Instr::Ldxr { .. }
        | Instr::Stxr { .. }
        | Instr::AtomicRmw { .. }
        | Instr::Cas { .. }
        | Instr::Bl(_)
        | Instr::Blr(_)
        | Instr::Ret(_)
        | Instr::B(_)
        | Instr::Br(_)
        | Instr::BCond(_, _)
        | Instr::Cbz { .. }
        | Instr::Tbz { .. } => true,
        Instr::DataProc1 { w, op, .. } => match op {
            DataProc1Op::REV32 => matches!(w, RegWidth::W64),
            _ => true,
        },
        Instr::FmovGprVec {
            sf,
            ftype,
            rmode,
            opcode,
            rn,
            rd,
        } => fmov_gpr_vec_spec(*sf, *ftype, *rmode, *opcode, *rn, *rd).is_some(),
        Instr::SimdImmShift {
            q,
            op,
            immh,
            immb,
            opcode,
            rn,
            rd,
        } => {
            if *immh == 0 {
                if (*opcode & 1) != 0 {
                    false
                } else {
                    let cmode = (*opcode >> 1) & 0xf;
                    matches!(
                        (*op, cmode),
                        (false, 0 | 2 | 4 | 6 | 8 | 10 | 12 | 13 | 14 | 15)
                            | (true, 0 | 2 | 4 | 6 | 8 | 10 | 12 | 13 | 14)
                    ) || (*op && cmode == 15 && *q)
                        || simd_mod_imm_rmw_spec(*q, *op, *immb, *opcode, *rn, *rd).is_some()
                }
            } else {
                simd_imm_shift_spec(*q, *op, *immh, *immb, *opcode, *rn, *rd).is_some()
            }
        }
        Instr::SimdThreeSame {
            q,
            u,
            size,
            rm,
            opcode,
            rn,
            rd,
        } => {
            (*opcode == 3 && ((!u && *size == 2 && rn == rm) || (*u && *size == 0 && rn == rm)))
                || simd_three_same_spec(*q, *u, *size, *rm, *opcode, *rn, *rd).is_some()
        }
        Instr::SimdTwoRegMisc {
            q,
            u,
            size,
            opcode,
            rn,
            rd,
        } => simd_two_reg_misc_spec(*q, *u, *size, *opcode, *rn, *rd).is_some(),
        Instr::SimdAcrossLanes {
            q,
            u,
            size,
            opcode,
            rn,
            rd,
        } => simd_across_lanes_spec(*q, *u, *size, *opcode, *rn, *rd).is_some(),
        Instr::SimdPermute {
            q,
            size,
            rm,
            opcode,
            rn,
            rd,
        } => simd_permute_spec(*q, *size, *rm, *opcode, *rn, *rd).is_some(),
        Instr::SimdExt {
            q,
            rm,
            imm4,
            rn,
            rd,
        } => simd_ext_spec(*q, *rm, *imm4, *rn, *rd).is_some(),
        Instr::SimdInsDup {
            q,
            op,
            imm5,
            imm4,
            rn,
            rd,
        } => {
            if let Some((esize, _)) = simd_ins_dup_lane_info(*imm5) {
                (*q && *op)
                    || (!*op && *imm4 == 1 && !(esize == 64 && !*q) && *rn == 31)
                    || (*q && !*op && *imm4 == 3 && *rn == 31)
                    || (!*op && *imm4 == 7 && ((*q && esize == 64) || (!*q && esize < 64)) && *rd == 31)
                    || (!*op && *imm4 == 5 && ((*q && esize < 64) || (!*q && esize < 32)) && *rd == 31)
                    || simd_ins_dup_spec(*q, *op, *imm5, *imm4, *rn, *rd).is_some()
            } else {
                false
            }
        }
        Instr::SimdDupScalar { imm5, rn, rd } => simd_dup_scalar_spec(*imm5, *rn, *rd).is_some(),
        Instr::SimdThreeDiff {
            q,
            u,
            size,
            rm,
            opcode,
            rn,
            rd,
        } => simd_three_diff_spec(*q, *u, *size, *rm, *opcode, *rn, *rd).is_some(),
        Instr::SimdLd1r { rn, .. } => matches!(rn, Reg::Gpr(_)),
        Instr::SimdLdSt1Single {
            q,
            opcode,
            s_bit,
            size,
            rn,
            ..
        }
        | Instr::St1SinglePost {
            q,
            opcode,
            s_bit,
            size,
            rn,
            ..
        } => matches!(rn, Reg::Gpr(_)) && decode_simd_ldst1_single(*q, *opcode, *s_bit, *size).is_some(),
        Instr::SimdLdSt1Multi { nregs, rn, .. } => {
            matches!(rn, Reg::Gpr(_)) && (1..=4).contains(nregs)
        }
        Instr::SimdLdStMulti {
            q,
            size,
            selem,
            rn,
            ..
        } => matches!(rn, Reg::Gpr(_)) && !(*size == 3 && !*q) && (2..=4).contains(selem),
        _ => false,
    }
}

fn record_blocker(
    map: &mut BTreeMap<String, BlockerStats>,
    key: String,
    fn_insns: usize,
    occ: usize,
    fn_name: &str,
    word: Option<u32>,
) {
    let entry = map.entry(key.clone()).or_insert_with(|| BlockerStats {
        key,
        blocked_insns: 0,
        blocked_fns: 0,
        occurrences: 0,
        example_fn: fn_name.to_string(),
        example_word: word,
    });
    entry.blocked_insns += fn_insns;
    entry.blocked_fns += 1;
    entry.occurrences += occ;
    if entry.example_word.is_none() && word.is_some() {
        entry.example_word = word;
    }
}

fn sort_blockers(map: BTreeMap<String, BlockerStats>, limit: usize) -> Vec<BlockerStats> {
    let mut v: Vec<BlockerStats> = map.into_values().collect();
    v.sort_by(|a, b| {
        b.blocked_insns
            .cmp(&a.blocked_insns)
            .then_with(|| b.blocked_fns.cmp(&a.blocked_fns))
            .then_with(|| a.key.cmp(&b.key))
    });
    v.truncate(limit);
    v
}

/// Run the ProofLib V4 liftability census on a single compiled AArch64 ELF binary.
pub fn run_elf_v4_census(label: &str, path: &Path, leak_model: LeakModel) -> Result<BinaryCensusReport> {
    let img = load_elf_image(path)?;
    let raw_table = vdec_arm64::arm64_raw_island_table();
    let raw_by_id: BTreeMap<u32, (&str, RawTiming)> = raw_table
        .iter()
        .map(|s| (s.id, (s.name.as_str(), s.timing)))
        .collect();

    let mut task_local = CohortMetrics::default();
    let mut shared_runtime = CohortMetrics::default();
    let mut first_task: BTreeMap<String, BlockerStats> = BTreeMap::new();
    let mut first_all: BTreeMap<String, BlockerStats> = BTreeMap::new();
    let mut insn_task: BTreeMap<String, BlockerStats> = BTreeMap::new();
    let mut insn_all: BTreeMap<String, BlockerStats> = BTreeMap::new();
    let mut sole_task: BTreeMap<String, BlockerStats> = BTreeMap::new();

    let lift_cfg = V4LiftConfig {
        leak_model,
        ..V4LiftConfig::default()
    };

    for func in &img.functions {
        let n_insns = func.bytes.len() / 4;
        if n_insns == 0 {
            continue;
        }
        let metrics = match func.scope {
            FnScope::TaskLocal => &mut task_local,
            FnScope::SharedRuntime => &mut shared_runtime,
        };
        metrics.total_fns += 1;
        metrics.total_insns += n_insns;

        let (relocs, parsed_relocs, cc_registry) = synthesize_elf_relocs(func, &img);
        let parsed_reloc_map: BTreeMap<usize, &ParsedReloc> =
            parsed_relocs.iter().map(|r| (r.offset, r)).collect();
        let jump_tables =
            fn_lift::recover_v4_jump_tables_at(&func.bytes, 0, &parsed_reloc_map, &img.rodata);

        match lift_arm64_v4_with_jump_tables(
            &func.name,
            &func.bytes,
            0,
            &relocs,
            None,
            &cc_registry,
            None,
            jump_tables,
            &lift_cfg,
        ) {
            Ok(lifted) => {
                // Verify static WF before counting as lifted.
                if let Err(wf_err) = lifted.l1_fn.check_wf() {
                    let (key, w) = (
                        format!("validate:{}", truncate_msg(&wf_err.to_string(), 64)),
                        None,
                    );
                    record_blocker(&mut first_all, key.clone(), n_insns, 1, &func.name, w);
                    if func.scope == FnScope::TaskLocal {
                        record_blocker(&mut first_task, key.clone(), n_insns, 1, &func.name, w);
                        record_blocker(&mut sole_task, key, n_insns, 1, &func.name, w);
                    }
                    continue;
                }

                metrics.lifted_fns += 1;
                metrics.lifted_insns += n_insns;

                let fn_raw_by_id: BTreeMap<u32, (&str, RawTiming)> = lifted
                    .l1_fn
                    .raw_table
                    .iter()
                    .map(|s| (s.id, (s.name.as_str(), s.timing)))
                    .collect();
                let mut fn_islands = 0usize;
                let mut fn_asserts = 0usize;
                for blk in &lifted.l1_fn.blocks {
                    for stmt in &blk.stmts {
                        match &stmt.op {
                            Op::IsaRaw { id, .. } => {
                                fn_islands += 1;
                                if let Some(&(rname, timing)) =
                                    fn_raw_by_id.get(id).or_else(|| raw_by_id.get(id))
                                {
                                    *metrics.island_by_name.entry(rname.to_string()).or_insert(0) += 1;
                                    match timing {
                                        RawTiming::DitSafe => metrics.island_dit_safe += 1,
                                        RawTiming::LeakInputs => metrics.island_leak_inputs += 1,
                                        RawTiming::VarTime => metrics.island_var_time += 1,
                                    }
                                }
                            }
                            Op::Assert { .. } => {
                                fn_asserts += 1;
                            }
                            _ => {}
                        }
                    }
                    if matches!(blk.term, vdec_core::ir::Term::Switch { .. }) {
                        metrics.switch_terms += 1;
                    }
                }
                metrics.island_ops += fn_islands;
                if fn_islands > 0 {
                    metrics.fns_with_islands += 1;
                }
                metrics.assert_ops += fn_asserts;
                if fn_asserts > 0 {
                    metrics.fns_with_asserts += 1;
                }
            }
            Err(err) => {
                let (first_key, first_word) = classify_lift_error(&err, &func.bytes);
                record_blocker(
                    &mut first_all,
                    first_key.clone(),
                    n_insns,
                    1,
                    &func.name,
                    first_word,
                );
                if func.scope == FnScope::TaskLocal {
                    record_blocker(
                        &mut first_task,
                        first_key.clone(),
                        n_insns,
                        1,
                        &func.name,
                        first_word,
                    );
                }

                let all_insns = scan_all_insn_blockers(&func.bytes);
                if all_insns.is_empty() {
                    // Non-instruction blocker (e.g., CFG or lowering edge case).
                    record_blocker(
                        &mut insn_all,
                        first_key.clone(),
                        n_insns,
                        1,
                        &func.name,
                        first_word,
                    );
                    if func.scope == FnScope::TaskLocal {
                        record_blocker(
                            &mut insn_task,
                            first_key.clone(),
                            n_insns,
                            1,
                            &func.name,
                            first_word,
                        );
                        record_blocker(
                            &mut sole_task,
                            first_key,
                            n_insns,
                            1,
                            &func.name,
                            first_word,
                        );
                    }
                } else {
                    for (k, &(occ, w)) in &all_insns {
                        record_blocker(&mut insn_all, k.clone(), n_insns, occ, &func.name, w);
                        if func.scope == FnScope::TaskLocal {
                            record_blocker(&mut insn_task, k.clone(), n_insns, occ, &func.name, w);
                        }
                    }
                    if func.scope == FnScope::TaskLocal && all_insns.len() == 1 {
                        let (k, &(occ, w)) = all_insns.iter().next().unwrap();
                        record_blocker(&mut sole_task, k.clone(), n_insns, occ, &func.name, w);
                    }
                }
            }
        }
    }

    let mut full_binary = task_local.clone();
    full_binary.merge_from(&shared_runtime);

    Ok(BinaryCensusReport {
        label: label.to_string(),
        path: path.display().to_string(),
        leak_model: leak_model.to_lean().trim_start_matches('.').to_string(),
        task_local,
        shared_runtime,
        full_binary,
        first_blockers_task: sort_blockers(first_task, 25),
        first_blockers_all: sort_blockers(first_all, 25),
        insn_blockers_task: sort_blockers(insn_task, 25),
        insn_blockers_all: sort_blockers(insn_all, 25),
        sole_unlock_task: sort_blockers(sole_task, 25),
    })
}

fn merge_blocker_lists(lists: impl Iterator<Item = Vec<BlockerStats>>, limit: usize) -> Vec<BlockerStats> {
    let mut agg: BTreeMap<String, BlockerStats> = BTreeMap::new();
    for list in lists {
        for b in list {
            let entry = agg.entry(b.key.clone()).or_insert_with(|| BlockerStats {
                key: b.key.clone(),
                blocked_insns: 0,
                blocked_fns: 0,
                occurrences: 0,
                example_fn: b.example_fn.clone(),
                example_word: b.example_word,
            });
            entry.blocked_insns += b.blocked_insns;
            entry.blocked_fns += b.blocked_fns;
            entry.occurrences += b.occurrences;
            if entry.example_word.is_none() && b.example_word.is_some() {
                entry.example_word = b.example_word;
            }
        }
    }
    sort_blockers(agg, limit)
}

/// Run the V4 liftability census across multiple named ELF binaries.
pub fn run_multi_elf_v4_census(
    entries: &[(String, std::path::PathBuf)],
    leak_model: LeakModel,
) -> Result<MultiBinaryCensusReport> {
    let mut binaries = Vec::with_capacity(entries.len());
    let mut agg_task = CohortMetrics::default();
    let mut agg_rt = CohortMetrics::default();
    let mut agg_full = CohortMetrics::default();

    for (label, path) in entries {
        let rep = run_elf_v4_census(label, path, leak_model)?;
        agg_task.merge_from(&rep.task_local);
        agg_rt.merge_from(&rep.shared_runtime);
        agg_full.merge_from(&rep.full_binary);
        binaries.push(rep);
    }

    let top_first_blockers_task =
        merge_blocker_lists(binaries.iter().map(|b| b.first_blockers_task.clone()), 30);
    let top_insn_blockers_task =
        merge_blocker_lists(binaries.iter().map(|b| b.insn_blockers_task.clone()), 30);
    let top_sole_unlock_task =
        merge_blocker_lists(binaries.iter().map(|b| b.sole_unlock_task.clone()), 30);
    let top_first_blockers_all =
        merge_blocker_lists(binaries.iter().map(|b| b.first_blockers_all.clone()), 30);

    Ok(MultiBinaryCensusReport {
        leak_model: leak_model.to_lean().trim_start_matches('.').to_string(),
        binaries,
        aggregate_task_local: agg_task,
        aggregate_shared_runtime: agg_rt,
        aggregate_full_binary: agg_full,
        top_first_blockers_task,
        top_insn_blockers_task,
        top_sole_unlock_task,
        top_first_blockers_all,
    })
}

/// Format a multi-binary V4 liftability census report as concise Markdown.
pub fn format_v4_census_markdown(rep: &MultiBinaryCensusReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "# ProofLib V4 Liftability Census (`leak_model = {}`)\n",
        rep.leak_model
    );
    let _ = writeln!(out, "## Task-Local Binaries (Excluding Shared Runtime Libraries)\n");
    let _ = writeln!(
        out,
        "| Binary | Task Fns (Lifted/Total) | Task Insns (Lifted/Total) | Insn Liftability | Island Ops (`IsaRaw`) | Island Fraction | `Op.assert` | Switches |"
    );
    let _ = writeln!(
        out,
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
    for b in &rep.binaries {
        let m = &b.task_local;
        let _ = writeln!(
            out,
            "| **{}** | {}/{} ({:.1}%) | {}/{} | **{:.2}%** | {} | {:.3}% | {} | {} |",
            b.label,
            m.lifted_fns,
            m.total_fns,
            m.fn_liftability_pct(),
            m.lifted_insns,
            m.total_insns,
            m.liftability_pct(),
            m.island_ops,
            m.island_fraction_pct(),
            m.assert_ops,
            m.switch_terms,
        );
    }
    let agg = &rep.aggregate_task_local;
    let _ = writeln!(
        out,
        "| **Total (Task-Local)** | **{}/{} ({:.1}%)** | **{}/{}** | **{:.2}%** | **{}** | **{:.3}%** | **{}** | **{}** |",
        agg.lifted_fns,
        agg.total_fns,
        agg.fn_liftability_pct(),
        agg.lifted_insns,
        agg.total_insns,
        agg.liftability_pct(),
        agg.island_ops,
        agg.island_fraction_pct(),
        agg.assert_ops,
        agg.switch_terms,
    );
    let rt = &rep.aggregate_shared_runtime;
    let _ = writeln!(
        out,
        "| *Shared Runtime (musl/mallocng/std/libcxx)* | {}/{} ({:.1}%) | {}/{} | {:.2}% | {} | {:.3}% | {} | {} |",
        rt.lifted_fns,
        rt.total_fns,
        rt.fn_liftability_pct(),
        rt.lifted_insns,
        rt.total_insns,
        rt.liftability_pct(),
        rt.island_ops,
        rt.island_fraction_pct(),
        rt.assert_ops,
        rt.switch_terms,
    );
    let full = &rep.aggregate_full_binary;
    let _ = writeln!(
        out,
        "| *Full Binaries Combined* | {}/{} ({:.1}%) | {}/{} | {:.2}% | {} | {:.3}% | {} | {} |",
        full.lifted_fns,
        full.total_fns,
        full.fn_liftability_pct(),
        full.lifted_insns,
        full.total_insns,
        full.liftability_pct(),
        full.island_ops,
        full.island_fraction_pct(),
        full.assert_ops,
        full.switch_terms,
    );

    if !agg.island_by_name.is_empty() {
        let _ = writeln!(out, "\n### Island Breakdown (Task-Local)\n");
        let _ = writeln!(
            out,
            "- `DitSafe`: {}, `LeakInputs`: {}, `VarTime`: {}",
            agg.island_dit_safe, agg.island_leak_inputs, agg.island_var_time
        );
        for (name, cnt) in &agg.island_by_name {
            let _ = writeln!(out, "- `{name}`: {cnt}");
        }
    }

    let _ = writeln!(
        out,
        "\n## Top Instruction-Weighted Blockers (Task-Local, All Unlifted Insns in Failed Fns)\n"
    );
    let _ = writeln!(
        out,
        "| Blocker | Blocked Insns | Blocked Fns | Occurrences | Example Word | Example Fn |"
    );
    let _ = writeln!(out, "| :--- | ---: | ---: | ---: | :--- | :--- |");
    for b in rep.top_insn_blockers_task.iter().take(25) {
        let w = b
            .example_word
            .map(|x| format!("`0x{x:08x}`"))
            .unwrap_or_else(|| "—".to_string());
        let _ = writeln!(
            out,
            "| `{}` | {} | {} | {} | {} | `{}` |",
            b.key, b.blocked_insns, b.blocked_fns, b.occurrences, w, b.example_fn
        );
    }

    let _ = writeln!(
        out,
        "\n## Top Sole-Blocker Unlocks (Task-Local Fns Blocked by ONLY This One Blocker)\n"
    );
    let _ = writeln!(
        out,
        "| Blocker | Immediate Unlock Insns | Immediate Unlock Fns | Example Word | Example Fn |"
    );
    let _ = writeln!(out, "| :--- | ---: | ---: | :--- | :--- |");
    for b in rep.top_sole_unlock_task.iter().take(20) {
        let w = b
            .example_word
            .map(|x| format!("`0x{x:08x}`"))
            .unwrap_or_else(|| "—".to_string());
        let _ = writeln!(
            out,
            "| `{}` | {} | {} | {} | `{}` |",
            b.key, b.blocked_insns, b.blocked_fns, w, b.example_fn
        );
    }

    let _ = writeln!(out, "\n## Top First-Error Blockers (Task-Local)\n");
    let _ = writeln!(
        out,
        "| Blocker | Blocked Insns | Blocked Fns | Example Word | Example Fn |"
    );
    let _ = writeln!(out, "| :--- | ---: | ---: | :--- | :--- |");
    for b in rep.top_first_blockers_task.iter().take(20) {
        let w = b
            .example_word
            .map(|x| format!("`0x{x:08x}`"))
            .unwrap_or_else(|| "—".to_string());
        let _ = writeln!(
            out,
            "| `{}` | {} | {} | {} | `{}` |",
            b.key, b.blocked_insns, b.blocked_fns, w, b.example_fn
        );
    }

    out
}

/// Parse `LABEL=PATH` CLI specifications for `--v4-census-elf`.
pub fn parse_labeled_elf_spec(spec: &str) -> Result<(String, std::path::PathBuf)> {
    if let Some((label, path)) = spec.split_once('=') {
        Ok((label.to_string(), std::path::PathBuf::from(path)))
    } else {
        let p = std::path::PathBuf::from(spec);
        let label = p
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or(spec)
            .to_string();
        Ok((label, p))
    }
}

/// Deduplicate and keep unused imports clean.
#[allow(dead_code)]
fn _keep_btreeset(_: BTreeSet<u64>) {}
