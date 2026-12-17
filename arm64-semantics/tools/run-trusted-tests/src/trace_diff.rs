// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Differential effect-trace validation comparing Lean's `Arm64.stepEffects` against Unicorn
//! (`code_hook` + `mem_hook`) and Sail Armv9.4-A (`emulator_{read,write}_mem*` + `z__BranchTaken`
//! + `zHint_Prefetch`) (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (empirical differential validator for the trusted effect-trace
//!   extractor `Arm64.stepEffects` in `Arm64/Trusted/Linux/Effects.lean`).
//! - **Purpose:** Provides:
//!   1. Explicit `pc + 4` fallthrough conditional-branch tests (`B.<cond>`, `CBZ`/`CBNZ`,
//!      `TBZ`/`TBNZ`) verifying `Effect.branch taken` flips between true and false inputs and
//!      matches Sail's `z__BranchTaken`.
//!   2. Targeted tricky-instruction vectors covering every load/store addressing mode, literal
//!      loads, pairs, ordered/RCpc/exclusive/CAS/CASP/LSE atomics, `DC ZVA`, `PRFM`, all AdvSIMD
//!      load/store families, `MRS`/`MSR` (including `MRS XZR, NZCV`), bitwise `FMOV (general)` vs
//!      FP conversions, and `UDIV`/`SDIV`.
//!   3. A multi-thousand-case randomized single-instruction effect-trace fuzzer across all 51
//!      instruction families plus dedicated randomized memory/branch/SIMD-load-store generators.
//!   4. Detailed mismatch formatting including instruction hex, optional `llvm-mc`
//!      disassembly, pre-state summary, and Lean/Sail/Unicorn traces.

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use anyhow::{Result, anyhow};
use isa_oracle::{
    Arm64Oracle, CpuState, DivOpEffect, FieldMismatch, NO_EXIT_PC, Outcome, Policy,
    StepEffectTrace, TestInput, ThreeWayVerdict, TraceOracleKind, UnicornTraceQuirk,
    classify_unicorn_trace_quirk, diff, diff_step_effects, format_intervals,
    is_non_nop_hint_encoding, mem_accesses_to_intervals,
};
use sail_aarch64::SailOracle;
use serde::Serialize;
use unicorn_aarch64::UnicornOracle;

use crate::assembler::LlvmAssembler;
use crate::compare::{OutcomeCounts, prepare_and_classify_test_inputs};
use crate::fuzz_gen::{
    FAMILY_NAMES, SplitMix64, build_record_with_edges, expand_records_to_test_inputs,
    gen_family_insn_record,
};
use crate::lean_oracle::LeanOracle;
use crate::model::{
    DEFAULT_CODE_BASE, DEFAULT_DATA_BASE, DEFAULT_EXIT_PC, DiffTestCase, OracleSelection,
};

/// Summary of an effect-trace differential validation run.
#[derive(Debug, Clone, Default, Serialize)]
pub struct TraceDiffReport {
    pub total_steps_checked: u64,
    pub total_cases: u64,
    pub sail_steps_checked: u64,
    pub unicorn_steps_checked: u64,
    pub state_mismatches: Vec<String>,
    pub sail_trace_mismatches: Vec<String>,
    pub unicorn_trace_mismatches: Vec<String>,
    pub property_mismatches: Vec<String>,
    pub unicorn_state_quirks_adjudicated_by_sail: u64,
    pub unicorn_stxr_cmpxchg_reads_adjudicated_by_sail: u64,
    pub unicorn_failed_cas_writes_adjudicated_by_sail: u64,
}

impl TraceDiffReport {
    pub fn is_clean(&self) -> bool {
        self.state_mismatches.is_empty()
            && self.sail_trace_mismatches.is_empty()
            && self.unicorn_trace_mismatches.is_empty()
            && self.property_mismatches.is_empty()
    }

    pub fn total_mismatches(&self) -> usize {
        self.state_mismatches.len()
            + self.sail_trace_mismatches.len()
            + self.unicorn_trace_mismatches.len()
            + self.property_mismatches.len()
    }
}

/// Best-effort single-instruction AArch64 disassembly via `llvm-mc --disassemble` (only called
/// when formatting a mismatch report).
pub fn disassemble_word(word: u32) -> String {
    use std::io::Write as _;
    use std::process::Stdio;
    let b = word.to_le_bytes();
    let hex_in = format!("0x{:02x} 0x{:02x} 0x{:02x} 0x{:02x}\n", b[0], b[1], b[2], b[3]);
    let child = Command::new("llvm-mc")
        .args([
            "--disassemble",
            "--triple=aarch64",
            "--mattr=+v8.4a,+aes,+sha2,+sha3,+neon,+lse,+rcpc,+crc,+dit,+dotprod,+fullfp16",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn();
    let Ok(mut child) = child else {
        return "<llvm-mc not found>".to_string();
    };
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(hex_in.as_bytes());
    }
    let Ok(out) = child.wait_with_output() else {
        return "<llvm-mc failed>".to_string();
    };
    if !out.status.success() {
        return "<llvm-mc failed>".to_string();
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    for line in stdout.lines() {
        let trimmed = line.trim();
        if !trimmed.is_empty() && !trimmed.starts_with('.') {
            return trimmed.split_whitespace().collect::<Vec<_>>().join(" ");
        }
    }
    "<disasm empty>".to_string()
}

/// Format a [`StepEffectTrace`] compactly for diagnostics.
pub fn format_step_trace(tr: &StepEffectTrace) -> String {
    let reads = format_intervals(&mem_accesses_to_intervals(&tr.mem_reads));
    let writes = format_intervals(&mem_accesses_to_intervals(&tr.mem_writes));
    let raw_r: Vec<String> = tr
        .mem_reads
        .iter()
        .map(|a| format!("(0x{:x}, {}B)", a.addr, a.bytes))
        .collect();
    let raw_w: Vec<String> = tr
        .mem_writes
        .iter()
        .map(|a| format!("(0x{:x}, {}B)", a.addr, a.bytes))
        .collect();
    let mut s = format!(
        "pc=0x{:016x} branch={:?} reads={} raw_r=[{}] writes={} raw_w=[{}]",
        tr.pc,
        tr.branch_taken,
        reads,
        raw_r.join(","),
        writes,
        raw_w.join(",")
    );
    if !tr.prefetches.is_empty() {
        let pf: Vec<String> = tr.prefetches.iter().map(|a| format!("0x{a:x}")).collect();
        let _ = write!(s, " prefetches=[{}]", pf.join(","));
    }
    if tr.has_var_time {
        s.push_str(" varTime=true");
    }
    if !tr.div_ops.is_empty() {
        let _ = write!(s, " divOps={:?}", tr.div_ops);
    }
    if tr.has_non_dit {
        let vals: Vec<String> = tr
            .non_dit_vals
            .iter()
            .take(8)
            .map(|v| format!("0x{v:x}"))
            .collect();
        let _ = write!(
            s,
            " nonDit=[{}{}]",
            vals.join(","),
            if tr.non_dit_vals.len() > 8 { ",..." } else { "" }
        );
    }
    s
}

/// Format key non-zero fields of a pre-step [`CpuState`] for mismatch diagnostics.
pub fn format_pre_state(st: &CpuState) -> String {
    let regs: Vec<String> = st
        .gprs
        .iter()
        .enumerate()
        .filter(|&(_, &v)| v != 0)
        .take(12)
        .map(|(i, &v)| format!("x{i}=0x{v:x}"))
        .collect();
    format!(
        "pc=0x{:016x} sp=0x{:016x} nzcv=0x{:x} regs=[{}]",
        st.pc,
        st.sp,
        st.nzcv & 0xf,
        regs.join(", ")
    )
}

/// Format a rich mismatch record containing hex word, disassembly, pre-state, Lean effects,
/// external oracle trace, and exact diff fields.
#[allow(clippy::too_many_arguments)]
pub fn format_trace_mismatch(
    label: &str,
    step_idx: usize,
    pre_pc: u64,
    post_pc: u64,
    insn_word: u32,
    pre_state: Option<&CpuState>,
    lean_tr: &StepEffectTrace,
    oracle_kind: TraceOracleKind,
    oracle_tr: &StepEffectTrace,
    diffs: &[FieldMismatch],
) -> String {
    let disasm = disassemble_word(insn_word);
    let diff_str: Vec<String> = diffs
        .iter()
        .map(|d| d.format_with_names("Lean", oracle_kind.name()))
        .collect();
    let pre_str = pre_state
        .map(format_pre_state)
        .unwrap_or_else(|| format!("pc=0x{pre_pc:016x}"));
    format!(
        "[{label}] step {step_idx} pc=0x{pre_pc:016x}->0x{post_pc:016x} word=0x{insn_word:08x} (`{disasm}`): {}\n    pre_state : {pre_str}\n    lean_eff  : {}\n    {:<10}: {}",
        diff_str.join("; "),
        format_step_trace(lean_tr),
        format!("{}_tr", oracle_kind.name().to_lowercase()),
        format_step_trace(oracle_tr),
    )
}

/// Build an assembly-backed [`DiffTestCase`] ending in `ret` for targeted effect-trace tests.
fn make_trace_case(
    name: &str,
    asm: &str,
    regs: &[(usize, u64)],
    vregs: &[(usize, u128)],
    nzcv: u8,
    mem_init: &[(u64, u64, usize)],
    mem_watch: &[(u64, usize)],
    skip_unicorn: Option<&str>,
) -> DiffTestCase {
    let mut reg_vals = vec![serde_json::json!("0x0000000000000000"); 31];
    reg_vals[30] = serde_json::json!(format!("0x{DEFAULT_EXIT_PC:016x}"));
    for &(idx, val) in regs {
        if idx < 31 {
            reg_vals[idx] = serde_json::json!(format!("0x{val:016x}"));
        }
    }
    let mut vreg_vals = vec![serde_json::json!("0x00000000000000000000000000000000"); 32];
    for &(idx, val) in vregs {
        if idx < 32 {
            vreg_vals[idx] = serde_json::json!(format!("0x{val:032x}"));
        }
    }
    let mem_init_json = mem_init
        .iter()
        .map(|&(a, v, s)| serde_json::json!([format!("0x{a:016x}"), format!("0x{v:016x}"), s]))
        .collect();
    let mem_watch_json = mem_watch
        .iter()
        .map(|&(a, s)| serde_json::json!([format!("0x{a:016x}"), s]))
        .collect();
    DiffTestCase {
        name: name.to_string(),
        asm: Some(format!("{}\nret", asm.trim())),
        base_pc: format!("0x{DEFAULT_CODE_BASE:016x}"),
        start_pc: None,
        exit_pc: format!("0x{DEFAULT_EXIT_PC:016x}"),
        max_steps: 500,
        words: Vec::new(),
        regs: reg_vals,
        vregs: vreg_vals,
        sp: format!("0x{:016x}", DEFAULT_DATA_BASE + 0x8000),
        nzcv,
        mem_init: mem_init_json,
        mem_watch: mem_watch_json,
        skip_sail: None,
        skip_unicorn: skip_unicorn.map(str::to_string),
    }
}

/// Build targeted multi-instruction test cases covering all tricky AArch64 instruction families
/// for `Arm64.stepEffects` validation against both Sail Armv9.4-A and Unicorn.
pub fn build_targeted_trace_cases() -> Result<Vec<DiffTestCase>> {
    let d = DEFAULT_DATA_BASE;
    let mut mem_seed: Vec<(u64, u64, usize)> = Vec::new();
    for i in 0..32u64 {
        mem_seed.push((
            d + i * 8,
            0x0102_0304_0506_0708u64.wrapping_mul(i + 1),
            8,
        ));
    }
    let watch_base = vec![
        (d, 8),
        (d + 8, 8),
        (d + 16, 8),
        (d + 24, 8),
        (d + 32, 8),
        (d + 40, 8),
        (d + 48, 8),
        (d + 56, 8),
        (d + 64, 8),
    ];

    let mut cases = vec![
        // 1. GP LDR/STR across ALL AddrModes (Offset, UnscaledOffset, PreIndex, PostIndex, RegOffset
        //    with UXTW/SXTW/LSL/SXTX and shift, plus SP-based).
        make_trace_case(
            "Trace/GpLdrStr_AllAddrModes",
            r#"
            ldrb w0, [x10, #3]
            ldrh w1, [x10, #6]
            ldr w2, [x10, #8]
            ldr x3, [x10, #16]
            ldrsb w4, [x10, #5]
            ldrsb x5, [x10, #5]
            ldrsh w6, [x10, #10]
            ldrsh x7, [x10, #10]
            ldrsw x8, [x10, #12]
            strb w0, [x10, #64]
            strh w1, [x10, #66]
            str w2, [x10, #68]
            str x3, [x10, #72]
            ldurb w0, [x10, #7]
            ldurh w1, [x10, #-2]
            ldur w2, [x10, #-4]
            ldur x3, [x10, #24]
            ldursb x4, [x10, #-1]
            ldursh x5, [x10, #-6]
            ldursw x6, [x10, #-8]
            sturb w0, [x10, #-3]
            sturh w1, [x10, #-6]
            stur w2, [x10, #-12]
            stur x3, [x10, #-16]
            ldr x0, [x10, #16]!
            str x0, [x10, #-8]!
            ldrb w1, [x10, #3]!
            strh w1, [x10, #-2]!
            ldr x0, [x10], #16
            str x0, [x10], #-8
            ldrsw x1, [x10], #4
            strb w1, [x10], #-1
            ldr x0, [x15, w11, uxtw]
            ldr x1, [x15, w11, uxtw #3]
            ldr w2, [x15, w12, sxtw #2]
            ldrh w3, [x15, x14, lsl #1]
            str x0, [x15, x13, sxtx #3]
            strb w2, [x15, x14]
            ldr x4, [x15, xzr, lsl #3]
            str x4, [x15, wzr, uxtw #3]
            ldr x5, [x10, #1]
            str x5, [x10, #3]
            ldr xzr, [x10]
            ldrb wzr, [x10, #1]
            str xzr, [x10, #80]
            str x1, [sp, #-16]!
            ldr x2, [sp], #16
            "#,
            &[
                (10, d + 0x40),
                (11, 0xffff_ffff_0000_0004), // high 32b non-zero for UXTW test
                (12, 0x0000_0000_ffff_fffc), // -4 as signed i32 for SXTW #2 (-16)
                (13, (-2i64) as u64),         // -2 for SXTX #3 (-16)
                (14, 5),
                (15, d + 0x80),
            ],
            &[],
            0,
            &mem_seed,
            &watch_base,
            None,
        ),
        // 2. PC-relative literal loads: GP (W32, X64, LDRSW) and SIMD (S32, D64, Q128), both
        //    forward and backward offsets.
        make_trace_case(
            "Trace/LdrLit_GpAndSimd",
            r#"
            b after_back_pool
            .balign 16
            back_pool:
            .quad 0x1122334455667788
            .quad 0x99aabbccddeeff00
            after_back_pool:
            ldr w0, fwd_pool
            ldr x1, fwd_pool
            ldrsw x2, fwd_pool
            ldr s0, fwd_pool
            ldr d1, fwd_pool
            ldr q2, fwd_pool
            ldr w3, back_pool
            ldr x4, back_pool
            ldrsw x5, back_pool
            ldr s3, back_pool
            ldr d4, back_pool
            ldr q5, back_pool
            b done_lit
            .balign 16
            fwd_pool:
            .quad 0xdeadbeefcafebabe
            .quad 0xfedcba9876543210
            done_lit:
            nop
            "#,
            &[],
            &[],
            0,
            &[],
            &[],
            None,
        ),
        // 3. GP pairs: LDP, STP, LDPSW, LDNP, STNP across Offset, PreIndex, PostIndex.
        make_trace_case(
            "Trace/Pair_LdpStpLdpswLdnpStnp",
            r#"
            ldp w0, w1, [x10, #8]
            ldp x2, x3, [x10, #16]!
            ldp x4, x5, [x10], #-16
            ldpsw x6, x7, [x10, #8]
            ldpsw x8, x9, [x10, #8]!
            ldpsw x11, x12, [x10], #-8
            stp w0, w1, [x10, #32]
            stp x2, x3, [x10, #16]!
            stp x4, x5, [x10], #-16
            ldnp w0, w1, [x10, #8]
            ldnp x2, x3, [x10, #16]
            ldnp x2, x3, [x10, #-16]
            stnp w0, w1, [x10, #40]
            stnp x2, x3, [x10, #48]
            stnp x2, x3, [x10, #-16]
            ldp xzr, x0, [x10]
            stp xzr, xzr, [x10, #64]
            "#,
            &[(10, d + 0x20)],
            &[],
            0,
            &mem_seed,
            &watch_base,
            None,
        ),
        // 4. Ordered & RCpc: LDAR*, STLR*, LDAPR*, LDAPUR*, STLUR*.
        make_trace_case(
            "Trace/OrderedRcpc_LdarStlrLdaprLdapurStlur",
            r#"
            ldarb w0, [x10]
            ldarh w1, [x10]
            ldar w2, [x10]
            ldar x3, [x10]
            stlrb w0, [x11]
            stlrh w1, [x11]
            stlr w2, [x11]
            stlr x3, [x11]
            ldaprb w4, [x10]
            ldaprh w5, [x10]
            ldapr w6, [x10]
            ldapr x7, [x10]
            ldapurb w0, [x10, #3]
            ldapurh w1, [x10, #-2]
            ldapur w2, [x10, #4]
            ldapur x3, [x10, #-8]
            ldapursb x4, [x10, #5]
            ldapursb w5, [x10, #5]
            ldapursh x6, [x10, #6]
            ldapursw x7, [x10, #8]
            stlurb w0, [x11, #3]
            stlurh w1, [x11, #-2]
            stlur w2, [x11, #4]
            stlur x3, [x11, #-8]
            ldar xzr, [sp]
            stlr x3, [sp]
            ldapr xzr, [sp]
            ldapur xzr, [sp, #8]
            stlur x3, [sp, #8]
            "#,
            &[(10, d + 0x20), (11, d + 0x60)],
            &[],
            0,
            &mem_seed,
            &watch_base,
            None,
        ),
        // 5. Exclusive loads/stores: LDXR/STXR (B/H/W/X) and LDXP/STXP (W/X).
        make_trace_case(
            "Trace/Exclusive_LdxrStxrLdxpStxp",
            r#"
            ldxrb w0, [x10]
            stxrb w1, w2, [x10]
            ldxrh w0, [x10]
            stxrh w1, w2, [x10]
            ldxr w0, [x10]
            stxr w1, w2, [x10]
            ldaxr x0, [x10]
            stlxr w1, x2, [x10]
            ldxp w0, w3, [x10]
            stxp w1, w2, w4, [x10]
            ldaxp x0, x3, [x10]
            stlxp w1, x2, x4, [x10]
            "#,
            &[(10, d + 0x20), (2, 0x1234_5678_9abc_def0), (4, 0xfedc_ba98_7654_3210)],
            &[],
            0,
            &mem_seed,
            &watch_base,
            None,
        ),
        // 6. CAS & CASP: BOTH match AND mismatch (incl. partial pair mismatches)!
        make_trace_case(
            "Trace/CasCasp_MatchAndMismatch",
            r#"
            // CASB match (with dirty upper bits in x0!) then mismatch
            movz x0, #0x00aa
            movk x0, #0xdead, lsl #16
            movk x0, #0xbeef, lsl #32
            mov w1, #0xbb
            casb w0, w1, [x10]
            mov w0, #0x11
            mov w1, #0x22
            casb w0, w1, [x10]
            // CASH match (with dirty upper bits in x0!) then mismatch
            movz x0, #0x3344
            movk x0, #0xcafe, lsl #16
            movk x0, #0xbabe, lsl #48
            mov w1, #0x5566
            cash w0, w1, [x11]
            mov w0, #0x9999
            mov w1, #0x7777
            cash w0, w1, [x11]
            // CAS W32 match (with dirty upper 32 bits in x0!) then mismatch
            ldr w0, [x12]
            movk x0, #0xfeed, lsl #32
            mov w1, #0x1234
            cas w0, w1, [x12]
            add w0, w1, #1
            mov w1, #0x5678
            cas w0, w1, [x12]
            // CASAL X64 match then mismatch
            ldr x0, [x13]
            mov x1, #0x4242
            casal x0, x1, [x13]
            add x0, x1, #1
            mov x1, #0x9999
            casal x0, x1, [x13]
            // CASP W32: match (with dirty upper 32 bits in x0/x1!), first-word mismatch, second-word mismatch
            ldp w0, w1, [x14]
            movk x0, #0x1111, lsl #32
            movk x1, #0x2222, lsl #48
            mov w2, #0x1010
            mov w3, #0x2020
            casp w0, w1, w2, w3, [x14]
            mov w0, #0x1011
            mov w1, #0x2020
            casp w0, w1, w2, w3, [x14]
            mov w0, #0x1010
            mov w1, #0x2021
            casp w0, w1, w2, w3, [x14]
            // CASPAL X64: match, first-word mismatch, second-word mismatch
            ldp x0, x1, [x15]
            mov x2, #0x3030
            mov x3, #0x4040
            caspal x0, x1, x2, x3, [x15]
            mov x0, #0x3031
            mov x1, #0x4040
            caspal x0, x1, x2, x3, [x15]
            mov x0, #0x3030
            mov x1, #0x4041
            caspal x0, x1, x2, x3, [x15]
            // CAS with XZR (match when [sp]==0, mismatch when [sp]!=0)
            str xzr, [sp]
            mov x1, #0x7777
            cas xzr, x1, [sp]
            cas xzr, x1, [sp]
            "#,
            &[
                (10, d),
                (11, d + 8),
                (12, d + 16),
                (13, d + 24),
                (14, d + 32),
                (15, d + 48),
            ],
            &[],
            0,
            &[
                (d, 0xaa, 1),
                (d + 8, 0x3344, 2),
                (d + 16, 0x1122_3344, 4),
                (d + 24, 0x1122_3344_5566_7788, 8),
                (d + 32, 0xaabb_ccdd_1122_3344, 8),
                (d + 48, 0x0102_0304_0506_0708, 8),
                (d + 56, 0x1112_1314_1516_1718, 8),
            ],
            &watch_base,
            None,
        ),
        // 7. LSE Atomic RMW & SWP (B/H/W/X, incl. STADD alias with rt=XZR).
        make_trace_case(
            "Trace/AtomicRmw_LdaddSwp",
            r#"
            ldaddb w1, w0, [x10]
            ldaddh w1, w0, [x10]
            ldadd w1, w0, [x10]
            ldaddal x1, x0, [x10]
            stadd x1, [x10]
            ldclr x2, x0, [x10]
            ldeor x2, x0, [x10]
            ldset x2, x0, [x10]
            ldsmax x2, x0, [x10]
            ldsmin x2, x0, [x10]
            ldumax x2, x0, [x10]
            ldumin x2, x0, [x10]
            swpb w1, w0, [x10]
            swph w1, w0, [x10]
            swp w1, w0, [x10]
            swpal x2, x0, [x10]
            ldadd x1, x0, [sp]
            swp x2, x0, [sp]
            "#,
            &[(1, 7), (2, 0x55aa_00ff), (10, d + 0x20)],
            &[],
            0,
            &mem_seed,
            &watch_base,
            None,
        ),
        // 8. DC ZVA (aligned and unaligned addresses).
        make_trace_case(
            "Trace/DcZva_AlignedAndUnaligned",
            r#"
            dc zva, x10
            dc zva, x11
            "#,
            &[(10, d + 0x45), (11, d + 0x80)],
            &[],
            0,
            &[
                (d + 0x40, 0x1111_1111_1111_1111, 8),
                (d + 0x78, 0x2222_2222_2222_2222, 8),
                (d + 0x80, 0x3333_3333_3333_3333, 8),
                (d + 0xb8, 0x4444_4444_4444_4444, 8),
                (d + 0xc0, 0x5555_5555_5555_5555, 8),
            ],
            &[
                (d + 0x40, 8),
                (d + 0x78, 8),
                (d + 0x80, 8),
                (d + 0xb8, 8),
                (d + 0xc0, 8),
            ],
            None,
        ),
        // 9. PRFM (Offset, UnscaledOffset, RegOffset) & PRFM (lit).
        make_trace_case(
            "Trace/Prfm_AllModesAndLit",
            r#"
            prfm pldl1keep, [x10, #16]
            prfum pstl2strm, [x10, #-8]
            prfm plil1keep, [x10, x11, lsl #3]
            prfm pldl1keep, pf_lit_target
            b pf_done
            .balign 8
            pf_lit_target:
            .quad 0x0123456789abcdef
            pf_done:
            nop
            "#,
            &[(10, d + 0x40), (11, 3)],
            &[],
            0,
            &mem_seed,
            &[],
            None,
        ),
        // 10. SIMD single & pair & non-temporal loads/stores: ldrSimd, strSimd, ldpSimd, stpSimd,
        //     ldnpSimd, stnpSimd across B/H/S/D/Q and all AddrModes.
        make_trace_case(
            "Trace/SimdLdrStr_LdpStp_LdnpStnp",
            r#"
            ldr b0, [x10, #3]
            ldr h1, [x10, #6]
            ldr s2, [x10, #8]
            ldr d3, [x10, #16]
            ldr q4, [x10, #32]
            str b0, [x11, #1]
            str h1, [x11, #2]
            str s2, [x11, #4]
            str d3, [x11, #8]
            str q4, [x11, #16]
            ldur b0, [x10, #-1]
            ldur h1, [x10, #-2]
            ldur s2, [x10, #-4]
            ldur d3, [x10, #-8]
            ldur q4, [x10, #-16]
            stur b0, [x11, #-1]
            stur h1, [x11, #-2]
            stur s2, [x11, #-4]
            stur d3, [x11, #-8]
            stur q4, [x11, #-16]
            ldr q5, [x10, #16]!
            str q5, [x10, #-16]!
            ldr d6, [x10], #8
            str d6, [x10], #-8
            ldr b7, [x12, x13]
            ldr h8, [x12, x13, lsl #1]
            ldr s9, [x12, w14, uxtw #2]
            ldr d10, [x12, x13, lsl #3]
            ldr q11, [x12, x13, lsl #4]
            str q11, [x12, w14, uxtw #4]
            ldp s0, s1, [x10, #8]
            ldp d2, d3, [x10, #16]!
            ldp q4, q5, [x10], #-16
            stp s0, s1, [x11, #8]
            stp d2, d3, [x11, #16]!
            stp q4, q5, [x11], #-16
            ldnp s0, s1, [x10, #8]
            ldnp d2, d3, [x10, #16]
            ldnp q4, q5, [x10, #32]
            ldnp q4, q5, [x10, #-32]
            stnp s0, s1, [x11, #8]
            stnp d2, d3, [x11, #16]
            stnp q4, q5, [x11, #32]
            stnp q4, q5, [x11, #-32]
            ldr q6, [x10, #3]
            str q6, [x11, #3]
            "#,
            &[
                (10, d + 0x40),
                (11, d + 0x80),
                (12, d + 0x40),
                (13, 2),
                (14, 0xaaaa_0000_0000_0001),
            ],
            &[],
            0,
            &mem_seed,
            &watch_base,
            None,
        ),
        // 11. AdvSIMD single-structure lane loads/stores: st1SinglePost, simdLdSt1Single, simdLdStSingle
        //     (LD1..LD4 / ST1..ST4 single lane, B/H/S/D, no-offset, post-index #imm, post-index Xm).
        make_trace_case(
            "Trace/SimdStruct_SingleLane_LdSt1to4",
            r#"
            // st1SinglePost & simdLdSt1Single
            ld1 {v0.b}[15], [x10]
            ld1 {v0.h}[7], [x10], #2
            ld1 {v0.s}[3], [x10], x12
            ld1 {v0.d}[1], [x10], #8
            st1 {v0.b}[15], [x11]
            st1 {v0.h}[7], [x11]
            st1 {v0.s}[3], [x11]
            st1 {v0.d}[1], [x11]
            st1 {v0.b}[15], [x11], #1
            st1 {v0.h}[7], [x11], x12
            st1 {v0.s}[3], [x11], #4
            st1 {v0.d}[1], [x11], #8
            // simdLdStSingle: LD2/ST2, LD3/ST3, LD4/ST4 single lane across B/H/S/D
            ld2 {v1.b, v2.b}[5], [x10]
            ld2 {v1.h, v2.h}[3], [x10], #4
            ld2 {v1.s, v2.s}[1], [x10], x12
            ld2 {v1.d, v2.d}[1], [x10], #16
            st2 {v1.b, v2.b}[5], [x11]
            st2 {v1.h, v2.h}[3], [x11], #4
            st2 {v1.s, v2.s}[1], [x11], x12
            st2 {v1.d, v2.d}[1], [x11], #16
            ld3 {v3.b, v4.b, v5.b}[2], [x10]
            ld3 {v3.h, v4.h, v5.h}[1], [x10], #6
            ld3 {v3.s, v4.s, v5.s}[2], [x10], x12
            ld3 {v3.d, v4.d, v5.d}[0], [x10], #24
            st3 {v3.b, v4.b, v5.b}[2], [x11]
            st3 {v3.h, v4.h, v5.h}[1], [x11], #6
            st3 {v3.s, v4.s, v5.s}[2], [x11], x12
            st3 {v3.d, v4.d, v5.d}[0], [x11], #24
            ld4 {v6.b, v7.b, v8.b, v9.b}[11], [x10]
            ld4 {v6.h, v7.h, v8.h, v9.h}[4], [x10], #8
            ld4 {v6.s, v7.s, v8.s, v9.s}[0], [x10], x12
            ld4 {v6.d, v7.d, v8.d, v9.d}[1], [x10], #32
            st4 {v6.b, v7.b, v8.b, v9.b}[11], [x11]
            st4 {v6.h, v7.h, v8.h, v9.h}[4], [x11], #8
            st4 {v6.s, v7.s, v8.s, v9.s}[0], [x11], x12
            st4 {v6.d, v7.d, v8.d, v9.d}[1], [x11], #32
            "#,
            &[(10, d + 0x10), (11, d + 0x100), (12, 4)],
            &[],
            0,
            &mem_seed,
            &[],
            None,
        ),
        // 12. AdvSIMD multi-structure loads/stores: simdLdSt1Multi (1..4 regs, 64b/128b) and
        //     simdLdStMulti (LD2..LD4 / ST2..ST4, 64b/128b, no-offset, post-index #imm, post-index Xm).
        make_trace_case(
            "Trace/SimdStruct_Multi_LdSt1to4",
            r#"
            // simdLdSt1Multi: 1, 2, 3, 4 regs (64b & 128b)
            ld1 {v0.8b}, [x10]
            ld1 {v0.16b}, [x10], #16
            ld1 {v0.4h, v1.4h}, [x10], x12
            ld1 {v0.8h, v1.8h}, [x10]
            ld1 {v0.2s, v1.2s, v2.2s}, [x10], #24
            ld1 {v0.4s, v1.4s, v2.4s}, [x10]
            ld1 {v0.1d, v1.1d, v2.1d, v3.1d}, [x10]
            ld1 {v0.2d, v1.2d, v2.2d, v3.2d}, [x10], #64
            st1 {v0.8b}, [x11]
            st1 {v0.16b}, [x11], #16
            st1 {v0.4h, v1.4h}, [x11], x12
            st1 {v0.8h, v1.8h}, [x11]
            st1 {v0.2s, v1.2s, v2.2s}, [x11], #24
            st1 {v0.4s, v1.4s, v2.4s}, [x11]
            st1 {v0.1d, v1.1d, v2.1d, v3.1d}, [x11]
            st1 {v0.2d, v1.2d, v2.2d, v3.2d}, [x11], #64
            // simdLdStMulti: LD2..LD4 / ST2..ST4 (64b & 128b)
            ld2 {v4.8b, v5.8b}, [x13]
            ld2 {v4.16b, v5.16b}, [x13], #32
            ld2 {v4.2d, v5.2d}, [x13], x12
            st2 {v4.8b, v5.8b}, [x14]
            st2 {v4.16b, v5.16b}, [x14], #32
            st2 {v4.2d, v5.2d}, [x14], x12
            ld3 {v6.4h, v7.4h, v8.4h}, [x13]
            ld3 {v6.4s, v7.4s, v8.4s}, [x13], #48
            st3 {v6.4h, v7.4h, v8.4h}, [x14]
            st3 {v6.4s, v7.4s, v8.4s}, [x14], #48
            ld4 {v9.2s, v10.2s, v11.2s, v12.2s}, [x13]
            ld4 {v9.2d, v10.2d, v11.2d, v12.2d}, [x13], #64
            ld4 {v30.2d, v31.2d, v0.2d, v1.2d}, [x13]
            st4 {v9.2s, v10.2s, v11.2s, v12.2s}, [x14]
            st4 {v9.2d, v10.2d, v11.2d, v12.2d}, [x14], #64
            st4 {v30.2d, v31.2d, v0.2d, v1.2d}, [x14]
            ld1 {v2.16b}, [sp]
            st1 {v2.16b}, [sp]
            add x15, x10, #3
            ld1 {v2.16b, v3.16b}, [x15]
            st1 {v2.16b, v3.16b}, [x15]
            ld3 {v4.8b, v5.8b, v6.8b}, [x15]
            st3 {v4.8b, v5.8b, v6.8b}, [x15]
            "#,
            &[
                (10, d),
                (11, d + 0x200),
                (12, 8),
                (13, d),
                (14, d + 0x400),
            ],
            &[],
            0,
            &mem_seed,
            &[],
            None,
        ),
        // 13. AdvSIMD replicate loads: simdLd1r..4r across B/H/S/D, Q=0 and Q=1, no-offset,
        //     post-index #imm, and post-index Xm.
        make_trace_case(
            "Trace/SimdStruct_Ld1rTo4r",
            r#"
            ld1r {v0.8b}, [x10]
            ld1r {v0.16b}, [x10], #1
            ld1r {v1.4h}, [x10], x11
            ld1r {v1.8h}, [x10], #2
            ld1r {v2.2s}, [x10]
            ld1r {v2.4s}, [x10], #4
            ld1r {v3.1d}, [x10]
            ld1r {v3.2d}, [x10], #8
            ld2r {v4.8b, v5.8b}, [x10]
            ld2r {v4.16b, v5.16b}, [x10], #2
            ld2r {v6.4h, v7.4h}, [x10], x11
            ld2r {v6.4s, v7.4s}, [x10], #8
            ld2r {v8.2d, v9.2d}, [x10], #16
            ld3r {v10.8b, v11.8b, v12.8b}, [x10]
            ld3r {v10.8h, v11.8h, v12.8h}, [x10], #6
            ld3r {v13.4s, v14.4s, v15.4s}, [x10], x11
            ld3r {v13.2d, v14.2d, v15.2d}, [x10], #24
            ld4r {v16.16b, v17.16b, v18.16b, v19.16b}, [x10]
            ld4r {v16.4h, v17.4h, v18.4h, v19.4h}, [x10], #8
            ld4r {v20.4s, v21.4s, v22.4s, v23.4s}, [x10], x11
            ld4r {v20.2d, v21.2d, v22.2d, v23.2d}, [x10], #32
            ld4r {v30.4s, v31.4s, v0.4s, v1.4s}, [sp]
            "#,
            &[(10, d), (11, 4)],
            &[],
            0,
            &mem_seed,
            &[],
            None,
        ),
        // 14. MRS/MSR (incl. MRS XZR, NZCV), FMOV (general) all 6 bitwise encodings, FP conv, UDIV/SDIV.
        make_trace_case(
            "Trace/SysReg_FmovGen_Div",
            r#"
            mrs xzr, nzcv
            mrs xzr, tpidr_el0
            mrs xzr, fpsr
            mrs xzr, fpcr
            mrs xzr, dczid_el0
            mrs x0, nzcv
            msr nzcv, x1
            mrs x2, tpidr_el0
            msr tpidr_el0, x3
            mrs x4, fpsr
            msr fpsr, x5
            mrs x6, fpcr
            mrs x7, dczid_el0
            fmov w8, s0
            fmov s1, w8
            fmov x9, d0
            fmov d2, x9
            fmov x10, v0.d[1]
            fmov v3.d[1], x10
            scvtf d4, x9
            fcvtzs x11, d4
            udiv w12, w13, w14
            sdiv w15, w13, w14
            udiv x16, x13, x14
            sdiv x17, x13, x14
            udiv w18, w13, wzr
            sdiv x19, x13, xzr
            mov x20, #0x8000000000000000
            mov x21, #-1
            sdiv x22, x20, x21
            "#,
            &[
                (1, 0xa000_0000),
                (3, 0x0000_1234_5678_9abc),
                (5, 0x15),
                (13, 0xffff_ffff_0000_0064), // high 32b set to test W32 masking
                (14, 0x0000_0007_0000_0009),
            ],
            &[(0, 0x1122_3344_5566_7788_99aa_bbcc_ddee_ff00u128)],
            0b1010,
            &[],
            &[],
            None,
        ),
    ];

    let assembler = LlvmAssembler::discover()?;
    let items: Vec<(u64, &str)> = cases
        .iter()
        .map(|tc| (tc.base_pc_u64().unwrap(), tc.asm.as_deref().unwrap()))
        .collect();
    let assembled = assembler.assemble_batch(&items)?;
    for (tc, words) in cases.iter_mut().zip(assembled) {
        tc.words = words.into_iter().map(|w| format!("0x{w:08x}")).collect();
    }
    Ok(cases)
}

/// Run explicit conditional-branch `pc + 4` fallthrough tests (`B.<cond>`, `CBZ`/`CBNZ`,
/// `TBZ`/`TBNZ`) verifying `Effect.branch taken` flips between true/false inputs even when
/// `next_pc == pc + 4`, and matches Sail's `z__BranchTaken` bit-for-bit.
pub fn run_cond_branch_fallthrough_checks(
    lean: &mut LeanOracle,
    sail: Option<&mut SailOracle>,
    unicorn: Option<&mut UnicornOracle>,
    report: &mut TraceDiffReport,
) -> Result<()> {
    let mut sail = sail;
    let mut unicorn = unicorn;
    let pc = DEFAULT_CODE_BASE;
    let sp = DEFAULT_DATA_BASE + 0x8000;
    let policy = Policy {
        neutralize_unmodeled_to_nop: false,
        neutralize_non_nop_hints: false,
        sail_adjudicates_unicorn_fp_quirks: false,
        compare_fpsr: true,
        compare_fpcr: false,
        compare_tpidr_el0: false,
    };

    // Each probe: (label, word, state_true, state_false, expect_target_is_pc_plus_4)
    let mut probes: Vec<(String, u32, CpuState, CpuState, bool)> = Vec::new();

    // B.<cond> .+4 (imm19 = 1 -> offset +4) and B.<cond> .+8 (imm19 = 2 -> offset +8)
    // Condition codes 0..13 (EQ..LE) all have both true and false NZCV states.
    let cond_specs: &[(&str, u32, u8, u8)] = &[
        ("eq", 0, 0b0100, 0b0000),
        ("ne", 1, 0b0000, 0b0100),
        ("cs", 2, 0b0010, 0b0000),
        ("cc", 3, 0b0000, 0b0010),
        ("mi", 4, 0b1000, 0b0000),
        ("pl", 5, 0b0000, 0b1000),
        ("vs", 6, 0b0001, 0b0000),
        ("vc", 7, 0b0000, 0b0001),
        ("hi", 8, 0b0010, 0b0110),
        ("ls", 9, 0b0110, 0b0010),
        ("ge", 10, 0b1001, 0b1000),
        ("lt", 11, 0b1000, 0b1001),
        ("gt", 12, 0b0000, 0b0100),
        ("le", 13, 0b0100, 0b0000),
    ];
    for &(cname, cond, nzcv_t, nzcv_f) in cond_specs {
        for &(imm19, tag, is_ft) in &[(1u32, "fallthrough", true), (2u32, "jump8", false)] {
            let word = 0x5400_0000 | (imm19 << 5) | cond;
            let mut st_t = CpuState::new(pc, sp);
            st_t.nzcv = nzcv_t;
            let mut st_f = CpuState::new(pc, sp);
            st_f.nzcv = nzcv_f;
            probes.push((format!("b.{cname}_{tag}"), word, st_t, st_f, is_ft));
        }
    }

    // CBZ / CBNZ (32-bit W0 and 64-bit X0), targeting .+4 and .+8.
    // Note: for 32-bit W0, use 0xdead_beef_0000_0000 for the "zero" case to catch missing 32-bit masking!
    for &(sf, wtag, val_zero, val_nz) in &[
        (0u32, "w", 0xdead_beef_0000_0000u64, 0x0000_0000_0000_0001u64),
        (1u32, "x", 0u64, 0x8000_0000_0000_0000u64),
    ] {
        for &(is_nz, op_name) in &[(0u32, "cbz"), (1u32, "cbnz")] {
            for &(imm19, tag, is_ft) in &[(1u32, "fallthrough", true), (2u32, "jump8", false)] {
                let word = (sf << 31) | 0x3400_0000 | (is_nz << 24) | (imm19 << 5); // Rt = 0
                let mut st_t = CpuState::new(pc, sp);
                st_t.set_x(0, if is_nz == 0 { val_zero } else { val_nz });
                let mut st_f = CpuState::new(pc, sp);
                st_f.set_x(0, if is_nz == 0 { val_nz } else { val_zero });
                probes.push((format!("{op_name}_{wtag}_{tag}"), word, st_t, st_f, is_ft));
            }
        }
    }

    // TBZ / TBNZ across bits 0, 31, 32, 63, targeting .+4 and .+8.
    for &bit_pos in &[0u32, 31, 32, 63] {
        let b5 = (bit_pos >> 5) & 1;
        let b40 = bit_pos & 0x1f;
        let bit_mask = 1u64 << bit_pos;
        for &(is_nz, op_name) in &[(0u32, "tbz"), (1u32, "tbnz")] {
            for &(imm14, tag, is_ft) in &[(1u32, "fallthrough", true), (2u32, "jump8", false)] {
                let word = (b5 << 31)
                    | 0x3600_0000
                    | (is_nz << 24)
                    | (b40 << 19)
                    | (imm14 << 5); // Rt = 0
                let mut st_t = CpuState::new(pc, sp);
                st_t.set_x(0, if is_nz == 0 { !bit_mask } else { bit_mask });
                let mut st_f = CpuState::new(pc, sp);
                st_f.set_x(0, if is_nz == 0 { bit_mask } else { !bit_mask });
                probes.push((
                    format!("{op_name}_bit{bit_pos}_{tag}"),
                    word,
                    st_t,
                    st_f,
                    is_ft,
                ));
            }
        }
    }

    // Always-taken / XZR fallthrough probes: B.AL .+4, B.NV .+4, CBZ/CBNZ/TBZ/TBNZ XZR .+4
    let extra_single_probes: &[(&str, u32, bool)] = &[
        ("b.al_fallthrough", 0x5400_002e, true),
        ("b.nv_fallthrough", 0x5400_002f, true),
        ("cbz_xzr_fallthrough", 0xb400_003f, true),
        ("cbnz_xzr_fallthrough", 0xb500_003f, false),
        ("tbz_xzr_b0_fallthrough", 0x3600_003f, true),
        ("tbnz_xzr_b63_fallthrough", 0xb7f8_003f, false),
    ];
    for &(label, word, expect_taken) in extra_single_probes {
        report.total_cases += 1;
        report.total_steps_checked += 1;
        let init_state = CpuState::new(pc, sp);
        let input = TestInput::single_insn(init_state.clone(), word);
        let (l_out, l_traces) = lean.run_traced(&input);
        let Outcome::Ok { state: ref ls, .. } = l_out else {
            report.state_mismatches.push(format!(
                "[CondBranch/{label}] Lean did not succeed: {}",
                l_out.summary()
            ));
            continue;
        };
        let Some(l_tr) = l_traces.first() else {
            report.property_mismatches.push(format!(
                "[CondBranch/{label}] Lean emitted 0 StepEffectTrace entries"
            ));
            continue;
        };
        if ls.pc != pc + 4 || l_tr.branch_taken != Some(expect_taken) {
            report.property_mismatches.push(format!(
                "[CondBranch/{label}] word=0x{word:08x}: expected pc=0x{:x} & branch({expect_taken}), got pc=0x{:x} & {:?}",
                pc + 4,
                ls.pc,
                l_tr.branch_taken
            ));
        }
        if let Some(s) = sail.as_deref_mut() {
            report.sail_steps_checked += 1;
            let (s_out, s_traces) = s.run_traced(&input);
            let s_diffs = diff(&l_out, &s_out, &policy);
            if !s_diffs.is_empty() {
                report
                    .state_mismatches
                    .push(format!("[CondBranch/{label}] Lean vs Sail state: {s_diffs:?}"));
            }
            if let Some(s_tr) = s_traces.first() {
                let tr_diffs =
                    diff_step_effects(pc, ls.pc, word, l_tr, s_tr, TraceOracleKind::Sail);
                if !tr_diffs.is_empty() {
                    report.sail_trace_mismatches.push(format_trace_mismatch(
                        &format!("CondBranch/{label}"),
                        1,
                        pc,
                        ls.pc,
                        word,
                        Some(&init_state),
                        l_tr,
                        TraceOracleKind::Sail,
                        s_tr,
                        &tr_diffs,
                    ));
                }
            }
        }
        if let Some(u) = unicorn.as_deref_mut() {
            report.unicorn_steps_checked += 1;
            let (u_out, u_traces) = u.run_traced(&input);
            let u_diffs = diff(&l_out, &u_out, &policy);
            if !u_diffs.is_empty() {
                report.state_mismatches.push(format!(
                    "[CondBranch/{label}] Lean vs Unicorn state: {u_diffs:?}"
                ));
            }
            if let Some(u_tr) = u_traces.first() {
                let tr_diffs =
                    diff_step_effects(pc, ls.pc, word, l_tr, u_tr, TraceOracleKind::Unicorn);
                if !tr_diffs.is_empty() {
                    report.unicorn_trace_mismatches.push(format_trace_mismatch(
                        &format!("CondBranch/{label}"),
                        1,
                        pc,
                        ls.pc,
                        word,
                        Some(&init_state),
                        l_tr,
                        TraceOracleKind::Unicorn,
                        u_tr,
                        &tr_diffs,
                    ));
                }
            }
        }
    }

    for (label, word, st_true, st_false, is_fallthrough) in probes {
        for &(expect_taken, ref init_state, polarity) in
            &[(true, st_true, "taken"), (false, st_false, "not_taken")]
        {
            report.total_cases += 1;
            report.total_steps_checked += 1;
            let input = TestInput::single_insn(init_state.clone(), word);
            let (l_out, l_traces) = lean.run_traced(&input);
            let Outcome::Ok { state: ref ls, .. } = l_out else {
                report.state_mismatches.push(format!(
                    "[CondBranch/{label}/{polarity}] Lean did not succeed: {}",
                    l_out.summary()
                ));
                continue;
            };
            let Some(l_tr) = l_traces.first() else {
                report.property_mismatches.push(format!(
                    "[CondBranch/{label}/{polarity}] Lean emitted 0 StepEffectTrace entries"
                ));
                continue;
            };
            if is_fallthrough && ls.pc != pc + 4 {
                report.property_mismatches.push(format!(
                    "[CondBranch/{label}/{polarity}] expected fallthrough pc=0x{:x}, got 0x{:x}",
                    pc + 4,
                    ls.pc
                ));
            }
            if l_tr.branch_taken != Some(expect_taken) {
                report.property_mismatches.push(format!(
                    "[CondBranch/{label}/{polarity}] word=0x{word:08x}: expected Lean Effect.branch({expect_taken}), got {:?}",
                    l_tr.branch_taken
                ));
            }

            if let Some(s) = sail.as_deref_mut() {
                report.sail_steps_checked += 1;
                let (s_out, s_traces) = s.run_traced(&input);
                let s_diffs = diff(&l_out, &s_out, &policy);
                if !s_diffs.is_empty() {
                    report.state_mismatches.push(format!(
                        "[CondBranch/{label}/{polarity}] Lean vs Sail state: {:?}",
                        s_diffs
                    ));
                }
                if let Some(s_tr) = s_traces.first() {
                    let tr_diffs = diff_step_effects(
                        pc,
                        ls.pc,
                        word,
                        l_tr,
                        s_tr,
                        TraceOracleKind::Sail,
                    );
                    if !tr_diffs.is_empty() {
                        report.sail_trace_mismatches.push(format_trace_mismatch(
                            &format!("CondBranch/{label}/{polarity}"),
                            1,
                            pc,
                            ls.pc,
                            word,
                            Some(init_state),
                            l_tr,
                            TraceOracleKind::Sail,
                            s_tr,
                            &tr_diffs,
                        ));
                    }
                }
            }

            if let Some(u) = unicorn.as_deref_mut() {
                report.unicorn_steps_checked += 1;
                let (u_out, u_traces) = u.run_traced(&input);
                let u_diffs = diff(&l_out, &u_out, &policy);
                if !u_diffs.is_empty() {
                    report.state_mismatches.push(format!(
                        "[CondBranch/{label}/{polarity}] Lean vs Unicorn state: {:?}",
                        u_diffs
                    ));
                }
                if let Some(u_tr) = u_traces.first() {
                    let tr_diffs = diff_step_effects(
                        pc,
                        ls.pc,
                        word,
                        l_tr,
                        u_tr,
                        TraceOracleKind::Unicorn,
                    );
                    if !tr_diffs.is_empty() {
                        report.unicorn_trace_mismatches.push(format_trace_mismatch(
                            &format!("CondBranch/{label}/{polarity}"),
                            1,
                            pc,
                            ls.pc,
                            word,
                            Some(init_state),
                            l_tr,
                            TraceOracleKind::Unicorn,
                            u_tr,
                            &tr_diffs,
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}

/// Verify Lean `stepEffects` semantic properties under `PSTATE.DIT = 1` on `MRS XZR, NZCV`,
/// bitwise `FMOV (general)` vs FP conversions, `UDIV`/`SDIV`, and DIT-covered ALU instructions,
/// cross-checked against Sail Armv9.4-A.
pub fn run_dit_and_special_effect_checks(
    lean: &mut LeanOracle,
    sail: Option<&mut SailOracle>,
    report: &mut TraceDiffReport,
) -> Result<()> {
    let mut sail = sail;
    let asm = LlvmAssembler::discover()?;
    let pc0 = DEFAULT_CODE_BASE;
    let sp0 = DEFAULT_DATA_BASE + 0x8000;
    let words = asm.assemble_words(
        r#"
        msr dit, #1
        add x0, x1, x2
        mrs xzr, nzcv
        fmov w3, s0
        fmov s1, w3
        fmov x4, d0
        fmov d2, x4
        fmov x5, v0.d[1]
        fmov v3.d[1], x5
        scvtf d4, x4
        fcvtzs x6, d4
        udiv w7, w8, w9
        sdiv x10, x8, x9
        "#,
        pc0,
    )?;
    let exit_pc = pc0 + (words.len() as u64) * 4;
    let mut init = CpuState::new(pc0, sp0);
    init.nzcv = 0b1010; // N=1, Z=0, C=1, V=0 -> 0xa000_0000
    init.set_x(1, 0x1111);
    init.set_x(2, 0x2222);
    init.set_x(8, 0xffff_ffff_0000_0064); // 100 in low 32 bits, high 32 bits all-ones
    init.set_x(9, 0x0000_0005_0000_0007); // 7 in low 32 bits
    init.set_v(0, 0x1122_3344_5566_7788_99aa_bbcc_ddee_ff00u128);
    let input = TestInput {
        state: init,
        code: vec![(pc0, words.clone())],
        mem: Vec::new(),
        mapped: vec![pc0..(pc0 + 0x1000)],
        watch: Vec::new(),
        exit_pc,
        max_steps: words.len() + 2,
    };

    report.total_cases += 1;
    let (l_out, l_traces) = lean.run_traced(&input);
    let Outcome::Ok { .. } = l_out else {
        report.state_mismatches.push(format!(
            "[DitSpecialEffects] Lean did not succeed: {}",
            l_out.summary()
        ));
        return Ok(());
    };
    if l_traces.len() != words.len() {
        report.property_mismatches.push(format!(
            "[DitSpecialEffects] expected {} step traces, got {}",
            words.len(),
            l_traces.len()
        ));
        return Ok(());
    }
    report.total_steps_checked += l_traces.len() as u64;

    if let Some(s) = sail.as_deref_mut() {
        let (s_out, s_traces) = s.run_traced(&input);
        let s_diffs = diff(&l_out, &s_out, &Policy::default());
        if !s_diffs.is_empty() {
            report
                .state_mismatches
                .push(format!("[DitSpecialEffects] Lean vs Sail state: {s_diffs:?}"));
        }
        for (i, (lt, st)) in l_traces.iter().zip(s_traces.iter()).enumerate() {
            report.sail_steps_checked += 1;
            let pre_pc = pc0 + (i as u64) * 4;
            let post_pc = pre_pc + 4;
            let tr_diffs = diff_step_effects(
                pre_pc,
                post_pc,
                words[i],
                lt,
                st,
                TraceOracleKind::Sail,
            );
            if !tr_diffs.is_empty() {
                report.sail_trace_mismatches.push(format_trace_mismatch(
                    "DitSpecialEffects",
                    i + 1,
                    pre_pc,
                    post_pc,
                    words[i],
                    None,
                    lt,
                    TraceOracleKind::Sail,
                    st,
                    &tr_diffs,
                ));
            }
        }
    }

    // Check Lean-specific constant-time effect properties at PSTATE.DIT = 1:
    // Step 1: `add x0, x1, x2` (DIT-covered -> no nonDit, no varTime)
    let add_tr = &l_traces[1];
    if add_tr.has_non_dit || add_tr.has_var_time {
        report.property_mismatches.push(format!(
            "[DitSpecialEffects] add under DIT=1 expected no nonDit/varTime, got {}",
            format_step_trace(add_tr)
        ));
    }
    // Step 2: `mrs xzr, nzcv` (non-DIT even at DIT=1 and with XZR dest! value = 0xa000_0000)
    let mrs_tr = &l_traces[2];
    if mrs_tr.has_var_time || !mrs_tr.has_non_dit || mrs_tr.non_dit_vals != vec![0xa000_0000] {
        report.property_mismatches.push(format!(
            "[DitSpecialEffects] mrs xzr, nzcv under DIT=1 expected nonDit=[0xa0000000] & varTime=false, got {}",
            format_step_trace(mrs_tr)
        ));
    }
    // Steps 3..=8: all 6 bitwise `fmov (general)` (non-DIT even at DIT=1, varTime=false)
    for idx in 3..=8 {
        let tr = &l_traces[idx];
        if tr.has_var_time || !tr.has_non_dit || tr.non_dit_vals.is_empty() {
            report.property_mismatches.push(format!(
                "[DitSpecialEffects] bitwise fmov step {} (0x{:08x}) expected nonDit & varTime=false, got {}",
                idx,
                words[idx],
                format_step_trace(tr)
            ));
        }
    }
    // Steps 9..=10: `scvtf` and `fcvtzs` (varTime=true)
    for idx in 9..=10 {
        let tr = &l_traces[idx];
        if !tr.has_var_time {
            report.property_mismatches.push(format!(
                "[DitSpecialEffects] FP conv step {} (0x{:08x}) expected varTime=true, got {}",
                idx,
                words[idx],
                format_step_trace(tr)
            ));
        }
    }
    // Step 11: `udiv w7, w8, w9` -> divOp(32, false, 0x64, 0x7), varTime=false
    let udiv_tr = &l_traces[11];
    let exp_udiv = vec![DivOpEffect {
        width_bits: 32,
        signed: false,
        rn: 0x64,
        rm: 0x7,
    }];
    if udiv_tr.has_var_time || udiv_tr.div_ops != exp_udiv {
        report.property_mismatches.push(format!(
            "[DitSpecialEffects] udiv w7, w8, w9 expected divOps={exp_udiv:?}, got {}",
            format_step_trace(udiv_tr)
        ));
    }
    // Step 12: `sdiv x10, x8, x9` -> divOp(64, true, x8, x9), varTime=false
    let sdiv_tr = &l_traces[12];
    let exp_sdiv = vec![DivOpEffect {
        width_bits: 64,
        signed: true,
        rn: 0xffff_ffff_0000_0064,
        rm: 0x0000_0005_0000_0007,
    }];
    if sdiv_tr.has_var_time || sdiv_tr.div_ops != exp_sdiv {
        report.property_mismatches.push(format!(
            "[DitSpecialEffects] sdiv x10, x8, x9 expected divOps={exp_sdiv:?}, got {}",
            format_step_trace(sdiv_tr)
        ));
    }
    Ok(())
}

/// Generate a randomized single-instruction batch record targeting tricky memory, branch,
/// atomic, prefetch, and AdvSIMD load/store encodings beyond the standard 51-family generator.
fn gen_tricky_trace_record(rng: &mut SplitMix64) -> [u64; 16] {
    let r = rng.next_u32();
    let rt = r & 0x1f;
    let rn = (r >> 5) & 0x1f;
    let mut rm = (r >> 10) & 0x1f;
    if rm == rn {
        rm = (rm + 1) % 30;
    }
    let sub = (r >> 24) % 12;
    let mut mem_base_reg: Option<u32> = Some(rn);
    let insn: u32 = match sub {
        // 0: GP LDR/STR RegOffset (with UXTW/SXTW/LSL/SXTX and shift S in {0,1})
        0 => {
            let sz = (r >> 30) & 3;
            let opc = match sz {
                0 | 1 => (r >> 22) & 3,
                2 => (r >> 22) % 3,
                _ => (r >> 22) & 1,
            };
            let opt = [2u32, 3, 6, 7][(r as usize >> 15) % 4]; // UXTW, LSL, SXTW, SXTX
            let s_bit = (r >> 18) & 1;
            let insn2 = (sz << 30)
                | 0x3820_0800
                | (opc << 22)
                | (rm << 16)
                | (opt << 13)
                | (s_bit << 12)
                | (rn << 5)
                | rt;
            let mut rec2 = build_record_with_edges(insn2, Some(rn), !0xfu64, rng);
            // `rec2[6]` overrides `gprs[rm]` (`r1_idx = rm = (insn >> 16) & 0x1f`)!
            let small_idx: u64 = if opt == 6 || opt == 7 {
                match rng.next_u64() % 3 {
                    0 => (-1i64) as u64,
                    1 => 0,
                    _ => 1,
                }
            } else {
                rng.next_u64() % 2
            };
            rec2[6] = small_idx;
            return rec2;
        }
        // 1: SIMD LDR/STR RegOffset (B/H/S/D/Q)
        1 => {
            let (sz, opc) = [
                (0u32, 0u32),
                (0, 1),
                (1, 0),
                (1, 1),
                (2, 0),
                (2, 1),
                (3, 0),
                (3, 1),
                (0, 2),
                (0, 3),
            ][(r as usize >> 19) % 10];
            let opt = [2u32, 3, 6, 7][(r as usize >> 15) % 4];
            let s_bit = (r >> 18) & 1;
            let insn2 = (sz << 30)
                | 0x3c20_0800
                | (opc << 22)
                | (rm << 16)
                | (opt << 13)
                | (s_bit << 12)
                | (rn << 5)
                | rt;
            let mut rec2 = build_record_with_edges(insn2, Some(rn), !0xfu64, rng);
            let small_idx: u64 = if opt == 6 || opt == 7 {
                if rng.next_u64() & 1 == 0 {
                    (-1i64) as u64
                } else {
                    0
                }
            } else {
                rng.next_u64() & 1
            };
            rec2[6] = small_idx;
            return rec2;
        }
        // 2: LDAR / STLR (B/H/W/X)
        2 => {
            let sz = (r >> 30) & 3;
            let is_load = (r >> 22) & 1;
            (sz << 30) | 0x089f_fc00 | (is_load << 22) | (rn << 5) | rt
        }
        // 3: LDAPUR / STLUR / LDAPURS (B/H/W/X)
        3 => {
            let sz = (r >> 30) & 3;
            let opc = match sz {
                0 | 1 => (r >> 22) & 3,
                2 => (r >> 22) % 3,
                _ => (r >> 22) & 1,
            };
            // Keep offset 8-byte aligned in {-16, -8, 0, 8} so natural alignment holds
            let simm9: u32 = match (r >> 12) & 3 {
                0 => 0,
                1 => 8,
                2 => (-8i32 as u32) & 0x1ff,
                _ => (-16i32 as u32) & 0x1ff,
            };
            (sz << 30) | 0x1900_0000 | (opc << 22) | (simm9 << 12) | (rn << 5) | rt
        }
        // 4: CASP (W32 / X64, even register pairs)
        4 => {
            let sz_bit = (r >> 30) & 1;
            let l_bit = (r >> 22) & 1;
            let o0 = (r >> 15) & 1;
            let rs = ((r >> 16) & 0x1e) as u32;
            let rt_even = (rt & 0x1e) as u32;
            (sz_bit << 30)
                | 0x0820_7c00
                | (l_bit << 22)
                | (rs << 16)
                | (o0 << 15)
                | (rn << 5)
                | rt_even
        }
        // 5: LDXP (W32 / X64)
        5 => {
            let sz_bit = (r >> 30) & 1;
            let o0 = (r >> 15) & 1;
            let mut rt2 = (r >> 10) & 0x1f;
            if rt2 == rt {
                rt2 = (rt + 1) & 0x1f;
            }
            (sz_bit << 30) | 0x887f_0000 | (o0 << 15) | (rt2 << 10) | (rn << 5) | rt
        }
        // 6: PRFM (unsigned imm, unscaled imm, literal)
        6 => {
            let prfop = [0u32, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21]
                [(r as usize) % 18];
            match (r >> 19) % 3 {
                0 => 0xf980_0000 | (((r >> 10) & 3) << 10) | (rn << 5) | prfop, // PRFM imm
                1 => 0xf880_0000 | (((r >> 12) & 7) << 12) | (rn << 5) | prfop, // PRFUM
                _ => {
                    mem_base_reg = None;
                    0xd800_0000 | (0x4008 << 5) | prfop // PRFM lit -> 0x20020
                }
            }
        }
        // 7: AdvSIMD LD2/LD3/LD4 & ST2/ST3/ST4 multi-structure (including 128-bit & post-index)
        7 => {
            let q = (r >> 30) & 1;
            let l_bit = (r >> 22) & 1;
            let post_idx = (r >> 23) & 1;
            let opcode = [0u32, 2, 4, 6, 7, 8, 10][(r as usize >> 12) % 7]; // LD4/ST4, LD1(4), LD3/ST3, LD1(3), LD1(1), LD2/ST2, LD1(2)
            let mut sz = (r >> 10) & 3;
            if sz == 3 && q == 0 && !matches!(opcode, 2 | 6 | 7 | 10) {
                sz = 2;
            }
            let rm_field = if post_idx == 0 {
                0u32
            } else if ((r >> 16) & 1) == 0 {
                31u32
            } else {
                rm
            };
            // Pin base & SP to 0x20000 so even 64-byte LD4/ST4 Q stays in [0x20000, 0x20040)!
            let insn2 = (q << 30)
                | 0x0c00_0000
                | (post_idx << 23)
                | (l_bit << 22)
                | (rm_field << 16)
                | (opcode << 12)
                | (sz << 10)
                | (rn << 5)
                | rt;
            let mut rec2 = build_record_with_edges(insn2, Some(rn), !0x3fu64, rng);
            rec2[2] = 0x20000; // SP = 0x20000 in case rn == 31
            return rec2;
        }
        // 8: Conditional branches targeting pc + 4 (fallthrough!) AND non-fallthrough
        8 => {
            mem_base_reg = None;
            let imm = if (r & 1) == 0 { 1u32 } else { ((r >> 19) & 7) + 2 };
            match (r >> 16) % 3 {
                0 => 0x5400_0000 | (imm << 5) | (r & 0xf), // B.cond
                1 => {
                    let sf = (r >> 31) & 1;
                    let is_nz = (r >> 24) & 1;
                    (sf << 31) | 0x3400_0000 | (is_nz << 24) | (imm << 5) | (rt & 3)
                }
                _ => {
                    let b5 = (r >> 31) & 1;
                    let is_nz = (r >> 24) & 1;
                    let b40 = (r >> 19) & 0x1f;
                    (b5 << 31) | 0x3600_0000 | (is_nz << 24) | (b40 << 19) | (imm << 5) | (rt & 3)
                }
            }
        }
        // 9: DC ZVA, Xt (base aligned inside [0x20000, 0x20040))
        9 => {
            let rd_use = if rt == 31 { 0 } else { rt };
            let insn2 = 0xd50b_7420 | rd_use;
            let mut rec2 = build_record_with_edges(insn2, Some(rd_use), !0x3fu64, rng);
            // `rec2[8]` overrides `gprs[mem_base_reg]` (`r3_idx = rd_use`)!
            rec2[8] = 0x20000 + (rng.next_u64() & 0x3f);
            return rec2;
        }
        // 10: AdvSIMD LD1R..LD4R
        10 => {
            let q = (r >> 30) & 1;
            let sz = (r >> 10) & 3;
            let r_bit = (r >> 21) & 1;
            let opc_lo = (r >> 13) & 1;
            let post_idx = (r >> 23) & 1;
            let rm_field = if post_idx == 0 {
                0u32
            } else if ((r >> 16) & 1) == 0 {
                31u32
            } else {
                rm
            };
            (q << 30)
                | 0x0d40_0000
                | (post_idx << 23)
                | (r_bit << 21)
                | (rm_field << 16)
                | ((0b110u32 | opc_lo) << 13)
                | (sz << 10)
                | (rn << 5)
                | rt
        }
        // 11: AdvSIMD LD1..LD4 / ST1..ST4 single-structure
        _ => {
            let q = (r >> 30) & 1;
            let l_bit = (r >> 22) & 1;
            let r_bit = (r >> 21) & 1;
            let opc_lo = (r >> 13) & 1;
            let post_idx = (r >> 23) & 1;
            let rm_field = if post_idx == 0 {
                0u32
            } else if ((r >> 16) & 1) == 0 {
                31u32
            } else {
                rm
            };
            let (scale, s_bit, sz) = [
                (0u32, (r >> 12) & 1, (r >> 10) & 3),
                (1, (r >> 12) & 1, ((r >> 11) & 1) << 1),
                (2, (r >> 12) & 1, 0),
                (2, 0, 1),
            ][((r >> 20) as usize) % 4];
            let opc = (scale << 1) | opc_lo;
            (q << 30)
                | 0x0d00_0000
                | (post_idx << 23)
                | (l_bit << 22)
                | (r_bit << 21)
                | (rm_field << 16)
                | (opc << 13)
                | (s_bit << 12)
                | (sz << 10)
                | (rn << 5)
                | rt
        }
    };
    build_record_with_edges(insn, mem_base_reg, !0xfu64, rng)
}

/// Evaluate a batch of 16-word single-instruction records comparing BOTH architectural state and
/// per-step `Arm64.stepEffects` across Lean, Sail Armv9.4-A, and Unicorn.
fn check_traced_insn_batch(
    lean: &mut LeanOracle,
    sail: &mut SailOracle,
    unicorn: &mut UnicornOracle,
    records: &[u64],
    tag: &str,
    report: &mut TraceDiffReport,
) -> Result<()> {
    if records.is_empty() {
        return Ok(());
    }
    let inputs = expand_records_to_test_inputs(records);
    let lean_res = lean.run_batch_traced(&inputs);
    let lean_outs: Vec<Outcome> = lean_res.iter().map(|(o, _)| o.clone()).collect();
    let policy = Policy::default();
    let mut counts = OutcomeCounts::default();
    let active_inputs = prepare_and_classify_test_inputs(&inputs, &lean_outs, &policy, &mut counts)
        .map_err(|e| anyhow!("[{tag}] {e}"))?;

    let sail_res = sail.run_batch_traced(&active_inputs);
    let uc_res = unicorn.run_batch_traced(&active_inputs);

    for idx in 0..inputs.len() {
        let inp = &inputs[idx];
        let (ref l_out, ref l_traces) = lean_res[idx];
        let non_nop_hint = policy.neutralize_non_nop_hints
            && inp.entry_word().is_some_and(is_non_nop_hint_encoding);
        if !matches!(l_out, Outcome::Ok { .. }) || non_nop_hint {
            continue;
        }
        let Outcome::Ok { state: ref ls, .. } = *l_out else {
            unreachable!()
        };
        let word = inp.entry_word().unwrap_or(0);
        let pre_pc = inp.state.pc;
        let post_pc = ls.pc;
        report.total_cases += 1;
        report.total_steps_checked += 1;

        let (ref s_out, ref s_traces) = sail_res[idx];
        let (ref u_out, ref u_traces) = uc_res[idx];

        let mut unicorn_state_ok = true;
        match policy.adjudicate_three_way(l_out, s_out, Some(u_out)) {
            ThreeWayVerdict::Match => {}
            ThreeWayVerdict::UnicornQuirkAdjudicatedBySail { .. } => {
                report.unicorn_state_quirks_adjudicated_by_sail += 1;
                unicorn_state_ok = false;
            }
            ThreeWayVerdict::Mismatch {
                oracle_name,
                mismatches,
            } => {
                let disasm = disassemble_word(word);
                let summary: Vec<String> = mismatches
                    .iter()
                    .take(6)
                    .map(|m| m.format_with_names("Lean", oracle_name))
                    .collect();
                report.state_mismatches.push(format!(
                    "[{tag}] word=0x{word:08x} (`{disasm}`): {}",
                    summary.join("; ")
                ));
                continue;
            }
        }

        let Some(l_tr) = l_traces.first() else {
            report.property_mismatches.push(format!(
                "[{tag}] word=0x{word:08x}: Lean returned 0 StepEffectTrace entries"
            ));
            continue;
        };

        // Compare against authoritative Sail trace.
        report.sail_steps_checked += 1;
        let mut sail_trace_clean = false;
        match s_traces.first() {
            Some(s_tr) => {
                let s_diffs = diff_step_effects(
                    pre_pc,
                    post_pc,
                    word,
                    l_tr,
                    s_tr,
                    TraceOracleKind::Sail,
                );
                if s_diffs.is_empty() {
                    sail_trace_clean = true;
                } else {
                    report.sail_trace_mismatches.push(format_trace_mismatch(
                        tag,
                        1,
                        pre_pc,
                        post_pc,
                        word,
                        Some(&inp.state),
                        l_tr,
                        TraceOracleKind::Sail,
                        s_tr,
                        &s_diffs,
                    ));
                }
            }
            None => {
                report.sail_trace_mismatches.push(format!(
                    "[{tag}] word=0x{word:08x}: Sail returned 0 StepEffectTrace entries"
                ));
            }
        }

        // Compare against Unicorn trace whenever Unicorn agreed on architectural state.
        if unicorn_state_ok {
            report.unicorn_steps_checked += 1;
            match u_traces.first() {
                Some(u_tr) => {
                    let u_diffs = diff_step_effects(
                        pre_pc,
                        post_pc,
                        word,
                        l_tr,
                        u_tr,
                        TraceOracleKind::Unicorn,
                    );
                    if !u_diffs.is_empty() {
                        if sail_trace_clean
                            && let Some(quirk) =
                                classify_unicorn_trace_quirk(word, l_tr, u_tr, &u_diffs)
                        {
                            match quirk {
                                UnicornTraceQuirk::StxrCmpxchgRead => {
                                    report.unicorn_stxr_cmpxchg_reads_adjudicated_by_sail += 1;
                                }
                                UnicornTraceQuirk::FailedCasWriteBack => {
                                    report.unicorn_failed_cas_writes_adjudicated_by_sail += 1;
                                }
                            }
                        } else {
                            report.unicorn_trace_mismatches.push(format_trace_mismatch(
                                tag,
                                1,
                                pre_pc,
                                post_pc,
                                word,
                                Some(&inp.state),
                                l_tr,
                                TraceOracleKind::Unicorn,
                                u_tr,
                                &u_diffs,
                            ));
                        }
                    }
                }
                None => {
                    report.unicorn_trace_mismatches.push(format!(
                        "[{tag}] word=0x{word:08x}: Unicorn returned 0 StepEffectTrace entries"
                    ));
                }
            }
        }
    }

    Ok(())
}

/// Run the targeted effect-trace vectors (conditional branch fallthroughs, DIT/MRS/FMOV/DIV
/// properties, and all tricky load/store/atomic/SIMD suites) plus a randomized multi-thousand-case
/// single-instruction effect-trace fuzz pass.
pub fn run_effect_trace_validation(
    diff_eval_bin: &Path,
    oracle_sel: OracleSelection,
    seed: u64,
    fuzz_cases_per_family: usize,
    extra_tricky_fuzz_cases: usize,
) -> Result<TraceDiffReport> {
    let mut report = TraceDiffReport::default();

    let mut lean = LeanOracle::new(diff_eval_bin).map_err(|e| anyhow!("{e}"))?;
    let mut sail = if oracle_sel.includes_sail() {
        Some(SailOracle::new()?)
    } else {
        None
    };
    let mut unicorn = if oracle_sel.includes_unicorn() {
        Some(UnicornOracle::new_with_tracing().map_err(|e| anyhow!("{e}"))?)
    } else {
        None
    };

    // 1. Explicit conditional branch `pc + 4` fallthrough + jump tests.
    run_cond_branch_fallthrough_checks(
        &mut lean,
        sail.as_mut(),
        unicorn.as_mut(),
        &mut report,
    )?;

    // 2. DIT=1 + MRS XZR, NZCV + bitwise FMOV (general) + UDIV/SDIV semantic property checks.
    run_dit_and_special_effect_checks(&mut lean, sail.as_mut(), &mut report)?;

    // 3. Targeted tricky-instruction multi-step cases run in lockstep with full state + trace diff.
    let targeted_cases = build_targeted_trace_cases()?;
    run_cases_lockstep_with_traces(
        &mut lean,
        sail.as_mut(),
        unicorn.as_mut(),
        &targeted_cases,
        &mut report,
    )?;

    // 4. Multi-thousand-case randomized effect-trace fuzzing (requires both Sail and Unicorn when All).
    if let (Some(s), Some(u)) = (sail.as_mut(), unicorn.as_mut()) {
        let mut rng = SplitMix64::new(seed ^ 0x5452_4143_455f_4449);
        if fuzz_cases_per_family > 0 {
            let mut fam_records =
                Vec::with_capacity(FAMILY_NAMES.len() * fuzz_cases_per_family * 16);
            for fam_idx in 0..FAMILY_NAMES.len() {
                for _ in 0..fuzz_cases_per_family {
                    fam_records.extend_from_slice(&gen_family_insn_record(fam_idx, &mut rng));
                }
            }
            check_traced_insn_batch(
                &mut lean,
                s,
                u,
                &fam_records,
                "trace_fuzz_51_families",
                &mut report,
            )?;
        }
        if extra_tricky_fuzz_cases > 0 {
            let mut tricky_records = Vec::with_capacity(extra_tricky_fuzz_cases * 16);
            for _ in 0..extra_tricky_fuzz_cases {
                tricky_records.extend_from_slice(&gen_tricky_trace_record(&mut rng));
            }
            check_traced_insn_batch(
                &mut lean,
                s,
                u,
                &tricky_records,
                "trace_fuzz_tricky_mem_branch_simd",
                &mut report,
            )?;
        }
    }

    Ok(report)
}

/// Step a slice of multi-instruction [`DiffTestCase`]s in lockstep comparing BOTH architectural
/// state and per-step `Arm64.stepEffects` against Sail and Unicorn.
pub fn run_cases_lockstep_with_traces(
    lean: &mut LeanOracle,
    mut sail: Option<&mut SailOracle>,
    mut unicorn: Option<&mut UnicornOracle>,
    cases: &[DiffTestCase],
    report: &mut TraceDiffReport,
) -> Result<()> {
    let policy = Policy {
        neutralize_unmodeled_to_nop: false,
        neutralize_non_nop_hints: false,
        sail_adjudicates_unicorn_fp_quirks: false,
        compare_fpsr: true,
        compare_fpcr: false,
        compare_tpidr_el0: false,
    };

    for tc in cases {
        report.total_cases += 1;
        let input = tc.to_test_input()?;
        let use_unicorn = unicorn.is_some() && tc.skip_unicorn.is_none();
        let use_sail = sail.is_some() && tc.skip_sail.is_none();
        let has_exclusive_ls = input
            .code
            .iter()
            .any(|(_, words)| words.iter().any(|&w| (w & 0x3f00_0000) == 0x0800_0000));

        lean.load(&input)
            .map_err(|e| anyhow!("LeanOracle::load failed on `{}`: {e}", tc.name))?;
        if use_unicorn && let Some(uc) = unicorn.as_deref_mut() {
            uc.load(&input)
                .map_err(|e| anyhow!("UnicornOracle::load failed on `{}`: {e}", tc.name))?;
        }
        if use_sail && let Some(s) = sail.as_deref_mut() {
            s.load(&input)
                .map_err(|e| anyhow!("SailOracle::load failed on `{}`: {e}", tc.name))?;
        }

        let mut cur_state = input.state.clone();
        let mut cur_pc = input.state.pc;
        let mut had_state_err = false;

        for step_idx in 1..=input.max_steps {
            if cur_pc == input.exit_pc {
                break;
            }
            let insn_word = input.word_at(cur_pc).unwrap_or(0);
            let (l_out, l_traces) = lean.step_traced();
            let u_res = if use_unicorn {
                let uc = unicorn.as_deref_mut().unwrap();
                Some(if has_exclusive_ls {
                    let mut prefix = input.clone();
                    prefix.exit_pc = NO_EXIT_PC;
                    prefix.max_steps = step_idx;
                    uc.run_traced(&prefix)
                } else {
                    uc.step_traced()
                })
            } else {
                None
            };
            let s_res = if use_sail {
                Some(sail.as_deref_mut().unwrap().step_traced())
            } else {
                None
            };

            let Outcome::Ok { state: ref next_st, .. } = l_out else {
                report.state_mismatches.push(format!(
                    "[{}] step {step_idx} (pc=0x{cur_pc:016x}, word=0x{insn_word:08x}): Lean {}",
                    tc.name,
                    l_out.summary()
                ));
                break;
            };
            let next_pc = next_st.pc;
            report.total_steps_checked += 1;

            if let Some((ref uo, _)) = u_res {
                let u_diffs = diff(&l_out, uo, &policy);
                if !u_diffs.is_empty() {
                    had_state_err = true;
                    for d in u_diffs {
                        report.state_mismatches.push(format!(
                            "[{}] step {step_idx} (pc=0x{cur_pc:016x}, word=0x{insn_word:08x}): {}",
                            tc.name,
                            d.format_with_names("Lean", "Unicorn")
                        ));
                    }
                }
            }
            if let Some((ref so, _)) = s_res {
                let s_diffs = diff(&l_out, so, &policy);
                if !s_diffs.is_empty() {
                    had_state_err = true;
                    for d in s_diffs {
                        report.state_mismatches.push(format!(
                            "[{}] step {step_idx} (pc=0x{cur_pc:016x}, word=0x{insn_word:08x}): {}",
                            tc.name,
                            d.format_with_names("Lean", "Sail")
                        ));
                    }
                }
            }
            if had_state_err {
                break;
            }

            let Some(l_tr) = l_traces.first() else {
                report.property_mismatches.push(format!(
                    "[{}] step {step_idx}: Lean returned 0 StepEffectTrace entries",
                    tc.name
                ));
                cur_pc = next_pc;
                cur_state = next_st.clone();
                continue;
            };

            let mut sail_trace_clean = false;
            if let Some((_, Some(ref s_tr))) = s_res {
                report.sail_steps_checked += 1;
                let s_diffs = diff_step_effects(
                    cur_pc,
                    next_pc,
                    insn_word,
                    l_tr,
                    s_tr,
                    TraceOracleKind::Sail,
                );
                if s_diffs.is_empty() {
                    sail_trace_clean = true;
                } else {
                    report.sail_trace_mismatches.push(format_trace_mismatch(
                        &tc.name,
                        step_idx,
                        cur_pc,
                        next_pc,
                        insn_word,
                        Some(&cur_state),
                        l_tr,
                        TraceOracleKind::Sail,
                        s_tr,
                        &s_diffs,
                    ));
                }
            }
            if let Some((_, ref u_traces)) = u_res {
                report.unicorn_steps_checked += 1;
                if let Some(u_tr) = u_traces.last() {
                    let u_diffs = diff_step_effects(
                        cur_pc,
                        next_pc,
                        insn_word,
                        l_tr,
                        u_tr,
                        TraceOracleKind::Unicorn,
                    );
                    if !u_diffs.is_empty() {
                        if sail_trace_clean
                            && let Some(quirk) =
                                classify_unicorn_trace_quirk(insn_word, l_tr, u_tr, &u_diffs)
                        {
                            match quirk {
                                UnicornTraceQuirk::StxrCmpxchgRead => {
                                    report.unicorn_stxr_cmpxchg_reads_adjudicated_by_sail += 1;
                                }
                                UnicornTraceQuirk::FailedCasWriteBack => {
                                    report.unicorn_failed_cas_writes_adjudicated_by_sail += 1;
                                }
                            }
                        } else {
                            report.unicorn_trace_mismatches.push(format_trace_mismatch(
                                &tc.name,
                                step_idx,
                                cur_pc,
                                next_pc,
                                insn_word,
                                Some(&cur_state),
                                l_tr,
                                TraceOracleKind::Unicorn,
                                u_tr,
                                &u_diffs,
                            ));
                        }
                    }
                }
            }

            cur_pc = next_pc;
            cur_state = next_st.clone();
        }
    }

    Ok(())
}

/// Print a concise summary of a [`TraceDiffReport`] (and up to `max_print` mismatches per bucket).
pub fn print_trace_diff_report(report: &TraceDiffReport, max_print: usize) {
    println!(
        "\nEffect-Trace Differential Summary (Lean `Arm64.stepEffects` vs Sail Armv9.4-A & Unicorn):"
    );
    println!("  Total cases checked     : {}", report.total_cases);
    println!("  Total steps checked     : {}", report.total_steps_checked);
    println!("  Sail steps checked      : {}", report.sail_steps_checked);
    println!("  Unicorn steps checked   : {}", report.unicorn_steps_checked);
    println!(
        "  Unicorn state quirks    : {}",
        report.unicorn_state_quirks_adjudicated_by_sail
    );
    println!(
        "  Unicorn TCG trace quirks: stxr_cmpxchg_reads={}, failed_cas_writebacks={} (adjudicated by Sail)",
        report.unicorn_stxr_cmpxchg_reads_adjudicated_by_sail,
        report.unicorn_failed_cas_writes_adjudicated_by_sail
    );
    println!("  State mismatches        : {}", report.state_mismatches.len());
    println!(
        "  Sail trace mismatches   : {}",
        report.sail_trace_mismatches.len()
    );
    println!(
        "  Unicorn trace mismatches: {}",
        report.unicorn_trace_mismatches.len()
    );
    println!(
        "  Property mismatches     : {}",
        report.property_mismatches.len()
    );

    for (heading, list) in [
        ("State mismatches", &report.state_mismatches),
        ("Sail trace mismatches", &report.sail_trace_mismatches),
        ("Unicorn trace mismatches", &report.unicorn_trace_mismatches),
        ("Property mismatches", &report.property_mismatches),
    ] {
        if !list.is_empty() {
            println!("\n--- {heading} (showing up to {max_print} of {}) ---", list.len());
            for item in list.iter().take(max_print) {
                println!("  {item}");
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_targeted_effect_traces_vs_sail_and_unicorn() {
        let root = crate::default_repo_root();
        let diff_eval_bin =
            crate::ensure_diff_eval_bin(&root, None).expect("ensure_diff_eval_bin succeeds");
        let report = run_effect_trace_validation(
            &diff_eval_bin,
            OracleSelection::All,
            0x2026_1211,
            0,
            0,
        )
        .expect("run_effect_trace_validation succeeds");
        print_trace_diff_report(&report, 30);
        assert!(
            report.is_clean(),
            "effect-trace differential mismatches detected: state={}, sail={}, unicorn={}, prop={}",
            report.state_mismatches.len(),
            report.sail_trace_mismatches.len(),
            report.unicorn_trace_mismatches.len(),
            report.property_mismatches.len()
        );
    }
}
