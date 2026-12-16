// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Common AArch64 ISA oracle trait, typed architectural state, and differential comparison policy
//! (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (shared interface and comparison engine for differential ISA
//!   testing across Lean 4 `Arm64.Step`, official ARM Sail Armv9.4-A, and Unicorn Engine).
//! - **Purpose:** Provides a single zero-dependency Rust crate defining:
//!   - [`CpuState`]: User-space (`EL0`) AArch64 architectural state (`X0..X30`, `V0..V31`, `SP`,
//!     `PC`, `NZCV`, `FPCR`, `FPSR`, `TPIDR_EL0`).
//!   - [`TestInput`]: Complete test input (`state`, `code`, `mem`, `mapped`, `watch`, `exit_pc`,
//!     `max_steps`).
//!   - [`Outcome`] and [`FaultKind`]: Structured execution outcomes (`Ok`, `Unmodeled`, `Fault`,
//!     `StepLimit`, `OracleError`).
//!   - [`Arm64Oracle`]: Trait implemented by `SailOracle`, `UnicornOracle`, and `LeanOracle`.
//!   - [`Policy`], [`FieldMismatch`], [`ThreeWayVerdict`], and [`diff`]: Single typed comparison
//!     and adjudication implementation.
//!
//! # Key Types & Functions
//! - [`CpuState`]: Complete user-space AArch64 register and control/status state.
//! - [`TestInput`]: Input state, code words, initial memory, mapped ranges, and watched ranges.
//! - [`Outcome`], [`FaultKind`]: Post-execution state or fault/unmodeled classification.
//! - [`Arm64Oracle`]: Common trait (`name`, `load`, `step`, `run`, `run_batch`).
//! - [`Policy`], [`diff`]: Typed state comparison and oracle quirk adjudication.
//!
//! # When to Read This File
//! - Read this file when auditing or modifying what state fields are compared across Lean, Sail,
//!   and Unicorn, or how `Arm64Oracle` steps and compares test inputs.

use std::fmt;
use std::ops::Range;

/// AArch64 architectural `NOP` instruction encoding (`0xd503_201f`).
pub const AARCH64_NOP_WORD: u32 = 0xd503_201f;

/// Sentinel `exit_pc` indicating that execution should run for `max_steps` instructions without
/// stopping early on a target program counter.
pub const NO_EXIT_PC: u64 = u64::MAX;

/// Mask of modeled `FPSR` cumulative status bits in `Arm64.State`:
/// `IOC` (bit 0), `DZC` (bit 1), `OFC` (bit 2), `UFC` (bit 3), `IXC` (bit 4), `IDC` (bit 7),
/// and `QC` (bit 27). All other bits (`RES0` and AArch32 `NZCV[31:28]`) are `0`.
pub const FPSR_MASK: u64 = 0x0800_009f;

/// Returns `true` if `insn` is in the AArch64 `HINT` encoding space (`0xd503_201f` mask `0xffff_f01f`)
/// with `CRm:op2` outside the side-effect-free hint subset `{0, 1, 4, 5, 16, 20, 22}`.
#[inline]
pub fn is_non_nop_hint_encoding(insn: u32) -> bool {
    (insn & 0xffff_f01f) == AARCH64_NOP_WORD
        && !matches!((insn >> 5) & 0x7f, 0 | 1 | 4 | 5 | 16 | 20 | 22)
}

/// Returns `true` if `insn` is an `SVC #imm16` supervisor call instruction (`0xd400_0001` mask `0xffe0_001f`).
#[inline]
pub fn is_svc_encoding(insn: u32) -> bool {
    (insn & 0xffe0_001f) == 0xd400_0001
}

/// Returns `true` if `insn` is a conditional branch (`B.<cond>`, `CBZ`/`CBNZ`, or `TBZ`/`TBNZ`).
#[inline]
pub fn is_cond_branch_encoding(insn: u32) -> bool {
    (insn & 0xff00_0010) == 0x5400_0000
        || (insn & 0x7e00_0000) == 0x3400_0000
        || (insn & 0x7e00_0000) == 0x3600_0000
}

/// If `insn` is a conditional branch (`B.<cond>`, `CBZ`/`CBNZ`, or `TBZ`/`TBNZ`) at `pc`,
/// return its taken target address.
#[inline]
pub fn cond_branch_target(pc: u64, insn: u32) -> Option<u64> {
    if (insn & 0xff00_0010) == 0x5400_0000 || (insn & 0x7e00_0000) == 0x3400_0000 {
        let imm19 = ((insn >> 5) & 0x7_ffff) as i32;
        let simm = ((imm19 << 13) >> 13) as i64;
        Some(pc.wrapping_add((simm << 2) as u64))
    } else if (insn & 0x7e00_0000) == 0x3600_0000 {
        let imm14 = ((insn >> 5) & 0x3fff) as i32;
        let simm = ((imm14 << 18) >> 18) as i64;
        Some(pc.wrapping_add((simm << 2) as u64))
    } else {
        None
    }
}

/// Returns `true` if `insn` is `DC ZVA, Xt` (`SYS #3, C7, C4, #1, Xt`, `0xd50b_7420` mask `0xffff_ffe0`).
#[inline]
pub fn is_dc_zva_encoding(insn: u32) -> bool {
    (insn & 0xffff_ffe0) == 0xd50b_7420
}

/// Returns `true` if `insn` is `STXR*`/`STLXR*` or `STXP`/`STLXP`.
#[inline]
pub fn is_stxr_stxp_encoding(insn: u32) -> bool {
    (insn & 0x3fe0_7c00) == 0x0800_7c00 || (insn & 0xbfe0_0000) == 0x8820_0000
}

/// Returns `true` if `insn` is `CAS*` or `CASP*`.
#[inline]
pub fn is_cas_casp_encoding(insn: u32) -> bool {
    (insn & 0x3fa0_7c00) == 0x08a0_7c00 || (insn & 0xbfa0_7c00) == 0x0820_7c00
}

/// Complete user-space AArch64 architectural state (`EL0`, `SP_EL0`, little-endian).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CpuState {
    /// General-purpose registers `X0`..`X30`.
    pub gprs: [u64; 31],
    /// 128-bit SIMD/FP vector registers `V0`..`V31` (`Q0`..`Q31`).
    pub vregs: [u128; 32],
    /// User stack pointer (`SP_EL0`).
    pub sp: u64,
    /// Program counter (`PC`).
    pub pc: u64,
    /// Condition flags `NZCV` in the low 4 bits (`bit 3 = N, bit 2 = Z, bit 1 = C, bit 0 = V`).
    pub nzcv: u8,
    /// Floating-point control register (`FPCR`).
    pub fpcr: u64,
    /// Floating-point status register (`FPSR`).
    pub fpsr: u64,
    /// User-space thread ID register (`TPIDR_EL0`).
    pub tpidr_el0: u64,
}

impl Default for CpuState {
    fn default() -> Self {
        Self {
            gprs: [0; 31],
            vregs: [0; 32],
            sp: 0,
            pc: 0,
            nzcv: 0,
            fpcr: 0,
            fpsr: 0,
            tpidr_el0: 0,
        }
    }
}

impl CpuState {
    /// Create a zeroed `CpuState` with the given initial `pc` and `sp`.
    pub fn new(pc: u64, sp: u64) -> Self {
        Self {
            pc,
            sp,
            ..Self::default()
        }
    }

    /// Read general-purpose register `X<idx>` (`0 <= idx < 31`).
    pub fn x(&self, idx: usize) -> u64 {
        self.gprs[idx]
    }

    /// Set general-purpose register `X<idx>` (`0 <= idx < 31`).
    pub fn set_x(&mut self, idx: usize, val: u64) {
        self.gprs[idx] = val;
    }

    /// Read 128-bit SIMD/FP register `V<idx>` (`0 <= idx < 32`).
    pub fn v(&self, idx: usize) -> u128 {
        self.vregs[idx]
    }

    /// Set 128-bit SIMD/FP register `V<idx>` (`0 <= idx < 32`).
    pub fn set_v(&mut self, idx: usize, val: u128) {
        self.vregs[idx] = val;
    }

    /// Return the `N` (Negative) condition flag (`bit 3` of `nzcv`).
    pub fn flag_n(&self) -> bool {
        (self.nzcv >> 3) & 1 != 0
    }

    /// Return the `Z` (Zero) condition flag (`bit 2` of `nzcv`).
    pub fn flag_z(&self) -> bool {
        (self.nzcv >> 2) & 1 != 0
    }

    /// Return the `C` (Carry) condition flag (`bit 1` of `nzcv`).
    pub fn flag_c(&self) -> bool {
        (self.nzcv >> 1) & 1 != 0
    }

    /// Return the `V` (Overflow) condition flag (`bit 0` of `nzcv`).
    pub fn flag_v(&self) -> bool {
        self.nzcv & 1 != 0
    }
}

/// Canonical input for a single-instruction or multi-instruction differential test run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestInput {
    /// Initial architectural state.
    pub state: CpuState,
    /// Little-endian 32-bit instruction word blocks `(base_pc, words)`.
    pub code: Vec<(u64, Vec<u32>)>,
    /// Initial data memory writes `(addr, bytes)`.
    pub mem: Vec<(u64, Vec<u8>)>,
    /// Mapped virtual address ranges `[start, end)`.
    pub mapped: Vec<Range<u64>>,
    /// Memory ranges `[start, end)` to read back into [`Outcome::Ok::mem`] after execution.
    pub watch: Vec<Range<u64>>,
    /// Stop address (`PC == exit_pc`), or [`NO_EXIT_PC`] (`u64::MAX`) for fixed-step runs.
    pub exit_pc: u64,
    /// Maximum number of instructions to step.
    pub max_steps: usize,
}

impl TestInput {
    /// Construct a single-instruction test input at `state.pc` with no extra data memory.
    pub fn single_insn(state: CpuState, word: u32) -> Self {
        let pc = state.pc;
        Self {
            state,
            code: vec![(pc, vec![word])],
            mem: Vec::new(),
            mapped: vec![pc..pc.wrapping_add(4)],
            watch: Vec::new(),
            exit_pc: NO_EXIT_PC,
            max_steps: 1,
        }
    }

    /// Look up the 32-bit instruction word at `addr` in `self.code`.
    pub fn word_at(&self, addr: u64) -> Option<u32> {
        for (base, words) in &self.code {
            if addr >= *base {
                let off = addr - *base;
                if off % 4 == 0 {
                    let idx = (off / 4) as usize;
                    if idx < words.len() {
                        return Some(words[idx]);
                    }
                }
            }
        }
        None
    }

    /// Return the initial instruction word at `self.state.pc`, if present in `self.code`.
    pub fn entry_word(&self) -> Option<u32> {
        self.word_at(self.state.pc)
    }

    /// Return a copy of `self` where the instruction word at `self.state.pc` is replaced with `NOP`.
    pub fn neutralized_to_nop(&self) -> Self {
        let mut out = self.clone();
        let pc = out.state.pc;
        for (base, words) in &mut out.code {
            if pc >= *base {
                let off = pc - *base;
                if off % 4 == 0 {
                    let idx = (off / 4) as usize;
                    if idx < words.len() {
                        words[idx] = AARCH64_NOP_WORD;
                    }
                }
            }
        }
        out
    }
}

/// Coarse architectural fault classification across Lean, Sail, and Unicorn.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FaultKind {
    /// Unmapped or permission-faulting memory fetch/load/store.
    Unmapped,
    /// Misaligned `PC`, `SP`, or atomic/exclusive memory address.
    Misaligned,
    /// Undefined instruction trap (`UDF`, `BRK`, reserved encoding trap).
    Undefined,
    /// Supervisor call (`SVC #imm`).
    Svc,
    /// Other synchronous trap or model assertion failure.
    Other,
}

/// Result of stepping or running a [`TestInput`] on an [`Arm64Oracle`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// Execution completed normally (`steps` instructions executed).
    Ok {
        /// Post-execution architectural state.
        state: CpuState,
        /// Watched memory slices `(start_addr, bytes)` corresponding to `TestInput::watch`.
        mem: Vec<(u64, Vec<u8>)>,
        /// Number of instructions executed.
        steps: usize,
    },
    /// Instruction word at `pc` is not modeled by the decoder (`Arm64.decode w = none`).
    Unmodeled { pc: u64, word: u32 },
    /// Execution raised an architectural fault or trap out of `EL0` at `pc`.
    Fault { pc: u64, kind: FaultKind },
    /// Execution reached `max_steps` without reaching `exit_pc`.
    StepLimit { pc: u64 },
    /// Internal emulator or IPC failure.
    OracleError(String),
}

impl Outcome {
    /// Short human-readable summary of the outcome variant.
    pub fn summary(&self) -> String {
        match self {
            Self::Ok { state, steps, .. } => {
                format!("Ok(pc=0x{:016x}, steps={steps})", state.pc)
            }
            Self::Unmodeled { pc, word } => {
                format!("Unmodeled(pc=0x{pc:016x}, word=0x{word:08x})")
            }
            Self::Fault { pc, kind } => {
                format!("Fault(pc=0x{pc:016x}, kind={kind:?})")
            }
            Self::StepLimit { pc } => {
                format!("StepLimit(pc=0x{pc:016x})")
            }
            Self::OracleError(msg) => format!("OracleError({msg})"),
        }
    }
}

/// Common interface implemented by all AArch64 ISA evaluators (Sail, Unicorn, and Lean).
pub trait Arm64Oracle {
    /// Human-readable oracle identifier (e.g. `"Lean"`, `"Sail"`, `"Unicorn"`).
    fn name(&self) -> &'static str;

    /// Reset the oracle and load `input` (registers, mapped pages, memory bytes, and code words).
    fn load(&mut self, input: &TestInput) -> Result<(), String>;

    /// Execute one instruction from the currently loaded state and return the post-step [`Outcome`].
    fn step(&mut self) -> Outcome;

    /// Load `input` and execute up to `input.max_steps` instructions until `PC == input.exit_pc`.
    fn run(&mut self, input: &TestInput) -> Outcome {
        if let Err(err) = self.load(input) {
            return Outcome::OracleError(err);
        }
        let mut total_steps = 0usize;
        loop {
            if total_steps >= input.max_steps {
                return Outcome::StepLimit {
                    pc: input.state.pc,
                };
            }
            match self.step() {
                Outcome::Ok {
                    state,
                    mem,
                    steps,
                } => {
                    total_steps += steps.max(1);
                    if state.pc == input.exit_pc
                        || (input.exit_pc == NO_EXIT_PC && total_steps >= input.max_steps)
                    {
                        return Outcome::Ok {
                            state,
                            mem,
                            steps: total_steps,
                        };
                    }
                    if total_steps >= input.max_steps {
                        return Outcome::StepLimit { pc: state.pc };
                    }
                }
                other => return other,
            }
        }
    }

    /// Execute a batch of independent [`TestInput`] records and return one [`Outcome`] per record.
    fn run_batch(&mut self, inputs: &[TestInput]) -> Vec<Outcome> {
        inputs.iter().map(|inp| self.run(inp)).collect()
    }
}

/// Policy governing differential comparison, hint neutralization, and oracle quirk adjudication.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Policy {
    /// Rewrite unmodeled (`Outcome::Unmodeled`) and faulting single-instruction probe inputs to `NOP`
    /// when preparing reference-oracle batches.
    pub neutralize_unmodeled_to_nop: bool,
    /// Rewrite non-NOP `HINT` encodings (`CRm:op2` outside `{0, 1, 4, 5, 16, 20, 22}`) to `NOP`.
    pub neutralize_non_nop_hints: bool,
    /// When Lean and authoritative Sail Armv9.4-A agree (`Outcome::Ok`) and Unicorn diverges,
    /// adjudicate the divergence as a known QEMU 5.0 TCG FP/SIMD quirk.
    pub sail_adjudicates_unicorn_fp_quirks: bool,
    /// Whether `CpuState::fpsr` (masked to [`FPSR_MASK`]) is compared (`true` by default).
    pub compare_fpsr: bool,
    /// Whether `CpuState::fpcr` is compared (`false` by default; `Arm64.State` pins `FPCR = 0`).
    pub compare_fpcr: bool,
    /// Whether `CpuState::tpidr_el0` is compared (`false` by default unless testing `TPIDR_EL0`).
    pub compare_tpidr_el0: bool,
}

impl Default for Policy {
    fn default() -> Self {
        Self {
            neutralize_unmodeled_to_nop: true,
            neutralize_non_nop_hints: true,
            sail_adjudicates_unicorn_fp_quirks: true,
            compare_fpsr: true,
            compare_fpcr: false,
            compare_tpidr_el0: false,
        }
    }
}

/// A single field or outcome mismatch between two [`Outcome`] values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldMismatch {
    /// Architectural field or outcome name (`"outcome"`, `"X0"`, `"V3"`, `"SP"`, `"PC"`, `"NZCV"`, `"Mem[0x...]"`).
    pub field: String,
    /// Value produced by the left-hand oracle.
    pub lhs: String,
    /// Value produced by the right-hand oracle.
    pub rhs: String,
}

impl FieldMismatch {
    /// Format this mismatch with explicit oracle names `lhs_name` and `rhs_name`.
    pub fn format_with_names(&self, lhs_name: &str, rhs_name: &str) -> String {
        format!(
            "{}: {lhs_name}={} vs {rhs_name}={}",
            self.field, self.lhs, self.rhs
        )
    }
}

impl fmt::Display for FieldMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} vs {}", self.field, self.lhs, self.rhs)
    }
}

fn format_mem_bytes_le(bytes: &[u8]) -> String {
    if bytes.len() <= 8 {
        let mut buf = [0u8; 8];
        buf[..bytes.len()].copy_from_slice(bytes);
        format!("0x{:016x}", u64::from_le_bytes(buf))
    } else {
        let mut s = String::with_capacity(2 + bytes.len() * 2);
        s.push_str("0x");
        for &b in bytes.iter().rev() {
            use std::fmt::Write as _;
            let _ = write!(s, "{b:02x}");
        }
        s
    }
}

/// Compare two [`Outcome`] values under `policy` and return all field mismatches (empty on match).
pub fn diff(a: &Outcome, b: &Outcome, policy: &Policy) -> Vec<FieldMismatch> {
    match (a, b) {
        (
            Outcome::Ok {
                state: sa,
                mem: ma,
                ..
            },
            Outcome::Ok {
                state: sb,
                mem: mb,
                ..
            },
        ) => {
            let mut errs = Vec::new();
            for r in 0..31 {
                if sa.gprs[r] != sb.gprs[r] {
                    errs.push(FieldMismatch {
                        field: format!("X{r}"),
                        lhs: format!("0x{:016x}", sa.gprs[r]),
                        rhs: format!("0x{:016x}", sb.gprs[r]),
                    });
                }
            }
            for r in 0..32 {
                if sa.vregs[r] != sb.vregs[r] {
                    errs.push(FieldMismatch {
                        field: format!("V{r}"),
                        lhs: format!("0x{:032x}", sa.vregs[r]),
                        rhs: format!("0x{:032x}", sb.vregs[r]),
                    });
                }
            }
            if sa.sp != sb.sp {
                errs.push(FieldMismatch {
                    field: "SP".to_string(),
                    lhs: format!("0x{:016x}", sa.sp),
                    rhs: format!("0x{:016x}", sb.sp),
                });
            }
            if sa.pc != sb.pc {
                errs.push(FieldMismatch {
                    field: "PC".to_string(),
                    lhs: format!("0x{:016x}", sa.pc),
                    rhs: format!("0x{:016x}", sb.pc),
                });
            }
            let nzcv_a = sa.nzcv & 0xF;
            let nzcv_b = sb.nzcv & 0xF;
            if nzcv_a != nzcv_b {
                errs.push(FieldMismatch {
                    field: "NZCV".to_string(),
                    lhs: format!("{nzcv_a}"),
                    rhs: format!("{nzcv_b}"),
                });
            }
            if policy.compare_fpcr && sa.fpcr != sb.fpcr {
                errs.push(FieldMismatch {
                    field: "FPCR".to_string(),
                    lhs: format!("0x{:016x}", sa.fpcr),
                    rhs: format!("0x{:016x}", sb.fpcr),
                });
            }
            if policy.compare_fpsr && (sa.fpsr & FPSR_MASK) != (sb.fpsr & FPSR_MASK) {
                errs.push(FieldMismatch {
                    field: "FPSR".to_string(),
                    lhs: format!("0x{:08x}", sa.fpsr & FPSR_MASK),
                    rhs: format!("0x{:08x}", sb.fpsr & FPSR_MASK),
                });
            }
            if policy.compare_tpidr_el0 && sa.tpidr_el0 != sb.tpidr_el0 {
                errs.push(FieldMismatch {
                    field: "TPIDR_EL0".to_string(),
                    lhs: format!("0x{:016x}", sa.tpidr_el0),
                    rhs: format!("0x{:016x}", sb.tpidr_el0),
                });
            }
            if ma.len() != mb.len() {
                errs.push(FieldMismatch {
                    field: "mem_watch.len".to_string(),
                    lhs: format!("{}", ma.len()),
                    rhs: format!("{}", mb.len()),
                });
            }
            for ((addr_a, bytes_a), (addr_b, bytes_b)) in ma.iter().zip(mb.iter()) {
                if addr_a != addr_b || bytes_a != bytes_b {
                    if bytes_a.len() == 64 && bytes_b.len() == 64 && addr_a == addr_b {
                        for w_idx in 0..8 {
                            let wa = &bytes_a[w_idx * 8..(w_idx + 1) * 8];
                            let wb = &bytes_b[w_idx * 8..(w_idx + 1) * 8];
                            if wa != wb {
                                errs.push(FieldMismatch {
                                    field: format!("Mem[0x{:016x}]", addr_a + (w_idx as u64) * 8),
                                    lhs: format_mem_bytes_le(wa),
                                    rhs: format_mem_bytes_le(wb),
                                });
                            }
                        }
                    } else {
                        errs.push(FieldMismatch {
                            field: format!("Mem[0x{addr_a:016x}]"),
                            lhs: format_mem_bytes_le(bytes_a),
                            rhs: format_mem_bytes_le(bytes_b),
                        });
                    }
                }
            }
            errs
        }
        (Outcome::Unmodeled { .. }, Outcome::Unmodeled { .. }) => Vec::new(),
        (Outcome::Fault { kind: ka, .. }, Outcome::Fault { kind: kb, .. }) => {
            if ka == kb {
                Vec::new()
            } else {
                vec![FieldMismatch {
                    field: "fault_kind".to_string(),
                    lhs: format!("{ka:?}"),
                    rhs: format!("{kb:?}"),
                }]
            }
        }
        (Outcome::StepLimit { pc: pa }, Outcome::StepLimit { pc: pb }) => {
            if pa == pb {
                Vec::new()
            } else {
                vec![FieldMismatch {
                    field: "step_limit.pc".to_string(),
                    lhs: format!("0x{pa:016x}"),
                    rhs: format!("0x{pb:016x}"),
                }]
            }
        }
        _ => vec![FieldMismatch {
            field: "outcome".to_string(),
            lhs: a.summary(),
            rhs: b.summary(),
        }],
    }
}

/// Verdict of a 3-way comparison between Lean, authoritative Sail Armv9.4-A, and optional Unicorn.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ThreeWayVerdict {
    /// Lean agreed with Sail (and Unicorn, if present).
    Match,
    /// Lean and Sail agreed bit-for-bit, while Unicorn diverged due to a known QEMU 5.0 TCG quirk.
    UnicornQuirkAdjudicatedBySail {
        unicorn_mismatches: Vec<FieldMismatch>,
    },
    /// Lean diverged from an active oracle.
    Mismatch {
        oracle_name: &'static str,
        mismatches: Vec<FieldMismatch>,
    },
}

impl Policy {
    /// Compare `lean` against authoritative `sail` and optional `unicorn` according to `self`.
    pub fn adjudicate_three_way(
        &self,
        lean: &Outcome,
        sail: &Outcome,
        unicorn: Option<&Outcome>,
    ) -> ThreeWayVerdict {
        let sail_mismatches = diff(lean, sail, self);
        if !sail_mismatches.is_empty() {
            return ThreeWayVerdict::Mismatch {
                oracle_name: "Sail",
                mismatches: sail_mismatches,
            };
        }
        if let Some(uc) = unicorn {
            let uc_mismatches = diff(lean, uc, self);
            if !uc_mismatches.is_empty() {
                if self.sail_adjudicates_unicorn_fp_quirks
                    && matches!(lean, Outcome::Ok { .. })
                    && matches!(sail, Outcome::Ok { .. })
                {
                    return ThreeWayVerdict::UnicornQuirkAdjudicatedBySail {
                        unicorn_mismatches: uc_mismatches,
                    };
                }
                return ThreeWayVerdict::Mismatch {
                    oracle_name: "Unicorn",
                    mismatches: uc_mismatches,
                };
            }
        }
        ThreeWayVerdict::Match
    }
}

/// A contiguous data memory access `(addr, bytes)` recorded during one instruction step.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MemAccess {
    pub addr: u64,
    pub bytes: u64,
}

/// Variable-latency integer division observation (`Effect.divOp` for `UDIV`/`SDIV`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DivOpEffect {
    /// Register width in bits (`32` for `W32`, `64` for `W64`).
    pub width_bits: u8,
    /// `true` for `SDIV`, `false` for `UDIV`.
    pub signed: bool,
    /// Width-masked dividend (`Rn`).
    pub rn: u64,
    /// Width-masked divisor (`Rm`).
    pub rm: u64,
}

/// Per-instruction effect trace emitted by Lean's `Arm64.stepEffects` or observed via hooks in
/// Unicorn (`code_hook` + `mem_hook`) or Sail Armv9.4-A (`emulator_{read,write}_mem*`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct StepEffectTrace {
    /// Executed instruction PC (`Effect.pc` in Lean, `code_hook` in Unicorn, `z_PC` in Sail).
    pub pc: u64,
    /// Whether an `Effect.pc` event was observed (`true` for valid single-step traces).
    pub has_pc: bool,
    /// Conditional branch outcome (`Effect.branch taken` in Lean; `z__BranchTaken` in Sail;
    /// `None` in Unicorn).
    pub branch_taken: Option<bool>,
    /// Data memory reads `(addr, bytes)` (`Effect.memRead` in Lean; data read hooks in Unicorn/Sail).
    pub mem_reads: Vec<MemAccess>,
    /// Data memory writes `(addr, bytes)` (`Effect.memWrite` in Lean; data write hooks in Unicorn/Sail).
    pub mem_writes: Vec<MemAccess>,
    /// Prefetch hint addresses observed by Sail (`zHint_Prefetch`).
    pub prefetches: Vec<u64>,
    /// Whether Lean emitted `Effect.varTime`.
    pub has_var_time: bool,
    /// `Effect.divOp` events emitted by Lean.
    pub div_ops: Vec<DivOpEffect>,
    /// Whether Lean emitted any `Effect.nonDit` event.
    pub has_non_dit: bool,
    /// Concatenated 64-bit values from Lean's `Effect.nonDit` events.
    pub non_dit_vals: Vec<u64>,
}

/// External emulator kind for per-step effect-trace comparison.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TraceOracleKind {
    /// Unicorn (`code_hook` + `mem_hook(MEM_READ | MEM_WRITE)`).
    Unicorn,
    /// Sail Armv9.4-A (`emulator_{read,write}_mem{,_exclusive}` + `z__BranchTaken` + `zHint_Prefetch`).
    Sail,
}

impl TraceOracleKind {
    /// Human-readable oracle name.
    pub fn name(self) -> &'static str {
        match self {
            Self::Unicorn => "Unicorn",
            Self::Sail => "Sail",
        }
    }
}

/// Convert a list of [`MemAccess`] records into canonical sorted, disjoint, non-adjacent inclusive
/// byte ranges `[lo, hi]`. Zero-length accesses (`bytes == 0`) contribute no bytes.
pub fn mem_accesses_to_intervals(accesses: &[MemAccess]) -> Vec<(u64, u64)> {
    let mut raw: Vec<(u64, u64)> = Vec::with_capacity(accesses.len());
    for a in accesses {
        if a.bytes == 0 {
            continue;
        }
        let span = a.bytes - 1;
        if let Some(hi) = a.addr.checked_add(span) {
            raw.push((a.addr, hi));
        } else {
            raw.push((a.addr, u64::MAX));
            raw.push((0, a.addr.wrapping_add(span)));
        }
    }
    raw.sort_unstable_by_key(|&(lo, hi)| (lo, hi));
    let mut merged: Vec<(u64, u64)> = Vec::with_capacity(raw.len());
    for (lo, hi) in raw {
        if let Some(last) = merged.last_mut()
            && (last.1 == u64::MAX || lo <= last.1 + 1)
        {
            if hi > last.1 {
                last.1 = hi;
            }
            continue;
        }
        merged.push((lo, hi));
    }
    merged
}

/// Compute the set difference `a \ b` of two canonical sorted disjoint inclusive interval lists.
pub fn subtract_intervals(a: &[(u64, u64)], b: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    let mut j = 0usize;
    for &(mut alo, ahi) in a {
        while j < b.len() && b[j].1 < alo {
            j += 1;
        }
        let mut covered = false;
        let mut k = j;
        while k < b.len() && b[k].0 <= ahi {
            let (blo, bhi) = b[k];
            if blo > alo {
                out.push((alo, blo - 1));
            }
            if bhi >= ahi {
                covered = true;
                break;
            }
            alo = bhi + 1;
            k += 1;
        }
        if !covered {
            out.push((alo, ahi));
        }
    }
    out
}

/// Format a list of inclusive byte intervals `[lo, hi]` for concise mismatch diagnostics.
pub fn format_intervals(intervals: &[(u64, u64)]) -> String {
    if intervals.is_empty() {
        return "[]".to_string();
    }
    let parts: Vec<String> = intervals
        .iter()
        .map(|&(lo, hi)| {
            if lo == hi {
                format!("[0x{lo:016x}; 1B]")
            } else {
                let len = (hi as u128) - (lo as u128) + 1;
                format!("[0x{lo:016x}..=0x{hi:016x}; {len}B]")
            }
        })
        .collect();
    parts.join(", ")
}

/// Compare one executed instruction's Lean [`StepEffectTrace`] against an external oracle's
/// [`StepEffectTrace`] (`Unicorn` or `Sail`) given `(pre_pc, post_pc, insn_word)`.
///
/// Reports:
/// - PC mismatches (`effect.pc`)
/// - Data memory read/write byte-interval coverage mismatches in BOTH directions:
///   - `missed_by_lean`: bytes touched by the oracle that Lean's `.memRead`/`.memWrite` omitted
///   - `extra_in_lean`: bytes emitted by Lean that the oracle did not touch
/// - Conditional branch mismatches (`effect.branch`): checks `Effect.branch taken` against
///   `(post_pc != pre_pc + 4)` whenever target `!= pre_pc + 4`, and against Sail's
///   `z__BranchTaken` for all conditional branches including `target == pre_pc + 4`
/// - Sail prefetch hint address mismatches (`effect.prefetch`)
pub fn diff_step_effects(
    pre_pc: u64,
    post_pc: u64,
    insn_word: u32,
    lean: &StepEffectTrace,
    oracle: &StepEffectTrace,
    oracle_kind: TraceOracleKind,
) -> Vec<FieldMismatch> {
    let mut errs = Vec::new();

    if !lean.has_pc || lean.pc != pre_pc {
        errs.push(FieldMismatch {
            field: "effect.pc".to_string(),
            lhs: if lean.has_pc {
                format!("0x{:016x}", lean.pc)
            } else {
                "<missing>".to_string()
            },
            rhs: format!("pre_pc=0x{pre_pc:016x}"),
        });
    }
    if !oracle.has_pc || oracle.pc != pre_pc {
        errs.push(FieldMismatch {
            field: "effect.oracle_pc".to_string(),
            lhs: format!("0x{:016x}", lean.pc),
            rhs: if oracle.has_pc {
                format!("0x{:016x}", oracle.pc)
            } else {
                "<missing>".to_string()
            },
        });
    }

    let lean_reads = mem_accesses_to_intervals(&lean.mem_reads);
    let oracle_reads = mem_accesses_to_intervals(&oracle.mem_reads);
    let missed_reads = subtract_intervals(&oracle_reads, &lean_reads);
    if !missed_reads.is_empty() {
        errs.push(FieldMismatch {
            field: "effect.memRead.missed_by_lean".to_string(),
            lhs: format_intervals(&lean_reads),
            rhs: format!(
                "{} (missed: {})",
                format_intervals(&oracle_reads),
                format_intervals(&missed_reads)
            ),
        });
    }
    let extra_reads = subtract_intervals(&lean_reads, &oracle_reads);
    if !extra_reads.is_empty() {
        errs.push(FieldMismatch {
            field: "effect.memRead.extra_in_lean".to_string(),
            lhs: format!(
                "{} (extra: {})",
                format_intervals(&lean_reads),
                format_intervals(&extra_reads)
            ),
            rhs: format_intervals(&oracle_reads),
        });
    }

    let lean_writes = mem_accesses_to_intervals(&lean.mem_writes);
    let oracle_writes = mem_accesses_to_intervals(&oracle.mem_writes);
    let missed_writes = subtract_intervals(&oracle_writes, &lean_writes);
    if !missed_writes.is_empty() {
        errs.push(FieldMismatch {
            field: "effect.memWrite.missed_by_lean".to_string(),
            lhs: format_intervals(&lean_writes),
            rhs: format!(
                "{} (missed: {})",
                format_intervals(&oracle_writes),
                format_intervals(&missed_writes)
            ),
        });
    }
    let extra_writes = subtract_intervals(&lean_writes, &oracle_writes);
    if !extra_writes.is_empty() {
        errs.push(FieldMismatch {
            field: "effect.memWrite.extra_in_lean".to_string(),
            lhs: format!(
                "{} (extra: {})",
                format_intervals(&lean_writes),
                format_intervals(&extra_writes)
            ),
            rhs: format_intervals(&oracle_writes),
        });
    }

    if oracle_kind == TraceOracleKind::Sail {
        let mut lean_pf: Vec<u64> = lean
            .mem_reads
            .iter()
            .filter(|a| a.bytes == 0)
            .map(|a| a.addr)
            .collect();
        let mut oracle_pf = oracle.prefetches.clone();
        lean_pf.sort_unstable();
        lean_pf.dedup();
        oracle_pf.sort_unstable();
        oracle_pf.dedup();
        if lean_pf != oracle_pf {
            let fmt_addrs = |xs: &[u64]| -> String {
                let s: Vec<String> = xs.iter().map(|a| format!("0x{a:016x}")).collect();
                format!("[{}]", s.join(", "))
            };
            errs.push(FieldMismatch {
                field: "effect.prefetch".to_string(),
                lhs: fmt_addrs(&lean_pf),
                rhs: fmt_addrs(&oracle_pf),
            });
        }
    }

    let is_cb = is_cond_branch_encoding(insn_word);
    match (is_cb, lean.branch_taken) {
        (true, None) => {
            errs.push(FieldMismatch {
                field: "effect.branch".to_string(),
                lhs: "<missing>".to_string(),
                rhs: "expected Effect.branch on conditional branch".to_string(),
            });
        }
        (false, Some(taken)) => {
            errs.push(FieldMismatch {
                field: "effect.branch".to_string(),
                lhs: format!("taken={taken}"),
                rhs: "unexpected Effect.branch on non-conditional-branch".to_string(),
            });
        }
        (true, Some(taken)) => {
            let fallthrough_pc = pre_pc.wrapping_add(4);
            let jumped = post_pc != fallthrough_pc;
            let target_is_fallthrough =
                cond_branch_target(pre_pc, insn_word) == Some(fallthrough_pc);
            if !target_is_fallthrough {
                if taken != jumped {
                    errs.push(FieldMismatch {
                        field: "effect.branch".to_string(),
                        lhs: format!("taken={taken}"),
                        rhs: format!(
                            "next_pc!=pc+4 is {jumped} (0x{pre_pc:016x}->0x{post_pc:016x})"
                        ),
                    });
                }
            } else if jumped && !taken {
                errs.push(FieldMismatch {
                    field: "effect.branch".to_string(),
                    lhs: "taken=false".to_string(),
                    rhs: format!("pc_jumped(0x{pre_pc:016x}->0x{post_pc:016x})"),
                });
            }
            if oracle_kind == TraceOracleKind::Sail
                && let Some(sail_taken) = oracle.branch_taken
                && taken != sail_taken
            {
                errs.push(FieldMismatch {
                    field: "effect.branch".to_string(),
                    lhs: format!("taken={taken}"),
                    rhs: format!("z__BranchTaken={sail_taken}"),
                });
            }
        }
        (false, None) => {}
    }

    errs
}

/// Known QEMU 5.0 TCG (`unicorn-engine 2.1.3`) memory-hook artifacts on AArch64 atomics where
/// authoritative Sail Armv9.4-A agrees 100% with Lean's `Arm64.stepEffects`:
/// - `StxrCmpxchgRead`: QEMU TCG lowers `STXR*`/`STXP*` to `helper_atomic_cmpxchg`, firing a
///   synthetic `MEM_READ` hook on the exact store interval; ARM ASL / Sail emits only a write.
/// - `FailedCasWriteBack`: QEMU TCG lowers `CAS*`/`CASP*` to `tcg_gen_atomic_cmpxchg`, firing a
///   `MEM_WRITE` hook on the exact read interval even when the compare fails
///   (`Unpredictable_WRITEFAILEDCAS = true`); Sail (`Unpredictable_WRITEFAILEDCAS = false`) and
///   Lean `Eval`/`Effects` emit only a read on compare mismatch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnicornTraceQuirk {
    StxrCmpxchgRead,
    FailedCasWriteBack,
}

/// Check whether a non-empty Unicorn-only `diff_step_effects` list is strictly one of the two
/// known QEMU 5.0 TCG `atomic_cmpxchg` hook artifacts. Callers must only adjudicate when
/// authoritative Sail Armv9.4-A also ran on this exact step and matched Lean 100%.
pub fn classify_unicorn_trace_quirk(
    insn_word: u32,
    lean: &StepEffectTrace,
    unicorn: &StepEffectTrace,
    uc_diffs: &[FieldMismatch],
) -> Option<UnicornTraceQuirk> {
    if uc_diffs.len() != 1 {
        return None;
    }
    if is_stxr_stxp_encoding(insn_word) && uc_diffs[0].field == "effect.memRead.missed_by_lean" {
        let lean_r = mem_accesses_to_intervals(&lean.mem_reads);
        let lean_w = mem_accesses_to_intervals(&lean.mem_writes);
        let uc_r = mem_accesses_to_intervals(&unicorn.mem_reads);
        if lean_r.is_empty() && !lean_w.is_empty() && uc_r == lean_w {
            return Some(UnicornTraceQuirk::StxrCmpxchgRead);
        }
    }
    if is_cas_casp_encoding(insn_word) && uc_diffs[0].field == "effect.memWrite.missed_by_lean" {
        let lean_r = mem_accesses_to_intervals(&lean.mem_reads);
        let lean_w = mem_accesses_to_intervals(&lean.mem_writes);
        let uc_w = mem_accesses_to_intervals(&unicorn.mem_writes);
        if lean_w.is_empty() && !lean_r.is_empty() && uc_w == lean_r {
            return Some(UnicornTraceQuirk::FailedCasWriteBack);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cpu_state_accessors_and_flags() {
        let mut st = CpuState::new(0x10000, 0x80000);
        st.set_x(5, 0x1234_5678_9abc_def0);
        st.set_v(12, 0x1122_3344_5566_7788_99aa_bbcc_ddee_ff00);
        st.nzcv = 0b1010;
        assert_eq!(st.x(5), 0x1234_5678_9abc_def0);
        assert_eq!(st.v(12), 0x1122_3344_5566_7788_99aa_bbcc_ddee_ff00);
        assert!(st.flag_n());
        assert!(!st.flag_z());
        assert!(st.flag_c());
        assert!(!st.flag_v());
    }

    #[test]
    fn test_diff_detects_register_and_memory_mismatches() {
        let policy = Policy::default();
        let mut s1 = CpuState::new(0x10004, 0x80000);
        s1.set_x(0, 42);
        let mut s2 = s1.clone();
        s2.set_x(0, 43);

        let o1 = Outcome::Ok {
            state: s1,
            mem: vec![(0x20000, vec![1, 2, 3, 4, 5, 6, 7, 8])],
            steps: 1,
        };
        let o2 = Outcome::Ok {
            state: s2,
            mem: vec![(0x20000, vec![1, 2, 3, 4, 5, 6, 7, 9])],
            steps: 1,
        };
        let m = diff(&o1, &o2, &policy);
        assert_eq!(m.len(), 2);
        assert_eq!(m[0].field, "X0");
        assert_eq!(m[1].field, "Mem[0x0000000000020000]");
    }

    #[test]
    fn test_policy_optional_fpsr_and_three_way_adjudication() {
        let mut policy = Policy::default();
        let mut s_lean = CpuState::new(0x10004, 0x80000);
        s_lean.set_v(0, 0x7ff8_0000_0000_0000);
        let mut s_sail = s_lean.clone();
        s_sail.fpsr = 0x10;
        let mut s_uc = s_lean.clone();
        s_uc.set_v(0, 0xfff8_0000_0000_0000);

        let o_lean = Outcome::Ok {
            state: s_lean,
            mem: vec![],
            steps: 1,
        };
        let o_sail = Outcome::Ok {
            state: s_sail,
            mem: vec![],
            steps: 1,
        };
        let o_uc = Outcome::Ok {
            state: s_uc,
            mem: vec![],
            steps: 1,
        };

        // Default policy compares FPSR masked to FPSR_MASK (0x0800_009f).
        assert_eq!(diff(&o_lean, &o_sail, &policy).len(), 1);

        policy.compare_fpsr = false;
        assert!(diff(&o_lean, &o_sail, &policy).is_empty());
        assert!(matches!(
            policy.adjudicate_three_way(&o_lean, &o_sail, Some(&o_uc)),
            ThreeWayVerdict::UnicornQuirkAdjudicatedBySail { .. }
        ));
    }

    #[test]
    fn test_non_nop_hint_and_neutralize() {
        assert!(!is_non_nop_hint_encoding(AARCH64_NOP_WORD));
        // PACIA1716 = 0xd503_211f (CRm:op2 = 8)
        assert!(is_non_nop_hint_encoding(0xd503_211f));
        let inp = TestInput::single_insn(CpuState::new(0x10000, 0x80000), 0xd503_211f);
        assert_eq!(inp.entry_word(), Some(0xd503_211f));
        let neut = inp.neutralized_to_nop();
        assert_eq!(neut.entry_word(), Some(AARCH64_NOP_WORD));
    }

    #[test]
    fn test_mem_interval_coverage_and_splitting() {
        // 16-byte Lean access vs two split 8-byte Unicorn accesses: exact match.
        let lean = mem_accesses_to_intervals(&[MemAccess {
            addr: 0x20000,
            bytes: 16,
        }]);
        let uc = mem_accesses_to_intervals(&[
            MemAccess {
                addr: 0x20008,
                bytes: 8,
            },
            MemAccess {
                addr: 0x20000,
                bytes: 8,
            },
        ]);
        assert_eq!(lean, vec![(0x20000, 0x2000f)]);
        assert_eq!(uc, vec![(0x20000, 0x2000f)]);
        assert!(subtract_intervals(&uc, &lean).is_empty());
        assert!(subtract_intervals(&lean, &uc).is_empty());

        // Missing byte in middle and extra byte at end.
        let partial_lean = mem_accesses_to_intervals(&[
            MemAccess {
                addr: 0x20000,
                bytes: 4,
            },
            MemAccess {
                addr: 0x20008,
                bytes: 9,
            },
        ]);
        assert_eq!(
            subtract_intervals(&uc, &partial_lean),
            vec![(0x20004, 0x20007)]
        );
        assert_eq!(
            subtract_intervals(&partial_lean, &uc),
            vec![(0x20010, 0x20010)]
        );

        // Zero-byte access contributes no intervals.
        assert!(mem_accesses_to_intervals(&[MemAccess { addr: 0x20000, bytes: 0 }]).is_empty());

        // Wraparound at u64::MAX.
        let wrap = mem_accesses_to_intervals(&[MemAccess {
            addr: u64::MAX - 1,
            bytes: 4,
        }]);
        assert_eq!(wrap, vec![(0, 1), (u64::MAX - 1, u64::MAX)]);
    }

    #[test]
    fn test_diff_step_effects_detects_missed_extra_and_branch_mismatches() {
        let pre_pc = 0x10000u64;
        // B.EQ .+4 (imm19 = 1, cond = 0): 0x5400_0020
        let beq_fallthrough = 0x5400_0020u32;
        assert!(is_cond_branch_encoding(beq_fallthrough));
        assert_eq!(cond_branch_target(pre_pc, beq_fallthrough), Some(pre_pc + 4));

        let lean_taken = StepEffectTrace {
            pc: pre_pc,
            has_pc: true,
            branch_taken: Some(true),
            ..Default::default()
        };
        let sail_not_taken = StepEffectTrace {
            pc: pre_pc,
            has_pc: true,
            branch_taken: Some(false),
            ..Default::default()
        };
        let errs = diff_step_effects(
            pre_pc,
            pre_pc + 4,
            beq_fallthrough,
            &lean_taken,
            &sail_not_taken,
            TraceOracleKind::Sail,
        );
        assert_eq!(errs.len(), 1);
        assert_eq!(errs[0].field, "effect.branch");

        // LDR x0, [x1] where Lean misses 4 bytes of an 8-byte load.
        let ldr_word = 0xf940_0020u32;
        let lean_short = StepEffectTrace {
            pc: pre_pc,
            has_pc: true,
            mem_reads: vec![MemAccess {
                addr: 0x20000,
                bytes: 4,
            }],
            ..Default::default()
        };
        let uc_full = StepEffectTrace {
            pc: pre_pc,
            has_pc: true,
            mem_reads: vec![MemAccess {
                addr: 0x20000,
                bytes: 8,
            }],
            ..Default::default()
        };
        let mem_errs = diff_step_effects(
            pre_pc,
            pre_pc + 4,
            ldr_word,
            &lean_short,
            &uc_full,
            TraceOracleKind::Unicorn,
        );
        assert_eq!(mem_errs.len(), 1);
        assert_eq!(mem_errs[0].field, "effect.memRead.missed_by_lean");
    }

    #[test]
    fn test_classify_unicorn_trace_quirk_positive_and_negative() {
        let pre_pc = 0x10000u64;
        // stxr w1, x2, [x10] = 0xc801_7d42
        let stxr_word = 0xc801_7d42u32;
        assert!(is_stxr_stxp_encoding(stxr_word));
        assert!(!is_cas_casp_encoding(stxr_word));
        let lean_stxr = StepEffectTrace {
            pc: pre_pc,
            has_pc: true,
            mem_writes: vec![MemAccess { addr: 0x20000, bytes: 8 }],
            ..Default::default()
        };
        let uc_stxr = StepEffectTrace {
            pc: pre_pc,
            has_pc: true,
            mem_reads: vec![MemAccess { addr: 0x20000, bytes: 8 }],
            mem_writes: vec![MemAccess { addr: 0x20000, bytes: 8 }],
            ..Default::default()
        };
        let diffs = diff_step_effects(
            pre_pc,
            pre_pc + 4,
            stxr_word,
            &lean_stxr,
            &uc_stxr,
            TraceOracleKind::Unicorn,
        );
        assert_eq!(
            classify_unicorn_trace_quirk(stxr_word, &lean_stxr, &uc_stxr, &diffs),
            Some(UnicornTraceQuirk::StxrCmpxchgRead)
        );
        // Must reject if the read address does not match the write address!
        let uc_stxr_wrong_addr = StepEffectTrace {
            pc: pre_pc,
            has_pc: true,
            mem_reads: vec![MemAccess { addr: 0x20008, bytes: 8 }],
            mem_writes: vec![MemAccess { addr: 0x20000, bytes: 8 }],
            ..Default::default()
        };
        let diffs_wrong = diff_step_effects(
            pre_pc,
            pre_pc + 4,
            stxr_word,
            &lean_stxr,
            &uc_stxr_wrong_addr,
            TraceOracleKind::Unicorn,
        );
        assert_eq!(
            classify_unicorn_trace_quirk(stxr_word, &lean_stxr, &uc_stxr_wrong_addr, &diffs_wrong),
            None
        );

        // casal x3, x1, [x10] = 0xc8e3_fd41
        let cas_word = 0xc8e3_fd41u32;
        assert!(is_cas_casp_encoding(cas_word));
        assert!(!is_stxr_stxp_encoding(cas_word));
        let lean_cas_fail = StepEffectTrace {
            pc: pre_pc,
            has_pc: true,
            mem_reads: vec![MemAccess { addr: 0x20000, bytes: 8 }],
            ..Default::default()
        };
        let uc_cas_fail = StepEffectTrace {
            pc: pre_pc,
            has_pc: true,
            mem_reads: vec![MemAccess { addr: 0x20000, bytes: 8 }],
            mem_writes: vec![MemAccess { addr: 0x20000, bytes: 8 }],
            ..Default::default()
        };
        let cas_diffs = diff_step_effects(
            pre_pc,
            pre_pc + 4,
            cas_word,
            &lean_cas_fail,
            &uc_cas_fail,
            TraceOracleKind::Unicorn,
        );
        assert_eq!(
            classify_unicorn_trace_quirk(cas_word, &lean_cas_fail, &uc_cas_fail, &cas_diffs),
            Some(UnicornTraceQuirk::FailedCasWriteBack)
        );
        // Must reject on a regular LDR even with identical trace shape!
        let ldr_word = 0xf940_0020u32;
        assert_eq!(
            classify_unicorn_trace_quirk(ldr_word, &lean_cas_fail, &uc_cas_fail, &cas_diffs),
            None
        );
    }
}
