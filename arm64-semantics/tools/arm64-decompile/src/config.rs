// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Declarative TOML configuration (`--config <decompile.toml>`) for out-of-source VDec generation.
//!
//! A package commits a small `Proofs/Build/decompile.toml` describing which `CodeAtom`s to lift
//! into `Generated/*Decomp.lean` (never committing the generated `.lean` files). Lake invokes
//! `arm64-decompile --config <path> --out-manifest <manifest>` during `target rustExports`.

use anyhow::{Context, Result, bail};
use serde::{Deserialize, Deserializer};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

/// Default straight-line basic-block instruction cap when `v4_atom_bridge = true` and
/// `v4_max_block_insns` is omitted. Matches `max_block_insns` (`64`) so normal functions stay
/// unsplit while huge straight-line blocks do not explode `checkArm64AtomBlocksSlice`'s
/// `decide +kernel` reduction. Set `v4_max_block_insns = 0` (`--v4-max-block-insns 0`) to
/// explicitly disable synthetic block splitting.
pub const DEFAULT_V4_ATOM_BRIDGE_MAX_BLOCK_INSNS: usize = 64;

/// Parsed ABI register list split into GPR indices (`x0..x30`) and FP/SIMD indices (`v0..v7`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ParsedRegList {
    pub gprs: Vec<u8>,
    pub vregs: Vec<u8>,
}

impl ParsedRegList {
    pub fn is_empty(&self) -> bool {
        self.gprs.is_empty() && self.vregs.is_empty()
    }
}

/// Parse a comma-separated list of AAPCS64 ABI registers:
/// - GPRs: `x0..x30`, `w0..w30` (case-insensitive)
/// - FP/SIMD: `v0..v7`, `d0..d7`, `s0..s7`, `q0..q7` (case-insensitive; canonicalized to VReg `0..7`)
pub fn parse_reg_list(s: &str) -> Result<ParsedRegList> {
    let mut out = ParsedRegList::default();
    for tok in s.split(',') {
        let t = tok.trim();
        if t.is_empty() {
            continue;
        }
        if let Some(num_str) = t
            .strip_prefix('x')
            .or_else(|| t.strip_prefix('X'))
            .or_else(|| t.strip_prefix('w'))
            .or_else(|| t.strip_prefix('W'))
        {
            let idx: u8 = num_str
                .parse()
                .with_context(|| format!("invalid register number `{}`", t))?;
            if idx >= 31 {
                bail!("register index {} out of range (expected 0..30)", idx);
            }
            if !out.gprs.contains(&idx) {
                out.gprs.push(idx);
            }
        } else if let Some(num_str) = t
            .strip_prefix('v')
            .or_else(|| t.strip_prefix('V'))
            .or_else(|| t.strip_prefix('d'))
            .or_else(|| t.strip_prefix('D'))
            .or_else(|| t.strip_prefix('s'))
            .or_else(|| t.strip_prefix('S'))
            .or_else(|| t.strip_prefix('q'))
            .or_else(|| t.strip_prefix('Q'))
        {
            let idx: u8 = num_str
                .parse()
                .with_context(|| format!("invalid FP/SIMD register number `{}`", t))?;
            if idx >= 8 {
                bail!(
                    "FP/SIMD ABI register `{}` out of range (expected v0..v7 / d0..d7 / s0..s7 / q0..q7)",
                    t
                );
            }
            if !out.vregs.contains(&idx) {
                out.vregs.push(idx);
            }
        } else {
            bail!(
                "invalid register `{}` (expected x0..x30/w0..w30 or v0..v7/d0..d7/s0..s7/q0..q7)",
                t
            );
        }
    }
    Ok(out)
}

/// Table form of a single `call_sigs` entry.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallSigTable {
    #[serde(default)]
    pub args: usize,
    #[serde(default)]
    pub rets: usize,
    #[serde(default)]
    pub vargs: usize,
    #[serde(default)]
    pub vrets: usize,
    #[serde(default)]
    pub sret: Option<bool>,
    #[serde(default)]
    pub variadic: Option<bool>,
}

/// Single value in a table-style `call_sigs = { "<sym>" = ... }` entry in `decompile.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(untagged)]
pub enum CallSigEntry {
    /// `[gpr_args, gpr_rets]`
    Tuple2([usize; 2]),
    /// `[gpr_args, gpr_rets, v_args, v_rets]`
    Tuple4([usize; 4]),
    /// `{ args = ..., rets = ..., vargs = ..., vrets = ..., sret = ... }`
    Table(CallSigTable),
}

/// Declarative `call_sigs` field in `decompile.toml`, accepting either the legacy array of
/// `"sym:args:rets[:vargs:vrets][:sret|:nosret]"` strings or a map `{ "<sym>" = [a, r] | [a, r, va, vr] | { ... } }`.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(untagged)]
pub enum CallSigsConfig {
    List(Vec<String>),
    Map(BTreeMap<String, CallSigEntry>),
}

impl Default for CallSigsConfig {
    fn default() -> Self {
        CallSigsConfig::List(Vec::new())
    }
}

impl CallSigsConfig {
    /// Normalize into canonical `--call-sig` strings understood by `parse_call_sigs`.
    pub fn into_cli_strings(self) -> Vec<String> {
        match self {
            CallSigsConfig::List(v) => v,
            CallSigsConfig::Map(m) => m
                .into_iter()
                .map(|(sym, entry)| match entry {
                    CallSigEntry::Tuple2([a, r]) => format!("{}:{}:{}", sym, a, r),
                    CallSigEntry::Tuple4([a, r, va, vr]) => {
                        if va == 0 && vr == 0 {
                            format!("{}:{}:{}", sym, a, r)
                        } else {
                            format!("{}:{}:{}:{}:{}", sym, a, r, va, vr)
                        }
                    }
                    CallSigEntry::Table(CallSigTable {
                        args,
                        rets,
                        vargs,
                        vrets,
                        sret,
                        variadic,
                    }) => {
                        let base = if vargs == 0 && vrets == 0 {
                            format!("{}:{}:{}", sym, args, rets)
                        } else {
                            format!("{}:{}:{}:{}:{}", sym, args, rets, vargs, vrets)
                        };
                        let base = match sret {
                            Some(true) => format!("{}:sret", base),
                            Some(false) => format!("{}:nosret", base),
                            None => base,
                        };
                        match variadic {
                            Some(true) => format!("{}:variadic", base),
                            Some(false) => format!("{}:fixed", base),
                            None => base,
                        }
                    }
                })
                .collect(),
        }
    }
}

/// Deserialize an optional register list accepting either a TOML array (`["x0", "x1"]`, `[]`)
/// or a comma-separated string (`"x0,x1"`, `""`).
fn deserialize_opt_reg_list<'de, D>(deserializer: D) -> std::result::Result<Option<Vec<String>>, D::Error>
where
    D: Deserializer<'de>,
{
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum StringOrVec {
        Vec(Vec<String>),
        Str(String),
    }

    match Option::<StringOrVec>::deserialize(deserializer)? {
        None => Ok(None),
        Some(StringOrVec::Vec(v)) => Ok(Some(v)),
        Some(StringOrVec::Str(s)) => {
            let trimmed = s.trim();
            if trimmed.is_empty() {
                Ok(Some(Vec::new()))
            } else {
                Ok(Some(
                    trimmed
                        .split(',')
                        .map(|p| p.trim().to_string())
                        .filter(|p| !p.is_empty())
                        .collect(),
                ))
            }
        }
    }
}

/// Lifting mode selected in TOML configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ConfigMode {
    Fn,
}

/// Configuration for CFG arm splitting (`split_arms`) in `decompile.toml`.
///
/// Accepts either a boolean (`true` = `<Stem>Arms` sibling directory next to `out`, `false` = off)
/// or an explicit directory path resolved relative to `out_dir`.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(untagged)]
pub enum SplitArmsConfig {
    Bool(bool),
    Dir(PathBuf),
}

/// V4 pipeline selection for a `[[fn]]` target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum V4SynthMode {
    /// Legacy VDec / `vdec-arm64` pipeline (default).
    #[default]
    Vdec,
    /// Placement-generic `Arm64AtomBridge` offline synthesizer.
    Synth,
    /// Placement-generic CPS / exception-handling `Arm64AtomCps` offline synthesizer.
    Cps,
    /// Concrete-ELF `ConcreteAtom` offline synthesizer.
    Concrete,
    /// Placement-generic extended syscall/GOT `MuslAtomHints` offline synthesizer.
    Musl,
}

impl V4SynthMode {
    pub fn parse(s: &str) -> Result<Self> {
        match s.trim() {
            "vdec" => Ok(Self::Vdec),
            "synth" => Ok(Self::Synth),
            "cps" => Ok(Self::Cps),
            "concrete" => Ok(Self::Concrete),
            "musl" => Ok(Self::Musl),
            other => bail!(
                "invalid `v4_mode = \"{other}\"` (expected `\"vdec\"`, `\"synth\"`, `\"cps\"`, `\"concrete\"`, or `\"musl\"`)"
            ),
        }
    }

    pub fn is_synth_pipeline(self) -> bool {
        !matches!(self, Self::Vdec)
    }
}

/// One calling-convention table entry in `v4_cc_entries`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4CcEntryConfig {
    pub id: u32,
    #[serde(default)]
    pub gpr_args: usize,
    #[serde(default)]
    pub gpr_rets: usize,
    #[serde(default)]
    pub v_args: usize,
    #[serde(default)]
    pub v_rets: usize,
    #[serde(default)]
    pub sret: bool,
    #[serde(default)]
    pub invoke: bool,
    #[serde(default)]
    pub arg_locs: Option<Vec<String>>,
    #[serde(default)]
    pub ret_locs: Option<Vec<String>>,
    #[serde(default)]
    pub preserved_locs: Option<Vec<String>>,
    #[serde(default)]
    pub lean_expr: Option<String>,
}

/// Inline calling-convention specification (`v4_cc`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4CcSpecConfig {
    #[serde(default)]
    pub id: Option<u32>,
    #[serde(default)]
    pub gpr_args: usize,
    #[serde(default)]
    pub gpr_rets: usize,
    #[serde(default)]
    pub v_args: usize,
    #[serde(default)]
    pub v_rets: usize,
    #[serde(default)]
    pub sret: bool,
    #[serde(default)]
    pub invoke: bool,
    #[serde(default)]
    pub arg_locs: Option<Vec<String>>,
    #[serde(default)]
    pub ret_locs: Option<Vec<String>>,
    #[serde(default)]
    pub preserved_locs: Option<Vec<String>>,
    #[serde(default)]
    pub lean_expr: Option<String>,
}

/// Direct callee descriptor (`v4_callees` / `v4_tail_alloc_callees`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4CalleeConfig {
    pub sym_id: usize,
    #[serde(default)]
    pub sym: Option<String>,
    #[serde(default)]
    pub cc_id: usize,
    #[serde(default)]
    pub stack_need: usize,
    #[serde(default)]
    pub flavor: Option<String>,
    #[serde(default)]
    pub preserve_d_regs: Vec<usize>,
    #[serde(default)]
    pub target_kind: Option<String>,
    #[serde(default)]
    pub atom_name: Option<String>,
    #[serde(default)]
    pub is_external: Option<bool>,
    #[serde(default)]
    pub weak: Option<bool>,
    #[serde(default)]
    pub sec_off: Option<usize>,
    #[serde(default)]
    pub addend: i64,
}

/// Static data reference descriptor (`v4_data_refs`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4DataRefConfig {
    pub sym_id: usize,
    #[serde(default)]
    pub target_kind: Option<String>,
    pub target_name: String,
    #[serde(default)]
    pub is_external: Option<bool>,
    #[serde(default)]
    pub weak: Option<bool>,
    #[serde(default)]
    pub sec_off: Option<usize>,
    #[serde(default)]
    pub addend: i64,
    #[serde(default)]
    pub sym_addend: i64,
}

/// Extended indirect callee descriptor (`v4_ind_callees_ext`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4IndCalleeExtConfig {
    pub off: u64,
    #[serde(default)]
    pub sym_id: Option<usize>,
    #[serde(default)]
    pub cc_id: usize,
    #[serde(default)]
    pub stack_need: usize,
    #[serde(default)]
    pub flavor: Option<String>,
    #[serde(default)]
    pub is_tail: bool,
    #[serde(default)]
    pub preserve_d_regs: Vec<usize>,
}

/// Jump-table `BR` descriptor (`v4_jump_tables`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4JumpTableConfig {
    pub off: u64,
    pub self_sym: usize,
    #[serde(default)]
    pub shift: usize,
    pub scrut_loc: String,
    #[serde(default)]
    pub arm_offsets: Vec<u64>,
    #[serde(default)]
    pub def_offset: Option<u64>,
    #[serde(default = "default_true")]
    pub is_stride: bool,
}

fn default_true() -> bool {
    true
}

/// Extended relative jump-table descriptor (`v4_jump_tables_ext`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4JumpTableExtConfig {
    pub off: u64,
    #[serde(alias = "tbl_sym")]
    pub table_sym_id: usize,
    #[serde(default)]
    pub tbl_addend: i64,
    #[serde(default)]
    pub idx_reg: Option<String>,
    #[serde(default)]
    pub base_off: Option<u64>,
    #[serde(default)]
    pub arm_offs: Vec<u64>,
    #[serde(default)]
    pub entries: Vec<u16>,
    #[serde(default)]
    pub default_off: Option<u64>,
}

/// CPS relocated `ADRP+ADD` symbol descriptor (`v4_adrp_syms`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4AdrpSymConfig {
    pub off: u64,
    pub sym_id: usize,
    #[serde(default)]
    pub target_kind: Option<String>,
    pub target_name: String,
    #[serde(default)]
    pub is_external: Option<bool>,
    #[serde(default)]
    pub weak: Option<bool>,
    #[serde(default)]
    pub sec_off: Option<usize>,
    #[serde(default)]
    pub addend: i64,
}

/// CPS noreturn `.call26` site descriptor (`v4_cps_calls`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4CpsCallConfig {
    pub off: u64,
    pub sym_id: usize,
    #[serde(default)]
    pub sym: Option<String>,
    #[serde(default)]
    pub cc_id: usize,
    #[serde(default)]
    pub stack_need: usize,
    #[serde(default)]
    pub flavor: Option<String>,
    #[serde(default)]
    pub target_kind: Option<String>,
    #[serde(default)]
    pub atom_name: Option<String>,
    #[serde(default)]
    pub is_external: Option<bool>,
    #[serde(default)]
    pub weak: Option<bool>,
    #[serde(default)]
    pub sec_off: Option<usize>,
    #[serde(default)]
    pub addend: i64,
    #[serde(default)]
    pub arg_locs: Option<Vec<String>>,
}

/// CPS dual-exit invoke `.call26` site descriptor (`v4_invokes`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4CpsInvokeConfig {
    pub off: u64,
    pub sym_id: usize,
    #[serde(default)]
    pub sym: Option<String>,
    #[serde(default)]
    pub cc_id: usize,
    #[serde(default)]
    pub stack_need: usize,
    #[serde(default)]
    pub flavor: Option<String>,
    pub lp_off: u64,
    #[serde(default)]
    pub target_kind: Option<String>,
    #[serde(default)]
    pub atom_name: Option<String>,
    #[serde(default)]
    pub is_external: Option<bool>,
    #[serde(default)]
    pub weak: Option<bool>,
    #[serde(default)]
    pub sec_off: Option<usize>,
    #[serde(default)]
    pub addend: i64,
    #[serde(default)]
    pub arg_locs: Option<Vec<String>>,
}

/// Concrete-ELF call/tail-call site descriptor (`v4_concrete_*callees`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4ConcreteCallSiteConfig {
    pub off: u64,
    pub sym_id: usize,
    #[serde(default)]
    pub cc_id: usize,
}

/// Concrete-ELF custom block descriptor (`v4_custom_blocks`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4ConcreteCustomConfig {
    /// Custom block kind: `"invoke_call26"`, `"stop_at_off"`, or `"and_sp_neg16"`.
    pub kind: String,
    pub off: u64,
    #[serde(default)]
    pub sym_id: Option<usize>,
    #[serde(default)]
    pub cc_id: Option<usize>,
    #[serde(default)]
    pub arg_locs: Option<Vec<String>>,
    #[serde(default)]
    pub preserved_locs: Option<Vec<String>>,
    #[serde(default)]
    pub norm_off: Option<u64>,
    #[serde(default)]
    pub lp_off: Option<u64>,
    #[serde(default)]
    pub ret_locs: Option<Vec<String>>,
    #[serde(default)]
    pub next_off: Option<u64>,
}

/// Concrete-ELF mid-function entry state (`v4_init_entry`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4ConcreteInitEntryConfig {
    #[serde(default)]
    pub entry_off: u64,
    #[serde(default)]
    pub entry_locs: Vec<String>,
    #[serde(default)]
    pub sp_off: i64,
    #[serde(default)]
    pub saved: Vec<String>,
    #[serde(default)]
    pub ret_state: Option<String>,
    #[serde(default)]
    pub free_slots: Vec<i64>,
}

/// One GOT reference descriptor in `v4_musl_got_refs`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4MuslGotRefConfig {
    pub sym_id: u32,
    pub got_page_sym: u32,
    #[serde(default)]
    pub target_kind: Option<String>,
    pub target_name: String,
    #[serde(default)]
    pub weak: bool,
}

/// One indirect call (`BLR`/`BR`) site in `v4_musl_ind_calls`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4MuslIndCallConfig {
    pub off: u64,
    pub cc_id: u32,
    #[serde(default)]
    pub stack_need: u64,
    #[serde(default)]
    pub flavor: Option<String>,
}

/// One `SVC #0` syscall site in `v4_musl_svc_calls`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4MuslSvcCallConfig {
    pub off: u64,
    pub sym_id: u32,
    pub cc_id: u32,
    #[serde(default)]
    pub arg_locs: Vec<String>,
    #[serde(default)]
    pub exiting: bool,
}

/// One per-offset relocation target rename in `v4_reloc_renames`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4RelocRenameConfig {
    pub off: u64,
    pub sym: String,
    #[serde(default)]
    pub weak: bool,
}

/// Per-block undefined-location seed descriptor (`v4_block_undef_locs`).
#[derive(Debug, Clone, PartialEq, Eq, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct V4BlockUndefLocsConfig {
    pub off: u64,
    pub locs: Vec<String>,
}

/// Resolved V4 offline-synthesizer configuration attached to each `ResolvedTarget`.
#[derive(Debug, Clone, Default)]
pub struct ResolvedV4SynthConfig {
    pub mode: V4SynthMode,
    pub cc_table: Option<String>,
    pub cc_entries: Vec<V4CcEntryConfig>,
    pub cc_id: Option<u32>,
    pub cc_expr: Option<String>,
    pub cc: Option<V4CcSpecConfig>,
    pub flavor: Option<String>,
    pub frame_size: Option<u64>,
    pub chunks: Vec<String>,
    pub spills: Vec<String>,
    pub callees: Vec<V4CalleeConfig>,
    pub tail_alloc_callees: Vec<V4CalleeConfig>,
    pub data_refs: Vec<V4DataRefConfig>,
    pub got_pairs: Vec<V4DataRefConfig>,
    pub tls_desc_refs: Vec<V4DataRefConfig>,
    pub ind_callees: Vec<V4IndCalleeExtConfig>,
    pub jump_tables: Vec<V4JumpTableConfig>,
    pub ind_callees_ext: Vec<V4IndCalleeExtConfig>,
    pub jump_tables_ext: Vec<V4JumpTableExtConfig>,
    pub extra_block_starts: Vec<u64>,
    pub block_undef_locs: Vec<V4BlockUndefLocsConfig>,
    pub mask_dead_calls: Vec<u64>,
    pub mask_dead_calls_name: Option<String>,
    pub mask_dead_calls_fn: Option<String>,
    pub slice_prefix: Option<u64>,
    pub inline_shards: Option<usize>,
    pub bridge_kind: Option<String>,
    // CPS fields
    pub entry_arg_locs: Option<Vec<String>>,
    pub entry_saved: Option<Vec<String>>,
    pub adrp_syms: Vec<V4AdrpSymConfig>,
    pub cps_calls: Vec<V4CpsCallConfig>,
    pub invokes: Vec<V4CpsInvokeConfig>,
    pub sym_callee_stacks: bool,
    pub sym_callee_stacks_helper: Option<String>,
    // Concrete fields
    pub concrete_bridge_import: Option<String>,
    pub concrete_placement: Option<PathBuf>,
    pub concrete_placement_import: Option<String>,
    pub concrete_placement_expr: Option<String>,
    pub concrete_sym_addrs_expr: Option<String>,
    pub concrete_callees: Vec<V4ConcreteCallSiteConfig>,
    pub concrete_ind_callees: Vec<V4ConcreteCallSiteConfig>,
    pub concrete_tail_callees: Vec<V4ConcreteCallSiteConfig>,
    pub concrete_tail_ind_callees: Vec<V4ConcreteCallSiteConfig>,
    pub custom_blocks: Vec<V4ConcreteCustomConfig>,
    pub init_entry: Option<V4ConcreteInitEntryConfig>,
    pub emit_facts: bool,
    // Extended syscall/GOT bridge fields
    pub musl_got_refs: Vec<V4MuslGotRefConfig>,
    pub musl_ind_calls: Vec<V4MuslIndCallConfig>,
    pub musl_svc_calls: Vec<V4MuslSvcCallConfig>,
    pub reloc_renames: Vec<V4RelocRenameConfig>,
    pub append_atoms: Vec<String>,
    pub atom_expr: Option<String>,
    pub skip_cert1: bool,
    // Naming / visibility / module header
    pub hints_name: Option<String>,
    pub l1_name: Option<String>,
    pub l2_name: Option<String>,
    pub chunks_name: Option<String>,
    pub callees_name: Option<String>,
    pub cert1_name: Option<String>,
    pub cert2_name: Option<String>,
    pub lower_name: Option<String>,
    pub expose_hints: Option<bool>,
    pub expose_l1: Option<bool>,
    pub expose_l2: Option<bool>,
    pub expose_chunks: Option<bool>,
    pub expose_callees: Option<bool>,
    pub expose_cert1: Option<bool>,
    pub expose_cert2: Option<bool>,
    pub private_imports: Vec<String>,
    pub module_prefix: Option<String>,
}

/// Top-level `decompile.toml` schema.
///
/// Relative paths (`atoms`, `out_dir`, `dwarf`, `layout_json`) are resolved against `base_dir`
/// (which itself resolves relative to the directory containing the TOML file and defaults to `.`).
/// For configs stored at `<Pkg>/Proofs/Build/decompile.toml`, set `base_dir = "../.."`.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DecompileConfig {
    /// Base directory for relative paths (relative to the TOML file's parent; default: `"."`).
    #[serde(default)]
    pub base_dir: Option<PathBuf>,
    /// Output directory relative to `base_dir` (default: `"Generated"`).
    #[serde(default)]
    pub out_dir: Option<PathBuf>,
    /// Default `*Atoms.lean` path relative to `base_dir`.
    #[serde(default)]
    pub atoms: Option<PathBuf>,
    /// Default lifting mode (`"fn"`, default: `"fn"`).
    #[serde(default)]
    pub mode: Option<ConfigMode>,
    /// Default Lean import path for `*Atoms.lean` (auto-inferred when omitted).
    #[serde(default)]
    pub atom_import: Option<String>,
    /// Default DWARF ELF/object/archive or `*Index.json` paths relative to `base_dir`.
    #[serde(default)]
    pub dwarf: Vec<PathBuf>,
    /// Disable automatic DWARF discovery by default.
    #[serde(default)]
    pub no_dwarf: Option<bool>,
    /// Default extra Lean `public import` modules.
    #[serde(default)]
    pub extra_imports: Vec<String>,
    /// Default extra Lean namespaces to `open`.
    #[serde(default)]
    pub open: Vec<String>,
    /// Default maximum instructions per basic block (default: `64`).
    #[serde(default)]
    pub max_block_insns: Option<usize>,
    /// Default ProofLib V2 mode (default: `false`). When `true`, suppresses V1 `VDec.Extract.*`
    /// emission unless explicitly opted in (`emit_pure`/`emit_monadic`/`emit_high = true`) and
    /// switches `--emit-skeleton` / `--split-arms` to ProofLib V2 output.
    #[serde(default)]
    pub v2: Option<bool>,
    /// Default ProofLib V4 mode (default: `false`). Lifts atoms through `vdec-arm64` and emits
    /// V4 Cert 1 (`L0 -> L1`) and Cert 2 (`L1 -> L2`) modules.
    #[serde(default)]
    pub v4: Option<bool>,
    /// Default V4 leakage model (`"erased"` or `"traced"`, default: `"erased"`).
    #[serde(default)]
    pub v4_leak_model: Option<String>,
    /// Default V4 Cert 2 output path relative to `out_dir` (defaults to `<Stem>Cert2.lean`).
    #[serde(default)]
    pub v4_cert2_out: Option<PathBuf>,
    /// Default maximum instructions per basic block for V4 lifting (`0` = unlimited; defaults to
    /// [`DEFAULT_V4_ATOM_BRIDGE_MAX_BLOCK_INSNS`] when `v4_atom_bridge = true` and `0` otherwise).
    #[serde(default)]
    pub v4_max_block_insns: Option<usize>,
    /// Default V4 sharded `wf` assembly mode (prove `wf` from per-shard `wf` lemmas).
    #[serde(default)]
    pub v4_wf_from_shards: Option<bool>,
    /// Default placement-generic `ProofLib.Arm64.V4.Arm64AtomBridge` mode (implies `v4 = true`).
    #[serde(default)]
    pub v4_atom_bridge: Option<bool>,
    /// Default V4 L2 raising emission (`raiseFn .erased <fn>_l1 L2Hints.default`; default: `true`
    /// when `v4_atom_bridge = true`).
    #[serde(default)]
    pub v4_l2: Option<bool>,
    /// Default V4 materialized L2 block literal + Cert 2 `checkRaise` emission under
    /// `v4_atom_bridge` (default: `false`).
    #[serde(default)]
    pub v4_l2_materialize: Option<bool>,
    /// Default `L2Hints.storeCoalesceEnabled` under `v4_atom_bridge` (default: `true`).
    #[serde(default)]
    pub v4_l2_store_coalesce: Option<bool>,
    /// Default `NoTpidr` emission (`checkAtomNoTpidr` + `Arm64AbiLowerSoundTermNoTpidr`) for
    /// `v4_atom_bridge` (default: `false`).
    #[serde(default)]
    pub v4_no_tpidr: Option<bool>,
    /// Default `With` (`FrameChunksAbLayout` + polymorphic callee stack bounds) lowering emission
    /// (`<fn>_lowerSoundWith`) under `v4_atom_bridge` (default: `false`).
    #[serde(default)]
    pub v4_emit_with: Option<bool>,
    /// Default minimum `maxCalleeStack` budget (bytes, 16-byte aligned) for `v4_atom_bridge`.
    #[serde(default)]
    pub v4_max_callee_stack: Option<u64>,
    /// Default per-callee stack-need entries (`"sym:stack"`) for `v4_atom_bridge`.
    #[serde(default)]
    pub v4_callee_stacks: Vec<String>,
    /// Default byte offsets marked as unreachable dead cold blocks (`dead := true`) for `v4_atom_bridge`.
    #[serde(default)]
    pub v4_dead_offsets: Vec<u64>,
    /// Default V4 pipeline mode (`"vdec"` [default], `"synth"`, `"cps"`, or `"concrete"`).
    #[serde(default)]
    pub v4_mode: Option<String>,
    /// Default Lean expression for the V4 calling-convention table (`v4_synth`).
    #[serde(default)]
    pub v4_cc_table: Option<String>,
    /// Default calling-convention table entries (`v4_synth`).
    #[serde(default)]
    pub v4_cc_entries: Vec<V4CcEntryConfig>,
    #[serde(default)]
    pub v4_cc_id: Option<u32>,
    #[serde(default)]
    pub v4_cc_expr: Option<String>,
    #[serde(default)]
    pub v4_cc: Option<V4CcSpecConfig>,
    #[serde(default)]
    pub v4_flavor: Option<String>,
    #[serde(default)]
    pub v4_frame_size: Option<u64>,
    #[serde(default)]
    pub v4_chunks: Vec<String>,
    #[serde(default)]
    pub v4_spills: Vec<String>,
    #[serde(default)]
    pub v4_callees: Vec<V4CalleeConfig>,
    #[serde(default)]
    pub v4_tail_alloc_callees: Vec<V4CalleeConfig>,
    #[serde(default)]
    pub v4_data_refs: Vec<V4DataRefConfig>,
    #[serde(default)]
    pub v4_got_pairs: Vec<V4DataRefConfig>,
    #[serde(default)]
    pub v4_tls_desc_refs: Vec<V4DataRefConfig>,
    #[serde(default)]
    pub v4_ind_callees: Vec<V4IndCalleeExtConfig>,
    #[serde(default)]
    pub v4_jump_tables: Vec<V4JumpTableConfig>,
    #[serde(default)]
    pub v4_ind_callees_ext: Vec<V4IndCalleeExtConfig>,
    #[serde(default)]
    pub v4_jump_tables_ext: Vec<V4JumpTableExtConfig>,
    #[serde(default)]
    pub v4_extra_block_starts: Vec<u64>,
    #[serde(default)]
    pub v4_block_undef_locs: Vec<V4BlockUndefLocsConfig>,
    #[serde(default)]
    pub v4_mask_dead_calls: Vec<u64>,
    #[serde(default)]
    pub v4_mask_dead_calls_name: Option<String>,
    #[serde(default)]
    pub v4_mask_dead_calls_fn: Option<String>,
    #[serde(default)]
    pub v4_slice_prefix: Option<u64>,
    #[serde(default)]
    pub v4_inline_shards: Option<usize>,
    #[serde(default)]
    pub v4_bridge_kind: Option<String>,
    // CPS defaults
    #[serde(default)]
    pub v4_entry_arg_locs: Option<Vec<String>>,
    #[serde(default)]
    pub v4_entry_saved: Option<Vec<String>>,
    #[serde(default)]
    pub v4_adrp_syms: Vec<V4AdrpSymConfig>,
    #[serde(default)]
    pub v4_cps_calls: Vec<V4CpsCallConfig>,
    #[serde(default)]
    pub v4_invokes: Vec<V4CpsInvokeConfig>,
    #[serde(default)]
    pub v4_sym_callee_stacks: Option<bool>,
    #[serde(default)]
    pub v4_sym_callee_stacks_helper: Option<String>,
    // Concrete defaults
    #[serde(default)]
    pub v4_concrete_bridge_import: Option<String>,
    #[serde(default)]
    pub v4_concrete_placement: Option<PathBuf>,
    #[serde(default)]
    pub v4_concrete_placement_import: Option<String>,
    #[serde(default)]
    pub v4_concrete_placement_expr: Option<String>,
    #[serde(default)]
    pub v4_concrete_sym_addrs_expr: Option<String>,
    #[serde(default)]
    pub v4_concrete_callees: Vec<V4ConcreteCallSiteConfig>,
    #[serde(default)]
    pub v4_concrete_ind_callees: Vec<V4ConcreteCallSiteConfig>,
    #[serde(default)]
    pub v4_concrete_tail_callees: Vec<V4ConcreteCallSiteConfig>,
    #[serde(default)]
    pub v4_concrete_tail_ind_callees: Vec<V4ConcreteCallSiteConfig>,
    #[serde(default)]
    pub v4_custom_blocks: Vec<V4ConcreteCustomConfig>,
    #[serde(default)]
    pub v4_init_entry: Option<V4ConcreteInitEntryConfig>,
    #[serde(default)]
    pub v4_emit_facts: Option<bool>,
    // Extended syscall/GOT defaults
    #[serde(default)]
    pub v4_musl_got_refs: Vec<V4MuslGotRefConfig>,
    #[serde(default)]
    pub v4_musl_ind_calls: Vec<V4MuslIndCallConfig>,
    #[serde(default)]
    pub v4_musl_svc_calls: Vec<V4MuslSvcCallConfig>,
    #[serde(default)]
    pub v4_reloc_renames: Vec<V4RelocRenameConfig>,
    #[serde(default)]
    pub v4_append_atoms: Vec<String>,
    #[serde(default)]
    pub v4_atom_expr: Option<String>,
    #[serde(default)]
    pub v4_skip_cert1: Option<bool>,
    // Naming / visibility / module defaults
    #[serde(default)]
    pub v4_hints_name: Option<String>,
    #[serde(default)]
    pub v4_l1_name: Option<String>,
    #[serde(default)]
    pub v4_l2_name: Option<String>,
    #[serde(default)]
    pub v4_chunks_name: Option<String>,
    #[serde(default)]
    pub v4_callees_name: Option<String>,
    #[serde(default)]
    pub v4_cert1_name: Option<String>,
    #[serde(default)]
    pub v4_cert2_name: Option<String>,
    #[serde(default)]
    pub v4_lower_name: Option<String>,
    #[serde(default)]
    pub v4_expose_hints: Option<bool>,
    #[serde(default)]
    pub v4_expose_l1: Option<bool>,
    #[serde(default)]
    pub v4_expose_l2: Option<bool>,
    #[serde(default)]
    pub v4_expose_chunks: Option<bool>,
    #[serde(default)]
    pub v4_expose_callees: Option<bool>,
    #[serde(default)]
    pub v4_expose_cert1: Option<bool>,
    #[serde(default)]
    pub v4_expose_cert2: Option<bool>,
    #[serde(default)]
    pub v4_private_imports: Vec<String>,
    #[serde(default)]
    pub v4_module_prefix: Option<String>,
    /// Default `VDec.Extract` policy: omitted = auto (or disabled when `v2 = true`), `true` = require, `false` = disable.
    #[serde(default)]
    pub emit_pure: Option<bool>,
    #[serde(default)]
    pub emit_monadic: Option<bool>,
    #[serde(default)]
    pub emit_high: Option<bool>,
    #[serde(default)]
    pub typed_calls: Option<bool>,
    #[serde(default)]
    pub emit_lenses: Option<bool>,
    /// Emit proof skeletons by default (default: `false`).
    #[serde(default)]
    pub emit_skeleton: Option<bool>,
    /// Default proof skeleton output path relative to `out_dir`.
    #[serde(default)]
    pub skeleton_out: Option<PathBuf>,
    /// Optional shared crate-level lenses output path relative to `out_dir` (e.g. `"CrateLenses.lean"`).
    /// When set, `--config` emits a single shared lenses module and imports it into every `[[fn]]` target.
    #[serde(default)]
    pub shared_lenses: Option<PathBuf>,
    /// Optional Lean namespace override for `shared_lenses` (defaults to the inferred module path).
    #[serde(default)]
    pub shared_lenses_namespace: Option<String>,
    #[serde(default)]
    pub layout_json: Option<PathBuf>,
    #[serde(default)]
    pub struct_specs: Vec<String>,
    #[serde(default)]
    pub shards: Option<usize>,
    /// Default CFG arm-splitting directory (relative to `out_dir`) or `true`/`false` toggle.
    #[serde(default)]
    pub split_arms: Option<SplitArmsConfig>,
    /// Default maximum number of parallel arm modules emitted by `split_arms` (default: `8`).
    #[serde(default)]
    pub max_arms: Option<usize>,
    /// Extra symbol/atom names treated as noreturn cold terminators (merged with per-target `noreturn_syms`).
    #[serde(default)]
    pub noreturn_syms: Vec<String>,
    /// Decompilation targets (`[[fn]]`).
    #[serde(rename = "fn", default)]
    pub targets: Vec<FnTargetConfig>,
    /// Automated equivalence-certificate targets (`[[equiv]]`).
    #[serde(rename = "equiv", default)]
    pub equiv_targets: Vec<EquivTargetConfig>,
}

/// Per-equivalence-pair entry (`[[equiv]]`) in `decompile.toml`.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EquivTargetConfig {
    /// Reference / source atom identifier, exported symbol name, or debugName.
    pub src_atom: String,
    /// Target / optimized binary atom identifier, exported symbol name, or debugName.
    pub bin_atom: String,
    /// Override source `*Atoms.lean` path relative to `base_dir` (defaults to top-level `atoms`).
    #[serde(default)]
    pub src_atoms: Option<PathBuf>,
    /// Override binary `*Atoms.lean` path relative to `base_dir` (defaults to top-level `atoms`).
    #[serde(default)]
    pub bin_atoms: Option<PathBuf>,
    /// Output `.lean` path relative to `out_dir` (default: `<UpperCamel(cert_name)>Equiv.lean`).
    #[serde(default)]
    pub out: Option<PathBuf>,
    /// Base Lean identifier prefix for emitted equivalence theorems (default: `bin_fn_name` or `bin_atom`).
    #[serde(default)]
    pub cert_name: Option<String>,
    /// Lean import path for the source decompiled module (`*Decomp`).
    #[serde(default)]
    pub src_decomp_import: Option<String>,
    /// Lean import path for the binary decompiled module (`*Decomp`).
    #[serde(default)]
    pub bin_decomp_import: Option<String>,
    /// Override source Lean function prefix (`<src_fn>Pure`/`<src_fn>Monadic`).
    #[serde(default)]
    pub src_fn_name: Option<String>,
    /// Override binary Lean function prefix (`<bin_fn>Pure`/`<bin_fn>Monadic`).
    #[serde(default)]
    pub bin_fn_name: Option<String>,
    /// Output Lean namespace (auto-inferred from `out` when omitted).
    #[serde(default)]
    pub namespace: Option<String>,
    /// Run off-kernel Z3 SMT-LIB2 pre-check before emitting the Lean certificate.
    #[serde(default)]
    pub z3_check: Option<bool>,
    /// Extra Lean `public import` modules merged with top-level `extra_imports`.
    #[serde(default)]
    pub extra_imports: Vec<String>,
    /// Extra Lean namespaces to `open` merged with top-level `open`.
    #[serde(default)]
    pub open: Vec<String>,
    /// Extra noreturn symbol/atom names merged with top-level `noreturn_syms`.
    #[serde(default)]
    pub noreturn_syms: Vec<String>,
}

/// Per-function entry (`[[fn]]`) in `decompile.toml`.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FnTargetConfig {
    /// Atom identifier (with or without `Atom` suffix), exported symbol name, or debugName.
    pub atom: String,
    /// Output `.lean` path relative to `out_dir` (default: `<UpperCamel(fn_name)>Decomp.lean`).
    #[serde(default)]
    pub out: Option<PathBuf>,
    /// Override `*Atoms.lean` path relative to `base_dir`.
    #[serde(default)]
    pub atoms: Option<PathBuf>,
    #[serde(default)]
    pub mode: Option<ConfigMode>,
    #[serde(default)]
    pub atom_import: Option<String>,
    #[serde(default)]
    pub atom_expr: Option<String>,
    #[serde(default)]
    pub namespace: Option<String>,
    #[serde(default)]
    pub fn_name: Option<String>,
    /// Explicit ABI entry argument registers (e.g. `["x0", "x1"]`, `[]`, or `"x8,x0"`).
    #[serde(default, deserialize_with = "deserialize_opt_reg_list")]
    pub args: Option<Vec<String>>,
    /// Explicit ABI return registers (e.g. `["x0"]`, `["x0", "x1"]`, `[]`, or `""` for void).
    #[serde(default, deserialize_with = "deserialize_opt_reg_list")]
    pub ret: Option<Vec<String>>,
    #[serde(default)]
    pub call_sigs: CallSigsConfig,
    #[serde(default)]
    pub indirect_sigs: Vec<String>,
    #[serde(default)]
    pub dwarf: Option<Vec<PathBuf>>,
    #[serde(default)]
    pub no_dwarf: Option<bool>,
    #[serde(default)]
    pub extra_imports: Vec<String>,
    #[serde(default)]
    pub open: Vec<String>,
    #[serde(default)]
    pub max_callee_stack: Option<usize>,
    #[serde(default)]
    pub allocas: Vec<String>,
    #[serde(default)]
    pub max_block_insns: Option<usize>,
    /// Per-target ProofLib V2 override (inherits top-level `v2`).
    #[serde(default)]
    pub v2: Option<bool>,
    /// Per-target ProofLib V4 override (inherits top-level `v4`).
    #[serde(default)]
    pub v4: Option<bool>,
    /// Per-target V4 leakage model override (`"erased"` or `"traced"`).
    #[serde(default)]
    pub v4_leak_model: Option<String>,
    /// Per-target V4 Cert 2 output path relative to `out_dir`.
    #[serde(default)]
    pub v4_cert2_out: Option<PathBuf>,
    /// Per-target maximum instructions per basic block for V4 lifting (`0` = unlimited; inherits
    /// top-level `v4_max_block_insns`, or [`DEFAULT_V4_ATOM_BRIDGE_MAX_BLOCK_INSNS`] under
    /// `v4_atom_bridge = true`).
    #[serde(default)]
    pub v4_max_block_insns: Option<usize>,
    /// Per-target V4 sharded `wf` assembly mode override.
    #[serde(default)]
    pub v4_wf_from_shards: Option<bool>,
    /// Per-target placement-generic `Arm64AtomBridge` override (inherits top-level `v4_atom_bridge`).
    #[serde(default)]
    pub v4_atom_bridge: Option<bool>,
    /// Per-target V4 L2 raising override (`raiseFn .erased <fn>_l1 L2Hints.default`).
    #[serde(default)]
    pub v4_l2: Option<bool>,
    /// Per-target V4 materialized L2 block literal + Cert 2 `checkRaise` override under
    /// `v4_atom_bridge`.
    #[serde(default)]
    pub v4_l2_materialize: Option<bool>,
    /// Per-target `L2Hints.storeCoalesceEnabled` override under `v4_atom_bridge`.
    #[serde(default)]
    pub v4_l2_store_coalesce: Option<bool>,
    /// Per-target `NoTpidr` override (`checkAtomNoTpidr` + `Arm64AbiLowerSoundTermNoTpidr`) for
    /// `v4_atom_bridge`.
    #[serde(default)]
    pub v4_no_tpidr: Option<bool>,
    /// Per-target `With` (`FrameChunksAbLayout` + polymorphic callee stack) override under `v4_atom_bridge`.
    #[serde(default)]
    pub v4_emit_with: Option<bool>,
    /// Per-target minimum `maxCalleeStack` budget (bytes, 16-byte aligned) for `v4_atom_bridge`.
    #[serde(default)]
    pub v4_max_callee_stack: Option<u64>,
    /// Per-target per-callee stack-need overrides (`"sym:stack"`) for `v4_atom_bridge`.
    #[serde(default)]
    pub v4_callee_stacks: Vec<String>,
    /// Per-target byte offsets marked as unreachable dead cold blocks (`dead := true`) for `v4_atom_bridge`.
    #[serde(default)]
    pub v4_dead_offsets: Vec<u64>,
    /// Per-target V4 pipeline mode (`"vdec"`, `"synth"`, `"cps"`, or `"concrete"`).
    #[serde(default)]
    pub v4_mode: Option<String>,
    #[serde(default)]
    pub v4_cc_table: Option<String>,
    #[serde(default)]
    pub v4_cc_entries: Vec<V4CcEntryConfig>,
    #[serde(default)]
    pub v4_cc_id: Option<u32>,
    #[serde(default)]
    pub v4_cc_expr: Option<String>,
    #[serde(default)]
    pub v4_cc: Option<V4CcSpecConfig>,
    #[serde(default)]
    pub v4_flavor: Option<String>,
    #[serde(default)]
    pub v4_frame_size: Option<u64>,
    #[serde(default)]
    pub v4_chunks: Vec<String>,
    #[serde(default)]
    pub v4_spills: Vec<String>,
    #[serde(default)]
    pub v4_callees: Vec<V4CalleeConfig>,
    #[serde(default)]
    pub v4_tail_alloc_callees: Vec<V4CalleeConfig>,
    #[serde(default)]
    pub v4_data_refs: Vec<V4DataRefConfig>,
    #[serde(default)]
    pub v4_got_pairs: Vec<V4DataRefConfig>,
    #[serde(default)]
    pub v4_tls_desc_refs: Vec<V4DataRefConfig>,
    #[serde(default)]
    pub v4_ind_callees: Vec<V4IndCalleeExtConfig>,
    #[serde(default)]
    pub v4_jump_tables: Vec<V4JumpTableConfig>,
    #[serde(default)]
    pub v4_ind_callees_ext: Vec<V4IndCalleeExtConfig>,
    #[serde(default)]
    pub v4_jump_tables_ext: Vec<V4JumpTableExtConfig>,
    #[serde(default)]
    pub v4_extra_block_starts: Vec<u64>,
    #[serde(default)]
    pub v4_block_undef_locs: Vec<V4BlockUndefLocsConfig>,
    #[serde(default)]
    pub v4_mask_dead_calls: Vec<u64>,
    #[serde(default)]
    pub v4_mask_dead_calls_name: Option<String>,
    #[serde(default)]
    pub v4_mask_dead_calls_fn: Option<String>,
    #[serde(default)]
    pub v4_slice_prefix: Option<u64>,
    #[serde(default)]
    pub v4_inline_shards: Option<usize>,
    #[serde(default)]
    pub v4_bridge_kind: Option<String>,
    // CPS overrides
    #[serde(default)]
    pub v4_entry_arg_locs: Option<Vec<String>>,
    #[serde(default)]
    pub v4_entry_saved: Option<Vec<String>>,
    #[serde(default)]
    pub v4_adrp_syms: Vec<V4AdrpSymConfig>,
    #[serde(default)]
    pub v4_cps_calls: Vec<V4CpsCallConfig>,
    #[serde(default)]
    pub v4_invokes: Vec<V4CpsInvokeConfig>,
    #[serde(default)]
    pub v4_sym_callee_stacks: Option<bool>,
    #[serde(default)]
    pub v4_sym_callee_stacks_helper: Option<String>,
    // Concrete overrides
    #[serde(default)]
    pub v4_concrete_bridge_import: Option<String>,
    #[serde(default)]
    pub v4_concrete_placement: Option<PathBuf>,
    #[serde(default)]
    pub v4_concrete_placement_import: Option<String>,
    #[serde(default)]
    pub v4_concrete_placement_expr: Option<String>,
    #[serde(default)]
    pub v4_concrete_sym_addrs_expr: Option<String>,
    #[serde(default)]
    pub v4_concrete_callees: Vec<V4ConcreteCallSiteConfig>,
    #[serde(default)]
    pub v4_concrete_ind_callees: Vec<V4ConcreteCallSiteConfig>,
    #[serde(default)]
    pub v4_concrete_tail_callees: Vec<V4ConcreteCallSiteConfig>,
    #[serde(default)]
    pub v4_concrete_tail_ind_callees: Vec<V4ConcreteCallSiteConfig>,
    #[serde(default)]
    pub v4_custom_blocks: Vec<V4ConcreteCustomConfig>,
    #[serde(default)]
    pub v4_init_entry: Option<V4ConcreteInitEntryConfig>,
    #[serde(default)]
    pub v4_emit_facts: Option<bool>,
    // Extended syscall/GOT overrides
    #[serde(default)]
    pub v4_musl_got_refs: Vec<V4MuslGotRefConfig>,
    #[serde(default)]
    pub v4_musl_ind_calls: Vec<V4MuslIndCallConfig>,
    #[serde(default)]
    pub v4_musl_svc_calls: Vec<V4MuslSvcCallConfig>,
    #[serde(default)]
    pub v4_reloc_renames: Vec<V4RelocRenameConfig>,
    #[serde(default)]
    pub v4_append_atoms: Vec<String>,
    #[serde(default)]
    pub v4_atom_expr: Option<String>,
    #[serde(default)]
    pub v4_skip_cert1: Option<bool>,
    // Naming / visibility / module overrides
    #[serde(default)]
    pub v4_hints_name: Option<String>,
    #[serde(default)]
    pub v4_l1_name: Option<String>,
    #[serde(default)]
    pub v4_l2_name: Option<String>,
    #[serde(default)]
    pub v4_chunks_name: Option<String>,
    #[serde(default)]
    pub v4_callees_name: Option<String>,
    #[serde(default)]
    pub v4_cert1_name: Option<String>,
    #[serde(default)]
    pub v4_cert2_name: Option<String>,
    #[serde(default)]
    pub v4_lower_name: Option<String>,
    #[serde(default)]
    pub v4_expose_hints: Option<bool>,
    #[serde(default)]
    pub v4_expose_l1: Option<bool>,
    #[serde(default)]
    pub v4_expose_l2: Option<bool>,
    #[serde(default)]
    pub v4_expose_chunks: Option<bool>,
    #[serde(default)]
    pub v4_expose_callees: Option<bool>,
    #[serde(default)]
    pub v4_expose_cert1: Option<bool>,
    #[serde(default)]
    pub v4_expose_cert2: Option<bool>,
    #[serde(default)]
    pub v4_private_imports: Vec<String>,
    #[serde(default)]
    pub v4_module_prefix: Option<String>,
    /// `VDec.Extract` policy: omitted = inherit/auto (or disabled when `v2 = true`), `true` = require, `false` = disable.
    #[serde(default)]
    pub emit_pure: Option<bool>,
    #[serde(default)]
    pub emit_monadic: Option<bool>,
    #[serde(default)]
    pub emit_high: Option<bool>,
    #[serde(default)]
    pub typed_calls: Option<bool>,
    #[serde(default)]
    pub emit_lenses: Option<bool>,
    /// Emit proof skeleton for this target (inherits top-level `emit_skeleton`).
    #[serde(default)]
    pub emit_skeleton: Option<bool>,
    /// Optional proof skeleton output path relative to `out_dir` (implies `emit_skeleton = true`).
    #[serde(default)]
    pub skeleton_out: Option<PathBuf>,
    #[serde(default)]
    pub dwarf_fn: Option<String>,
    #[serde(default)]
    pub names: Option<Vec<String>>,
    #[serde(default)]
    pub layout_json: Option<PathBuf>,
    #[serde(default)]
    pub struct_specs: Vec<String>,
    #[serde(default)]
    pub param_structs: Vec<String>,
    #[serde(default)]
    pub shards: Option<usize>,
    /// Optional CFG arm-splitting output directory (relative to `out_dir`) or `true`/`false` toggle.
    #[serde(default)]
    pub split_arms: Option<SplitArmsConfig>,
    /// Optional maximum number of parallel arm modules emitted by `split_arms` (default: `8`).
    #[serde(default)]
    pub max_arms: Option<usize>,
    /// Extra symbol/atom names treated as noreturn cold terminators for this target.
    #[serde(default)]
    pub noreturn_syms: Vec<String>,
    /// Optional non-zero entry byte offset within a merged multi-entry section atom (4-byte aligned).
    #[serde(default)]
    pub entry_offset: Option<usize>,
    /// Optional CFG block indices to mark cold `Term.unreachable` (pruning orphaned successors).
    #[serde(default)]
    pub unreachable_blocks: Vec<usize>,
}

/// Pure extraction policy for a resolved target.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PurePolicy {
    Auto,
    Require,
    Disable,
}

/// Fully resolved single decompilation job ready to execute.
#[derive(Debug, Clone)]
pub struct ResolvedTarget {
    pub mode: ConfigMode,
    pub atoms: PathBuf,
    pub atom: String,
    pub atom_import: Option<String>,
    pub atom_expr: Option<String>,
    pub namespace: Option<String>,
    pub fn_name: Option<String>,
    pub args: Option<String>,
    pub ret: Option<String>,
    pub call_sigs: Vec<String>,
    pub indirect_sigs: Vec<String>,
    pub dwarf_paths: Vec<PathBuf>,
    pub no_dwarf: bool,
    pub extra_imports: Vec<String>,
    pub extra_opens: Vec<String>,
    pub max_callee_stack: usize,
    pub allocas: String,
    pub max_block_insns: usize,
    pub v2: bool,
    pub v4: bool,
    pub v4_leak_model: String,
    pub v4_cert2_out: Option<PathBuf>,
    pub v4_max_block_insns: usize,
    /// Explicit TOML value (`target.v4_max_block_insns.or(cfg.v4_max_block_insns)`) prior to
    /// applying mode-dependent defaults, so CLI `--v4-atom-bridge` never overrides an explicit `0`.
    pub v4_max_block_insns_explicit: Option<usize>,
    pub v4_wf_from_shards: bool,
    pub v4_atom_bridge: bool,
    pub v4_l2: bool,
    pub v4_l2_materialize: bool,
    pub v4_l2_store_coalesce: bool,
    pub v4_no_tpidr: bool,
    pub v4_emit_with: bool,
    pub v4_max_callee_stack: Option<u64>,
    pub v4_callee_stacks: Vec<String>,
    pub v4_dead_offsets: Vec<u64>,
    pub v4_synth: ResolvedV4SynthConfig,
    pub pure_policy: PurePolicy,
    pub emit_monadic: bool,
    pub emit_high: bool,
    pub typed_calls: bool,
    pub emit_lenses: bool,
    pub emit_skeleton: bool,
    pub skeleton_out: Option<PathBuf>,
    pub dwarf_fn: Option<String>,
    pub names: Option<String>,
    pub layout_json: Option<PathBuf>,
    pub struct_specs: Vec<String>,
    pub param_structs: Vec<String>,
    pub shards: usize,
    pub split_arms: Option<PathBuf>,
    pub max_arms: usize,
    pub noreturn_syms: Vec<String>,
    pub entry_offset: usize,
    pub unreachable_blocks: Vec<usize>,
    pub out: PathBuf,
}

/// Fully resolved single equivalence-certificate job ready to execute.
#[derive(Debug, Clone)]
pub struct ResolvedEquivTarget {
    pub src_atoms: PathBuf,
    pub src_atom: String,
    pub bin_atoms: PathBuf,
    pub bin_atom: String,
    pub cert_name: Option<String>,
    pub src_decomp_import: Option<String>,
    pub bin_decomp_import: Option<String>,
    pub src_fn_name: Option<String>,
    pub bin_fn_name: Option<String>,
    pub namespace: Option<String>,
    pub z3_check: bool,
    pub extra_imports: Vec<String>,
    pub extra_opens: Vec<String>,
    pub max_block_insns: usize,
    pub dwarf_paths: Vec<PathBuf>,
    pub no_dwarf: bool,
    pub noreturn_syms: Vec<String>,
    pub out: PathBuf,
}

/// Resolved crate-level shared struct lenses output (`shared_lenses` in `decompile.toml`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedSharedLenses {
    pub out: PathBuf,
    pub import_path: String,
    pub namespace: String,
    pub dwarf: Vec<PathBuf>,
    pub no_dwarf: bool,
    pub layout_json: Option<PathBuf>,
    pub struct_specs: Vec<String>,
    pub extra_imports: Vec<String>,
}

/// Parsed and resolved batch plan from a `decompile.toml` file.
#[derive(Debug, Clone)]
pub struct ResolvedBatch {
    pub base_dir: PathBuf,
    pub shared_lenses: Option<ResolvedSharedLenses>,
    pub targets: Vec<ResolvedTarget>,
    pub equiv_targets: Vec<ResolvedEquivTarget>,
}

pub fn normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in path.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                if !matches!(
                    out.components().next_back(),
                    None | Some(Component::ParentDir | Component::RootDir | Component::Prefix(_))
                ) {
                    out.pop();
                } else if !matches!(
                    out.components().next_back(),
                    Some(Component::RootDir | Component::Prefix(_))
                ) {
                    out.push(c);
                }
            }
            other => out.push(other),
        }
    }
    if out.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        out
    }
}

fn resolve_rel(base: &Path, p: &Path) -> PathBuf {
    if p.is_absolute() {
        normalize_path(p)
    } else {
        normalize_path(&base.join(p))
    }
}

fn default_out_filename(fn_name_or_atom: &str) -> String {
    let trimmed = fn_name_or_atom
        .strip_suffix("Atom")
        .unwrap_or(fn_name_or_atom);
    let mut upper = String::new();
    let mut cap_next = true;
    for ch in trimmed.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap_next {
                upper.push(ch.to_ascii_uppercase());
                cap_next = false;
            } else {
                upper.push(ch);
            }
        } else {
            cap_next = true;
        }
    }
    if upper.is_empty() {
        upper.push_str("Fn");
    }
    if upper.ends_with("Decomp") {
        format!("{}.lean", upper)
    } else {
        format!("{}Decomp.lean", upper)
    }
}

fn default_equiv_out_filename(cert_or_atom: &str) -> String {
    let trimmed = cert_or_atom
        .strip_suffix("Atom")
        .unwrap_or(cert_or_atom);
    let mut upper = String::new();
    let mut cap_next = true;
    for ch in trimmed.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap_next {
                upper.push(ch.to_ascii_uppercase());
                cap_next = false;
            } else {
                upper.push(ch);
            }
        } else {
            cap_next = true;
        }
    }
    if upper.is_empty() {
        upper.push_str("Fn");
    }
    if upper.ends_with("Equiv") {
        format!("{}.lean", upper)
    } else {
        format!("{}Equiv.lean", upper)
    }
}

fn merge_dedup(base: &[String], extra: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(base.len() + extra.len());
    for s in base.iter().chain(extra.iter()) {
        if !out.iter().any(|x| x == s) {
            out.push(s.clone());
        }
    }
    out
}

fn merge_dedup_u64(base: &[u64], extra: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(base.len() + extra.len());
    for &v in base.iter().chain(extra.iter()) {
        if !out.contains(&v) {
            out.push(v);
        }
    }
    out
}

fn merge_cc_entries(base: &[V4CcEntryConfig], extra: &[V4CcEntryConfig]) -> Vec<V4CcEntryConfig> {
    let mut out: Vec<V4CcEntryConfig> = base.to_vec();
    for entry in extra {
        if let Some(slot) = out.iter_mut().find(|e| e.id == entry.id) {
            *slot = entry.clone();
        } else {
            out.push(entry.clone());
        }
    }
    out
}

fn extend_vec<T: Clone>(base: &[T], extra: Vec<T>) -> Vec<T> {
    let mut out = base.to_vec();
    out.extend(extra);
    out
}

/// Load and validate a TOML decompilation config file.
pub fn load_config(config_path: &Path, cli_base_dir: Option<&Path>) -> Result<ResolvedBatch> {
    let raw = fs::read_to_string(config_path)
        .with_context(|| format!("failed to read decompile config `{}`", config_path.display()))?;
    let cfg: DecompileConfig = toml::from_str(&raw)
        .with_context(|| format!("failed to parse TOML config `{}`", config_path.display()))?;
    resolve_config(cfg, config_path, cli_base_dir)
}

pub fn resolve_config(
    cfg: DecompileConfig,
    config_path: &Path,
    cli_base_dir: Option<&Path>,
) -> Result<ResolvedBatch> {
    if cfg.targets.is_empty() && cfg.equiv_targets.is_empty() {
        bail!(
            "decompile config `{}` defines zero `[[fn]]` or `[[equiv]]` targets",
            config_path.display()
        );
    }
    let cfg_dir = config_path.parent().unwrap_or_else(|| Path::new("."));
    let cfg_dir = if cfg_dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        cfg_dir
    };
    let base_dir = match cli_base_dir {
        Some(d) => normalize_path(d),
        None => match &cfg.base_dir {
            Some(rel) => resolve_rel(cfg_dir, rel),
            None => normalize_path(cfg_dir),
        },
    };
    let out_dir_rel = cfg
        .out_dir
        .clone()
        .unwrap_or_else(|| PathBuf::from("Generated"));
    let out_dir = resolve_rel(&base_dir, &out_dir_rel);

    let mut targets = Vec::with_capacity(cfg.targets.len());
    let mut seen_outs: BTreeSet<PathBuf> = BTreeSet::new();
    let mut seen_synth_outs: BTreeSet<PathBuf> = BTreeSet::new();

    let default_dwarf: Vec<PathBuf> = cfg
        .dwarf
        .iter()
        .map(|p| resolve_rel(&base_dir, p))
        .collect();
    let default_no_dwarf = cfg.no_dwarf.unwrap_or(false);
    let default_max_block_insns = cfg.max_block_insns.unwrap_or(64);

    let mut shared_lenses = if let Some(sl_rel) = &cfg.shared_lenses {
        let out = resolve_rel(&out_dir, sl_rel);
        if out.extension().and_then(|e| e.to_str()) != Some("lean") {
            bail!(
                "`shared_lenses` output `{}` in `{}` must have a `.lean` extension",
                out.display(),
                config_path.display()
            );
        }
        if !seen_outs.insert(out.clone()) {
            bail!(
                "duplicate output path `{}` in `{}`",
                out.display(),
                config_path.display()
            );
        }
        let import_path = crate::infer::infer_lean_module(&out).with_context(|| {
            format!(
                "failed to infer Lean module path for `shared_lenses` output `{}`",
                out.display()
            )
        })?;
        let namespace = cfg
            .shared_lenses_namespace
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .unwrap_or_else(|| import_path.clone());
        let layout_json = cfg
            .layout_json
            .as_ref()
            .map(|p| resolve_rel(&base_dir, p));
        Some(ResolvedSharedLenses {
            out,
            import_path,
            namespace,
            dwarf: default_dwarf.clone(),
            no_dwarf: default_no_dwarf,
            layout_json,
            struct_specs: merge_dedup(&cfg.struct_specs, &[]),
            extra_imports: merge_dedup(&cfg.extra_imports, &[]),
        })
    } else {
        None
    };

    for (idx, t) in cfg.targets.into_iter().enumerate() {
        let atoms_rel = t.atoms.or_else(|| cfg.atoms.clone()).ok_or_else(|| {
            anyhow::anyhow!(
                "target #{idx} (`{}`) in `{}` is missing `atoms` (set at top level or per `[[fn]]`)",
                t.atom,
                config_path.display()
            )
        })?;
        let atoms = resolve_rel(&base_dir, &atoms_rel);
        let out_rel = t.out.unwrap_or_else(|| {
            let stem_src = t.fn_name.as_deref().unwrap_or(&t.atom);
            PathBuf::from(default_out_filename(stem_src))
        });
        let out = resolve_rel(&out_dir, &out_rel);
        if out.extension().and_then(|e| e.to_str()) != Some("lean") {
            bail!(
                "target #{idx} (`{}`) output `{}` must have a `.lean` extension",
                t.atom,
                out.display()
            );
        }
        let v4_mode_str = t
            .v4_mode
            .as_deref()
            .or(cfg.v4_mode.as_deref())
            .unwrap_or("vdec");
        let v4_mode = V4SynthMode::parse(v4_mode_str).with_context(|| {
            format!("target #{idx} (`{}`) in `{}`", t.atom, config_path.display())
        })?;
        if v4_mode.is_synth_pipeline() {
            if seen_outs.contains(&out) {
                bail!(
                    "duplicate output path `{}` in `{}` (cannot mix v4_mode = \"{}\" with non-synth targets)",
                    out.display(),
                    config_path.display(),
                    v4_mode_str
                );
            }
            seen_synth_outs.insert(out.clone());
        } else {
            if seen_synth_outs.contains(&out) || !seen_outs.insert(out.clone()) {
                bail!(
                    "duplicate output path `{}` in `{}`",
                    out.display(),
                    config_path.display()
                );
            }
        }

        let shards = t.shards.or(cfg.shards).unwrap_or(1);
        if shards == 0 {
            bail!(
                "target #{idx} (`{}`) has `shards = 0` (must be >= 1)",
                t.atom
            );
        }
        let max_arms = t
            .max_arms
            .or(cfg.max_arms)
            .unwrap_or(crate::arm_split::DEFAULT_MAX_ARMS);
        if max_arms == 0 {
            bail!(
                "target #{idx} (`{}`) has `max_arms = 0` (must be >= 1)",
                t.atom
            );
        }
        let split_arms = match t.split_arms.or_else(|| cfg.split_arms.clone()) {
            None | Some(SplitArmsConfig::Bool(false)) => None,
            Some(SplitArmsConfig::Bool(true)) => {
                let stem = out
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or(&t.atom);
                let base = stem.strip_suffix("Decomp").unwrap_or(stem);
                Some(out.with_file_name(format!("{}Arms", base)))
            }
            Some(SplitArmsConfig::Dir(rel)) => Some(resolve_rel(&out_dir, &rel)),
        };
        let max_callee_stack = t.max_callee_stack.unwrap_or(0);
        if max_callee_stack % 16 != 0 {
            bail!(
                "target #{idx} (`{}`) has `max_callee_stack = {}` (must be 16-byte aligned)",
                t.atom,
                max_callee_stack
            );
        }

        let v2 = t.v2.or(cfg.v2).unwrap_or(false);
        let v4_atom_bridge = t.v4_atom_bridge.or(cfg.v4_atom_bridge).unwrap_or(false);
        let v4 = v4_atom_bridge || t.v4.or(cfg.v4).unwrap_or(false);
        let v4_l2 = t
            .v4_l2
            .or(cfg.v4_l2)
            .unwrap_or(v4_atom_bridge || v4_mode.is_synth_pipeline());
        let v4_l2_materialize = t
            .v4_l2_materialize
            .or(cfg.v4_l2_materialize)
            .unwrap_or(false);
        let v4_l2_store_coalesce = t
            .v4_l2_store_coalesce
            .or(cfg.v4_l2_store_coalesce)
            .unwrap_or(true);
        let v4_no_tpidr = t.v4_no_tpidr.or(cfg.v4_no_tpidr).unwrap_or(false);
        let v4_emit_with = t.v4_emit_with.or(cfg.v4_emit_with).unwrap_or(false);
        let v4_max_callee_stack = t.v4_max_callee_stack.or(cfg.v4_max_callee_stack);
        if let Some(mcs) = v4_max_callee_stack
            && mcs % 16 != 0
        {
            bail!(
                "target #{idx} (`{}`) has `v4_max_callee_stack = {}` (must be 16-byte aligned)",
                t.atom,
                mcs
            );
        }
        let mut v4_callee_stacks = cfg.v4_callee_stacks.clone();
        v4_callee_stacks.extend(t.v4_callee_stacks);
        let mut v4_dead_offsets = cfg.v4_dead_offsets.clone();
        for off in t.v4_dead_offsets {
            if !v4_dead_offsets.contains(&off) {
                v4_dead_offsets.push(off);
            }
        }
        for &off in &v4_dead_offsets {
            if off % 4 != 0 {
                bail!(
                    "target #{idx} (`{}`) has unaligned `v4_dead_offsets` entry 0x{:x} (must be 4-byte aligned)",
                    t.atom,
                    off
                );
            }
        }
        let v4_extra_block_starts = merge_dedup_u64(&cfg.v4_extra_block_starts, &t.v4_extra_block_starts);
        for &off in &v4_extra_block_starts {
            if off % 4 != 0 {
                bail!(
                    "target #{idx} (`{}`) has unaligned `v4_extra_block_starts` entry 0x{:x} (must be 4-byte aligned)",
                    t.atom,
                    off
                );
            }
        }
        let v4_mask_dead_calls = merge_dedup_u64(&cfg.v4_mask_dead_calls, &t.v4_mask_dead_calls);
        for &off in &v4_mask_dead_calls {
            if off % 4 != 0 {
                bail!(
                    "target #{idx} (`{}`) has unaligned `v4_mask_dead_calls` entry 0x{:x} (must be 4-byte aligned)",
                    t.atom,
                    off
                );
            }
        }
        let v4_frame_size = t.v4_frame_size.or(cfg.v4_frame_size);
        if let Some(fsz) = v4_frame_size
            && fsz % 16 != 0
        {
            bail!(
                "target #{idx} (`{}`) has `v4_frame_size = {}` (must be 16-byte aligned)",
                t.atom,
                fsz
            );
        }
        let v4_concrete_placement = t
            .v4_concrete_placement
            .or_else(|| cfg.v4_concrete_placement.clone())
            .map(|p| resolve_rel(&base_dir, &p));
        let v4_synth = ResolvedV4SynthConfig {
            mode: v4_mode,
            cc_table: t.v4_cc_table.or_else(|| cfg.v4_cc_table.clone()),
            cc_entries: merge_cc_entries(&cfg.v4_cc_entries, &t.v4_cc_entries),
            cc_id: t.v4_cc_id.or(cfg.v4_cc_id),
            cc_expr: t.v4_cc_expr.or_else(|| cfg.v4_cc_expr.clone()),
            cc: t.v4_cc.or_else(|| cfg.v4_cc.clone()),
            flavor: t.v4_flavor.or_else(|| cfg.v4_flavor.clone()),
            frame_size: v4_frame_size,
            chunks: if !t.v4_chunks.is_empty() {
                t.v4_chunks
            } else {
                cfg.v4_chunks.clone()
            },
            spills: if !t.v4_spills.is_empty() {
                t.v4_spills
            } else {
                cfg.v4_spills.clone()
            },
            callees: extend_vec(&cfg.v4_callees, t.v4_callees),
            tail_alloc_callees: extend_vec(&cfg.v4_tail_alloc_callees, t.v4_tail_alloc_callees),
            data_refs: extend_vec(&cfg.v4_data_refs, t.v4_data_refs),
            got_pairs: extend_vec(&cfg.v4_got_pairs, t.v4_got_pairs),
            tls_desc_refs: extend_vec(&cfg.v4_tls_desc_refs, t.v4_tls_desc_refs),
            ind_callees: extend_vec(&cfg.v4_ind_callees, t.v4_ind_callees),
            jump_tables: extend_vec(&cfg.v4_jump_tables, t.v4_jump_tables),
            ind_callees_ext: extend_vec(&cfg.v4_ind_callees_ext, t.v4_ind_callees_ext),
            jump_tables_ext: extend_vec(&cfg.v4_jump_tables_ext, t.v4_jump_tables_ext),
            extra_block_starts: v4_extra_block_starts,
            block_undef_locs: extend_vec(&cfg.v4_block_undef_locs, t.v4_block_undef_locs),
            mask_dead_calls: v4_mask_dead_calls,
            mask_dead_calls_name: t
                .v4_mask_dead_calls_name
                .or_else(|| cfg.v4_mask_dead_calls_name.clone()),
            mask_dead_calls_fn: t
                .v4_mask_dead_calls_fn
                .or_else(|| cfg.v4_mask_dead_calls_fn.clone()),
            slice_prefix: t.v4_slice_prefix.or(cfg.v4_slice_prefix),
            inline_shards: t.v4_inline_shards.or(cfg.v4_inline_shards),
            bridge_kind: t.v4_bridge_kind.or_else(|| cfg.v4_bridge_kind.clone()),
            entry_arg_locs: t
                .v4_entry_arg_locs
                .or_else(|| cfg.v4_entry_arg_locs.clone()),
            entry_saved: t.v4_entry_saved.or_else(|| cfg.v4_entry_saved.clone()),
            adrp_syms: extend_vec(&cfg.v4_adrp_syms, t.v4_adrp_syms),
            cps_calls: extend_vec(&cfg.v4_cps_calls, t.v4_cps_calls),
            invokes: extend_vec(&cfg.v4_invokes, t.v4_invokes),
            sym_callee_stacks: t
                .v4_sym_callee_stacks
                .or(cfg.v4_sym_callee_stacks)
                .unwrap_or(false),
            sym_callee_stacks_helper: t
                .v4_sym_callee_stacks_helper
                .or_else(|| cfg.v4_sym_callee_stacks_helper.clone()),
            concrete_bridge_import: t
                .v4_concrete_bridge_import
                .or_else(|| cfg.v4_concrete_bridge_import.clone()),
            concrete_placement: v4_concrete_placement,
            concrete_placement_import: t
                .v4_concrete_placement_import
                .or_else(|| cfg.v4_concrete_placement_import.clone()),
            concrete_placement_expr: t
                .v4_concrete_placement_expr
                .or_else(|| cfg.v4_concrete_placement_expr.clone()),
            concrete_sym_addrs_expr: t
                .v4_concrete_sym_addrs_expr
                .or_else(|| cfg.v4_concrete_sym_addrs_expr.clone()),
            concrete_callees: extend_vec(&cfg.v4_concrete_callees, t.v4_concrete_callees),
            concrete_ind_callees: extend_vec(&cfg.v4_concrete_ind_callees, t.v4_concrete_ind_callees),
            concrete_tail_callees: extend_vec(&cfg.v4_concrete_tail_callees, t.v4_concrete_tail_callees),
            concrete_tail_ind_callees: extend_vec(
                &cfg.v4_concrete_tail_ind_callees,
                t.v4_concrete_tail_ind_callees,
            ),
            custom_blocks: extend_vec(&cfg.v4_custom_blocks, t.v4_custom_blocks),
            init_entry: t.v4_init_entry.or_else(|| cfg.v4_init_entry.clone()),
            emit_facts: t.v4_emit_facts.or(cfg.v4_emit_facts).unwrap_or(false),
            musl_got_refs: extend_vec(&cfg.v4_musl_got_refs, t.v4_musl_got_refs),
            musl_ind_calls: extend_vec(&cfg.v4_musl_ind_calls, t.v4_musl_ind_calls),
            musl_svc_calls: extend_vec(&cfg.v4_musl_svc_calls, t.v4_musl_svc_calls),
            reloc_renames: extend_vec(&cfg.v4_reloc_renames, t.v4_reloc_renames),
            append_atoms: extend_vec(&cfg.v4_append_atoms, t.v4_append_atoms),
            atom_expr: t.v4_atom_expr.or_else(|| cfg.v4_atom_expr.clone()),
            skip_cert1: t.v4_skip_cert1.or(cfg.v4_skip_cert1).unwrap_or(false),
            hints_name: t.v4_hints_name.or_else(|| cfg.v4_hints_name.clone()),
            l1_name: t.v4_l1_name.or_else(|| cfg.v4_l1_name.clone()),
            l2_name: t.v4_l2_name.or_else(|| cfg.v4_l2_name.clone()),
            chunks_name: t.v4_chunks_name.or_else(|| cfg.v4_chunks_name.clone()),
            callees_name: t.v4_callees_name.or_else(|| cfg.v4_callees_name.clone()),
            cert1_name: t.v4_cert1_name.or_else(|| cfg.v4_cert1_name.clone()),
            cert2_name: t.v4_cert2_name.or_else(|| cfg.v4_cert2_name.clone()),
            lower_name: t.v4_lower_name.or_else(|| cfg.v4_lower_name.clone()),
            expose_hints: t.v4_expose_hints.or(cfg.v4_expose_hints),
            expose_l1: t.v4_expose_l1.or(cfg.v4_expose_l1),
            expose_l2: t.v4_expose_l2.or(cfg.v4_expose_l2),
            expose_chunks: t.v4_expose_chunks.or(cfg.v4_expose_chunks),
            expose_callees: t.v4_expose_callees.or(cfg.v4_expose_callees),
            expose_cert1: t.v4_expose_cert1.or(cfg.v4_expose_cert1),
            expose_cert2: t.v4_expose_cert2.or(cfg.v4_expose_cert2),
            private_imports: merge_dedup(&cfg.v4_private_imports, &t.v4_private_imports),
            module_prefix: t.v4_module_prefix.or_else(|| cfg.v4_module_prefix.clone()),
        };
        let v4_leak_model = t
            .v4_leak_model
            .or_else(|| cfg.v4_leak_model.clone())
            .unwrap_or_else(|| "erased".to_string());
        if !matches!(v4_leak_model.as_str(), "erased" | "traced") {
            bail!(
                "target #{idx} (`{}`) has invalid `v4_leak_model = \"{}\"` (expected `\"erased\"` or `\"traced\"`)",
                t.atom,
                v4_leak_model
            );
        }
        let v4_cert2_out = t
            .v4_cert2_out
            .or_else(|| cfg.v4_cert2_out.clone())
            .map(|p| resolve_rel(&out_dir, &p));
        if let Some(ref cert2_out) = v4_cert2_out
            && cert2_out.extension().and_then(|e| e.to_str()) != Some("lean")
        {
            bail!(
                "target #{idx} (`{}`) `v4_cert2_out` `{}` must have a `.lean` extension",
                t.atom,
                cert2_out.display()
            );
        }
        if v4 && !v4_atom_bridge && !v4_mode.is_synth_pipeline() {
            let eff_cert2 = v4_cert2_out
                .clone()
                .unwrap_or_else(|| v4_cert2_path_for(&out));
            if seen_synth_outs.contains(&eff_cert2) || !seen_outs.insert(eff_cert2.clone()) {
                bail!(
                    "duplicate output path `{}` in `{}`",
                    eff_cert2.display(),
                    config_path.display()
                );
            }
        }
        let v4_max_block_insns_explicit = t.v4_max_block_insns.or(cfg.v4_max_block_insns);
        let v4_max_block_insns = v4_max_block_insns_explicit.unwrap_or(if v4_atom_bridge {
            DEFAULT_V4_ATOM_BRIDGE_MAX_BLOCK_INSNS
        } else {
            0
        });
        let v4_wf_from_shards = t
            .v4_wf_from_shards
            .or(cfg.v4_wf_from_shards)
            .unwrap_or(false);
        let pure_policy = match t.emit_pure.or(cfg.emit_pure) {
            None => {
                if v2 {
                    PurePolicy::Disable
                } else {
                    PurePolicy::Auto
                }
            }
            Some(true) => PurePolicy::Require,
            Some(false) => PurePolicy::Disable,
        };
        let skeleton_out = t
            .skeleton_out
            .or_else(|| cfg.skeleton_out.clone())
            .map(|p| resolve_rel(&out_dir, &p));
        let emit_skeleton =
            t.emit_skeleton.or(cfg.emit_skeleton).unwrap_or(false) || skeleton_out.is_some();
        let dwarf_raw = t.dwarf.unwrap_or_else(|| cfg.dwarf.clone());
        let dwarf_paths: Vec<PathBuf> = dwarf_raw.iter().map(|p| resolve_rel(&base_dir, p)).collect();
        let layout_json = t
            .layout_json
            .or_else(|| cfg.layout_json.clone())
            .map(|p| resolve_rel(&base_dir, &p));

        let mut extra_imports = merge_dedup(&cfg.extra_imports, &t.extra_imports);
        let mut extra_opens = merge_dedup(&cfg.open, &t.open);
        let emit_lenses = if let Some(sl) = shared_lenses.as_mut() {
            // Collect per-target DWARF paths and struct specs into the shared crate lenses module.
            for dp in &dwarf_paths {
                if !sl.dwarf.iter().any(|x| x == dp) {
                    sl.dwarf.push(dp.clone());
                }
            }
            for sp in &t.struct_specs {
                if !sl.struct_specs.iter().any(|x| x == sp) {
                    sl.struct_specs.push(sp.clone());
                }
            }
            // Inject shared lenses import and namespace open (when distinct from target namespace).
            if !extra_imports.iter().any(|x| x == &sl.import_path) {
                extra_imports.push(sl.import_path.clone());
            }
            let target_ns = t
                .namespace
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(str::to_string)
                .or_else(|| crate::infer::infer_lean_module(&out).ok());
            if target_ns.as_deref() != Some(sl.namespace.as_str())
                && !extra_opens.iter().any(|x| x == &sl.namespace)
            {
                extra_opens.push(sl.namespace.clone());
            }
            // Suppress per-atom `emit_lenses` duplication unless explicitly opted in on this target.
            t.emit_lenses.unwrap_or(false)
        } else {
            t.emit_lenses.or(cfg.emit_lenses).unwrap_or(false)
        };

        let emit_monadic = t.emit_monadic.or(cfg.emit_monadic).unwrap_or(false);
        let typed_calls = t.typed_calls.or(cfg.typed_calls).unwrap_or(false);
        let emit_high =
            t.emit_high.or(cfg.emit_high).unwrap_or(false) || (typed_calls && emit_monadic);

        targets.push(ResolvedTarget {
            mode: t.mode.or(cfg.mode).unwrap_or(ConfigMode::Fn),
            atoms,
            atom: t.atom,
            atom_import: t.atom_import.or_else(|| cfg.atom_import.clone()),
            atom_expr: t.atom_expr,
            namespace: t.namespace,
            fn_name: t.fn_name,
            args: t.args.map(|v| v.join(",")),
            ret: t.ret.map(|v| v.join(",")),
            call_sigs: t.call_sigs.into_cli_strings(),
            indirect_sigs: t.indirect_sigs,
            dwarf_paths,
            no_dwarf: t.no_dwarf.or(cfg.no_dwarf).unwrap_or(false),
            extra_imports,
            extra_opens,
            max_callee_stack,
            allocas: t.allocas.join(","),
            max_block_insns: t.max_block_insns.or(cfg.max_block_insns).unwrap_or(64),
            v2,
            v4,
            v4_leak_model,
            v4_cert2_out,
            v4_max_block_insns,
            v4_max_block_insns_explicit,
            v4_wf_from_shards,
            v4_atom_bridge,
            v4_l2,
            v4_l2_materialize,
            v4_l2_store_coalesce,
            v4_no_tpidr,
            v4_emit_with,
            v4_max_callee_stack,
            v4_callee_stacks,
            v4_dead_offsets,
            v4_synth,
            pure_policy,
            emit_monadic,
            emit_high,
            typed_calls,
            emit_lenses,
            emit_skeleton,
            skeleton_out,
            dwarf_fn: t.dwarf_fn,
            names: t.names.map(|v| v.join(",")),
            layout_json,
            struct_specs: merge_dedup(&cfg.struct_specs, &t.struct_specs),
            param_structs: t.param_structs,
            shards,
            split_arms,
            max_arms,
            noreturn_syms: merge_dedup(&cfg.noreturn_syms, &t.noreturn_syms),
            entry_offset: t.entry_offset.unwrap_or(0),
            unreachable_blocks: t.unreachable_blocks,
            out,
        });
    }

    let mut equiv_targets = Vec::with_capacity(cfg.equiv_targets.len());

    for (idx, e) in cfg.equiv_targets.into_iter().enumerate() {
        let src_atoms_rel = e.src_atoms.or_else(|| cfg.atoms.clone()).ok_or_else(|| {
            anyhow::anyhow!(
                "equiv target #{idx} (`{}` vs `{}`) in `{}` is missing `src_atoms` (or top-level `atoms`)",
                e.src_atom,
                e.bin_atom,
                config_path.display()
            )
        })?;
        let bin_atoms_rel = e.bin_atoms.or_else(|| cfg.atoms.clone()).ok_or_else(|| {
            anyhow::anyhow!(
                "equiv target #{idx} (`{}` vs `{}`) in `{}` is missing `bin_atoms` (or top-level `atoms`)",
                e.src_atom,
                e.bin_atom,
                config_path.display()
            )
        })?;
        let src_atoms = resolve_rel(&base_dir, &src_atoms_rel);
        let bin_atoms = resolve_rel(&base_dir, &bin_atoms_rel);
        let out_rel = e.out.unwrap_or_else(|| {
            let stem_src = e
                .cert_name
                .as_deref()
                .or(e.bin_fn_name.as_deref())
                .unwrap_or(&e.bin_atom);
            PathBuf::from(default_equiv_out_filename(stem_src))
        });
        let out = resolve_rel(&out_dir, &out_rel);
        if out.extension().and_then(|ext| ext.to_str()) != Some("lean") {
            bail!(
                "equiv target #{idx} (`{}` vs `{}`) output `{}` must have a `.lean` extension",
                e.src_atom,
                e.bin_atom,
                out.display()
            );
        }
        if seen_synth_outs.contains(&out) || !seen_outs.insert(out.clone()) {
            bail!(
                "duplicate output path `{}` in `{}`",
                out.display(),
                config_path.display()
            );
        }

        // Auto-infer `src_decomp_import` / `bin_decomp_import` from sibling `[[fn]]` entries
        // in the same `decompile.toml` when omitted.
        let infer_from_fn = |atoms_p: &Path, atom_q: &str| -> Option<String> {
            targets
                .iter()
                .find(|t| t.atoms == atoms_p && t.atom == atom_q)
                .and_then(|t| crate::infer::infer_lean_module(&t.out).ok())
        };
        let src_decomp_import = e
            .src_decomp_import
            .or_else(|| infer_from_fn(&src_atoms, &e.src_atom));
        let bin_decomp_import = e
            .bin_decomp_import
            .or_else(|| infer_from_fn(&bin_atoms, &e.bin_atom));

        equiv_targets.push(ResolvedEquivTarget {
            src_atoms,
            src_atom: e.src_atom,
            bin_atoms,
            bin_atom: e.bin_atom,
            cert_name: e.cert_name,
            src_decomp_import,
            bin_decomp_import,
            src_fn_name: e.src_fn_name,
            bin_fn_name: e.bin_fn_name,
            namespace: e.namespace,
            z3_check: e.z3_check.unwrap_or(false),
            extra_imports: merge_dedup(&cfg.extra_imports, &e.extra_imports),
            extra_opens: merge_dedup(&cfg.open, &e.open),
            max_block_insns: default_max_block_insns,
            dwarf_paths: default_dwarf.clone(),
            no_dwarf: default_no_dwarf,
            noreturn_syms: merge_dedup(&cfg.noreturn_syms, &e.noreturn_syms),
            out,
        });
    }

    Ok(ResolvedBatch {
        base_dir,
        shared_lenses,
        targets,
        equiv_targets,
    })
}

/// Write `content` to `path` only when the file does not exist or its bytes differ, preserving
/// mtimes for unchanged generated modules so Lake skips redundant recompilation.
pub fn write_if_changed(path: &Path, content: &str) -> Result<bool> {
    if let Ok(existing) = fs::read_to_string(path)
        && existing == content
    {
        return Ok(false);
    }
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp = path.with_extension(format!("lean.tmp.{}", std::process::id()));
    fs::write(&tmp, content)?;
    fs::rename(&tmp, path)?;
    Ok(true)
}

/// Remove stale `Shard*.lean` / `Meta.lean` files under `<out_stem>/` when shard counts shrink
/// (`Some(active_shards)`) or a target switches from sharded to single-file (`None`).
pub fn cleanup_stale_shards(out_path: &Path, active_shards: Option<usize>) -> Result<()> {
    let shard_dir = out_path.with_extension("");
    if !shard_dir.is_dir() {
        return Ok(());
    }
    let entries = fs::read_dir(&shard_dir)?;
    for entry in entries {
        let entry = entry?;
        let fname = entry.file_name();
        let Some(name) = fname.to_str() else { continue };
        let stale = match active_shards {
            None => name == "Meta.lean" || (name.starts_with("Shard") && name.ends_with(".lean")),
            Some(k) => name
                .strip_prefix("Shard")
                .and_then(|s| s.strip_suffix(".lean"))
                .is_some_and(|rest| rest.parse::<usize>().is_ok_and(|j| j >= k)),
        };
        if stale {
            let _ = fs::remove_file(entry.path());
        }
    }
    if active_shards.is_none() {
        let _ = fs::remove_dir(&shard_dir);
    }
    Ok(())
}

/// Derive the default ProofLib V4 Cert 2 module path for `out_path` (`<Stem>Cert2.lean`).
pub fn v4_cert2_path_for(out_path: &Path) -> PathBuf {
    let stem = out_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("V4");
    out_path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .join(format!("{stem}Cert2.lean"))
}

/// Atomically write the sorted list of generated output paths (relative to `base_dir`, `/`
/// separators, one per line) for Lake trace tracking and stale-file cleanup.
pub fn write_out_manifest(
    manifest_path: &Path,
    base_dir: &Path,
    outputs: &[PathBuf],
) -> Result<()> {
    let norm_base = normalize_path(base_dir);
    let mut rels: BTreeSet<String> = BTreeSet::new();
    for out in outputs {
        let norm_out = normalize_path(out);
        let rel = norm_out
            .strip_prefix(&norm_base)
            .unwrap_or(&norm_out)
            .to_string_lossy()
            .replace('\\', "/");
        rels.insert(rel);
    }
    let mut body = String::new();
    for r in rels {
        body.push_str(&r);
        body.push('\n');
    }
    if let Some(parent) = manifest_path.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp = manifest_path.with_extension(format!("tmp.{}", std::process::id()));
    fs::write(&tmp, body)?;
    fs::rename(&tmp, manifest_path)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_minimal_config_with_defaults() {
        let toml_src = r#"
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
open = ["CaseStudies.Widget"]

[[fn]]
atom = "foo"
out = "FooDecomp.lean"

[[fn]]
atom = "bar_baz"
fn_name = "barBaz"
args = ["x0", "x1"]
ret = []
shards = 4
max_block_insns = 128
emit_pure = false
open = ["Extra.Ns"]
"#;
        let cfg: DecompileConfig = toml::from_str(toml_src).unwrap();
        let batch = resolve_config(
            cfg,
            Path::new("CaseStudies/Widget/Proofs/Build/decompile.toml"),
            None,
        )
        .unwrap();
        assert_eq!(batch.base_dir, PathBuf::from("CaseStudies/Widget"));
        assert_eq!(batch.targets.len(), 2);

        let t0 = &batch.targets[0];
        assert_eq!(t0.atoms, PathBuf::from("CaseStudies/Widget/Generated/WidgetAtoms.lean"));
        assert_eq!(t0.out, PathBuf::from("CaseStudies/Widget/Generated/FooDecomp.lean"));
        assert_eq!(t0.extra_opens, vec!["CaseStudies.Widget"]);
        assert_eq!(t0.pure_policy, PurePolicy::Auto);
        assert_eq!(t0.shards, 1);

        let t1 = &batch.targets[1];
        assert_eq!(t1.out, PathBuf::from("CaseStudies/Widget/Generated/BarBazDecomp.lean"));
        assert_eq!(t1.args.as_deref(), Some("x0,x1"));
        assert_eq!(t1.ret.as_deref(), Some(""));
        assert_eq!(t1.shards, 4);
        assert_eq!(t1.max_block_insns, 128);
        assert_eq!(t1.pure_policy, PurePolicy::Disable);
        assert_eq!(t1.extra_opens, vec!["CaseStudies.Widget", "Extra.Ns"]);
    }

    #[test]
    fn reject_unknown_toml_fields() {
        let bad = r#"
atoms = "Generated/WidgetAtoms.lean"
[[fn]]
atom = "foo"
bogus_key = true
"#;
        assert!(toml::from_str::<DecompileConfig>(bad).is_err());
    }

    #[test]
    fn reject_duplicate_outputs() {
        let dup = r#"
atoms = "Generated/WidgetAtoms.lean"
[[fn]]
atom = "foo"
out = "SameDecomp.lean"
[[fn]]
atom = "bar"
out = "SameDecomp.lean"
"#;
        let cfg: DecompileConfig = toml::from_str(dup).unwrap();
        let err = resolve_config(cfg, Path::new("decompile.toml"), None).unwrap_err();
        assert!(err.to_string().contains("duplicate output path"));
    }

    #[test]
    fn default_out_filename_formats_camel() {
        assert_eq!(default_out_filename("memmove"), "MemmoveDecomp.lean");
        assert_eq!(default_out_filename("write_mantissa_long"), "WriteMantissaLongDecomp.lean");
        assert_eq!(default_out_filename("writeMantissaLong"), "WriteMantissaLongDecomp.lean");
        assert_eq!(default_out_filename("fooAtom"), "FooDecomp.lean");
    }

    #[test]
    fn write_if_changed_and_stale_shard_cleanup() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("../target/test_cfg_cleanup_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let out = dir.join("FooDecomp.lean");
        assert!(write_if_changed(&out, "-- v1\n").unwrap());
        assert!(!write_if_changed(&out, "-- v1\n").unwrap());
        assert!(write_if_changed(&out, "-- v2\n").unwrap());

        let sdir = dir.join("FooDecomp");
        fs::create_dir_all(&sdir).unwrap();
        fs::write(sdir.join("Meta.lean"), "m").unwrap();
        for i in 0..4 {
            fs::write(sdir.join(format!("Shard{}.lean", i)), "s").unwrap();
        }
        cleanup_stale_shards(&out, Some(2)).unwrap();
        assert!(sdir.join("Meta.lean").exists());
        assert!(sdir.join("Shard0.lean").exists());
        assert!(sdir.join("Shard1.lean").exists());
        assert!(!sdir.join("Shard2.lean").exists());
        assert!(!sdir.join("Shard3.lean").exists());

        cleanup_stale_shards(&out, None).unwrap();
        assert!(!sdir.exists());

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn parse_equiv_targets_with_fn_targets_and_defaults() {
        let toml_src = r#"
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
open = ["CaseStudies.Widget"]

[[fn]]
atom = "foo_o0"
out = "FooO0Decomp.lean"

[[fn]]
atom = "foo_o2"
out = "FooO2Decomp.lean"

[[equiv]]
src_atom = "foo_o0"
bin_atom = "foo_o2"
cert_name = "fooEquiv"
z3_check = true

[[equiv]]
src_atoms = "Generated/RefAtoms.lean"
src_atom = "bar_ref"
bin_atom = "bar_opt"
src_decomp_import = "CaseStudies.Widget.Generated.BarRefDecomp"
bin_decomp_import = "CaseStudies.Widget.Generated.BarOptDecomp"
src_fn_name = "barRef"
bin_fn_name = "barOpt"
namespace = "CaseStudies.Widget.Generated.BarEquiv"
out = "BarCustomEquiv.lean"
"#;
        let cfg: DecompileConfig = toml::from_str(toml_src).unwrap();
        let batch = resolve_config(
            cfg,
            Path::new("CaseStudies/Widget/Proofs/Build/decompile.toml"),
            None,
        )
        .unwrap();
        assert_eq!(batch.targets.len(), 2);
        assert_eq!(batch.equiv_targets.len(), 2);

        let e0 = &batch.equiv_targets[0];
        assert_eq!(
            e0.src_atoms,
            PathBuf::from("CaseStudies/Widget/Generated/WidgetAtoms.lean")
        );
        assert_eq!(
            e0.bin_atoms,
            PathBuf::from("CaseStudies/Widget/Generated/WidgetAtoms.lean")
        );
        assert_eq!(
            e0.out,
            PathBuf::from("CaseStudies/Widget/Generated/FooEquiv.lean")
        );
        assert!(e0.z3_check);
        assert_eq!(
            e0.src_decomp_import.as_deref(),
            Some("CaseStudies.Widget.Generated.FooO0Decomp")
        );
        assert_eq!(
            e0.bin_decomp_import.as_deref(),
            Some("CaseStudies.Widget.Generated.FooO2Decomp")
        );

        let e1 = &batch.equiv_targets[1];
        assert_eq!(
            e1.src_atoms,
            PathBuf::from("CaseStudies/Widget/Generated/RefAtoms.lean")
        );
        assert_eq!(
            e1.out,
            PathBuf::from("CaseStudies/Widget/Generated/BarCustomEquiv.lean")
        );
        assert!(!e1.z3_check);
        assert_eq!(e1.src_fn_name.as_deref(), Some("barRef"));
        assert_eq!(e1.bin_fn_name.as_deref(), Some("barOpt"));
        assert_eq!(
            e1.namespace.as_deref(),
            Some("CaseStudies.Widget.Generated.BarEquiv")
        );
        assert!(batch.shared_lenses.is_none());
    }

    #[test]
    fn parse_shared_lenses_propagates_imports_opens_and_suppresses_per_atom_lenses() {
        let toml_src = r#"
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
dwarf = ["Build/widget.elf"]
layout_json = "Build/layout.json"
struct_specs = ["Header(8):ver@0:u32,len@4:u32"]
extra_imports = ["CaseStudies.Widget.Common"]
open = ["CaseStudies.Widget"]
emit_lenses = true
shared_lenses = "WidgetLenses.lean"

[[fn]]
atom = "foo"
out = "FooDecomp.lean"
struct_specs = ["Footer(8):crc@0:u64"]

[[fn]]
atom = "bar"
out = "BarDecomp.lean"
emit_lenses = true
namespace = "CaseStudies.Widget.Generated.WidgetLenses"
"#;
        let cfg: DecompileConfig = toml::from_str(toml_src).unwrap();
        let batch = resolve_config(
            cfg,
            Path::new("CaseStudies/Widget/Proofs/Build/decompile.toml"),
            None,
        )
        .unwrap();

        let sl = batch.shared_lenses.as_ref().expect("shared_lenses should be resolved");
        assert_eq!(
            sl.out,
            PathBuf::from("CaseStudies/Widget/Generated/WidgetLenses.lean")
        );
        assert_eq!(sl.import_path, "CaseStudies.Widget.Generated.WidgetLenses");
        assert_eq!(sl.namespace, "CaseStudies.Widget.Generated.WidgetLenses");
        assert_eq!(
            sl.dwarf,
            vec![PathBuf::from("CaseStudies/Widget/Build/widget.elf")]
        );
        assert!(!sl.no_dwarf);
        assert_eq!(
            sl.layout_json,
            Some(PathBuf::from("CaseStudies/Widget/Build/layout.json"))
        );
        assert_eq!(
            sl.struct_specs,
            vec![
                "Header(8):ver@0:u32,len@4:u32".to_string(),
                "Footer(8):crc@0:u64".to_string()
            ]
        );
        assert_eq!(sl.extra_imports, vec!["CaseStudies.Widget.Common"]);

        // First target gets shared_lenses import & open, and per-atom `emit_lenses` is suppressed
        // despite top-level `emit_lenses = true`.
        let t0 = &batch.targets[0];
        assert!(
            t0.extra_imports
                .contains(&"CaseStudies.Widget.Generated.WidgetLenses".to_string())
        );
        assert!(
            t0.extra_opens
                .contains(&"CaseStudies.Widget.Generated.WidgetLenses".to_string())
        );
        assert!(!t0.emit_lenses);

        // Second target explicitly opts into `emit_lenses = true` and shares the same namespace,
        // so `extra_opens` does not redundantly open its own namespace.
        let t1 = &batch.targets[1];
        assert!(
            t1.extra_imports
                .contains(&"CaseStudies.Widget.Generated.WidgetLenses".to_string())
        );
        assert!(
            !t1.extra_opens
                .contains(&"CaseStudies.Widget.Generated.WidgetLenses".to_string())
        );
        assert!(t1.emit_lenses);
    }

    #[test]
    fn shared_lenses_namespace_override_and_collision_rejection() {
        let toml_ns = r#"
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
shared_lenses = "CrateLenses.lean"
shared_lenses_namespace = "CaseStudies.Widget.Types"

[[fn]]
atom = "foo"
out = "FooDecomp.lean"
"#;
        let cfg: DecompileConfig = toml::from_str(toml_ns).unwrap();
        let batch = resolve_config(
            cfg,
            Path::new("CaseStudies/Widget/Proofs/Build/decompile.toml"),
            None,
        )
        .unwrap();
        let sl = batch.shared_lenses.as_ref().unwrap();
        assert_eq!(sl.import_path, "CaseStudies.Widget.Generated.CrateLenses");
        assert_eq!(sl.namespace, "CaseStudies.Widget.Types");
        assert_eq!(
            batch.targets[0].extra_imports,
            vec!["CaseStudies.Widget.Generated.CrateLenses"]
        );
        assert_eq!(batch.targets[0].extra_opens, vec!["CaseStudies.Widget.Types"]);

        // Colliding `[[fn]]` output path with `shared_lenses` is rejected.
        let dup_fn = r#"
atoms = "Generated/WidgetAtoms.lean"
shared_lenses = "CrateLenses.lean"
[[fn]]
atom = "foo"
out = "CrateLenses.lean"
"#;
        let err = resolve_config(
            toml::from_str(dup_fn).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("duplicate output path"));

        // Colliding `[[equiv]]` output path with `shared_lenses` is rejected.
        let dup_equiv = r#"
atoms = "Generated/WidgetAtoms.lean"
shared_lenses = "CrateLenses.lean"
[[equiv]]
src_atom = "foo_o0"
bin_atom = "foo_o2"
out = "CrateLenses.lean"
"#;
        let err = resolve_config(
            toml::from_str(dup_equiv).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("duplicate output path"));

        // Non-`.lean` extension on `shared_lenses` is rejected.
        let bad_ext = r#"
atoms = "Generated/WidgetAtoms.lean"
shared_lenses = "CrateLenses.txt"
[[fn]]
atom = "foo"
"#;
        let err = resolve_config(
            toml::from_str(bad_ext).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("must have a `.lean` extension"));
    }

    #[test]
    fn parse_noreturn_syms_merges_top_level_and_per_target() {
        let toml_str = r#"
atoms = "Generated/WidgetAtoms.lean"
noreturn_syms = ["custom_abort", "shared_panic"]

[[fn]]
atom = "foo"
noreturn_syms = ["shared_panic", "foo_trap"]

[[equiv]]
src_atom = "foo_o0"
bin_atom = "foo_o2"
noreturn_syms = ["equiv_trap"]
"#;
        let cfg: DecompileConfig = toml::from_str(toml_str).unwrap();
        let batch = resolve_config(cfg, Path::new("decompile.toml"), None).unwrap();
        assert_eq!(
            batch.targets[0].noreturn_syms,
            vec!["custom_abort", "shared_panic", "foo_trap"]
        );
        assert_eq!(
            batch.equiv_targets[0].noreturn_syms,
            vec!["custom_abort", "shared_panic", "equiv_trap"]
        );
    }

    #[test]
    fn parse_args_and_ret_accepts_array_and_string_forms() {
        let toml_str = r#"
atoms = "Generated/WidgetAtoms.lean"

[[fn]]
atom = "alpha_arr"
args = ["x8", "x0", "x1"]
ret = []

[[fn]]
atom = "alpha_str"
args = "x8, x0, x1"
ret = ""

[[fn]]
atom = "beta_str"
args = "x0"
ret = "x0, x1"
"#;
        let cfg: DecompileConfig = toml::from_str(toml_str).unwrap();
        let batch = resolve_config(cfg, Path::new("decompile.toml"), None).unwrap();
        assert_eq!(batch.targets[0].args.as_deref(), Some("x8,x0,x1"));
        assert_eq!(batch.targets[0].ret.as_deref(), Some(""));
        assert_eq!(batch.targets[1].args.as_deref(), Some("x8,x0,x1"));
        assert_eq!(batch.targets[1].ret.as_deref(), Some(""));
        assert_eq!(batch.targets[2].args.as_deref(), Some("x0"));
        assert_eq!(batch.targets[2].ret.as_deref(), Some("x0,x1"));
    }

    #[test]
    fn parse_entry_offset_and_unreachable_blocks() {
        let toml_str = r#"
atoms = "Generated/WidgetAtoms.lean"

[[fn]]
atom = "merged_helper"
entry_offset = 20
unreachable_blocks = [3, 5]
"#;
        let cfg: DecompileConfig = toml::from_str(toml_str).unwrap();
        let batch = resolve_config(cfg, Path::new("decompile.toml"), None).unwrap();
        assert_eq!(batch.targets[0].entry_offset, 20);
        assert_eq!(batch.targets[0].unreachable_blocks, vec![3, 5]);
    }

    #[test]
    fn parse_split_arms_and_max_arms_toml_options() {
        let toml_str = r#"
base_dir = "../.."
out_dir = "Generated"
atoms = "Generated/WidgetAtoms.lean"
split_arms = true
max_arms = 6

[[fn]]
atom = "dispatch_auto"
out = "DispatchAutoDecomp.lean"

[[fn]]
atom = "dispatch_custom"
out = "DispatchCustomDecomp.lean"
split_arms = "CustomArms"
max_arms = 3

[[fn]]
atom = "dispatch_off"
out = "DispatchOffDecomp.lean"
split_arms = false
"#;
        let cfg: DecompileConfig = toml::from_str(toml_str).unwrap();
        let batch = resolve_config(
            cfg,
            Path::new("CaseStudies/Widget/Proofs/Build/decompile.toml"),
            None,
        )
        .unwrap();
        assert_eq!(
            batch.targets[0].split_arms.as_deref(),
            Some(Path::new("CaseStudies/Widget/Generated/DispatchAutoArms"))
        );
        assert_eq!(batch.targets[0].max_arms, 6);
        assert_eq!(
            batch.targets[1].split_arms.as_deref(),
            Some(Path::new("CaseStudies/Widget/Generated/CustomArms"))
        );
        assert_eq!(batch.targets[1].max_arms, 3);
        assert_eq!(batch.targets[2].split_arms, None);
        assert_eq!(batch.targets[2].max_arms, 6);

        let bad_toml = r#"
atoms = "Generated/WidgetAtoms.lean"
[[fn]]
atom = "bad"
max_arms = 0
"#;
        let err = resolve_config(
            toml::from_str(bad_toml).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("max_arms = 0"));
    }

    #[test]
    fn parse_typed_calls_default_and_per_fn_override() {
        let toml_str = r#"
atoms = "Generated/WidgetAtoms.lean"
emit_high = true
typed_calls = true

[[fn]]
atom = "inherit_on"

[[fn]]
atom = "override_off"
typed_calls = false
"#;
        let cfg: DecompileConfig = toml::from_str(toml_str).unwrap();
        let batch = resolve_config(cfg, Path::new("decompile.toml"), None).unwrap();
        assert!(batch.targets[0].typed_calls);
        assert!(!batch.targets[1].typed_calls);
    }

    #[test]
    fn typed_calls_with_emit_monadic_implies_emit_high() {
        let toml_str = r#"
atoms = "Generated/WidgetAtoms.lean"
emit_monadic = true
typed_calls = true

[[fn]]
atom = "monadic_typed"

[[fn]]
atom = "monadic_untyped"
typed_calls = false
"#;
        let cfg: DecompileConfig = toml::from_str(toml_str).unwrap();
        let batch = resolve_config(cfg, Path::new("decompile.toml"), None).unwrap();
        assert!(batch.targets[0].emit_monadic);
        assert!(batch.targets[0].typed_calls);
        assert!(
            batch.targets[0].emit_high,
            "typed_calls = true with emit_monadic = true must imply emit_high = true"
        );
        assert!(batch.targets[1].emit_monadic);
        assert!(!batch.targets[1].typed_calls);
        assert!(!batch.targets[1].emit_high);
    }

    #[test]
    fn parse_v4_config_defaults_overrides_and_validation() {
        let toml_str = r#"
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
v4 = true
v4_leak_model = "traced"
v4_max_block_insns = 48
v4_wf_from_shards = true

[[fn]]
atom = "inherit_v4"
out = "InheritV4.lean"

[[fn]]
atom = "override_v4"
out = "OverrideV4.lean"
v4_leak_model = "erased"
v4_cert2_out = "CustomCert2.lean"
v4_max_block_insns = 0
v4_wf_from_shards = false

[[fn]]
atom = "override_v2_only"
v4 = false
v2 = true
"#;
        let cfg: DecompileConfig = toml::from_str(toml_str).unwrap();
        let batch = resolve_config(cfg, Path::new("decompile.toml"), None).unwrap();
        assert!(batch.targets[0].v4);
        assert_eq!(batch.targets[0].v4_leak_model, "traced");
        assert_eq!(batch.targets[0].v4_cert2_out, None);
        assert_eq!(batch.targets[0].v4_max_block_insns, 48);
        assert!(batch.targets[0].v4_wf_from_shards);

        assert!(batch.targets[1].v4);
        assert_eq!(batch.targets[1].v4_leak_model, "erased");
        assert_eq!(
            batch.targets[1].v4_cert2_out.as_deref(),
            Some(Path::new("Generated/CustomCert2.lean"))
        );
        assert_eq!(batch.targets[1].v4_max_block_insns, 0);
        assert!(!batch.targets[1].v4_wf_from_shards);

        assert!(!batch.targets[2].v4);
        assert!(batch.targets[2].v2);

        let bad_toml = r#"
atoms = "Generated/WidgetAtoms.lean"
v4 = true
v4_leak_model = "bogus"
[[fn]]
atom = "bad_leak"
"#;
        let err = resolve_config(
            toml::from_str(bad_toml).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("v4_leak_model"));

        let bad_ext_toml = r#"
atoms = "Generated/WidgetAtoms.lean"
v4 = true
[[fn]]
atom = "bad_ext"
v4_cert2_out = "BadCert2.txt"
"#;
        let err = resolve_config(
            toml::from_str(bad_ext_toml).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains(".lean"));

        let dup_top_cert2_toml = r#"
atoms = "Generated/WidgetAtoms.lean"
v4 = true
v4_cert2_out = "SharedCert2.lean"
[[fn]]
atom = "fn_a"
out = "FnA.lean"
[[fn]]
atom = "fn_b"
out = "FnB.lean"
"#;
        let err = resolve_config(
            toml::from_str(dup_top_cert2_toml).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("duplicate output path"));

        let implicit_collision_toml = r#"
atoms = "Generated/WidgetAtoms.lean"
v4 = true
[[fn]]
atom = "fn_a"
out = "FnA.lean"
[[fn]]
atom = "fn_b"
out = "FnACert2.lean"
"#;
        let err = resolve_config(
            toml::from_str(implicit_collision_toml).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("duplicate output path"));
    }

    #[test]
    fn parse_v4_atom_bridge_config_defaults_overrides_and_validation() {
        let toml_str = r#"
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
v4_atom_bridge = true
v4_no_tpidr = true
v4_emit_with = true
v4_max_callee_stack = 64
v4_callee_stacks = ["helper_a:32"]
v4_dead_offsets = [0x100]

[[fn]]
atom = "inherit_ab"
out = "InheritAb.lean"

[[fn]]
atom = "override_ab"
out = "OverrideAb.lean"
v4_l2 = false
v4_no_tpidr = false
v4_emit_with = false
v4_max_callee_stack = 128
v4_callee_stacks = ["helper_b:96"]
v4_dead_offsets = [0x200]

[[fn]]
atom = "no_cert2_collision"
out = "InheritAbCert2.lean"
"#;
        let cfg: DecompileConfig = toml::from_str(toml_str).unwrap();
        let batch = resolve_config(cfg, Path::new("decompile.toml"), None).unwrap();
        assert!(batch.targets[0].v4);
        assert!(batch.targets[0].v4_atom_bridge);
        assert!(batch.targets[0].v4_l2);
        assert!(batch.targets[0].v4_no_tpidr);
        assert!(batch.targets[0].v4_emit_with);
        assert_eq!(
            batch.targets[0].v4_max_block_insns,
            DEFAULT_V4_ATOM_BRIDGE_MAX_BLOCK_INSNS
        );
        assert_eq!(batch.targets[0].v4_max_callee_stack, Some(64));
        assert_eq!(batch.targets[0].v4_callee_stacks, vec!["helper_a:32"]);
        assert_eq!(batch.targets[0].v4_dead_offsets, vec![0x100]);

        assert!(batch.targets[1].v4);
        assert!(batch.targets[1].v4_atom_bridge);
        assert!(!batch.targets[1].v4_l2);
        assert!(!batch.targets[1].v4_no_tpidr);
        assert!(!batch.targets[1].v4_emit_with);
        assert_eq!(batch.targets[1].v4_max_callee_stack, Some(128));
        assert_eq!(
            batch.targets[1].v4_callee_stacks,
            vec!["helper_a:32", "helper_b:96"]
        );
        assert_eq!(batch.targets[1].v4_dead_offsets, vec![0x100, 0x200]);

        // Unaligned `v4_max_callee_stack` must fail.
        let bad_stack = r#"
atoms = "Generated/WidgetAtoms.lean"
v4_atom_bridge = true
v4_max_callee_stack = 24
[[fn]]
atom = "bad"
"#;
        let err = resolve_config(
            toml::from_str(bad_stack).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("v4_max_callee_stack"));

        // Unaligned `v4_dead_offsets` must fail.
        let bad_dead = r#"
atoms = "Generated/WidgetAtoms.lean"
v4_atom_bridge = true
[[fn]]
atom = "bad"
v4_dead_offsets = [0x12]
"#;
        let err = resolve_config(
            toml::from_str(bad_dead).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("v4_dead_offsets"));
    }

    #[test]
    fn parse_v4_atom_bridge_max_block_insns_default_and_explicit_zero_opt_out() {
        let toml_str = r#"
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
v4_atom_bridge = true

[[fn]]
atom = "default_cap"
out = "DefaultCap.lean"

[[fn]]
atom = "explicit_zero"
out = "ExplicitZero.lean"
v4_max_block_insns = 0

[[fn]]
atom = "explicit_tight"
out = "ExplicitTight.lean"
v4_max_block_insns = 16

[[fn]]
atom = "plain_v4_default"
out = "PlainV4.lean"
v4 = true
v4_atom_bridge = false
"#;
        let cfg: DecompileConfig = toml::from_str(toml_str).unwrap();
        let batch = resolve_config(cfg, Path::new("decompile.toml"), None).unwrap();
        assert_eq!(
            batch.targets[0].v4_max_block_insns,
            DEFAULT_V4_ATOM_BRIDGE_MAX_BLOCK_INSNS
        );
        assert_eq!(batch.targets[0].v4_max_block_insns_explicit, None);
        assert_eq!(batch.targets[1].v4_max_block_insns, 0);
        assert_eq!(batch.targets[1].v4_max_block_insns_explicit, Some(0));
        assert_eq!(batch.targets[2].v4_max_block_insns, 16);
        assert_eq!(batch.targets[2].v4_max_block_insns_explicit, Some(16));
        assert_eq!(batch.targets[3].v4_max_block_insns, 0);
        assert_eq!(batch.targets[3].v4_max_block_insns_explicit, None);

        // Top-level explicit `v4_max_block_insns = 0` opts out all inheriting targets.
        let top_zero_toml = r#"
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"
v4_atom_bridge = true
v4_max_block_insns = 0

[[fn]]
atom = "inherit_zero"
out = "InheritZero.lean"

[[fn]]
atom = "override_cap"
out = "OverrideCap.lean"
v4_max_block_insns = 24
"#;
        let cfg2: DecompileConfig = toml::from_str(top_zero_toml).unwrap();
        let batch2 = resolve_config(cfg2, Path::new("decompile.toml"), None).unwrap();
        assert_eq!(batch2.targets[0].v4_max_block_insns, 0);
        assert_eq!(batch2.targets[1].v4_max_block_insns, 24);
    }

    #[test]
    fn parse_v4_synth_grouped_and_validate_modes() {
        let toml_str = r#"
base_dir = "../.."
atoms = "Generated/AlphaAtoms.lean"
out_dir = "Generated"
v4_mode = "synth"
v4_cc_table = "myCcTable"
v4_module_prefix = "MyPkg"
v4_private_imports = ["MyPkg.PrivHelper"]
v4_cc_entries = [
  { id = 0, gpr_args = 2, gpr_rets = 1 },
  { id = 1, gpr_args = 1, gpr_rets = 0, invoke = true }
]

[[fn]]
atom = "fn_a"
out = "GroupedV4.lean"
v4_cc_id = 0
v4_frame_size = 32
v4_chunks = ["local:0:16", "saved:x29", "saved:x30"]
v4_bridge_kind = "tpidr_with"
v4_mask_dead_calls = [0x10]

[[fn]]
atom = "fn_b"
atoms = "Generated/BetaAtoms.lean"
out = "GroupedV4.lean"
v4_mode = "cps"
v4_cc_id = 0
v4_sym_callee_stacks = true
entry_offset = 4
v4_entry_arg_locs = ["x1"]
v4_entry_saved = ["x19:inReg"]

[[fn]]
atom = "fn_c"
out = "ConcreteV4.lean"
v4_mode = "concrete"
v4_concrete_placement = "Generated/BinPlacement.lean"
v4_emit_facts = true
"#;
        let cfg: DecompileConfig = toml::from_str(toml_str).unwrap();
        let batch = resolve_config(
            cfg,
            Path::new("Pkg/Proofs/Build/decompile.toml"),
            None,
        )
        .unwrap();
        assert_eq!(batch.targets.len(), 3);
        assert_eq!(batch.targets[0].v4_synth.mode, V4SynthMode::Synth);
        assert_eq!(batch.targets[1].v4_synth.mode, V4SynthMode::Cps);
        assert_eq!(batch.targets[2].v4_synth.mode, V4SynthMode::Concrete);
        assert_eq!(batch.targets[0].out, batch.targets[1].out);
        assert_eq!(
            batch.targets[2].v4_synth.concrete_placement,
            Some(PathBuf::from("Pkg/Generated/BinPlacement.lean"))
        );
        assert!(batch.targets[0].v4_l2);
        assert!(batch.targets[1].v4_synth.sym_callee_stacks);
        assert!(batch.targets[2].v4_synth.emit_facts);

        // Invalid `v4_mode` must fail.
        let bad_mode = r#"
atoms = "Generated/AlphaAtoms.lean"
[[fn]]
atom = "bad"
v4_mode = "bogus"
"#;
        let err = resolve_config(
            toml::from_str(bad_mode).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(format!("{err:#}").contains("v4_mode"));

        // Mixing `v4_mode = "vdec"` and `v4_mode = "synth"` on the same `out` must fail.
        let mixed = r#"
atoms = "Generated/AlphaAtoms.lean"
[[fn]]
atom = "a"
out = "Same.lean"
[[fn]]
atom = "b"
out = "Same.lean"
v4_mode = "synth"
"#;
        let err = resolve_config(
            toml::from_str(mixed).unwrap(),
            Path::new("decompile.toml"),
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("duplicate output path"));
    }

    #[test]
    fn parse_v4_synth_extended_reloc_and_slice_fields() {
        let toml_src = r#"
base_dir = "../.."
atoms = "Generated/AlphaAtoms.lean"
out_dir = "Generated"
v4_mode = "synth"

[[fn]]
atom = "widget_fn"
out = "WidgetV4.lean"
v4_cc_id = 0
v4_slice_prefix = 24
v4_got_pairs = [
  { sym_id = 1, target_kind = "sym", target_name = "widget_global" },
]
v4_tls_desc_refs = [
  { sym_id = 2, target_kind = "sym", target_name = "widget_tls", addend = 8 },
]
v4_ind_callees = [
  { off = 0x30, sym_id = 3, cc_id = 2, stack_need = 32 },
]
v4_jump_tables = [
  { off = 0x40, self_sym = 0, shift = 2, scrut_loc = "x0", arm_offsets = [0x44, 0x50] },
]
v4_block_undef_locs = [
  { off = 0x60, locs = ["x17"] },
]
"#;
        let cfg: DecompileConfig = toml::from_str(toml_src).unwrap();
        let batch = resolve_config(
            cfg,
            Path::new("Pkg/Proofs/Build/decompile.toml"),
            None,
        )
        .unwrap();
        assert_eq!(batch.targets.len(), 1);
        let vs = &batch.targets[0].v4_synth;
        assert_eq!(vs.slice_prefix, Some(24));
        assert_eq!(vs.got_pairs.len(), 1);
        assert_eq!(vs.got_pairs[0].sym_id, 1);
        assert_eq!(vs.got_pairs[0].target_name, "widget_global");
        assert_eq!(vs.tls_desc_refs.len(), 1);
        assert_eq!(vs.tls_desc_refs[0].sym_id, 2);
        assert_eq!(vs.tls_desc_refs[0].addend, 8);
        assert_eq!(vs.ind_callees.len(), 1);
        assert_eq!(vs.ind_callees[0].off, 0x30);
        assert_eq!(vs.ind_callees[0].stack_need, 32);
        assert_eq!(vs.jump_tables.len(), 1);
        assert_eq!(vs.jump_tables[0].off, 0x40);
        assert_eq!(vs.jump_tables[0].arm_offsets, vec![0x44, 0x50]);
        assert_eq!(vs.block_undef_locs.len(), 1);
        assert_eq!(vs.block_undef_locs[0].off, 0x60);
        assert_eq!(vs.block_undef_locs[0].locs, vec!["x17".to_string()]);
    }

    #[test]
    fn parse_v4_musl_mode_config_fields() {
        let toml_src = r#"
base_dir = "../.."
atoms = "Generated/AlphaAtoms.lean"
out_dir = "Generated"
v4_mode = "musl"

[[fn]]
atom = "widget_sys"
v4_atom_expr = "widgetSysViewAtom"
v4_append_atoms = ["widget_sys_tail"]
v4_skip_cert1 = true
out = "WidgetSysV4.lean"
v4_cc_id = 1
v4_reloc_renames = [
  { off = 0x10, sym = "helper_a" },
]
v4_musl_got_refs = [
  { sym_id = 10, got_page_sym = 11, target_kind = "sym", target_name = "global_fn", weak = true },
]
v4_musl_ind_calls = [
  { off = 0x20, cc_id = 2, stack_need = 16 },
]
v4_musl_svc_calls = [
  { off = 0x30, sym_id = 20, cc_id = 1, arg_locs = ["x8", "x0"], exiting = false },
]
"#;
        let cfg: DecompileConfig = toml::from_str(toml_src).unwrap();
        let batch = resolve_config(
            cfg,
            Path::new("Pkg/Proofs/Build/decompile.toml"),
            None,
        )
        .unwrap();
        assert_eq!(batch.targets.len(), 1);
        let vs = &batch.targets[0].v4_synth;
        assert_eq!(vs.mode, V4SynthMode::Musl);
        assert_eq!(vs.atom_expr.as_deref(), Some("widgetSysViewAtom"));
        assert_eq!(vs.append_atoms, vec!["widget_sys_tail".to_string()]);
        assert!(vs.skip_cert1);
        assert_eq!(vs.reloc_renames.len(), 1);
        assert_eq!(vs.reloc_renames[0].off, 0x10);
        assert_eq!(vs.reloc_renames[0].sym, "helper_a");
        assert_eq!(vs.musl_got_refs.len(), 1);
        assert_eq!(vs.musl_got_refs[0].sym_id, 10);
        assert_eq!(vs.musl_got_refs[0].got_page_sym, 11);
        assert!(vs.musl_got_refs[0].weak);
        assert_eq!(vs.musl_ind_calls.len(), 1);
        assert_eq!(vs.musl_ind_calls[0].stack_need, 16);
        assert_eq!(vs.musl_svc_calls.len(), 1);
        assert_eq!(vs.musl_svc_calls[0].sym_id, 20);
        assert!(!vs.musl_svc_calls[0].exiting);
    }
}
