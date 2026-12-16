// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Lean 4.35 `module` code generator for ProofLib V4 synthesized certificates across all three
//! bridge modes (`Arm64AtomBridge`, `Arm64AtomCps`, and concrete-ELF `ConcreteAtom`).
//!
//! Supports single-file modules, grouped multi-function modules (including mixed Arm64 + CPS
//! modules), inline-sharded single-file Arm64/CPS proofs, and multi-file sharded bundles
//! (`<Stem>/Meta.lean`, `<Stem>/Shard{i}.lean`, `<Out>.lean`) with Apache 2.0 headers,
//! `module`, `set_option autoImplicit false`, `set_option maxRecDepth 200000`, and zero
//! `maxHeartbeats` overrides.

use std::collections::HashSet;
use std::fmt::Write as _;

use super::ir::{
    AbiFlavor, Arm64AtomHints, ConcreteAtomHints, CpsAtomHints, FrameChunk, L2Hints, MuslAtomHints,
    Op, Term, V4Fn, fmt_lean_list,
};

const LEAN_APACHE_HEADER: &str = "\
/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the \"Apache 2.0\"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an \"AS IS\" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/
";

const MOD_ARM64_BRIDGE: &str = "ProofLib.Arm64.V4.Arm64AtomBridge";
const MOD_ARM64_CPS: &str = "ProofLib.Arm64.V4.Arm64AtomCps";
const MOD_L2_RAISE: &str = "ProofLib.Core.V4.L2.Raise";

const DEFAULT_OPENS: &[&str] = &["ProofLib.V4", "ProofLib.V4.L1", "ProofLib.Arm64.V4"];

// ============================================================================
// 1. Public Output & Configuration Types
// ============================================================================

/// One emitted Lean 4 source file relative to the caller's output root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedLeanFile {
    pub rel_path: String,
    pub content: String,
}

/// Shared module header metadata for an emitted Lean 4 V4 certificate file or shard bundle.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct EmitModuleHeader {
    pub module_prefix: String,
    pub out_rel_path: String,
    pub namespace: String,
    pub public_imports: Vec<String>,
    pub private_imports: Vec<String>,
    pub opens: Vec<String>,
}

/// Specification for masking dead relocation offsets out of an atom prior to Cert 1 checking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaskDeadCallsSpec {
    /// Explicit identifier for the masked `CodeAtom` definition (defaults to `<fn_name>_maskedAtom`).
    pub masked_atom_name: Option<String>,
    /// Optional helper function name (e.g. `"maskDeadCallsAtom"`). When `None`, emits an inline
    /// structure update `{ <atom> with relocs := <atom>.relocs.filter (fun r => ![...].contains r.offset) }`.
    pub helper_fn: Option<String>,
    /// Relocation byte offsets masked out of `atom.relocs`.
    pub dead_offsets: Vec<usize>,
}

/// Placement-generic lowering theorem variant emitted for an `Arm64AtomBridge` item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Arm64BridgeKind {
    #[default]
    None,
    Tpidr,
    TpidrWith,
    TpidrWithTailAlloc,
    NoTpidr,
}

/// Emission specification for one placement-generic `Arm64AtomBridge` function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmitArm64Item {
    pub fn_name: String,
    pub hints_name: Option<String>,
    pub l1_name: Option<String>,
    pub l2_name: Option<String>,
    pub chunks_name: Option<String>,
    pub callees_name: Option<String>,
    pub cert1_name: Option<String>,
    pub cert2_name: Option<String>,
    pub lower_name: Option<String>,
    pub atom_expr: String,
    pub cc_table_expr: String,
    pub cc_expr: String,
    pub max_callee_stack: u64,
    pub flavor: AbiFlavor,
    pub hints: Arm64AtomHints,
    pub l1: V4Fn,
    pub l2: Option<V4Fn>,
    pub l2_hints: Option<L2Hints>,
    pub mask_dead_calls: Option<MaskDeadCallsSpec>,
    pub expose_hints: bool,
    pub expose_l1: bool,
    pub expose_l2: bool,
    pub expose_chunks: bool,
    pub expose_callees: bool,
    pub expose_cert1: bool,
    pub expose_cert2: bool,
    pub emit_no_tpidr: bool,
    pub bridge_kind: Arm64BridgeKind,
    /// When `shards <= 1` and `inline_shards > 1`, splits `checkArm64Atom` into inline
    /// `checkArm64AtomHeaderFor` + `checkArm64AtomBlocksAux` slices folded within the same file.
    pub inline_shards: usize,
}

impl EmitArm64Item {
    pub fn hints_ident(&self) -> String {
        self.hints_name
            .clone()
            .unwrap_or_else(|| format!("{}_hints", self.fn_name))
    }

    pub fn l1_ident(&self) -> String {
        self.l1_name
            .clone()
            .unwrap_or_else(|| format!("{}_l1", self.fn_name))
    }

    pub fn l2_ident(&self) -> String {
        self.l2_name
            .clone()
            .unwrap_or_else(|| format!("{}_l2", self.fn_name))
    }

    pub fn chunks_ident(&self) -> String {
        self.chunks_name
            .clone()
            .unwrap_or_else(|| format!("{}_chunks", self.fn_name))
    }

    pub fn callees_ident(&self) -> String {
        self.callees_name
            .clone()
            .unwrap_or_else(|| format!("{}_callees", self.fn_name))
    }

    pub fn cert1_ident(&self) -> String {
        self.cert1_name
            .clone()
            .unwrap_or_else(|| format!("{}_cert1", self.fn_name))
    }

    pub fn cert2_ident(&self) -> String {
        self.cert2_name
            .clone()
            .unwrap_or_else(|| format!("{}_cert2", self.fn_name))
    }

    pub fn lower_ident(&self) -> String {
        self.lower_name
            .clone()
            .unwrap_or_else(|| format!("{}_lower", self.fn_name))
    }

    pub fn masked_atom_ident(&self) -> Option<String> {
        self.mask_dead_calls.as_ref().map(|m| {
            m.masked_atom_name
                .clone()
                .unwrap_or_else(|| format!("{}_maskedAtom", self.fn_name))
        })
    }

    pub fn effective_atom_expr(&self) -> String {
        self.masked_atom_ident()
            .unwrap_or_else(|| self.atom_expr.clone())
    }

    fn emit_chunks_def(&self) -> bool {
        self.expose_chunks || self.chunks_name.is_some()
    }

    fn emit_callees_def(&self) -> bool {
        self.expose_callees || self.callees_name.is_some()
    }

    fn l2_hints_expr(&self) -> String {
        match &self.l2_hints {
            Some(h) => format!("({})", h.fmt_lean()),
            None => "(L2.L2Hints.canonical .erased)".to_string(),
        }
    }

    fn has_local_allocas(&self) -> bool {
        self.hints
            .chunks
            .iter()
            .any(|c| matches!(c, FrameChunk::LocalAlloca { .. }))
    }

    fn has_tail_call(&self) -> bool {
        self.l1
            .blocks
            .iter()
            .any(|b| matches!(b.term, Term::TailCall(..) | Term::TailCallInd(..)))
    }
}

/// Emission specification for one CPS / exception-handling `Arm64AtomCps` function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmitCpsItem {
    pub fn_name: String,
    pub hints_name: Option<String>,
    pub l1_name: Option<String>,
    pub l2_name: Option<String>,
    pub cert1_name: Option<String>,
    pub cert2_name: Option<String>,
    pub sym_cert1_name: Option<String>,
    pub atom_expr: String,
    pub cc_table_expr: String,
    pub cc_expr: String,
    pub hints: CpsAtomHints,
    pub l1: V4Fn,
    pub l2: Option<V4Fn>,
    pub l2_hints: Option<L2Hints>,
    pub expose_hints: bool,
    pub expose_l1: bool,
    pub expose_l2: bool,
    pub expose_cert1: bool,
    pub expose_cert2: bool,
    /// When true, also emits a parameterized `checkCpsAtom` lifting theorem via
    /// `checkCpsAtom_mapCalleeStacks` so downstream proofs can instantiate symbolic callee stack
    /// bounds without re-running `decide +kernel`.
    pub emit_sym_callee_stacks: bool,
    /// Optional external `checkCpsAtom_mapCalleeStacks` theorem expression. When `None` and
    /// `emit_sym_callee_stacks` is true, emits a self-contained private helper once per module.
    pub sym_callee_stacks_helper: Option<String>,
    /// Optional inline sharding when `shards <= 1` and `inline_shards > 1`.
    pub inline_shards: usize,
}

impl EmitCpsItem {
    pub fn hints_ident(&self) -> String {
        self.hints_name
            .clone()
            .unwrap_or_else(|| format!("{}_hints", self.fn_name))
    }

    pub fn l1_ident(&self) -> String {
        self.l1_name
            .clone()
            .unwrap_or_else(|| format!("{}_l1", self.fn_name))
    }

    pub fn l2_ident(&self) -> String {
        self.l2_name
            .clone()
            .unwrap_or_else(|| format!("{}_l2", self.fn_name))
    }

    pub fn cert1_ident(&self) -> String {
        self.cert1_name
            .clone()
            .unwrap_or_else(|| format!("{}_cert1", self.fn_name))
    }

    pub fn cert2_ident(&self) -> String {
        self.cert2_name
            .clone()
            .unwrap_or_else(|| format!("{}_cert2", self.fn_name))
    }

    pub fn sym_cert1_ident(&self) -> String {
        self.sym_cert1_name
            .clone()
            .unwrap_or_else(|| format!("{}_cert1_sym", self.fn_name))
    }

    fn l2_hints_expr(&self) -> String {
        match &self.l2_hints {
            Some(h) => format!("({})", h.fmt_lean()),
            None => "(L2.L2Hints.canonical .erased)".to_string(),
        }
    }
}

/// Emission specification for one concrete-ELF `ConcreteAtom` function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmitConcreteItem {
    pub fn_name: String,
    pub hints_name: Option<String>,
    pub l1_name: Option<String>,
    pub l2_name: Option<String>,
    pub l2_hints_name: Option<String>,
    pub cert1_name: Option<String>,
    pub cert2_name: Option<String>,
    pub facts_name: Option<String>,
    pub atom_expr: String,
    pub placement_expr: String,
    pub cc_table_expr: String,
    pub cc_expr: String,
    /// Expression of type `SymId → BitVec 64` passed to `checkConcreteAtom` (defaults to
    /// `"(fun _ => 0#64)"` if empty).
    pub sym_addrs_expr: String,
    pub hints: ConcreteAtomHints,
    pub l1: V4Fn,
    pub l2: Option<V4Fn>,
    pub l2_hints: Option<L2Hints>,
    /// When true, emits `<fn>_facts` certifying `fnHasNoSyscall`, `fnHasTailCall`,
    /// `fnHasNonCustomExit`, empty L2 tables, and frame-chunk well-formedness.
    pub emit_facts: bool,
}

impl EmitConcreteItem {
    pub fn hints_ident(&self) -> String {
        self.hints_name
            .clone()
            .unwrap_or_else(|| format!("{}_hints", self.fn_name))
    }

    pub fn l1_ident(&self) -> String {
        self.l1_name
            .clone()
            .unwrap_or_else(|| format!("{}_l1", self.fn_name))
    }

    pub fn l2_ident(&self) -> String {
        self.l2_name
            .clone()
            .unwrap_or_else(|| format!("{}_l2", self.fn_name))
    }

    pub fn l2_hints_ident(&self) -> String {
        self.l2_hints_name
            .clone()
            .unwrap_or_else(|| format!("{}_l2Hints", self.fn_name))
    }

    pub fn cert1_ident(&self) -> String {
        self.cert1_name
            .clone()
            .unwrap_or_else(|| format!("{}_cert1", self.fn_name))
    }

    pub fn cert2_ident(&self) -> String {
        self.cert2_name
            .clone()
            .unwrap_or_else(|| format!("{}_cert2", self.fn_name))
    }

    pub fn facts_ident(&self) -> String {
        self.facts_name
            .clone()
            .unwrap_or_else(|| format!("{}_facts", self.fn_name))
    }

    fn sym_addrs_or_default(&self) -> &str {
        if self.sym_addrs_expr.trim().is_empty() {
            "(fun _ => 0#64)"
        } else {
            self.sym_addrs_expr.trim()
        }
    }
}

/// Emission specification for one extended syscall/GOT `MuslAtomHints` / `checkMuslAtom` function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmitMuslItem {
    pub fn_name: String,
    pub hints_name: Option<String>,
    pub l1_name: Option<String>,
    pub l2_name: Option<String>,
    pub cert1_name: Option<String>,
    pub cert2_name: Option<String>,
    pub atom_expr: String,
    pub cc_table_expr: String,
    pub hints: MuslAtomHints,
    pub l1: V4Fn,
    pub l2: Option<V4Fn>,
    pub l2_hints: Option<L2Hints>,
    pub expose_hints: bool,
    pub expose_l1: bool,
    pub expose_l2: bool,
    pub expose_cert1: bool,
    pub expose_cert2: bool,
    pub skip_cert1: bool,
}

impl EmitMuslItem {
    fn hints_ident(&self) -> String {
        self.hints_name
            .clone()
            .unwrap_or_else(|| format!("{}_hints", self.fn_name))
    }

    fn l1_ident(&self) -> String {
        self.l1_name
            .clone()
            .unwrap_or_else(|| format!("{}_l1", self.fn_name))
    }

    fn l2_ident(&self) -> String {
        self.l2_name
            .clone()
            .unwrap_or_else(|| format!("{}_l2", self.fn_name))
    }

    fn cert1_ident(&self) -> String {
        self.cert1_name
            .clone()
            .unwrap_or_else(|| format!("{}_cert1", self.fn_name))
    }

    fn cert2_ident(&self) -> String {
        self.cert2_name
            .clone()
            .unwrap_or_else(|| format!("{}_cert2", self.fn_name))
    }

    fn l2_hints_expr(&self) -> String {
        match &self.l2_hints {
            Some(h) if !h.rodata.is_empty() || !h.raw_table.is_empty() => h.fmt_lean(),
            _ => "L2.L2Hints.default".to_string(),
        }
    }
}

/// Tagged union of all supported V4 synthesized certificate items.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EmitItem {
    Arm64(EmitArm64Item),
    Cps(EmitCpsItem),
    Concrete(EmitConcreteItem),
    Musl(EmitMuslItem),
}

// ============================================================================
// 2. Shard Partitioning & Path / Module Naming Helpers
// ============================================================================

/// Partition `0..total` into contiguous non-empty `(start, len)` ranges with uniform chunk size
/// `ceil(total / shards)`. Never emits empty shards; returns an empty vec iff `total == 0`.
pub fn compute_shard_ranges(total: usize, shards: usize) -> Vec<(usize, usize)> {
    if total == 0 {
        return Vec::new();
    }
    let k = shards.max(1).min(total);
    let chunk = total.div_ceil(k);
    let mut ranges = Vec::with_capacity(k);
    let mut start = 0;
    while start < total {
        let len = (total - start).min(chunk);
        ranges.push((start, len));
        start += len;
    }
    ranges
}

fn normalize_rel_path(path: &str) -> String {
    let trimmed = path.trim().replace('\\', "/");
    let stripped = trimmed
        .strip_prefix("./")
        .unwrap_or(&trimmed)
        .trim_start_matches('/');
    stripped.to_string()
}

fn derive_stem_paths(header: &EmitModuleHeader) -> Result<(String, String, String), String> {
    let out_rel = normalize_rel_path(&header.out_rel_path);
    if out_rel.is_empty() {
        return Err("emit_v4_synth_module: out_rel_path must be non-empty".to_string());
    }
    let stem_rel = out_rel
        .strip_suffix(".lean")
        .unwrap_or(&out_rel)
        .to_string();
    if stem_rel.is_empty() {
        return Err("emit_v4_synth_module: out_rel_path must have a non-empty stem".to_string());
    }
    let stem_mod = stem_rel.replace('/', ".");
    let prefix = header.module_prefix.trim().trim_end_matches('.');
    let full_stem_mod = if prefix.is_empty() {
        stem_mod
    } else if prefix == stem_mod || prefix.ends_with(&format!(".{stem_mod}")) {
        prefix.to_string()
    } else if stem_mod.starts_with(&format!("{prefix}.")) {
        stem_mod
    } else {
        format!("{prefix}.{stem_mod}")
    };
    Ok((out_rel, stem_rel, full_stem_mod))
}

fn paren_if_compound(expr: &str) -> String {
    let s = expr.trim();
    if s.is_empty() {
        return "()".to_string();
    }
    if is_balanced_parenthesized(s) {
        return s.to_string();
    }
    if s.chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '\'' | '#'))
    {
        s.to_string()
    } else {
        format!("({s})")
    }
}

fn is_balanced_parenthesized(s: &str) -> bool {
    if !(s.starts_with('(') && s.ends_with(')')) {
        return false;
    }
    let mut depth = 0i32;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && idx + ch.len_utf8() < s.len() {
                    return false;
                }
                if depth < 0 {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

fn fmt_hex_nat_list(offs: &[usize]) -> String {
    if offs.is_empty() {
        "([] : List Nat)".to_string()
    } else {
        fmt_lean_list(offs, |o| format!("0x{o:x}"))
    }
}

fn dedup_preserve(items: impl IntoIterator<Item = String>) -> Vec<String> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for item in items {
        let s = item.trim().to_string();
        if !s.is_empty() && seen.insert(s.clone()) {
            out.push(s);
        }
    }
    out
}

fn write_module_preamble(
    out: &mut String,
    public_imports: &[String],
    private_imports: &[String],
    namespace: &str,
    opens: &[String],
) {
    out.push_str(LEAN_APACHE_HEADER);
    out.push('\n');
    out.push_str("-- Auto-generated by `arm64-decompile` V4 certificate synthesizer. Do not edit by hand.\n\n");
    out.push_str("module\n\n");

    let pub_dedup = dedup_preserve(public_imports.iter().cloned());
    let pub_set: HashSet<&str> = pub_dedup.iter().map(String::as_str).collect();
    let priv_dedup: Vec<String> = dedup_preserve(private_imports.iter().cloned())
        .into_iter()
        .filter(|m| !pub_set.contains(m.as_str()))
        .collect();

    for m in &pub_dedup {
        let _ = writeln!(out, "public import {m}");
    }
    if !pub_dedup.is_empty() && !priv_dedup.is_empty() {
        out.push('\n');
    }
    for m in &priv_dedup {
        let _ = writeln!(out, "import {m}");
    }

    out.push('\n');
    out.push_str("set_option autoImplicit false\n");
    out.push_str("set_option maxRecDepth 200000\n\n");

    let ns = namespace.trim();
    if !ns.is_empty() {
        let _ = writeln!(out, "namespace {ns}\n");
    }

    let open_tokens = dedup_preserve(
        DEFAULT_OPENS
            .iter()
            .map(|s| (*s).to_string())
            .chain(
                opens
                    .iter()
                    .flat_map(|line| line.split_whitespace().map(str::to_string)),
            ),
    );
    if !open_tokens.is_empty() {
        let _ = writeln!(out, "open {}\n", open_tokens.join(" "));
    }
}

fn write_module_footer(out: &mut String, namespace: &str) {
    let ns = namespace.trim();
    if !ns.is_empty() {
        let _ = writeln!(out, "end {ns}");
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DefVis {
    ExposePublic,
    Public,
    Private,
}

impl DefVis {
    fn kw(self) -> &'static str {
        match self {
            DefVis::ExposePublic => "@[expose] public def",
            DefVis::Public => "public def",
            DefVis::Private => "private def",
        }
    }
}

fn thm_vis(is_public: bool) -> &'static str {
    if is_public {
        "public theorem"
    } else {
        "private theorem"
    }
}

// ============================================================================
// 3. Validation & Import Requirements
// ============================================================================

fn validate_items(items: &[EmitItem]) -> Result<(), String> {
    if items.is_empty() {
        return Err("emit_v4_synth_module: items must be non-empty".to_string());
    }
    for item in items {
        match item {
            EmitItem::Arm64(a) => {
                if a.fn_name.trim().is_empty() {
                    return Err("EmitArm64Item: fn_name must be non-empty".to_string());
                }
                if a.hints.blocks.len() != a.l1.blocks.len() {
                    return Err(format!(
                        "EmitArm64Item `{}`: hints.blocks.len() ({}) != l1.blocks.len() ({})",
                        a.fn_name,
                        a.hints.blocks.len(),
                        a.l1.blocks.len()
                    ));
                }
                if a.bridge_kind != Arm64BridgeKind::None && a.flavor != AbiFlavor::Sysv {
                    return Err(format!(
                        "EmitArm64Item `{}`: Arm64AtomBridge lowering theorems currently require AbiFlavor::Sysv",
                        a.fn_name
                    ));
                }
                if a.bridge_kind == Arm64BridgeKind::NoTpidr && !a.hints.jump_tables_ext.is_empty()
                {
                    return Err(format!(
                        "EmitArm64Item `{}`: Arm64BridgeKind::NoTpidr does not support non-empty jump_tables_ext",
                        a.fn_name
                    ));
                }
            }
            EmitItem::Cps(c) => {
                if c.fn_name.trim().is_empty() {
                    return Err("EmitCpsItem: fn_name must be non-empty".to_string());
                }
                if c.hints.blocks.len() != c.l1.blocks.len() {
                    return Err(format!(
                        "EmitCpsItem `{}`: hints.blocks.len() ({}) != l1.blocks.len() ({})",
                        c.fn_name,
                        c.hints.blocks.len(),
                        c.l1.blocks.len()
                    ));
                }
            }
            EmitItem::Concrete(k) => {
                if k.fn_name.trim().is_empty() {
                    return Err("EmitConcreteItem: fn_name must be non-empty".to_string());
                }
                if k.hints.blocks.len() != k.l1.blocks.len() {
                    return Err(format!(
                        "EmitConcreteItem `{}`: hints.blocks.len() ({}) != l1.blocks.len() ({})",
                        k.fn_name,
                        k.hints.blocks.len(),
                        k.l1.blocks.len()
                    ));
                }
            }
            EmitItem::Musl(m) => {
                if m.fn_name.trim().is_empty() {
                    return Err("EmitMuslItem: fn_name must be non-empty".to_string());
                }
                if m.hints.blocks.len() != m.l1.blocks.len() {
                    return Err(format!(
                        "EmitMuslItem `{}`: hints.blocks.len() ({}) != l1.blocks.len() ({})",
                        m.fn_name,
                        m.hints.blocks.len(),
                        m.l1.blocks.len()
                    ));
                }
            }
        }
    }
    Ok(())
}

struct ModuleImportNeeds {
    has_arm64: bool,
    has_cps: bool,
    has_concrete: bool,
    needs_l2_public: bool,
    needs_l2_any: bool,
    needs_cps_sym_helper: bool,
}

fn analyze_imports(items: &[EmitItem]) -> ModuleImportNeeds {
    let mut needs = ModuleImportNeeds {
        has_arm64: false,
        has_cps: false,
        has_concrete: false,
        needs_l2_public: false,
        needs_l2_any: false,
        needs_cps_sym_helper: false,
    };
    for item in items {
        match item {
            EmitItem::Arm64(a) => {
                needs.has_arm64 = true;
                if a.l2.is_some() {
                    needs.needs_l2_any = true;
                    if a.expose_cert2
                        || (a.bridge_kind != Arm64BridgeKind::None
                            && a.l2_hints
                                .as_ref()
                                .is_some_and(|h| !h.rodata.is_empty() || !h.raw_table.is_empty()))
                    {
                        needs.needs_l2_public = true;
                    }
                }
            }
            EmitItem::Cps(c) => {
                needs.has_cps = true;
                if c.l2.is_some() {
                    needs.needs_l2_any = true;
                    if c.expose_cert2 {
                        needs.needs_l2_public = true;
                    }
                }
                if c.emit_sym_callee_stacks && c.sym_callee_stacks_helper.is_none() {
                    needs.needs_cps_sym_helper = true;
                }
            }
            EmitItem::Concrete(k) => {
                needs.has_concrete = true;
                if k.l2.is_some() {
                    needs.needs_l2_any = true;
                    needs.needs_l2_public = true;
                }
            }
            EmitItem::Musl(m) => {
                needs.has_arm64 = true;
                if m.l2.is_some() {
                    needs.needs_l2_any = true;
                    if m.expose_cert2 {
                        needs.needs_l2_public = true;
                    }
                }
            }
        }
    }
    needs
}

// ============================================================================
// 4. Arm64AtomBridge Emitters
// ============================================================================

fn emit_masked_atom_def(out: &mut String, item: &EmitArm64Item, vis: DefVis) {
    let Some(spec) = &item.mask_dead_calls else {
        return;
    };
    let name = item.masked_atom_ident().unwrap();
    let atom = paren_if_compound(&item.atom_expr);
    let offs = fmt_hex_nat_list(&spec.dead_offsets);
    match &spec.helper_fn {
        Some(helper) => {
            let _ = writeln!(
                out,
                "{} {name} : AtomSep.ObjLink.CodeAtom :=\n  {helper} {atom} {offs}\n",
                vis.kw()
            );
        }
        None => {
            let _ = writeln!(
                out,
                "{} {name} : AtomSep.ObjLink.CodeAtom :=\n  {{ {atom} with relocs := {atom}.relocs.filter (fun r => !{offs}.contains r.offset) }}\n",
                vis.kw()
            );
        }
    }
}

fn emit_arm64_defs_single(out: &mut String, item: &EmitArm64Item) {
    let has_bridge = item.bridge_kind != Arm64BridgeKind::None;
    let hints_in_pub_sig = item.expose_cert1;
    let l1_in_pub_sig = item.expose_cert1
        || (item.l2.is_some() && item.expose_cert2)
        || (item.l2.is_none() && has_bridge);
    let l2_in_pub_sig = item.expose_cert2 || has_bridge;

    let masked_vis = if item.expose_cert1 || has_bridge {
        DefVis::ExposePublic
    } else {
        DefVis::Private
    };
    emit_masked_atom_def(out, item, masked_vis);

    if item.emit_chunks_def() {
        let _ = writeln!(
            out,
            "@[expose] public def {} : List FrameChunk :=\n  {}\n",
            item.chunks_ident(),
            fmt_lean_list(&item.hints.chunks, |c| c.fmt_lean())
        );
    }
    if item.emit_callees_def() {
        let _ = writeln!(
            out,
            "@[expose] public def {} : List Arm64AtomCalleeDesc :=\n  {}\n",
            item.callees_ident(),
            fmt_lean_list(&item.hints.callees, |c| c.fmt_lean())
        );
    }

    let hints_vis = if item.expose_hints {
        DefVis::ExposePublic
    } else if hints_in_pub_sig {
        DefVis::Public
    } else {
        DefVis::Private
    };
    let _ = writeln!(
        out,
        "{} {} : Arm64AtomHints :=\n{}\n",
        hints_vis.kw(),
        item.hints_ident(),
        item.hints.fmt_lean()
    );

    let l1_vis = if item.expose_l1 {
        DefVis::ExposePublic
    } else if l1_in_pub_sig {
        DefVis::Public
    } else {
        DefVis::Private
    };
    let _ = writeln!(
        out,
        "{} {} : V4Fn :=\n{}\n",
        l1_vis.kw(),
        item.l1_ident(),
        item.l1.fmt_lean()
    );

    if let Some(l2) = &item.l2 {
        let l2_vis = if item.expose_l2 {
            DefVis::ExposePublic
        } else if l2_in_pub_sig {
            DefVis::Public
        } else {
            DefVis::Private
        };
        let _ = writeln!(
            out,
            "{} {} : V4Fn :=\n{}\n",
            l2_vis.kw(),
            item.l2_ident(),
            l2.fmt_lean()
        );
    }
}

fn emit_arm64_meta_defs(out: &mut String, item: &EmitArm64Item, ranges: &[(usize, usize)]) {
    emit_masked_atom_def(out, item, DefVis::ExposePublic);

    if item.emit_chunks_def() {
        let _ = writeln!(
            out,
            "@[expose] public def {} : List FrameChunk :=\n  {}\n",
            item.chunks_ident(),
            fmt_lean_list(&item.hints.chunks, |c| c.fmt_lean())
        );
    }
    if item.emit_callees_def() {
        let _ = writeln!(
            out,
            "@[expose] public def {} : List Arm64AtomCalleeDesc :=\n  {}\n",
            item.callees_ident(),
            fmt_lean_list(&item.hints.callees, |c| c.fmt_lean())
        );
    }

    let hints = item.hints_ident();
    let l1 = item.l1_ident();
    let _ = writeln!(
        out,
        "@[expose] public def {hints} : Arm64AtomHints :=\n{}\n",
        item.hints.fmt_lean()
    );
    let _ = writeln!(
        out,
        "@[expose] public def {l1} : V4Fn :=\n{}\n",
        item.l1.fmt_lean()
    );
    if let Some(l2) = &item.l2 {
        let _ = writeln!(
            out,
            "@[expose] public def {} : V4Fn :=\n{}\n",
            item.l2_ident(),
            l2.fmt_lean()
        );
    }

    let _ = writeln!(
        out,
        "@[expose] public def {}_mcfg0 : MachCFG _root_.Arm64.Instr :=\n  mcfgOfBase 0#64 {l1}.entry {hints}.blocks\n",
        item.fn_name
    );
    let _ = writeln!(
        out,
        "@[expose] public def {}_initFreeSlots : List Int :=\n  frameChunksInitSlots (-({hints}.frameSize : Int)) {hints}.chunks\n",
        item.fn_name
    );

    for (idx, (start, len)) in ranges.iter().enumerate() {
        let _ = writeln!(
            out,
            "@[expose] public def {}_hints_s{idx} : List Arm64AtomBlockHint :=\n  ({hints}.blocks.drop {start}).take {len}\n",
            item.fn_name
        );
        let _ = writeln!(
            out,
            "@[expose] public def {}_l1_s{idx} : List V4Block :=\n  ({l1}.blocks.drop {start}).take {len}\n",
            item.fn_name
        );
    }
}

fn emit_arm64_shard_theorem(out: &mut String, item: &EmitArm64Item, shard_idx: usize) {
    let atom = paren_if_compound(&item.effective_atom_expr());
    let cc_table = paren_if_compound(&item.cc_table_expr);
    let cc = paren_if_compound(&item.cc_expr);
    let hints = item.hints_ident();
    let fn_name = &item.fn_name;
    let _ = writeln!(
        out,
        "public theorem {fn_name}_cert1_s{shard_idx} :\n    \
         checkArm64AtomBlocksAux {atom} {cc_table} {cc} {hints}\n      \
         {fn_name}_mcfg0 {fn_name}_initFreeSlots\n      \
         {fn_name}_hints_s{shard_idx} {fn_name}_l1_s{shard_idx} = true := by\n  \
         decide +kernel\n"
    );
}

/// Emit a balanced binary fold tree of `checkArm64AtomBlocksAux_append_true` calls.
/// Returns `(proof_ident, hints_concat_expr, l1_concat_expr)`.
fn emit_arm64_fold_tree(
    out: &mut String,
    leaves: &[(String, String, String)],
    lo: usize,
    hi: usize,
) -> (String, String, String) {
    debug_assert!(lo < hi);
    if lo + 1 == hi {
        return leaves[lo].clone();
    }
    let mid = lo + (hi - lo) / 2;
    let (lp, lh, lb) = emit_arm64_fold_tree(out, leaves, lo, mid);
    let (rp, rh, rb) = emit_arm64_fold_tree(out, leaves, mid, hi);
    let name = format!("h_{lo}_{}", hi - 1);
    let _ = writeln!(
        out,
        "  have {name} := checkArm64AtomBlocksAux_append_true _ _ _ _ _ _ {lp} {rp}"
    );
    (name, format!("({lh} ++ {rh})"), format!("({lb} ++ {rb})"))
}

fn emit_arm64_cert1_and_cert2(
    out: &mut String,
    item: &EmitArm64Item,
    external_ranges: Option<&[(usize, usize)]>,
) {
    let atom = paren_if_compound(&item.effective_atom_expr());
    let cc_table = paren_if_compound(&item.cc_table_expr);
    let cc = paren_if_compound(&item.cc_expr);
    let hints = item.hints_ident();
    let l1 = item.l1_ident();
    let cert1 = item.cert1_ident();
    let cert1_kw = thm_vis(item.expose_cert1);

    if let Some(ranges) = external_ranges {
        if ranges.is_empty() {
            let _ = writeln!(
                out,
                "{cert1_kw} {cert1} :\n    checkArm64Atom {atom} {cc_table} {hints} {l1} = true := by\n  decide +kernel\n"
            );
        } else {
            let fn_name = &item.fn_name;
            let _ = writeln!(
                out,
                "private theorem {fn_name}_cert1_hdr :\n    \
                 checkArm64AtomHeaderFor {atom} {cc} {hints} {l1} = true := by\n  \
                 decide +kernel\n"
            );
            let _ = writeln!(
                out,
                "{cert1_kw} {cert1} :\n    \
                 checkArm64Atom {atom} {cc_table} {hints} {l1} = true := by"
            );
            let _ = writeln!(
                out,
                "  refine checkArm64Atom_of_headerFor_and_blocksAux\n    \
                 {atom} {cc_table} {cc} {hints} {l1} rfl {fn_name}_cert1_hdr ?_"
            );
            let leaves: Vec<(String, String, String)> = (0..ranges.len())
                .map(|i| {
                    (
                        format!("{fn_name}_cert1_s{i}"),
                        format!("{fn_name}_hints_s{i}"),
                        format!("{fn_name}_l1_s{i}"),
                    )
                })
                .collect();
            let (root_p, root_h, root_b) = emit_arm64_fold_tree(out, &leaves, 0, leaves.len());
            if leaves.len() == 1 {
                let _ = writeln!(out, "  have hAll := {root_p}");
                let _ = writeln!(out, "  have hh : {root_h} = {hints}.blocks := rfl");
                let _ = writeln!(out, "  have hb : {root_b} = {l1}.blocks := rfl");
                let _ = writeln!(out, "  rw [hh, hb] at hAll");
                let _ = writeln!(out, "  exact hAll\n");
            } else {
                let _ = writeln!(out, "  have hh : {root_h} = {hints}.blocks := rfl");
                let _ = writeln!(out, "  have hb : {root_b} = {l1}.blocks := rfl");
                let _ = writeln!(out, "  rw [hh, hb] at {root_p}");
                let _ = writeln!(out, "  exact {root_p}\n");
            }
        }
    } else if item.inline_shards > 1 {
        let ranges = compute_shard_ranges(item.hints.blocks.len(), item.inline_shards);
        if ranges.len() <= 1 {
            let _ = writeln!(
                out,
                "{cert1_kw} {cert1} :\n    checkArm64Atom {atom} {cc_table} {hints} {l1} = true := by\n  decide +kernel\n"
            );
        } else {
            let fn_name = &item.fn_name;
            let _ = writeln!(
                out,
                "private def {fn_name}_mcfg0 : MachCFG _root_.Arm64.Instr :=\n  mcfgOfBase 0#64 {l1}.entry {hints}.blocks\n"
            );
            let _ = writeln!(
                out,
                "private def {fn_name}_initFreeSlots : List Int :=\n  frameChunksInitSlots (-({hints}.frameSize : Int)) {hints}.chunks\n"
            );
            let _ = writeln!(
                out,
                "private theorem {fn_name}_cert1_hdr :\n    \
                 checkArm64AtomHeaderFor {atom} {cc} {hints} {l1} = true := by\n  \
                 decide +kernel\n"
            );
            for (idx, (start, len)) in ranges.iter().enumerate() {
                let _ = writeln!(
                    out,
                    "private theorem {fn_name}_cert1_s{idx} :\n    \
                     checkArm64AtomBlocksAux {atom} {cc_table} {cc} {hints}\n      \
                     {fn_name}_mcfg0 {fn_name}_initFreeSlots\n      \
                     (({hints}.blocks.drop {start}).take {len})\n      \
                     (({l1}.blocks.drop {start}).take {len}) = true := by\n  \
                     decide +kernel\n"
                );
            }
            let _ = writeln!(
                out,
                "{cert1_kw} {cert1} :\n    \
                 checkArm64Atom {atom} {cc_table} {hints} {l1} = true := by"
            );
            let _ = writeln!(
                out,
                "  refine checkArm64Atom_of_headerFor_and_blocksAux\n    \
                 {atom} {cc_table} {cc} {hints} {l1} rfl {fn_name}_cert1_hdr ?_"
            );
            let leaves: Vec<(String, String, String)> = ranges
                .iter()
                .enumerate()
                .map(|(i, (start, len))| {
                    (
                        format!("{fn_name}_cert1_s{i}"),
                        format!("(({hints}.blocks.drop {start}).take {len})"),
                        format!("(({l1}.blocks.drop {start}).take {len})"),
                    )
                })
                .collect();
            let (root_p, root_h, root_b) = emit_arm64_fold_tree(out, &leaves, 0, leaves.len());
            let _ = writeln!(out, "  have hh : {root_h} = {hints}.blocks := rfl");
            let _ = writeln!(out, "  have hb : {root_b} = {l1}.blocks := rfl");
            let _ = writeln!(out, "  rw [hh, hb] at {root_p}");
            let _ = writeln!(out, "  exact {root_p}\n");
        }
    } else {
        let _ = writeln!(
            out,
            "{cert1_kw} {cert1} :\n    checkArm64Atom {atom} {cc_table} {hints} {l1} = true := by\n  decide +kernel\n"
        );
    }

    if item.emit_no_tpidr || item.bridge_kind == Arm64BridgeKind::NoTpidr {
        let no_tpidr_kw = if item.bridge_kind == Arm64BridgeKind::NoTpidr {
            "private theorem"
        } else {
            cert1_kw
        };
        let _ = writeln!(
            out,
            "{no_tpidr_kw} {}_no_tpidr :\n    checkAtomNoTpidr {atom} {hints} = true := by\n  decide +kernel\n",
            item.fn_name
        );
    }

    if item.l2.is_some() {
        let cert2 = item.cert2_ident();
        let cert2_kw = thm_vis(item.expose_cert2);
        let l2 = item.l2_ident();
        let l2_hints = item.l2_hints_expr();
        let _ = writeln!(
            out,
            "{cert2_kw} {cert2} :\n    L2.checkRaise .erased {l1} {l2_hints} {l2} = true := by\n  decide +kernel\n"
        );
    }
}

fn emit_arm64_bridge_theorem(out: &mut String, item: &EmitArm64Item, hints_is_exposed: bool) {
    if item.bridge_kind == Arm64BridgeKind::None {
        return;
    }

    let atom = paren_if_compound(&item.effective_atom_expr());
    let cc_table = paren_if_compound(&item.cc_table_expr);
    let cc = paren_if_compound(&item.cc_expr);
    let hints = item.hints_ident();
    let l1 = item.l1_ident();
    let target_fn = if item.l2.is_some() {
        item.l2_ident()
    } else {
        l1.clone()
    };
    let cert1 = item.cert1_ident();
    let lower_name = item.lower_ident();
    let frame_size = item.hints.frame_size;

    let chunks_ref = if item.emit_chunks_def() {
        item.chunks_ident()
    } else if hints_is_exposed {
        format!("{hints}.chunks")
    } else {
        format!(
            "({} : List FrameChunk)",
            fmt_lean_list(&item.hints.chunks, |c| c.fmt_lean())
        )
    };
    let callees_ref = if item.emit_callees_def() {
        item.callees_ident()
    } else if hints_is_exposed {
        format!("{hints}.callees")
    } else {
        format!(
            "({} : List Arm64AtomCalleeDesc)",
            fmt_lean_list(&item.hints.callees, |c| c.fmt_lean())
        )
    };
    let field_or_lit = |field: &str, lit: String, ty: &str| -> String {
        if hints_is_exposed {
            format!("{hints}.{field}")
        } else {
            format!("({lit} : List {ty})")
        }
    };

    let data_refs_ref = field_or_lit(
        "dataRefs",
        fmt_lean_list(&item.hints.data_refs, |d| d.fmt_lean()),
        "Arm64DataRefDesc",
    );
    let syms_ref = field_or_lit(
        "syms",
        fmt_lean_list(&item.hints.syms, |s| s.fmt_lean()),
        "Arm64AtomSymDesc",
    );
    let got_refs_ref = field_or_lit(
        "gotRefs",
        fmt_lean_list(&item.hints.got_refs, |g| g.fmt_lean()),
        "Arm64GotRefDesc",
    );
    let got_pairs_ref = field_or_lit(
        "gotPairs",
        fmt_lean_list(&item.hints.got_pairs, |g| g.fmt_lean()),
        "Arm64GotPairDesc",
    );
    let tls_desc_ref = field_or_lit(
        "tlsDescRefs",
        fmt_lean_list(&item.hints.tls_desc_refs, |t| t.fmt_lean()),
        "Arm64TlsDescRefDesc",
    );
    let ind_calls_ref = field_or_lit(
        "indCalls",
        fmt_lean_list(&item.hints.ind_calls, |c| c.fmt_lean()),
        "Arm64IndCallDesc",
    );
    let ind_callees_ref = field_or_lit(
        "indCallees",
        fmt_lean_list(&item.hints.ind_callees, |c| c.fmt_lean()),
        "Arm64IndCallDesc",
    );
    let tail_alloc_ref = field_or_lit(
        "tailAllocCallees",
        fmt_lean_list(&item.hints.tail_alloc_callees, |c| c.fmt_lean()),
        "Arm64AtomCalleeDesc",
    );
    let ind_ext_ref = field_or_lit(
        "indCalleesExt",
        fmt_lean_list(&item.hints.ind_callees_ext, |c| c.fmt_lean()),
        "Arm64IndCalleeDesc",
    );
    let tail_alloc_ind_ref = field_or_lit(
        "tailAllocIndCallees",
        fmt_lean_list(&item.hints.tail_alloc_ind_callees, |c| c.fmt_lean()),
        "Arm64IndCalleeDesc",
    );
    let jt_ext_ref = field_or_lit(
        "jumpTablesExt",
        fmt_lean_list(&item.hints.jump_tables_ext, |j| j.fmt_lean()),
        "Arm64JumpTableDesc",
    );

    let is_tail_alloc = item.bridge_kind == Arm64BridgeKind::TpidrWithTailAlloc;
    let is_with = matches!(
        item.bridge_kind,
        Arm64BridgeKind::TpidrWith | Arm64BridgeKind::TpidrWithTailAlloc
    );
    let has_callees = !item.hints.callees.is_empty();
    let has_data_refs = !item.hints.data_refs.is_empty();
    let has_syms = !item.hints.syms.is_empty();
    let has_got_refs = !item.hints.got_refs.is_empty();
    let has_got_pairs = !item.hints.got_pairs.is_empty();
    let has_tls_desc = !item.hints.tls_desc_refs.is_empty();
    let has_ind_calls = !item.hints.ind_calls.is_empty();
    let has_ind_callees = !item.hints.ind_callees.is_empty();
    let has_tail_alloc = !item.hints.tail_alloc_callees.is_empty();
    let has_ind_ext = !item.hints.ind_callees_ext.is_empty();
    let has_tail_alloc_ind = !item.hints.tail_alloc_ind_callees.is_empty();
    let has_jt_ext = !item.hints.jump_tables_ext.is_empty();

    let needs_max_stack_param = if is_tail_alloc {
        has_callees || has_tail_alloc || has_ind_ext || has_tail_alloc_ind || has_ind_calls
    } else if is_with {
        has_callees || has_ind_callees || has_ind_calls
    } else {
        false
    };

    let default_max_stack = if is_with {
        item.max_callee_stack
            .max(item.hints.max_callee_stack as u64)
    } else {
        item.hints.max_callee_stack as u64
    };
    let max_stack_expr = if needs_max_stack_param {
        "maxCalleeStack".to_string()
    } else {
        default_max_stack.to_string()
    };

    let l2_rodata_nonempty = item
        .l2_hints
        .as_ref()
        .is_some_and(|h| !h.rodata.is_empty());
    let l2_raw_nonempty = item
        .l2_hints
        .as_ref()
        .is_some_and(|h| !h.raw_table.is_empty());

    let _ = writeln!(out, "public theorem {lower_name}");
    let _ = writeln!(out, "    (onExit : AsmCore.Process.ProcessOutcome → Prop)");
    let _ = writeln!(out, "    (pl : AtomSep.ObjLink.LinkPlacement)");
    let _ = writeln!(
        out,
        "    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]"
    );
    if is_tail_alloc {
        let _ = writeln!(out, "    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)");
    } else {
        let _ = writeln!(out, "    (envCtx : Arm64EnvCtx)");
    }
    if needs_max_stack_param {
        let _ = writeln!(out, "    (maxCalleeStack : Nat)");
    }
    if is_with && has_callees {
        let _ = writeln!(out, "    (calleeStack : Arm64AtomCalleeDesc → Nat)");
    }
    if is_tail_alloc && has_tail_alloc {
        let _ = writeln!(out, "    (tailAllocStack : Arm64AtomCalleeDesc → Nat)");
    }
    if is_tail_alloc && has_ind_ext {
        let _ = writeln!(out, "    (indCalleeStack : Arm64IndCalleeDesc → Nat)");
    }
    if is_tail_alloc && has_tail_alloc_ind {
        let _ = writeln!(out, "    (tailAllocIndStack : Arm64IndCalleeDesc → Nat)");
    }
    if item.bridge_kind == Arm64BridgeKind::TpidrWith && has_ind_callees {
        let _ = writeln!(out, "    (indCalleeStack : Arm64IndCallDesc → Nat)");
    }

    let _ = writeln!(
        out,
        "    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded {atom} pl))"
    );
    let _ = writeln!(
        out,
        "    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded {atom} pl))"
    );

    if is_with && has_callees {
        let _ = writeln!(
            out,
            "    (hStackLe : ∀ d ∈ {callees_ref}, calleeStack d ≤ maxCalleeStack)"
        );
    }
    if is_tail_alloc && has_tail_alloc {
        let _ = writeln!(
            out,
            "    (hTailAllocStackLe : ∀ d ∈ {tail_alloc_ref}, tailAllocStack d ≤ {frame_size} + maxCalleeStack)"
        );
    }
    if is_tail_alloc && has_ind_ext {
        let _ = writeln!(
            out,
            "    (hIndStackLe : ∀ d ∈ {ind_ext_ref}, indCalleeStack d ≤ maxCalleeStack)"
        );
    }
    if is_tail_alloc && has_tail_alloc_ind {
        let _ = writeln!(
            out,
            "    (hTailAllocIndStackLe : ∀ d ∈ {tail_alloc_ind_ref}, tailAllocIndStack d ≤ {frame_size} + maxCalleeStack)"
        );
    }
    if item.bridge_kind == Arm64BridgeKind::TpidrWith && has_ind_callees {
        let _ = writeln!(
            out,
            "    (hIndStackLe : ∀ d ∈ {ind_callees_ref}, indCalleeStack d ≤ maxCalleeStack)"
        );
    }

    if has_callees {
        let stack_arg = if is_with {
            "(calleeStack desc)"
        } else {
            "desc.stackNeed"
        };
        if is_tail_alloc {
            let _ = writeln!(
                out,
                "    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)\n\
                 \x20       (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),\n\
                 \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
                 \x20     desc ∈ {callees_ref} →\n\
                 \x20     {cc_table}.lookup desc.ccId = some calleeCc →\n\
                 \x20     callConvToCallSig? calleeCc {stack_arg} desc.flavor = some sig →\n\
                 \x20     (envCtx ab).calls desc.sym desc.ccId spec →\n\
                 \x20     pl.isUndefWeakTarget desc.target = false ∧\n\
                 \x20     AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit\n\
                 \x20       (pl.resolveTarget desc.target desc.addend)\n\
                 \x20       (V4CallSpec.toCallSpec sig spec)))"
            );
        } else {
            let _ = writeln!(
                out,
                "    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)\n\
                 \x20       (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),\n\
                 \x20     desc ∈ {callees_ref} →\n\
                 \x20     {cc_table}.lookup desc.ccId = some calleeCc →\n\
                 \x20     callConvToCallSig? calleeCc {stack_arg} desc.flavor = some sig →\n\
                 \x20     envCtx.calls desc.sym desc.ccId spec →\n\
                 \x20     pl.isUndefWeakTarget desc.target = false ∧\n\
                 \x20     AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit\n\
                 \x20       (pl.resolveTarget desc.target desc.addend)\n\
                 \x20       (V4CallSpec.toCallSpec sig spec)))"
            );
        }
    }

    if is_tail_alloc && has_tail_alloc {
        let _ = writeln!(
            out,
            "    (hTailAllocCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)\n\
             \x20       (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),\n\
             \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
             \x20     desc ∈ {tail_alloc_ref} →\n\
             \x20     {cc_table}.lookup desc.ccId = some calleeCc →\n\
             \x20     callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →\n\
             \x20     (envCtx ab).calls desc.sym desc.ccId spec →\n\
             \x20     pl.isUndefWeakTarget desc.target = false ∧\n\
             \x20     ∃ calleeSpec : V4CallSpec AtomSep.SepProp,\n\
             \x20       (∀ args, AtomSep.Entails (spec.pre args) (AtomSep.bupd (AtomSep.sepConj (allocaRes {target_fn}.allocas ab) (calleeSpec.pre args)))) ∧\n\
             \x20       (∀ args rets, AtomSep.Entails (calleeSpec.post args rets) (spec.post args rets)) ∧\n\
             \x20       AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit\n\
             \x20         (pl.resolveTarget desc.target desc.addend)\n\
             \x20         (V4CallSpec.toCallSpec sig calleeSpec)))"
        );
    }

    if is_tail_alloc && has_ind_ext {
        let _ = writeln!(
            out,
            "    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)\n\
             \x20       (sig : AtomSep.ABI.V2.CallSig) (tgt : BitVec 64) (spec : V4CallSpec AtomSep.SepProp),\n\
             \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
             \x20     desc ∈ {ind_ext_ref} →\n\
             \x20     {cc_table}.lookup desc.ccId = some calleeCc →\n\
             \x20     callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →\n\
             \x20     (envCtx ab).callsInd tgt desc.ccId spec →\n\
             \x20     AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit tgt (V4CallSpec.toCallSpec sig spec)))"
        );
    }

    if is_tail_alloc && has_tail_alloc_ind {
        let _ = writeln!(
            out,
            "    (hTailAllocIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)\n\
             \x20       (sig : AtomSep.ABI.V2.CallSig) (tgt : BitVec 64) (spec : V4CallSpec AtomSep.SepProp),\n\
             \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
             \x20     desc ∈ {tail_alloc_ind_ref} →\n\
             \x20     {cc_table}.lookup desc.ccId = some calleeCc →\n\
             \x20     callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig →\n\
             \x20     (envCtx ab).callsInd tgt desc.ccId spec →\n\
             \x20     ∃ calleeSpec : V4CallSpec AtomSep.SepProp,\n\
             \x20       (∀ args, AtomSep.Entails (spec.pre args) (AtomSep.bupd (AtomSep.sepConj (allocaRes {target_fn}.allocas ab) (calleeSpec.pre args)))) ∧\n\
             \x20       (∀ args rets, AtomSep.Entails (calleeSpec.post args rets) (spec.post args rets)) ∧\n\
             \x20       AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit tgt (V4CallSpec.toCallSpec sig calleeSpec)))"
        );
    }

    if !is_tail_alloc && has_ind_callees {
        let ind_stack_arg = if item.bridge_kind == Arm64BridgeKind::TpidrWith {
            "(indCalleeStack desc)"
        } else {
            "desc.stackNeed"
        };
        let _ = writeln!(
            out,
            "    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)\n\
             \x20       (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec AtomSep.SepProp),\n\
             \x20     desc ∈ {ind_callees_ref} →\n\
             \x20     {cc_table}.lookup desc.ccId = some calleeCc →\n\
             \x20     callConvToCallSig? calleeCc {ind_stack_arg} desc.flavor = some sig →\n\
             \x20     envCtx.callsInd fnPtr desc.ccId spec →\n\
             \x20     AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)))"
        );
    }

    if has_data_refs {
        if is_tail_alloc {
            let _ = writeln!(
                out,
                "    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),\n\
                 \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
                 \x20     desc ∈ {data_refs_ref} →\n\
                 \x20     (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =\n\
                 \x20       pl.resolveTarget desc.target desc.addend)"
            );
        } else {
            let _ = writeln!(
                out,
                "    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ {data_refs_ref} →\n\
                 \x20     envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =\n\
                 \x20       pl.resolveTarget desc.target desc.addend)"
            );
        }
    }

    if has_syms {
        if is_tail_alloc {
            let _ = writeln!(
                out,
                "    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),\n\
                 \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
                 \x20     desc ∈ {syms_ref} →\n\
                 \x20     (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend)"
            );
        } else {
            let _ = writeln!(
                out,
                "    (hSyms : ∀ desc ∈ {syms_ref},\n\
                 \x20     envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)"
            );
        }
    }

    if has_ind_calls {
        if is_tail_alloc {
            let _ = writeln!(
                out,
                "    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)\n\
                 \x20       (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec AtomSep.SepProp),\n\
                 \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
                 \x20     desc ∈ {ind_calls_ref} →\n\
                 \x20     {cc_table}.lookup desc.ccId = some calleeCc →\n\
                 \x20     (envCtx ab).callsInd targetPc desc.ccId spec →\n\
                 \x20     ∃ (indStack : Nat) (sig : AtomSep.ABI.V2.CallSig),\n\
                 \x20       indStack ≤ (if desc.isTail then {frame_size} + {max_stack_expr} else {max_stack_expr}) ∧\n\
                 \x20       callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧\n\
                 \x20       AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)))"
            );
        } else {
            let _ = writeln!(
                out,
                "    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)\n\
                 \x20       (targetPc : BitVec 64) (spec : V4CallSpec AtomSep.SepProp),\n\
                 \x20     desc ∈ {ind_calls_ref} →\n\
                 \x20     {cc_table}.lookup desc.ccId = some calleeCc →\n\
                 \x20     envCtx.callsInd targetPc desc.ccId spec →\n\
                 \x20     ∃ (indStack : Nat) (sig : AtomSep.ABI.V2.CallSig),\n\
                 \x20       indStack ≤ (if desc.isTail then {frame_size} + {max_stack_expr} else {max_stack_expr}) ∧\n\
                 \x20       callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧\n\
                 \x20       AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)))"
            );
        }
    }

    if has_got_refs {
        if is_tail_alloc {
            let _ = writeln!(
                out,
                "    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),\n\
                 \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
                 \x20     desc ∈ {got_refs_ref} →\n\
                 \x20     (envCtx ab).symAddr desc.pageSym = _root_.Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧\n\
                 \x20     (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧\n\
                 \x20     AtomSep.Entails ctx (AtomSep.ObjLink.GotSlotFrozen pl desc.target))"
            );
        } else {
            let _ = writeln!(
                out,
                "    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ {got_refs_ref} →\n\
                 \x20     envCtx.symAddr desc.pageSym = _root_.Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧\n\
                 \x20     envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧\n\
                 \x20     AtomSep.Entails ctx (AtomSep.ObjLink.GotSlotFrozen pl desc.target))"
            );
        }
    }

    if has_got_pairs {
        if is_tail_alloc {
            let _ = writeln!(
                out,
                "    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),\n\
                 \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
                 \x20     desc ∈ {got_pairs_ref} →\n\
                 \x20     (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧\n\
                 \x20     AtomSep.Entails ctx (AtomSep.ObjLink.GotSlotFrozen pl desc.target))"
            );
        } else {
            let _ = writeln!(
                out,
                "    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ {got_pairs_ref} →\n\
                 \x20     envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧\n\
                 \x20     AtomSep.Entails ctx (AtomSep.ObjLink.GotSlotFrozen pl desc.target))"
            );
        }
    }

    if has_tls_desc {
        if is_tail_alloc {
            let _ = writeln!(
                out,
                "    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),\n\
                 \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
                 \x20     desc ∈ {tls_desc_ref} →\n\
                 \x20     (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =\n\
                 \x20       pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64)"
            );
        } else {
            let _ = writeln!(
                out,
                "    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ {tls_desc_ref} →\n\
                 \x20     envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =\n\
                 \x20       pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64)"
            );
        }
    }

    if has_jt_ext && item.bridge_kind != Arm64BridgeKind::NoTpidr {
        if is_tail_alloc {
            let _ = writeln!(
                out,
                "    (hJumpTables : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),\n\
                 \x20     FrameChunksAbLayout {frame_size} {chunks_ref} ab →\n\
                 \x20     d ∈ {jt_ext_ref} →\n\
                 \x20     AtomSep.Entails ctx (AtomSep.ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded\n\
                 \x20       (d.entries.flatMap AsmCore.leBytes16)))"
            );
        } else {
            let _ = writeln!(
                out,
                "    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ {jt_ext_ref} →\n\
                 \x20     AtomSep.Entails ctx (AtomSep.ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded\n\
                 \x20       (d.entries.flatMap AsmCore.leBytes16)))"
            );
        }
    }

    let need_tail_top_hyp = item.bridge_kind == Arm64BridgeKind::TpidrWith
        && has_callees
        && item.has_local_allocas()
        && item.has_tail_call();
    if need_tail_top_hyp {
        let _ = writeln!(
            out,
            "    (hTailTop : ∀ d ∈ {callees_ref},\n\
             \x20     d.stackNeed ≤ frameChunksTopNonAllocaBytes {chunks_ref} →\n\
             \x20     calleeStack d ≤ frameChunksTopNonAllocaBytes {chunks_ref})"
        );
    }

    if item.l2.is_some() && l2_rodata_nonempty {
        let l2_h = item.l2_hints_expr();
        let _ = writeln!(
            out,
            "    (hRo : L2.RodataCtxOk arm64V4Arch ctx {l2_h}.rodata)"
        );
    }
    if item.l2.is_some() && l2_raw_nonempty {
        let l2_h = item.l2_hints_expr();
        let _ = writeln!(
            out,
            "    (hRaw : L2.RawTableConsistent arm64V4Arch (L2.rawTableLookup {l2_h}.rawTable))"
        );
    }

    let flavor_lit = item.flavor.fmt_lean();
    let (carrier_ty, ret_sig) = match item.bridge_kind {
        Arm64BridgeKind::Tpidr => (
            "Arm64AbiLowerSoundTermTpidr",
            format!(
                "Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr {atom}.id) ctx envCtx\n        \
                 {cc} ({frame_size} + {max_stack_expr}) {flavor_lit} {target_fn}"
            ),
        ),
        Arm64BridgeKind::TpidrWith => (
            "Arm64AbiLowerSoundTermTpidrWith",
            format!(
                "Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr {atom}.id) ctx envCtx\n        \
                 {cc} ({frame_size} + {max_stack_expr}) {flavor_lit}\n        \
                 (FrameChunksAbLayout {frame_size} {chunks_ref}) {target_fn}"
            ),
        ),
        Arm64BridgeKind::TpidrWithTailAlloc => (
            "Arm64AbiLowerSoundTermTpidrWithEnv",
            format!(
                "Arm64AbiLowerSoundTermTpidrWithEnv onExit (pl.atomAddr {atom}.id) ctx envCtx\n        \
                 {cc} ({frame_size} + {max_stack_expr}) {flavor_lit}\n        \
                 (FrameChunksAbLayout {frame_size} {chunks_ref}) {target_fn}"
            ),
        ),
        Arm64BridgeKind::NoTpidr => (
            "Arm64AbiLowerSoundTermNoTpidr",
            format!(
                "Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr {atom}.id) ctx envCtx\n        \
                 {cc} ({frame_size} + {max_stack_expr}) {flavor_lit} {target_fn}"
            ),
        ),
        Arm64BridgeKind::None => unreachable!(),
    };

    let _ = writeln!(out, "    : {ret_sig} :=");

    let h_pres = "(by first | (intro _ h; exact h) | decide)";
    let mut named_args = String::new();
    if has_data_refs {
        named_args.push_str(" (hDataRefs := hDataRefs)");
    }
    if has_ind_calls {
        named_args.push_str(" (hIndCalls := hIndCalls)");
    }
    if has_got_refs {
        named_args.push_str(" (hGotRefs := hGotRefs)");
    }
    if has_got_pairs {
        named_args.push_str(" (hGotPairs := hGotPairs)");
    }
    if has_tls_desc {
        named_args.push_str(" (hTlsDescRefs := hTlsDescRefs)");
    }

    let l1_proof = match item.bridge_kind {
        Arm64BridgeKind::Tpidr => {
            let h_calls = if has_callees {
                "hCalls"
            } else {
                "(fun _ _ _ _ h => nomatch h)"
            };
            let mut extra = named_args;
            if has_ind_callees {
                extra.push_str(" (hCallsInd := hCallsInd)");
            }
            if has_jt_ext {
                extra.push_str(" (hJumpTablesExt := hJumpTablesExt)");
            }
            if has_syms {
                format!(
                    "arm64AtomBridge_abiLowerSoundTermTpidr_syms onExit {atom} pl ctx\n      \
                     {cc_table} {cc} {hints} {l1} envCtx\n      \
                     rfl {h_pres} hCode hVen {cert1} {h_calls} hSyms{extra}"
                )
            } else {
                format!(
                    "arm64AtomBridge_abiLowerSoundTermTpidr onExit {atom} pl ctx\n      \
                     {cc_table} {cc} {hints} {l1} envCtx\n      \
                     rfl {h_pres} hCode hVen {cert1} {h_calls}{extra}"
                )
            }
        }
        Arm64BridgeKind::TpidrWith => {
            let stack_fn = if has_callees {
                "calleeStack"
            } else {
                "(fun _ => 0)"
            };
            let h_stack_le = if has_callees {
                "hStackLe"
            } else {
                "(fun _ h => nomatch h)"
            };
            let h_calls = if has_callees {
                "hCalls"
            } else {
                "(fun _ _ _ _ h => nomatch h)"
            };
            let mut extra = named_args;
            if has_syms {
                extra.push_str(" (hSyms := hSyms)");
            }
            if !item.has_local_allocas() {
                extra.push_str(" (hTailTop := Or.inl (by decide))");
            } else if !has_callees && item.has_tail_call() {
                extra.push_str(" (hTailTop := Or.inr (Or.inr (fun _ h => nomatch h)))");
            } else if need_tail_top_hyp {
                extra.push_str(" (hTailTop := Or.inr (Or.inr hTailTop))");
            }
            if has_ind_callees {
                extra.push_str(
                    " (indCalleeStack := indCalleeStack) (hIndStackLe := hIndStackLe) (hCallsInd := hCallsInd)",
                );
            }
            if has_jt_ext {
                extra.push_str(" (hJumpTablesExt := hJumpTablesExt)");
            }
            format!(
                "arm64AtomBridge_abiLowerSoundTermTpidrWith onExit {atom} pl ctx\n      \
                 {cc_table} {cc} {hints} {l1} envCtx {max_stack_expr} {stack_fn}\n      \
                 rfl {h_pres} hCode hVen {cert1} {h_stack_le} {h_calls}{extra}"
            )
        }
        Arm64BridgeKind::TpidrWithTailAlloc => {
            let stack_fn = if has_callees {
                "calleeStack"
            } else {
                "(fun _ => 0)"
            };
            let h_stack_le = if has_callees {
                "hStackLe"
            } else {
                "(fun _ h => nomatch h)"
            };
            let h_calls = if has_callees {
                "hCalls"
            } else {
                "(fun _ _ _ _ _ _ h => nomatch h)"
            };
            let mut extra = named_args;
            if has_tail_alloc {
                extra.push_str(
                    " (tailAllocStack := tailAllocStack) (hTailAllocStackLe := hTailAllocStackLe) (hTailAllocCalls := hTailAllocCalls)",
                );
            }
            if has_ind_ext {
                extra.push_str(
                    " (indCalleeStack := indCalleeStack) (hIndStackLe := hIndStackLe) (hCallsInd := hCallsInd)",
                );
            }
            if has_tail_alloc_ind {
                extra.push_str(
                    " (tailAllocIndStack := tailAllocIndStack) (hTailAllocIndStackLe := hTailAllocIndStackLe) (hTailAllocIndCalls := hTailAllocIndCalls)",
                );
            }
            if has_syms {
                extra.push_str(" (hSyms := hSyms)");
            }
            if has_jt_ext {
                extra.push_str(" (hJumpTables := hJumpTables)");
            }
            format!(
                "arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc onExit {atom} pl ctx\n      \
                 {cc_table} {cc} {hints} {l1} envCtx {max_stack_expr} {stack_fn}\n      \
                 (hcc := rfl) (hPres := {h_pres}) (hCode := hCode) (hVen := hVen) (hChk := {cert1})\n      \
                 (hStackLe := {h_stack_le}) (hCalls := {h_calls}){extra}"
            )
        }
        Arm64BridgeKind::NoTpidr => {
            let h_calls = if has_callees {
                "hCalls"
            } else {
                "(fun _ _ _ _ h => nomatch h)"
            };
            let mut extra = named_args;
            if has_syms {
                extra.push_str(" (hSyms := hSyms)");
            }
            if has_ind_callees {
                extra.push_str(" (hCallsInd := hCallsInd)");
            }
            format!(
                "arm64AtomBridge_abiLowerSoundTermNoTpidr onExit {atom} pl ctx\n      \
                 {cc_table} {cc} {hints} {l1} envCtx\n      \
                 rfl {h_pres} hCode hVen {cert1} {}_no_tpidr {h_calls}{extra}",
                item.fn_name
            )
        }
        Arm64BridgeKind::None => unreachable!(),
    };

    if item.l2.is_some() {
        let l2 = item.l2_ident();
        let cert2 = item.cert2_ident();
        let l2_hints = item.l2_hints_expr();
        let h_ro = if l2_rodata_nonempty {
            "hRo"
        } else {
            "(L2.rodataCtxOk_nil arm64V4Arch ctx)"
        };
        let h_raw = if l2_raw_nonempty {
            "hRaw"
        } else {
            "(L2.rawTableConsistent_empty arm64V4Arch)"
        };
        let _ = writeln!(
            out,
            "  {carrier_ty}.of_refines (fnHi := {l2}) (fnLo := {l1}) (hPers := hPers) rfl\n    \
             (AtomSep.Entails.refl ctx)\n    \
             (L2.checkRaise_sound_term arm64V4Arch .erased ctx hPers {l1} {l2} {l2_hints}\n      \
             {h_ro} {h_raw} {cert2})\n    \
             ({l1_proof})\n"
        );
    } else {
        let _ = writeln!(out, "  {l1_proof}\n");
    }
}

// ============================================================================
// 5. CpsAtom Emitters
// ============================================================================

const CPS_LIST_TAKE_DROP_SPLIT: &str = "\
private theorem list_take_drop_split {α : Type} (l : List α) (a b : Nat) :
    (l.drop a).take b ++ (l.drop (a + b)) = l.drop a := by
  rw [← List.drop_drop]
  exact List.take_append_drop b (l.drop a)
";

const CPS_MAP_CALLEE_STACKS_HELPER: &str = "\
private theorem v4Synth_find_map_calleeStack (f : Arm64AtomCalleeDesc → Nat)
    (p : Arm64AtomCalleeDesc → Bool)
    (hp : ∀ d, p { d with stackNeed := f d } = p d) :
    ∀ cs : List Arm64AtomCalleeDesc,
      (cs.map (fun d => { d with stackNeed := f d })).find? p =
      (cs.find? p).map (fun d => { d with stackNeed := f d })
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, List.find?_cons, hp c]
    cases p c <;> simp [v4Synth_find_map_calleeStack f p hp cs]

private theorem v4Synth_callConvToCallSig_isSome_stackNeed (cc : CallConv Arm64Loc)
    (s1 s2 : Nat) (fl : AtomSep.AbiFlavor) :
    (callConvToCallSig? cc s1 fl).isSome = (callConvToCallSig? cc s2 fl).isSome := by
  unfold callConvToCallSig? callConvToCallSigAux
  cases List.mapM arm64LocToRegLoc? cc.argLocs <;> cases List.mapM arm64LocToRegLoc? cc.retLocs <;> rfl

private theorem v4Synth_checkArm64AtomCall26_mapCalleeStacks_some
    (atom : AtomSep.ObjLink.CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : CpsAtomHints) (maxCallee' : Nat) (f : Arm64AtomCalleeDesc → Nat)
    (off : Nat) (st st' : Arm64StepState) (op : Op)
    (hLe : ∀ d ∈ hints.callees, f d ≤ maxCallee')
    (hOk : checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints off st op = some st') :
    checkArm64AtomCall26 atom ccTable cc
      ({ hints with
        maxCalleeStack := maxCallee'
        callees := hints.callees.map (fun d => { d with stackNeed := f d }) } : CpsAtomHints).toArm64Hints
      off st op = some st' := by
  unfold checkArm64AtomCall26 at hOk ⊢
  cases op with
  | call sym ccId argVars =>
    simp only [CpsAtomHints.toArm64Hints] at hOk ⊢
    cases hrel : AtomSep.ObjLink.relocSiteAt atom.relocs off with
    | none => rw [hrel] at hOk; simp at hOk
    | some r =>
      rw [hrel] at hOk
      dsimp only at hOk ⊢
      have hfind := v4Synth_find_map_calleeStack f
        (fun c => c.sym == sym && c.ccId == ccId && c.target == r.target && c.addend == r.addend)
        (fun _ => rfl) hints.callees
      rw [hfind]
      cases hfc : hints.callees.find?
          (fun c => c.sym == sym && c.ccId == ccId && c.target == r.target && c.addend == r.addend) with
      | none => rw [hfc] at hOk; simp at hOk
      | some c =>
        rw [hfc] at hOk
        have hmem : c ∈ hints.callees := List.mem_of_find?_eq_some hfc
        have hle' : f c ≤ maxCallee' := hLe c hmem
        simp only [Option.map_some]
        cases hcc : ccTable.lookup ccId with
        | none => rw [hcc] at hOk; simp at hOk
        | some calleeCc =>
          rw [hcc] at hOk
          dsimp only at hOk ⊢
          split at hOk
          · rename_i hcond
            rw [v4Synth_callConvToCallSig_isSome_stackNeed calleeCc (f c) c.stackNeed c.flavor]
            split
            · exact hOk
            · rename_i hneg
              exfalso; apply hneg
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
              rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
              exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, decide_eq_true hle'⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
          · simp at hOk
  | _ => simp at hOk

private theorem v4Synth_checkCpsBlockInsns_mapCalleeStacks
    (atom : AtomSep.ObjLink.CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : CpsAtomHints) (maxCallee' : Nat) (f : Arm64AtomCalleeDesc → Nat)
    (mcfg0 : MachCFG _root_.Arm64.Instr) (initFreeSlots : List Int) (term : Term)
    (hLe : ∀ d ∈ hints.callees, f d ≤ maxCallee') :
    ∀ (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op),
      checkCpsBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term n curOff st freeSlots remOps = true →
      checkCpsBlockInsns atom ccTable cc
        { hints with
          maxCalleeStack := maxCallee'
          callees := hints.callees.map (fun d => { d with stackNeed := f d }) }
        mcfg0 initFreeSlots term n curOff st freeSlots remOps = true
  | 0, _, _, _, _, h => h
  | 1, _, _, _, [], h => by
    unfold checkCpsBlockInsns at h ⊢
    exact h
  | 1, curOff, st, freeSlots, op :: ops2, h => by
    unfold checkCpsBlockInsns at h ⊢
    dsimp only at h ⊢
    have hnr_eq : checkCpsNoreturnCall26 atom
        { hints with maxCalleeStack := maxCallee', callees := hints.callees.map (fun d => { d with stackNeed := f d }) }
        curOff st freeSlots (op :: ops2) term =
        checkCpsNoreturnCall26 atom hints curOff st freeSlots (op :: ops2) term := rfl
    have hinv_eq : checkCpsInvokeCall26 atom
        { hints with maxCalleeStack := maxCallee', callees := hints.callees.map (fun d => { d with stackNeed := f d }) }
        curOff st freeSlots (op :: ops2) term =
        checkCpsInvokeCall26 atom hints curOff st freeSlots (op :: ops2) term := rfl
    rw [hnr_eq, hinv_eq]
    split at h
    · rename_i hc; simp [hc]
    · rename_i hc; simp only [hc]
      split at h
      · rename_i hi; simp [hi]
      · rename_i hi; simp only [hi]
        split at h
        · rename_i hb; simp only [hb, ↓reduceIte]
          cases hrel : AtomSep.ObjLink.relocSiteAt atom.relocs curOff with
          | none => rw [hrel] at h; exact h
          | some r =>
            rw [hrel] at h; dsimp only at h ⊢
            split at h
            · rename_i hnr; simp only [hnr, ↓reduceIte]
              cases hcall : checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints curOff st op with
              | none => rw [hcall] at h; simp at h
              | some st' =>
                rw [hcall] at h
                rw [v4Synth_checkArm64AtomCall26_mapCalleeStacks_some atom ccTable cc hints maxCallee' f curOff st st' op hLe hcall]
                exact h
            · simp at h
        · simp at h
  | n + 2, curOff, st, freeSlots, remOps, h => by
    unfold checkCpsBlockInsns at h ⊢
    dsimp only at h ⊢
    have hadrp_eq : checkCpsAdrpAdd atom cc
        { hints with maxCalleeStack := maxCallee', callees := hints.callees.map (fun d => { d with stackNeed := f d }) }
        curOff st remOps =
        checkCpsAdrpAdd atom cc hints curOff st remOps := rfl
    rw [hadrp_eq]
    cases hadrp : checkCpsAdrpAdd atom cc hints curOff st remOps with
    | some res =>
      rw [hadrp] at h
      rcases res with ⟨st', ops2⟩
      exact v4Synth_checkCpsBlockInsns_mapCalleeStacks atom ccTable cc hints maxCallee' f mcfg0 initFreeSlots term hLe n (curOff + 8) st' freeSlots ops2 h
    | none =>
      rw [hadrp] at h; dsimp only at h ⊢
      split at h
      · rename_i hb; simp only [hb, ↓reduceIte]
        cases hrel : AtomSep.ObjLink.relocSiteAt atom.relocs curOff with
        | none =>
          rw [hrel] at h; dsimp only at h ⊢
          cases hdec : _root_.Arm64.decode (AsmCore.word32OfBytesLE atom.bytes curOff) with
          | none => rw [hdec] at h; simp at h
          | some insn =>
            rw [hdec] at h; dsimp only at h ⊢
            split at h
            · rename_i hsvc; simp only [hsvc, ↓reduceIte]
              cases hstep : checkCpsNoRelocStep cc (some (frameChunksLocalBaseOff hints.frameSize hints.chunks)) insn st freeSlots remOps with
              | none => rw [hstep] at h; simp at h
              | some res =>
                rw [hstep] at h
                rcases res with ⟨st', fs', ops2⟩
                exact v4Synth_checkCpsBlockInsns_mapCalleeStacks atom ccTable cc hints maxCallee' f mcfg0 initFreeSlots term hLe (n + 1) (curOff + 4) st' fs' ops2 h
            · simp at h
        | some r =>
          rw [hrel] at h; dsimp only at h ⊢
          cases remOps with
          | nil => simp at h
          | cons op ops2 =>
            dsimp only at h ⊢
            split at h
            · rename_i hnr; simp only [hnr, ↓reduceIte]
              cases hcall : checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints curOff st op with
              | none => rw [hcall] at h; simp at h
              | some st' =>
                rw [hcall] at h
                rw [v4Synth_checkArm64AtomCall26_mapCalleeStacks_some atom ccTable cc hints maxCallee' f curOff st st' op hLe hcall]
                exact v4Synth_checkCpsBlockInsns_mapCalleeStacks atom ccTable cc hints maxCallee' f mcfg0 initFreeSlots term hLe (n + 1) (curOff + 4) st' freeSlots ops2 h
            · simp at h
      · simp at h

private theorem v4Synth_checkCpsBlocksAux_mapCalleeStacks
    (atom : AtomSep.ObjLink.CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : CpsAtomHints) (maxCallee' : Nat) (f : Arm64AtomCalleeDesc → Nat)
    (mcfg0 : MachCFG _root_.Arm64.Instr) (initFreeSlots : List Int)
    (hLe : ∀ d ∈ hints.callees, f d ≤ maxCallee') :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkCpsBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      checkCpsBlocksAux atom ccTable cc
        { hints with
          maxCalleeStack := maxCallee'
          callees := hints.callees.map (fun d => { d with stackNeed := f d }) }
        mcfg0 initFreeSlots hs bs = true
  | [], [], _ => rfl
  | h :: hs, b :: bs, hOk => by
    simp only [checkCpsBlocksAux, Bool.and_eq_true] at hOk ⊢
    refine ⟨?_, v4Synth_checkCpsBlocksAux_mapCalleeStacks atom ccTable cc hints maxCallee' f mcfg0 initFreeSlots hLe hs bs hOk.2⟩
    have hb := hOk.1
    unfold checkCpsBlock at hb ⊢
    by_cases hd : h.dead
    · simp only [hd, ↓reduceIte] at hb ⊢; exact hb
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      exact v4Synth_checkCpsBlockInsns_mapCalleeStacks atom ccTable cc hints maxCallee' f mcfg0 initFreeSlots b.term hLe h.insnsLen h.off _ h.freeSlots b.ops hb
  | [], _ :: _, h => by simp [checkCpsBlocksAux] at h
  | _ :: _, [], h => by simp [checkCpsBlocksAux] at h

private theorem checkCpsAtom_mapCalleeStacks
    (atom : AtomSep.ObjLink.CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : CpsAtomHints) (fn : V4Fn) (maxCallee' : Nat) (f : Arm64AtomCalleeDesc → Nat)
    (hChk : checkCpsAtom atom ccTable cc hints fn = true)
    (hLe : ∀ d ∈ hints.callees, f d ≤ maxCallee') :
    checkCpsAtom atom ccTable cc
      { hints with
        maxCalleeStack := maxCallee'
        callees := hints.callees.map (fun d => { d with stackNeed := f d }) }
      fn = true := by
  unfold checkCpsAtom at hChk ⊢
  simp only [Bool.and_eq_true] at hChk ⊢
  exact ⟨hChk.1, v4Synth_checkCpsBlocksAux_mapCalleeStacks atom ccTable cc hints maxCallee' f _ _ hLe _ _ hChk.2⟩
";

fn emit_cps_defs_single(out: &mut String, item: &EmitCpsItem) {
    let hints_in_pub_sig = item.expose_cert1 || item.emit_sym_callee_stacks;
    let l1_in_pub_sig =
        item.expose_cert1 || item.emit_sym_callee_stacks || (item.l2.is_some() && item.expose_cert2);
    let l2_in_pub_sig = item.expose_cert2;

    let hints_vis = if item.expose_hints {
        DefVis::ExposePublic
    } else if hints_in_pub_sig {
        DefVis::Public
    } else {
        DefVis::Private
    };
    let _ = writeln!(
        out,
        "{} {} : CpsAtomHints :=\n{}\n",
        hints_vis.kw(),
        item.hints_ident(),
        item.hints.fmt_lean()
    );

    let l1_vis = if item.expose_l1 {
        DefVis::ExposePublic
    } else if l1_in_pub_sig {
        DefVis::Public
    } else {
        DefVis::Private
    };
    let _ = writeln!(
        out,
        "{} {} : V4Fn :=\n{}\n",
        l1_vis.kw(),
        item.l1_ident(),
        item.l1.fmt_lean()
    );

    if let Some(l2) = &item.l2 {
        let l2_vis = if item.expose_l2 {
            DefVis::ExposePublic
        } else if l2_in_pub_sig {
            DefVis::Public
        } else {
            DefVis::Private
        };
        let _ = writeln!(
            out,
            "{} {} : V4Fn :=\n{}\n",
            l2_vis.kw(),
            item.l2_ident(),
            l2.fmt_lean()
        );
    }
}

fn emit_cps_meta_defs(out: &mut String, item: &EmitCpsItem) {
    let _ = writeln!(
        out,
        "@[expose] public def {} : CpsAtomHints :=\n{}\n",
        item.hints_ident(),
        item.hints.fmt_lean()
    );
    let _ = writeln!(
        out,
        "@[expose] public def {} : V4Fn :=\n{}\n",
        item.l1_ident(),
        item.l1.fmt_lean()
    );
    if let Some(l2) = &item.l2 {
        let _ = writeln!(
            out,
            "@[expose] public def {} : V4Fn :=\n{}\n",
            item.l2_ident(),
            l2.fmt_lean()
        );
    }
}

fn emit_cps_shard_theorem(
    out: &mut String,
    item: &EmitCpsItem,
    shard_idx: usize,
    start: usize,
    len: usize,
) {
    let atom = paren_if_compound(&item.atom_expr);
    let cc_table = paren_if_compound(&item.cc_table_expr);
    let cc = paren_if_compound(&item.cc_expr);
    let hints = item.hints_ident();
    let l1 = item.l1_ident();
    let fn_name = &item.fn_name;
    let _ = writeln!(
        out,
        "public theorem {fn_name}_cert1_s{shard_idx} :\n    \
         checkCpsBlocksAux {atom} {cc_table} {cc} {hints}\n      \
         (mcfgOfBase 0#64 {l1}.entry {hints}.blocks)\n      \
         (frameChunksInitSlots (-({hints}.frameSize : Int)) {hints}.chunks)\n      \
         (({hints}.blocks.drop {start}).take {len})\n      \
         (({l1}.blocks.drop {start}).take {len}) = true := by\n  \
         decide +kernel\n"
    );
}

fn emit_cps_sharded_assembly(
    out: &mut String,
    item: &EmitCpsItem,
    ranges: &[(usize, usize)],
    inline: bool,
) {
    let atom = paren_if_compound(&item.atom_expr);
    let cc_table = paren_if_compound(&item.cc_table_expr);
    let cc = paren_if_compound(&item.cc_expr);
    let hints = item.hints_ident();
    let l1 = item.l1_ident();
    let fn_name = &item.fn_name;
    let cert1 = item.cert1_ident();
    let cert1_kw = thm_vis(item.expose_cert1);
    let total_blocks = item.hints.blocks.len();

    if inline {
        for (idx, (start, len)) in ranges.iter().enumerate() {
            let _ = writeln!(
                out,
                "private theorem {fn_name}_cert1_s{idx} :\n    \
                 checkCpsBlocksAux {atom} {cc_table} {cc} {hints}\n      \
                 (mcfgOfBase 0#64 {l1}.entry {hints}.blocks)\n      \
                 (frameChunksInitSlots (-({hints}.frameSize : Int)) {hints}.chunks)\n      \
                 (({hints}.blocks.drop {start}).take {len})\n      \
                 (({l1}.blocks.drop {start}).take {len}) = true := by\n  \
                 decide +kernel\n"
            );
        }
    }

    let _ = writeln!(
        out,
        "private theorem {fn_name}_cert1_hdr :\n    \
         checkCpsAtomHeader {atom} {cc_table} {cc} {hints} {l1} = true := by\n  \
         decide +kernel\n"
    );

    let _ = writeln!(
        out,
        "{cert1_kw} {cert1} :\n    \
         checkCpsAtom {atom} {cc_table} {cc} {hints} {l1} = true := by"
    );
    let _ = writeln!(
        out,
        "  refine checkCpsAtom_of_header_and_blocks _ _ _ _ _ {fn_name}_cert1_hdr ?_"
    );
    let _ = writeln!(
        out,
        "  have hDropH : {hints}.blocks.drop {total_blocks} = [] := rfl"
    );
    let _ = writeln!(
        out,
        "  have hDropB : {l1}.blocks.drop {total_blocks} = [] := rfl"
    );
    let _ = writeln!(
        out,
        "  have hTail :\n      \
         checkCpsBlocksAux {atom} {cc_table} {cc} {hints}\n        \
         (mcfgOfBase 0#64 {l1}.entry {hints}.blocks)\n        \
         (frameChunksInitSlots (-({hints}.frameSize : Int)) {hints}.chunks)\n        \
         ({hints}.blocks.drop {total_blocks}) ({l1}.blocks.drop {total_blocks}) = true := by\n    \
         rw [hDropH, hDropB]; rfl"
    );

    let mut acc = "hTail".to_string();
    for (idx, (start, len)) in ranges.iter().enumerate().rev() {
        let cur = format!("hS{idx}");
        let _ = writeln!(
            out,
            "  have {cur} := checkCpsBlocksAux_append _ _ _ _ _ _ _ _ _ _ {fn_name}_cert1_s{idx} {acc}"
        );
        let _ = writeln!(
            out,
            "  rw [list_take_drop_split {hints}.blocks {start} {len}, list_take_drop_split {l1}.blocks {start} {len}] at {cur}"
        );
        acc = cur;
    }
    let _ = writeln!(out, "  rw [List.drop_zero, List.drop_zero] at {acc}");
    let _ = writeln!(out, "  exact {acc}\n");
}

fn emit_cps_certs(
    out: &mut String,
    item: &EmitCpsItem,
    external_ranges: Option<&[(usize, usize)]>,
) {
    let atom = paren_if_compound(&item.atom_expr);
    let cc_table = paren_if_compound(&item.cc_table_expr);
    let cc = paren_if_compound(&item.cc_expr);
    let hints = item.hints_ident();
    let l1 = item.l1_ident();
    let cert1 = item.cert1_ident();
    let cert1_kw = thm_vis(item.expose_cert1);

    if let Some(ranges) = external_ranges {
        if ranges.is_empty() {
            let _ = writeln!(
                out,
                "{cert1_kw} {cert1} :\n    checkCpsAtom {atom} {cc_table} {cc} {hints} {l1} = true := by\n  decide +kernel\n"
            );
        } else {
            emit_cps_sharded_assembly(out, item, ranges, false);
        }
    } else if item.inline_shards > 1 {
        let ranges = compute_shard_ranges(item.hints.blocks.len(), item.inline_shards);
        if ranges.len() <= 1 {
            let _ = writeln!(
                out,
                "{cert1_kw} {cert1} :\n    checkCpsAtom {atom} {cc_table} {cc} {hints} {l1} = true := by\n  decide +kernel\n"
            );
        } else {
            emit_cps_sharded_assembly(out, item, &ranges, true);
        }
    } else {
        let _ = writeln!(
            out,
            "{cert1_kw} {cert1} :\n    checkCpsAtom {atom} {cc_table} {cc} {hints} {l1} = true := by\n  decide +kernel\n"
        );
    }

    if item.l2.is_some() {
        let cert2 = item.cert2_ident();
        let cert2_kw = thm_vis(item.expose_cert2);
        let l2 = item.l2_ident();
        let l2_hints = item.l2_hints_expr();
        let _ = writeln!(
            out,
            "{cert2_kw} {cert2} :\n    L2.checkRaise .erased {l1} {l2_hints} {l2} = true := by\n  decide +kernel\n"
        );
    }

    if item.emit_sym_callee_stacks {
        let sym_name = item.sym_cert1_ident();
        let helper = item
            .sym_callee_stacks_helper
            .as_deref()
            .unwrap_or("checkCpsAtom_mapCalleeStacks");
        let _ = writeln!(
            out,
            "public theorem {sym_name}\n    \
             (maxCallee' : Nat) (f : Arm64AtomCalleeDesc → Nat)\n    \
             (hLe : ∀ d ∈ {hints}.callees, f d ≤ maxCallee') :\n    \
             checkCpsAtom {atom} {cc_table} {cc}\n      \
             {{ {hints} with\n        \
             maxCalleeStack := maxCallee'\n        \
             callees := {hints}.callees.map (fun d => {{ d with stackNeed := f d }}) }}\n      \
             {l1} = true :=\n  \
             {helper} {atom} {cc_table} {cc} {hints} {l1} maxCallee' f {cert1} hLe\n"
        );
    }
}

// ============================================================================
// 6. ConcreteAtom Emitters
// ============================================================================

fn fn_has_no_syscall(fn_ir: &V4Fn) -> bool {
    fn_ir
        .blocks
        .iter()
        .all(|b| b.ops.iter().all(|op| !matches!(op, Op::Syscall(..))))
}

fn fn_has_tail_call(fn_ir: &V4Fn) -> bool {
    fn_ir
        .blocks
        .iter()
        .any(|b| matches!(b.term, Term::TailCall(..) | Term::TailCallInd(..)))
}

fn fn_has_non_custom_exit(hints: &ConcreteAtomHints, fn_ir: &V4Fn) -> bool {
    fn_ir.blocks.iter().enumerate().any(|(i, b)| {
        !hints.custom_blocks.contains(&i)
            && matches!(
                b.term,
                Term::Ret(..) | Term::TailCall(..) | Term::TailCallInd(..)
            )
    })
}

fn emit_concrete_defs(out: &mut String, item: &EmitConcreteItem) {
    let hints = item.hints_ident();
    let l1 = item.l1_ident();
    let _ = writeln!(
        out,
        "@[expose] public def {hints} : ConcreteAtomHints :=\n{}\n",
        item.hints.fmt_lean()
    );
    let _ = writeln!(
        out,
        "@[expose] public def {l1} : V4Fn :=\n{}\n",
        item.l1.fmt_lean()
    );
    if let Some(l2) = &item.l2 {
        let l2_name = item.l2_ident();
        let l2_hints_name = item.l2_hints_ident();
        let _ = writeln!(
            out,
            "@[expose] public def {l2_name} : V4Fn :=\n{}\n",
            l2.fmt_lean()
        );
        match &item.l2_hints {
            Some(h) => {
                let _ = writeln!(
                    out,
                    "@[expose] public def {l2_hints_name} : L2.L2Hints :=\n  {}\n",
                    h.fmt_lean()
                );
            }
            None => {
                let _ = writeln!(
                    out,
                    "@[expose] public def {l2_hints_name} : L2.L2Hints :=\n  L2.L2Hints.canonical .erased\n"
                );
            }
        }
    }
}

fn emit_concrete_certs(out: &mut String, item: &EmitConcreteItem) {
    let atom = paren_if_compound(&item.atom_expr);
    let pl = paren_if_compound(&item.placement_expr);
    let cc_table = paren_if_compound(&item.cc_table_expr);
    let cc = paren_if_compound(&item.cc_expr);
    let sym_addrs = paren_if_compound(item.sym_addrs_or_default());
    let hints = item.hints_ident();
    let l1 = item.l1_ident();
    let cert1 = item.cert1_ident();

    let _ = writeln!(
        out,
        "public theorem {cert1} :\n    \
         checkConcreteAtom {atom} {pl} {cc_table} {cc}\n      \
         {hints} {sym_addrs} {l1} = true := by\n  \
         decide +kernel\n"
    );

    if item.l2.is_some() {
        let cert2 = item.cert2_ident();
        let l2 = item.l2_ident();
        let l2_hints = item.l2_hints_ident();
        let _ = writeln!(
            out,
            "public theorem {cert2} :\n    \
             L2.checkRaise .erased {l1} {l2_hints} {l2} = true := by\n  \
             decide +kernel\n"
        );
    }

    if item.emit_facts {
        let facts = item.facts_ident();
        let target_fn_ir = item.l2.as_ref().unwrap_or(&item.l1);
        let target_fn_name = if item.l2.is_some() {
            item.l2_ident()
        } else {
            l1.clone()
        };
        let no_sys = fn_has_no_syscall(target_fn_ir);
        let has_tail = fn_has_tail_call(&item.l1);
        let has_non_custom_exit = fn_has_non_custom_exit(&item.hints, &item.l1);
        let frame_size = item.hints.frame_size;

        let mut conjuncts = vec![
            format!("fnHasNoSyscall {target_fn_name} = {no_sys}"),
            format!("fnHasTailCall {l1} = {has_tail}"),
            format!("fnHasNonCustomExit {hints} {l1} = {has_non_custom_exit}"),
        ];
        if item.l2.is_some() {
            let l2_hints_name = item.l2_hints_ident();
            let ro_empty = item
                .l2_hints
                .as_ref()
                .map_or(true, |h| h.rodata.is_empty());
            let raw_empty = item
                .l2_hints
                .as_ref()
                .map_or(true, |h| h.raw_table.is_empty());
            if ro_empty {
                conjuncts.push(format!("{l2_hints_name}.rodata = []"));
            }
            if raw_empty {
                conjuncts.push(format!("{l2_hints_name}.rawTable = []"));
            }
        }
        conjuncts.push(format!("frameChunksBytes {hints}.chunks = {frame_size}"));
        conjuncts.push(format!(
            "checkFrameChunksAllocasAux 0 {hints}.chunks {l1}.allocas = true"
        ));

        let _ = writeln!(
            out,
            "public theorem {facts} :\n    {} := by\n  decide +kernel\n",
            conjuncts.join(" ∧\n    ")
        );
    }
}

// ============================================================================
// 6b. Extended Syscall/GOT Bridge (`MuslAtomHints` / `checkMuslAtom`) Emitters
// ============================================================================

fn emit_musl_defs(out: &mut String, item: &EmitMuslItem) {
    let pick_vis = |expose: bool, in_pub: bool| -> &'static str {
        if expose {
            DefVis::ExposePublic.kw()
        } else if in_pub {
            DefVis::Public.kw()
        } else {
            DefVis::Private.kw()
        }
    };
    let hints = item.hints_ident();
    let l1 = item.l1_ident();
    let hints_vis = pick_vis(item.expose_hints, !item.skip_cert1 && item.expose_cert1);
    let l1_in_pub = (!item.skip_cert1 && item.expose_cert1)
        || (item.l2.is_some() && item.expose_cert2);
    let l1_vis = pick_vis(item.expose_l1, l1_in_pub);

    let _ = writeln!(
        out,
        "{hints_vis} {hints} : MuslAtomHints :=\n{}\n",
        item.hints.fmt_lean()
    );
    let _ = writeln!(
        out,
        "{l1_vis} {l1} : V4Fn :=\n{}\n",
        item.l1.fmt_lean()
    );
    if let Some(l2_fn) = &item.l2 {
        let l2 = item.l2_ident();
        let l2_vis = pick_vis(item.expose_l2, item.expose_cert2);
        let _ = writeln!(
            out,
            "{l2_vis} {l2} : V4Fn :=\n{}\n",
            l2_fn.fmt_lean()
        );
    }
}

fn emit_musl_certs(out: &mut String, item: &EmitMuslItem) {
    let atom = paren_if_compound(&item.atom_expr);
    let cc_table = paren_if_compound(&item.cc_table_expr);
    let hints = item.hints_ident();
    let l1 = item.l1_ident();

    if !item.skip_cert1 {
        let cert1 = item.cert1_ident();
        let cert1_kw = thm_vis(item.expose_cert1);
        let _ = writeln!(
            out,
            "{cert1_kw} {cert1} :\n    checkMuslAtom {atom} {cc_table} {hints} {l1} = true := by\n  decide +kernel\n"
        );
    }

    if item.l2.is_some() {
        let cert2 = item.cert2_ident();
        let cert2_kw = thm_vis(item.expose_cert2);
        let l2 = item.l2_ident();
        let l2_hints = item.l2_hints_expr();
        let _ = writeln!(
            out,
            "{cert2_kw} {cert2} :\n    L2.checkRaise .erased {l1} {l2_hints} {l2} = true := by\n  decide +kernel\n"
        );
    }
}

// ============================================================================
// 7. Unified Module Entry Point
// ============================================================================

/// Emit a Lean 4.35 `module` (single-file when `shards <= 1`, or sharded `<Stem>/Meta.lean` +
/// `<Stem>/Shard{i}.lean` + `<Out>.lean` when `shards > 1`) for one or more V4 synthesized items.
pub fn emit_v4_synth_module(
    header: &EmitModuleHeader,
    items: &[EmitItem],
    shards: usize,
) -> Result<Vec<EmittedLeanFile>, String> {
    validate_items(items)?;
    let (out_rel, stem_rel, full_stem_mod) = derive_stem_paths(header)?;
    let needs = analyze_imports(items);

    let per_item_ranges: Vec<Vec<(usize, usize)>> = if shards > 1 {
        items
            .iter()
            .map(|item| match item {
                EmitItem::Arm64(a) => compute_shard_ranges(a.hints.blocks.len(), shards),
                EmitItem::Cps(c) => compute_shard_ranges(c.hints.blocks.len(), shards),
                EmitItem::Concrete(_) => Vec::new(),
                EmitItem::Musl(_) => Vec::new(),
            })
            .collect()
    } else {
        Vec::new()
    };
    let max_shards = per_item_ranges.iter().map(Vec::len).max().unwrap_or(0);
    let use_sharded_bundle = shards > 1 && max_shards > 0;

    if !use_sharded_bundle {
        let mut pub_imports = Vec::new();
        if needs.has_arm64 || needs.has_concrete {
            pub_imports.push(MOD_ARM64_BRIDGE.to_string());
        }
        if needs.has_cps {
            pub_imports.push(MOD_ARM64_CPS.to_string());
        }
        if needs.needs_l2_public {
            pub_imports.push(MOD_L2_RAISE.to_string());
        }
        pub_imports.extend(header.public_imports.iter().cloned());

        let mut priv_imports = Vec::new();
        if needs.needs_l2_any && !needs.needs_l2_public {
            priv_imports.push(MOD_L2_RAISE.to_string());
        }
        priv_imports.extend(header.private_imports.iter().cloned());

        let mut content = String::new();
        write_module_preamble(
            &mut content,
            &pub_imports,
            &priv_imports,
            &header.namespace,
            &header.opens,
        );

        let needs_take_drop = items.iter().any(|item| match item {
            EmitItem::Cps(c) => {
                c.inline_shards > 1
                    && compute_shard_ranges(c.hints.blocks.len(), c.inline_shards).len() > 1
            }
            _ => false,
        });
        if needs_take_drop {
            content.push_str(CPS_LIST_TAKE_DROP_SPLIT);
            content.push('\n');
        }
        if needs.needs_cps_sym_helper {
            content.push_str(CPS_MAP_CALLEE_STACKS_HELPER);
            content.push('\n');
        }

        for item in items {
            match item {
                EmitItem::Arm64(a) => {
                    emit_arm64_defs_single(&mut content, a);
                    emit_arm64_cert1_and_cert2(&mut content, a, None);
                    emit_arm64_bridge_theorem(&mut content, a, a.expose_hints);
                }
                EmitItem::Cps(c) => {
                    emit_cps_defs_single(&mut content, c);
                    emit_cps_certs(&mut content, c, None);
                }
                EmitItem::Concrete(k) => {
                    emit_concrete_defs(&mut content, k);
                    emit_concrete_certs(&mut content, k);
                }
                EmitItem::Musl(m) => {
                    emit_musl_defs(&mut content, m);
                    emit_musl_certs(&mut content, m);
                }
            }
        }

        write_module_footer(&mut content, &header.namespace);
        return Ok(vec![EmittedLeanFile {
            rel_path: out_rel,
            content,
        }]);
    }

    // Sharded multi-file bundle: `<Stem>/Meta.lean`, `<Stem>/Shard{0..k-1}.lean`, `<Out>.lean`.
    let meta_rel = format!("{stem_rel}/Meta.lean");
    let meta_mod = format!("{full_stem_mod}.Meta");

    // 1. `<Stem>/Meta.lean`
    let mut meta_pub_imports = Vec::new();
    if needs.has_arm64 || needs.has_concrete {
        meta_pub_imports.push(MOD_ARM64_BRIDGE.to_string());
    }
    if needs.has_cps {
        meta_pub_imports.push(MOD_ARM64_CPS.to_string());
    }
    if needs.has_concrete && needs.needs_l2_public {
        meta_pub_imports.push(MOD_L2_RAISE.to_string());
    }
    meta_pub_imports.extend(header.public_imports.iter().cloned());

    let mut meta_content = String::new();
    write_module_preamble(
        &mut meta_content,
        &meta_pub_imports,
        &[],
        &header.namespace,
        &header.opens,
    );
    for (item, ranges) in items.iter().zip(&per_item_ranges) {
        match item {
            EmitItem::Arm64(a) => emit_arm64_meta_defs(&mut meta_content, a, ranges),
            EmitItem::Cps(c) => emit_cps_meta_defs(&mut meta_content, c),
            EmitItem::Concrete(k) => emit_concrete_defs(&mut meta_content, k),
            EmitItem::Musl(m) => emit_musl_defs(&mut meta_content, m),
        }
    }
    write_module_footer(&mut meta_content, &header.namespace);

    let mut files = Vec::with_capacity(max_shards + 2);
    files.push(EmittedLeanFile {
        rel_path: meta_rel,
        content: meta_content,
    });

    // 2. `<Stem>/Shard{i}.lean`
    let mut shard_mods = Vec::with_capacity(max_shards);
    for shard_idx in 0..max_shards {
        let shard_rel = format!("{stem_rel}/Shard{shard_idx}.lean");
        let shard_mod = format!("{full_stem_mod}.Shard{shard_idx}");
        shard_mods.push(shard_mod);

        let mut shard_content = String::new();
        write_module_preamble(
            &mut shard_content,
            &[meta_mod.clone()],
            &[],
            &header.namespace,
            &header.opens,
        );
        for (item, ranges) in items.iter().zip(&per_item_ranges) {
            let Some(&(start, len)) = ranges.get(shard_idx) else {
                continue;
            };
            match item {
                EmitItem::Arm64(a) => emit_arm64_shard_theorem(&mut shard_content, a, shard_idx),
                EmitItem::Cps(c) => {
                    emit_cps_shard_theorem(&mut shard_content, c, shard_idx, start, len)
                }
                EmitItem::Concrete(_) | EmitItem::Musl(_) => {}
            }
        }
        write_module_footer(&mut shard_content, &header.namespace);
        files.push(EmittedLeanFile {
            rel_path: shard_rel,
            content: shard_content,
        });
    }

    // 3. `<Out>.lean`
    let mut top_pub_imports = vec![meta_mod];
    if needs.needs_l2_public {
        top_pub_imports.push(MOD_L2_RAISE.to_string());
    }
    let mut top_priv_imports = shard_mods;
    if needs.needs_l2_any && !needs.needs_l2_public {
        top_priv_imports.push(MOD_L2_RAISE.to_string());
    }
    top_priv_imports.extend(header.private_imports.iter().cloned());

    let mut top_content = String::new();
    write_module_preamble(
        &mut top_content,
        &top_pub_imports,
        &top_priv_imports,
        &header.namespace,
        &header.opens,
    );

    let has_sharded_cps = items
        .iter()
        .zip(&per_item_ranges)
        .any(|(item, ranges)| matches!(item, EmitItem::Cps(_)) && !ranges.is_empty());
    if has_sharded_cps {
        top_content.push_str(CPS_LIST_TAKE_DROP_SPLIT);
        top_content.push('\n');
    }
    if needs.needs_cps_sym_helper {
        top_content.push_str(CPS_MAP_CALLEE_STACKS_HELPER);
        top_content.push('\n');
    }

    for (item, ranges) in items.iter().zip(&per_item_ranges) {
        match item {
            EmitItem::Arm64(a) => {
                emit_arm64_cert1_and_cert2(&mut top_content, a, Some(ranges));
                emit_arm64_bridge_theorem(&mut top_content, a, true);
            }
            EmitItem::Cps(c) => {
                emit_cps_certs(&mut top_content, c, Some(ranges));
            }
            EmitItem::Concrete(k) => {
                emit_concrete_certs(&mut top_content, k);
            }
            EmitItem::Musl(m) => {
                emit_musl_certs(&mut top_content, m);
            }
        }
    }

    write_module_footer(&mut top_content, &header.namespace);
    files.push(EmittedLeanFile {
        rel_path: out_rel,
        content: top_content,
    });

    Ok(files)
}

// ============================================================================
// 8. Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4_synth::ir::{
        AllocaSlot, Arm64AtomBlockHint, Arm64CalleeDesc, Arm64DataRefDesc, Arm64Loc, CorePureOp,
        SavedLocState, TargetRef, Ty, V4Block, W,
    };

    fn sample_block(off: usize) -> (Arm64AtomBlockHint, V4Block) {
        let hint = Arm64AtomBlockHint {
            off,
            insns_len: 2,
            entry_locs: vec![(Arm64Loc::X(0), 0)],
            sp_off: 0,
            saved: vec![],
            ret_state: SavedLocState::InReg,
            free_slots: vec![],
            dead: false,
            stop: false,
            undef_locs: vec![],
            d64_spills: vec![],
        };
        let blk = V4Block {
            params: vec![Ty::Int(W::W64)],
            ops: vec![Op::Pure(CorePureOp::Const(W::W64, 1), vec![])],
            term: Term::Ret(vec![0]),
        };
        (hint, blk)
    }

    fn make_arm64_item(name: &str, num_blocks: usize, bridge: Arm64BridgeKind) -> EmitArm64Item {
        let mut h_blocks = Vec::with_capacity(num_blocks);
        let mut f_blocks = Vec::with_capacity(num_blocks);
        for i in 0..num_blocks {
            let (h, b) = sample_block(i * 8);
            h_blocks.push(h);
            f_blocks.push(b);
        }
        let l1 = V4Fn {
            cc: 0,
            entry: 0,
            allocas: vec![AllocaSlot { size: 16, align: 8 }],
            blocks: f_blocks.clone(),
        };
        let l2 = V4Fn {
            cc: 0,
            entry: 0,
            allocas: vec![AllocaSlot { size: 16, align: 8 }],
            blocks: f_blocks,
        };
        let hints = Arm64AtomHints {
            frame_size: 32,
            max_callee_stack: 64,
            chunks: vec![
                FrameChunk::LocalAlloca { slot: 0, size: 16 },
                FrameChunk::Saved,
                FrameChunk::Saved,
            ],
            callees: vec![Arm64CalleeDesc {
                sym: 0,
                target: TargetRef::Sym {
                    name: "helper_fn".to_string(),
                    weak: false,
                },
                addend: 0,
                cc_id: 0,
                stack_need: 64,
                flavor: AbiFlavor::Sysv,
                preserve_d_regs: vec![],
            }],
            data_refs: vec![Arm64DataRefDesc {
                sym: 1,
                target: TargetRef::Sym {
                    name: "const_tbl".to_string(),
                    weak: false,
                },
                addend: 0,
                sym_addend: 0,
            }],
            blocks: h_blocks,
            ..Arm64AtomHints::default()
        };
        EmitArm64Item {
            fn_name: name.to_string(),
            hints_name: None,
            l1_name: None,
            l2_name: None,
            chunks_name: None,
            callees_name: None,
            cert1_name: None,
            cert2_name: None,
            lower_name: None,
            atom_expr: format!("{name}Atom"),
            cc_table_expr: "myCcTable".to_string(),
            cc_expr: "myCcC 1 1".to_string(),
            max_callee_stack: 64,
            flavor: AbiFlavor::Sysv,
            hints,
            l1,
            l2: Some(l2),
            l2_hints: None,
            mask_dead_calls: None,
            expose_hints: true,
            expose_l1: true,
            expose_l2: true,
            expose_chunks: false,
            expose_callees: false,
            expose_cert1: true,
            expose_cert2: true,
            emit_no_tpidr: bridge == Arm64BridgeKind::NoTpidr,
            bridge_kind: bridge,
            inline_shards: 0,
        }
    }

    fn make_cps_item(name: &str, num_blocks: usize, sym_stacks: bool) -> EmitCpsItem {
        let mut h_blocks = Vec::with_capacity(num_blocks);
        let mut f_blocks = Vec::with_capacity(num_blocks);
        for i in 0..num_blocks {
            let (h, b) = sample_block(i * 8);
            h_blocks.push(h);
            f_blocks.push(b);
        }
        let l1 = V4Fn {
            cc: 0,
            entry: 0,
            allocas: vec![],
            blocks: f_blocks.clone(),
        };
        let l2 = V4Fn {
            cc: 0,
            entry: 0,
            allocas: vec![],
            blocks: f_blocks,
        };
        let hints = CpsAtomHints {
            entry_off: 0,
            entry_arg_locs: vec![Arm64Loc::X(0)],
            entry_sp_off: 0,
            entry_saved: vec![(Arm64Loc::X(19), SavedLocState::InReg)],
            entry_ret_state: SavedLocState::InReg,
            frame_size: 16,
            max_callee_stack: 0,
            chunks: vec![FrameChunk::Saved, FrameChunk::Saved],
            spills: vec![],
            callees: vec![Arm64CalleeDesc {
                sym: 0,
                target: TargetRef::Sym {
                    name: "callee_fn".to_string(),
                    weak: false,
                },
                addend: 0,
                cc_id: 0,
                stack_need: 0,
                flavor: AbiFlavor::Sysv,
                preserve_d_regs: vec![],
            }],
            adrp_syms: vec![],
            cps_calls: vec![],
            invokes: vec![],
            blocks: h_blocks,
        };
        EmitCpsItem {
            fn_name: name.to_string(),
            hints_name: None,
            l1_name: None,
            l2_name: None,
            cert1_name: None,
            cert2_name: None,
            sym_cert1_name: None,
            atom_expr: format!("{name}Atom"),
            cc_table_expr: "myCcTable".to_string(),
            cc_expr: "myCcC 1 1".to_string(),
            hints,
            l1,
            l2: Some(l2),
            l2_hints: None,
            expose_hints: true,
            expose_l1: true,
            expose_l2: true,
            expose_cert1: true,
            expose_cert2: true,
            emit_sym_callee_stacks: sym_stacks,
            sym_callee_stacks_helper: None,
            inline_shards: 0,
        }
    }

    fn make_concrete_item(name: &str) -> EmitConcreteItem {
        let (h0, b0) = sample_block(0);
        let l1 = V4Fn {
            cc: 0,
            entry: 0,
            allocas: vec![AllocaSlot { size: 0, align: 1 }],
            blocks: vec![b0.clone()],
        };
        let l2 = V4Fn {
            cc: 0,
            entry: 0,
            allocas: vec![AllocaSlot { size: 0, align: 1 }],
            blocks: vec![b0],
        };
        let hints = ConcreteAtomHints {
            entry_off: 0,
            entry_sp_off: 0,
            frame_size: 16,
            chunks: vec![
                FrameChunk::LocalAlloca { slot: 0, size: 0 },
                FrameChunk::Saved,
                FrameChunk::Saved,
            ],
            spills: vec![],
            custom_blocks: vec![0],
            blocks: vec![h0],
        };
        EmitConcreteItem {
            fn_name: name.to_string(),
            hints_name: None,
            l1_name: None,
            l2_name: None,
            l2_hints_name: None,
            cert1_name: None,
            cert2_name: None,
            facts_name: None,
            atom_expr: format!("{name}Atom"),
            placement_expr: "myBinPl".to_string(),
            cc_table_expr: "myCcTable".to_string(),
            cc_expr: "myCc".to_string(),
            sym_addrs_expr: "mySymAddrs".to_string(),
            hints,
            l1,
            l2: Some(l2),
            l2_hints: None,
            emit_facts: true,
        }
    }

    fn assert_common_invariants(file: &EmittedLeanFile) {
        assert!(
            file.content.starts_with("/-\nCopyright 2026 Google LLC"),
            "{}: missing Apache 2.0 header",
            file.rel_path
        );
        assert!(
            file.content.contains("\nmodule\n"),
            "{}: missing `module` directive",
            file.rel_path
        );
        assert!(
            file.content.contains("set_option autoImplicit false\n"),
            "{}: missing `set_option autoImplicit false`",
            file.rel_path
        );
        assert!(
            file.content.contains("set_option maxRecDepth 200000\n"),
            "{}: missing `set_option maxRecDepth 200000`",
            file.rel_path
        );
        assert!(
            !file.content.contains("maxHeartbeats"),
            "{}: must not emit `maxHeartbeats`",
            file.rel_path
        );
    }

    #[test]
    fn shard_range_math_even_and_never_empty() {
        assert_eq!(compute_shard_ranges(0, 4), vec![]);
        assert_eq!(
            compute_shard_ranges(100, 4),
            vec![(0, 25), (25, 25), (50, 25), (75, 25)]
        );
        let r131 = compute_shard_ranges(131, 10);
        assert_eq!(r131.len(), 10);
        assert!(r131.iter().all(|&(_, len)| len > 0 && len <= 14));
        assert_eq!(r131.iter().map(|&(_, len)| len).sum::<usize>(), 131);
        assert_eq!(r131.last(), Some(&(126, 5)));

        // When `shards` exceeds `total` or `ceil(total/shards) * (shards - 1) >= total`,
        // no empty shards are produced and the union covers `0..total` exactly.
        for total in 1..=25 {
            for shards in 1..=12 {
                let ranges = compute_shard_ranges(total, shards);
                assert!(!ranges.is_empty());
                assert!(ranges.len() <= shards);
                let mut cur = 0;
                for (start, len) in ranges {
                    assert_eq!(start, cur);
                    assert!(len > 0);
                    cur += len;
                }
                assert_eq!(cur, total);
            }
        }
    }

    #[test]
    fn single_file_arm64_with_bridge_mask_and_inline_shards() {
        let mut item = make_arm64_item("alpha", 6, Arm64BridgeKind::TpidrWith);
        item.mask_dead_calls = Some(MaskDeadCallsSpec {
            masked_atom_name: None,
            helper_fn: None,
            dead_offsets: vec![0x3f4, 0x438],
        });
        item.inline_shards = 3;
        item.expose_hints = false;
        item.expose_chunks = true;
        item.expose_callees = true;

        let header = EmitModuleHeader {
            module_prefix: "MyPkg.Generated".to_string(),
            out_rel_path: "AlphaV4.lean".to_string(),
            namespace: "MyPkg.Generated.Alpha".to_string(),
            public_imports: vec!["MyPkg.Atoms".to_string(), "MyPkg.V4Common".to_string()],
            private_imports: vec![],
            opens: vec!["MyPkg.Atoms".to_string()],
        };

        let files = emit_v4_synth_module(&header, &[EmitItem::Arm64(item)], 1).unwrap();
        assert_eq!(files.len(), 1);
        let f = &files[0];
        assert_eq!(f.rel_path, "AlphaV4.lean");
        assert_common_invariants(f);

        assert!(f.content.contains("public import ProofLib.Arm64.V4.Arm64AtomBridge"));
        assert!(f.content.contains("public import ProofLib.Core.V4.L2.Raise"));
        assert!(f.content.contains("@[expose] public def alpha_maskedAtom : AtomSep.ObjLink.CodeAtom :="));
        assert!(f.content.contains("![0x3f4, 0x438].contains r.offset"));
        assert!(f.content.contains("@[expose] public def alpha_chunks : List FrameChunk"));
        assert!(f.content.contains("@[expose] public def alpha_callees : List Arm64AtomCalleeDesc"));
        assert!(f.content.contains("private theorem alpha_cert1_hdr"));
        assert!(f.content.contains("private theorem alpha_cert1_s0"));
        assert!(f.content.contains("private theorem alpha_cert1_s2"));
        assert!(f.content.contains("checkArm64AtomBlocksAux_append_true _ _ _ _ _ _"));
        assert!(f.content.contains("checkArm64Atom_of_headerFor_and_blocksAux"));
        assert!(f.content.contains("public theorem alpha_cert1 :"));
        assert!(f.content.contains("public theorem alpha_cert2 :"));
        assert!(f.content.contains("L2.checkRaise .erased alpha_l1"));
        assert!(f.content.contains("public theorem alpha_lower"));
        assert!(f.content.contains("Arm64AbiLowerSoundTermTpidrWith.of_refines"));
        assert!(f.content.contains("L2.checkRaise_sound_term"));
        assert!(f.content.contains("arm64AtomBridge_abiLowerSoundTermTpidrWith"));
        assert!(f.content.contains("FrameChunksAbLayout 32 alpha_chunks"));
        assert!(f.content.contains("end MyPkg.Generated.Alpha"));
    }

    #[test]
    fn sharded_arm64_emits_meta_shards_and_top_with_tail_alloc_bridge() {
        let mut item = make_arm64_item("beta", 11, Arm64BridgeKind::TpidrWithTailAlloc);
        item.mask_dead_calls = Some(MaskDeadCallsSpec {
            masked_atom_name: Some("betaMasked".to_string()),
            helper_fn: Some("maskDeadCallsAtom".to_string()),
            dead_offsets: vec![0x40],
        });
        let header = EmitModuleHeader {
            module_prefix: "MyPkg.Generated".to_string(),
            out_rel_path: "Sub/BetaV4.lean".to_string(),
            namespace: "MyPkg.Generated.Sub".to_string(),
            public_imports: vec!["MyPkg.Atoms".to_string()],
            private_imports: vec![],
            opens: vec!["MyPkg".to_string()],
        };

        let files = emit_v4_synth_module(&header, &[EmitItem::Arm64(item)], 4).unwrap();
        // 11 blocks with 4 shards -> ceil(11/4) = 3 -> ranges: (0,3), (3,3), (6,3), (9,2) => 4 shards + Meta + Top = 6 files
        assert_eq!(files.len(), 6);
        for f in &files {
            assert_common_invariants(f);
        }

        assert_eq!(files[0].rel_path, "Sub/BetaV4/Meta.lean");
        assert!(files[0].content.contains("@[expose] public def betaMasked : AtomSep.ObjLink.CodeAtom :=\n  maskDeadCallsAtom betaAtom [0x40]"));
        assert!(files[0].content.contains("@[expose] public def beta_mcfg0"));
        assert!(files[0].content.contains("@[expose] public def beta_initFreeSlots"));
        assert!(files[0].content.contains("@[expose] public def beta_hints_s0"));
        assert!(files[0].content.contains("(beta_hints.blocks.drop 9).take 2"));
        assert!(files[0].content.contains("@[expose] public def beta_l1_s3"));

        for i in 0..4 {
            assert_eq!(files[1 + i].rel_path, format!("Sub/BetaV4/Shard{i}.lean"));
            assert!(files[1 + i].content.contains("public import MyPkg.Generated.Sub.BetaV4.Meta"));
            assert!(files[1 + i].content.contains(&format!("public theorem beta_cert1_s{i} :")));
            assert!(files[1 + i].content.contains("checkArm64AtomBlocksAux betaMasked"));
        }

        let top = &files[5];
        assert_eq!(top.rel_path, "Sub/BetaV4.lean");
        assert!(top.content.contains("public import MyPkg.Generated.Sub.BetaV4.Meta"));
        for i in 0..4 {
            assert!(top.content.contains(&format!("\nimport MyPkg.Generated.Sub.BetaV4.Shard{i}\n")));
        }
        assert!(top.content.contains("checkArm64AtomHeaderFor betaMasked"));
        assert!(top.content.contains("checkArm64AtomBlocksAux_append_true _ _ _ _ _ _"));
        assert!(top.content.contains("checkArm64Atom_of_headerFor_and_blocksAux"));
        assert!(top.content.contains("Arm64AbiLowerSoundTermTpidrWithEnv.of_refines"));
        assert!(top.content.contains("arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc"));
    }

    #[test]
    fn sharded_cps_with_sym_callee_stacks() {
        let item = make_cps_item("gamma", 13, true);
        let header = EmitModuleHeader {
            module_prefix: "MyPkg.Generated".to_string(),
            out_rel_path: "GammaV4.lean".to_string(),
            namespace: "MyPkg.Generated.Gamma".to_string(),
            public_imports: vec!["MyPkg.Atoms".to_string()],
            private_imports: vec![],
            opens: vec![],
        };

        let files = emit_v4_synth_module(&header, &[EmitItem::Cps(item)], 4).unwrap();
        // 13 blocks / 4 shards -> chunk = 4 -> (0,4), (4,4), (8,4), (12,1) => 4 shards + Meta + Top = 6 files
        assert_eq!(files.len(), 6);
        for f in &files {
            assert_common_invariants(f);
        }

        assert_eq!(files[0].rel_path, "GammaV4/Meta.lean");
        assert!(files[0].content.contains("public import ProofLib.Arm64.V4.Arm64AtomCps"));
        assert!(files[0].content.contains("@[expose] public def gamma_hints : CpsAtomHints"));
        assert!(files[0].content.contains("@[expose] public def gamma_l1 : V4Fn"));
        assert!(files[0].content.contains("@[expose] public def gamma_l2 : V4Fn"));

        assert_eq!(files[4].rel_path, "GammaV4/Shard3.lean");
        assert!(files[4].content.contains("((gamma_hints.blocks.drop 12).take 1)"));
        assert!(files[4].content.contains("((gamma_l1.blocks.drop 12).take 1)"));

        let top = &files[5];
        assert_eq!(top.rel_path, "GammaV4.lean");
        assert!(top.content.contains("private theorem list_take_drop_split"));
        assert!(top.content.contains("have hDropH : gamma_hints.blocks.drop 13 = [] := rfl"));
        assert!(top.content.contains("have hDropB : gamma_l1.blocks.drop 13 = [] := rfl"));
        assert!(top.content.contains("checkCpsBlocksAux_append _ _ _ _ _ _ _ _ _ _ gamma_cert1_s3 hTail"));
        assert!(top.content.contains("rw [list_take_drop_split gamma_hints.blocks 12 1, list_take_drop_split gamma_l1.blocks 12 1]"));
        assert!(top.content.contains("checkCpsAtom_of_header_and_blocks _ _ _ _ _ gamma_cert1_hdr ?_"));
        assert!(top.content.contains("private theorem checkCpsAtom_mapCalleeStacks"));
        assert!(top.content.contains("public theorem gamma_cert1_sym"));
        assert!(top.content.contains("checkCpsAtom_mapCalleeStacks gammaAtom myCcTable (myCcC 1 1) gamma_hints gamma_l1 maxCallee' f gamma_cert1 hLe"));
    }

    #[test]
    fn grouped_mixed_arm64_and_cps_module() {
        let mut arm_item = make_arm64_item("fnA", 5, Arm64BridgeKind::NoTpidr);
        arm_item.l2 = None;
        let cps_item = make_cps_item("fnB", 7, true);

        let header = EmitModuleHeader {
            module_prefix: "MyPkg.Generated".to_string(),
            out_rel_path: "GroupV4.lean".to_string(),
            namespace: "MyPkg.Generated.Group".to_string(),
            public_imports: vec!["MyPkg.Atoms".to_string()],
            private_imports: vec![],
            opens: vec![],
        };

        // Single-file grouped mixed Arm64 + CPS
        let single = emit_v4_synth_module(
            &header,
            &[EmitItem::Arm64(arm_item.clone()), EmitItem::Cps(cps_item.clone())],
            1,
        )
        .unwrap();
        assert_eq!(single.len(), 1);
        assert_common_invariants(&single[0]);
        assert!(single[0].content.contains("public import ProofLib.Arm64.V4.Arm64AtomBridge"));
        assert!(single[0].content.contains("public import ProofLib.Arm64.V4.Arm64AtomCps"));
        assert!(single[0].content.contains("private theorem fnA_no_tpidr :"));
        assert!(single[0].content.contains("arm64AtomBridge_abiLowerSoundTermNoTpidr"));
        assert!(single[0].content.contains("public theorem fnB_cert1 :"));
        assert!(single[0].content.contains("public theorem fnB_cert1_sym"));

        // Sharded grouped mixed Arm64 (5 blks -> 3 shards: 2,2,1) + CPS (7 blks -> 3 shards: 3,3,1)
        let sharded = emit_v4_synth_module(
            &header,
            &[EmitItem::Arm64(arm_item), EmitItem::Cps(cps_item)],
            3,
        )
        .unwrap();
        assert_eq!(sharded.len(), 5); // Meta + 3 Shards + Top
        for f in &sharded {
            assert_common_invariants(f);
        }
        assert!(sharded[1].content.contains("public theorem fnA_cert1_s0"));
        assert!(sharded[1].content.contains("public theorem fnB_cert1_s0"));
        assert!(sharded[3].content.contains("public theorem fnA_cert1_s2"));
        assert!(sharded[3].content.contains("public theorem fnB_cert1_s2"));
        let top = &sharded[4];
        assert!(top.content.contains("public theorem fnA_cert1 :"));
        assert!(top.content.contains("public theorem fnA_lower"));
        assert!(top.content.contains("public theorem fnB_cert1 :"));
        assert!(top.content.contains("public theorem fnB_cert1_sym"));
    }

    #[test]
    fn concrete_atom_module_with_facts_and_l2_hints() {
        let item1 = make_concrete_item("startupA");
        let mut item2 = make_concrete_item("startupB");
        item2.hints.custom_blocks.clear();
        item2.l1.blocks[0].term = Term::TailCall(0, 0, vec![0]);

        let header = EmitModuleHeader {
            module_prefix: "MyPkg.Generated".to_string(),
            out_rel_path: "ConcreteV4.lean".to_string(),
            namespace: "MyPkg.Generated.Concrete".to_string(),
            public_imports: vec!["MyPkg.ConcreteBridge".to_string()],
            private_imports: vec![],
            opens: vec!["MyPkg.ConcreteBridge".to_string()],
        };

        let files = emit_v4_synth_module(
            &header,
            &[EmitItem::Concrete(item1), EmitItem::Concrete(item2)],
            1,
        )
        .unwrap();
        assert_eq!(files.len(), 1);
        let f = &files[0];
        assert_common_invariants(f);

        assert!(f.content.contains("public import ProofLib.Core.V4.L2.Raise"));
        assert!(f.content.contains("@[expose] public def startupA_hints : ConcreteAtomHints"));
        assert!(f.content.contains("@[expose] public def startupA_l2Hints : L2.L2Hints :=\n  L2.L2Hints.canonical .erased"));
        assert!(f.content.contains("checkConcreteAtom startupAAtom myBinPl myCcTable myCc"));
        assert!(f.content.contains("public theorem startupA_cert2 :"));
        assert!(f.content.contains("fnHasNoSyscall startupA_l2 = true"));
        assert!(f.content.contains("fnHasTailCall startupA_l1 = false"));
        assert!(f.content.contains("fnHasNonCustomExit startupA_hints startupA_l1 = false"));

        assert!(f.content.contains("fnHasTailCall startupB_l1 = true"));
        assert!(f.content.contains("fnHasNonCustomExit startupB_hints startupB_l1 = true"));
    }

    #[test]
    fn arm64_tpidr_syms_and_validation_checks() {
        let mut item = make_arm64_item("delta", 2, Arm64BridgeKind::Tpidr);
        item.hints.syms.push(crate::v4_synth::ir::Arm64AtomSymDesc {
            sym: 2,
            target: TargetRef::Sym {
                name: "sym_tbl".to_string(),
                weak: false,
            },
            addend: 0,
        });
        let header = EmitModuleHeader {
            module_prefix: "MyPkg.Generated".to_string(),
            out_rel_path: "DeltaV4.lean".to_string(),
            namespace: "MyPkg.Generated.Delta".to_string(),
            public_imports: vec!["MyPkg.Atoms".to_string()],
            private_imports: vec![],
            opens: vec![],
        };
        let files = emit_v4_synth_module(&header, &[EmitItem::Arm64(item.clone())], 1).unwrap();
        assert_eq!(files.len(), 1);
        assert_common_invariants(&files[0]);
        assert!(files[0].content.contains("arm64AtomBridge_abiLowerSoundTermTpidr_syms"));
        assert!(files[0].content.contains("Arm64AbiLowerSoundTermTpidr.of_refines"));

        // Validation errors
        assert!(emit_v4_synth_module(&header, &[], 1).is_err());
        let mut bad_len = item.clone();
        bad_len.l1.blocks.pop();
        assert!(emit_v4_synth_module(&header, &[EmitItem::Arm64(bad_len)], 1).is_err());
        let mut bad_flavor = item;
        bad_flavor.flavor = AbiFlavor::FixedX18;
        assert!(emit_v4_synth_module(&header, &[EmitItem::Arm64(bad_flavor)], 1).is_err());
    }

    #[test]
    fn musl_item_and_standalone_no_tpidr_emission() {
        let mut arm_item = make_arm64_item("throwHelper", 1, Arm64BridgeKind::None);
        arm_item.emit_no_tpidr = true;
        arm_item.l2 = None;

        let (h0, b0) = sample_block(0);
        let l1 = V4Fn {
            cc: 0,
            entry: 0,
            allocas: vec![],
            blocks: vec![b0.clone()],
        };
        let l2 = V4Fn {
            cc: 0,
            entry: 0,
            allocas: vec![],
            blocks: vec![b0],
        };
        let musl_hints = crate::v4_synth::ir::MuslAtomHints {
            frame_size: 0,
            max_callee_stack: 0,
            chunks: vec![],
            spills: vec![],
            callees: vec![],
            blocks: vec![h0],
            data_refs: vec![],
            got_refs: vec![],
            ind_calls: vec![],
            svc_calls: vec![],
        };
        let musl_item = EmitMuslItem {
            fn_name: "sysHelper".to_string(),
            hints_name: None,
            l1_name: None,
            l2_name: None,
            cert1_name: None,
            cert2_name: None,
            atom_expr: "sysHelperAtom".to_string(),
            cc_table_expr: "myCcTable".to_string(),
            hints: musl_hints.clone(),
            l1: l1.clone(),
            l2: Some(l2.clone()),
            l2_hints: None,
            expose_hints: true,
            expose_l1: true,
            expose_l2: true,
            expose_cert1: true,
            expose_cert2: true,
            skip_cert1: false,
        };
        let musl_skip = EmitMuslItem {
            fn_name: "sysSkipped".to_string(),
            hints_name: None,
            l1_name: None,
            l2_name: None,
            cert1_name: None,
            cert2_name: None,
            atom_expr: "sysSkippedAtom".to_string(),
            cc_table_expr: "myCcTable".to_string(),
            hints: musl_hints,
            l1,
            l2: Some(l2),
            l2_hints: None,
            expose_hints: true,
            expose_l1: true,
            expose_l2: true,
            expose_cert1: true,
            expose_cert2: true,
            skip_cert1: true,
        };

        let header = EmitModuleHeader {
            module_prefix: "MyPkg.Generated".to_string(),
            out_rel_path: "MuslMixV4.lean".to_string(),
            namespace: "MyPkg.V4".to_string(),
            public_imports: vec!["MyPkg.Atoms".to_string()],
            private_imports: vec![],
            opens: vec![],
        };
        let files = emit_v4_synth_module(
            &header,
            &[
                EmitItem::Arm64(arm_item),
                EmitItem::Musl(musl_item),
                EmitItem::Musl(musl_skip),
            ],
            1,
        )
        .unwrap();
        assert_eq!(files.len(), 1);
        assert_common_invariants(&files[0]);
        assert!(files[0].content.contains("public theorem throwHelper_no_tpidr :"));
        assert!(files[0].content.contains("public theorem sysHelper_cert1 :"));
        assert!(files[0].content.contains("checkMuslAtom sysHelperAtom myCcTable sysHelper_hints sysHelper_l1 = true"));
        assert!(files[0].content.contains("public theorem sysHelper_cert2 :"));
        assert!(!files[0].content.contains("sysSkipped_cert1"));
        assert!(files[0].content.contains("public theorem sysSkipped_cert2 :"));
    }
}
