// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Batch driver wiring `decompile.toml` targets (`v4_mode = "synth" | "cps" | "concrete"`)
//! into the offline ProofLib V4 certificate synthesizers and Lean 4 module emitter.
//!
//! Caches parsed `*Atoms.lean` files and `*BinPlacement.lean` decision trees across the entire
//! batch, groups targets sharing the same resolved `out` path into one Lean module (preserving
//! first-seen order and supporting mixed `synth` + `cps` modules and multiple `*Atoms.lean`
//! sources per module), and writes every generated file (single, grouped, or sharded
//! `<Stem>/Meta.lean` + `<Stem>/Shard{i}.lean` + `<Out>.lean`) for `--out-manifest` tracking.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use anyhow::{Context, Result, bail};
use regex::Regex;

use crate::atoms::{self, ParsedCodeAtom};
use crate::config::{
    self, ResolvedTarget, V4CalleeConfig, V4ConcreteCustomConfig, V4ConcreteInitEntryConfig,
    V4JumpTableExtConfig, V4SynthMode,
};
use crate::infer;

use super::arm64_decode::{Instr, LinkPlacement, decode, word32_le};
use super::arm64_synth::{
    Arm64AtomSynthConfig, SynthAtom, synth_arm64_atom, synth_arm64_atom_l2,
};
use super::concrete_synth::{
    ConcreteCallSite, ConcreteInitEntry, ConcreteSynthConfig, synth_concrete_atom,
    synth_concrete_atom_l2,
};
use super::cps_synth::{
    CpsAtomSynthConfig, CpsInvokeSpec, CpsNoreturnSpec, synth_cps_atom, synth_cps_atom_l2,
};
use super::emit::{
    Arm64BridgeKind, EmitArm64Item, EmitConcreteItem, EmitCpsItem, EmitItem, EmitModuleHeader,
    EmitMuslItem, MaskDeadCallsSpec, emit_v4_synth_module,
};
use super::ir::{
    AbiFlavor, Arm64AtomCalleeDesc, Arm64DataRefDesc, Arm64GotPairDesc, Arm64IndCallDesc,
    Arm64IndCalleeDesc, Arm64JumpTableDesc, Arm64JumpTableHint, Arm64Loc, Arm64TlsDescRefDesc,
    AtomId, CallConvSpec, ConcreteCustomKind, CpsAdrpSymDesc, FrameChunk, L2Hints, MemW,
    MuslGotRefDesc, MuslIndCallDesc, MuslSvcCallDesc, SavedLocState, SpillSlotDesc, TargetRef,
};
use super::musl_synth::{MuslAtomSynthConfig, synth_musl_atom, synth_musl_atom_l2};

// ============================================================================
// 1. Compact Config String Parsers
// ============================================================================

fn parse_usize_auto(s: &str) -> Result<usize> {
    let t = s.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        usize::from_str_radix(hex, 16).with_context(|| format!("invalid hex integer `{s}`"))
    } else {
        t.parse::<usize>()
            .with_context(|| format!("invalid integer `{s}`"))
    }
}

fn parse_i64_auto(s: &str) -> Result<i64> {
    let t = s.trim();
    if let Some(rest) = t.strip_prefix('-') {
        let r = rest.trim();
        let mag = if let Some(hex) = r.strip_prefix("0x").or_else(|| r.strip_prefix("0X")) {
            i64::from_str_radix(hex, 16)
                .with_context(|| format!("invalid negative hex integer `{s}`"))?
        } else {
            r.parse::<i64>()
                .with_context(|| format!("invalid negative integer `{s}`"))?
        };
        Ok(-mag)
    } else if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        i64::from_str_radix(hex, 16).with_context(|| format!("invalid hex integer `{s}`"))
    } else {
        t.parse::<i64>()
            .with_context(|| format!("invalid integer `{s}`"))
    }
}

/// Parse one architectural AArch64 location (`x0..x30`, `w0..w30`, `fp`, `lr`, `sp`,
/// `v0..v31`/`d0..d31`/`s0..s31`/`q0..q31`, `flagN`/`flagZ`/`flagC`/`flagV`).
pub fn parse_arm64_loc(s: &str) -> Result<Arm64Loc> {
    let raw = s.trim().trim_start_matches('.');
    let lower = raw.to_ascii_lowercase();
    match lower.as_str() {
        "sp" => return Ok(Arm64Loc::Sp),
        "fp" => return Ok(Arm64Loc::X(29)),
        "lr" => return Ok(Arm64Loc::X(30)),
        "flagn" | "n" => return Ok(Arm64Loc::FlagN),
        "flagz" | "z" => return Ok(Arm64Loc::FlagZ),
        "flagc" | "c" => return Ok(Arm64Loc::FlagC),
        "flagv" | "v" => return Ok(Arm64Loc::FlagV),
        _ => {}
    }
    if let Some(rest) = lower.strip_prefix('x').or_else(|| lower.strip_prefix('w')) {
        let idx: u8 = rest
            .parse()
            .with_context(|| format!("invalid GPR location `{s}` (expected x0..x30)"))?;
        if idx > 30 {
            bail!("GPR location `{s}` out of range (expected x0..x30)");
        }
        return Ok(Arm64Loc::X(idx));
    }
    if let Some(rest) = lower
        .strip_prefix('v')
        .or_else(|| lower.strip_prefix('d'))
        .or_else(|| lower.strip_prefix('s'))
        .or_else(|| lower.strip_prefix('q'))
    {
        let idx: u8 = rest
            .parse()
            .with_context(|| format!("invalid vector/FP location `{s}` (expected v0..v31/d0..d31)"))?;
        if idx > 31 {
            bail!("vector/FP location `{s}` out of range (expected v0..v31/d0..d31)");
        }
        return Ok(Arm64Loc::V(idx));
    }
    bail!(
        "invalid Arm64Loc `{s}` (expected x0..x30, sp, v0..v31/d0..d31, or flagN/flagZ/flagC/flagV)"
    )
}

/// Parse one compact `v4_chunks` entry:
/// - `"saved"` or `"saved:<reg>"` (e.g. `"saved:x29"`, `"saved:d8"`) -> `FrameChunk::Saved`
/// - `"local:<slot>:<size>"` (e.g. `"local:0:32"`) -> `FrameChunk::LocalAlloca { slot, size }`
/// - `"pad:<size>"` (e.g. `"pad:8"`) -> `FrameChunk::Pad(size)`
pub fn parse_v4_chunk(s: &str) -> Result<FrameChunk> {
    let trimmed = s.trim();
    if trimmed.eq_ignore_ascii_case("saved") {
        return Ok(FrameChunk::Saved);
    }
    let parts: Vec<&str> = trimmed.split(':').map(str::trim).collect();
    match parts.as_slice() {
        [kind, reg] if kind.eq_ignore_ascii_case("saved") => {
            let loc = parse_arm64_loc(reg).with_context(|| {
                format!("invalid register in `v4_chunks` entry `{s}`")
            })?;
            if !matches!(loc, Arm64Loc::X(_) | Arm64Loc::V(_)) {
                bail!("`v4_chunks` saved register `{s}` must be a GPR or FP/SIMD register");
            }
            Ok(FrameChunk::Saved)
        }
        [kind, slot_s, size_s] if kind.eq_ignore_ascii_case("local") => {
            let slot = parse_usize_auto(slot_s)
                .with_context(|| format!("invalid slot index in `v4_chunks` entry `{s}`"))?;
            let size = parse_usize_auto(size_s)
                .with_context(|| format!("invalid byte size in `v4_chunks` entry `{s}`"))?;
            Ok(FrameChunk::LocalAlloca { slot, size })
        }
        [kind, size_s] if kind.eq_ignore_ascii_case("pad") => {
            let size = parse_usize_auto(size_s)
                .with_context(|| format!("invalid byte size in `v4_chunks` entry `{s}`"))?;
            Ok(FrameChunk::Pad(size))
        }
        _ => bail!(
            "invalid `v4_chunks` entry `{s}` (expected `\"saved\"`, `\"saved:<reg>\"`, `\"local:<slot>:<size>\"`, or `\"pad:<size>\"`)"
        ),
    }
}

fn find_local_alloca_slot_at_off(
    frame_size: usize,
    chunks: &[FrameChunk],
    target_off: i64,
) -> Option<usize> {
    let mut cur = -(frame_size as i64);
    for &c in chunks {
        if let FrameChunk::LocalAlloca { slot, .. } = c
            && cur == target_off
        {
            return Some(slot);
        }
        cur += c.bytes() as i64;
    }
    None
}

/// Parse one compact `v4_spills` entry:
/// - `"<reg>:<off>"` (e.g. `"x19:-16"`, `"d8:-32"`)
/// - `"<slot>:<off>"` (e.g. `"0:-32"`)
/// - `"<slot>:<off>:<size>"` (e.g. `"0:-32:8"`)
pub fn parse_v4_spill(
    s: &str,
    idx: usize,
    chunks: &[FrameChunk],
    frame_size: usize,
) -> Result<SpillSlotDesc> {
    let parts: Vec<&str> = s.trim().split(':').map(str::trim).collect();
    match parts.as_slice() {
        [slot_s, off_s, size_s] => {
            let slot = parse_usize_auto(slot_s)
                .with_context(|| format!("invalid slot in `v4_spills` entry `{s}`"))?;
            let offset_from_entry_sp = parse_i64_auto(off_s)
                .with_context(|| format!("invalid offset in `v4_spills` entry `{s}`"))?;
            let size = parse_usize_auto(size_s)
                .with_context(|| format!("invalid size in `v4_spills` entry `{s}`"))?;
            Ok(SpillSlotDesc {
                slot,
                offset_from_entry_sp,
                size,
            })
        }
        [head, off_s] => {
            let offset_from_entry_sp = parse_i64_auto(off_s)
                .with_context(|| format!("invalid offset in `v4_spills` entry `{s}`"))?;
            if let Ok(slot) = parse_usize_auto(head) {
                return Ok(SpillSlotDesc {
                    slot,
                    offset_from_entry_sp,
                    size: 8,
                });
            }
            let loc = parse_arm64_loc(head)
                .with_context(|| format!("invalid register/slot in `v4_spills` entry `{s}`"))?;
            let lower = head.to_ascii_lowercase();
            let size = match loc {
                Arm64Loc::X(_) => 8,
                Arm64Loc::V(_) => {
                    if lower.starts_with('d') {
                        8
                    } else if lower.starts_with('s') {
                        4
                    } else {
                        16
                    }
                }
                _ => bail!("`v4_spills` register `{s}` must be a GPR or FP/SIMD register"),
            };
            let slot = find_local_alloca_slot_at_off(frame_size, chunks, offset_from_entry_sp)
                .unwrap_or(idx);
            Ok(SpillSlotDesc {
                slot,
                offset_from_entry_sp,
                size,
            })
        }
        _ => bail!(
            "invalid `v4_spills` entry `{s}` (expected `\"<reg>:<off>\"`, `\"<slot>:<off>\"`, or `\"<slot>:<off>:<size>\"`)"
        ),
    }
}

fn parse_mem_width(s: &str) -> Result<MemW> {
    match s.trim().trim_start_matches('.').to_ascii_lowercase().as_str() {
        "w8" | "1" | "m8" => Ok(MemW::W8),
        "w16" | "2" | "m16" => Ok(MemW::W16),
        "w32" | "4" | "m32" => Ok(MemW::W32),
        "w64" | "8" | "m64" => Ok(MemW::W64),
        "w128" | "16" | "m128" => Ok(MemW::W128),
        other => bail!("invalid memory width `{other}` (expected w8/w16/w32/w64/w128)"),
    }
}

/// Parse a `SavedLocState` (`"inReg"`, `"spilled:-16"`, `"spilled:-16:w64"`).
pub fn parse_saved_loc_state(s: &str) -> Result<SavedLocState> {
    let t = s.trim().trim_start_matches('.');
    if t.eq_ignore_ascii_case("inreg") || t.eq_ignore_ascii_case("in_reg") {
        return Ok(SavedLocState::InReg);
    }
    let parts: Vec<&str> = t.split(':').map(str::trim).collect();
    match parts.as_slice() {
        [k, off_s] if k.eq_ignore_ascii_case("spilled") => {
            let off_from_entry_sp = parse_i64_auto(off_s)
                .with_context(|| format!("invalid spilled offset in `{s}`"))?;
            Ok(SavedLocState::Spilled {
                off_from_entry_sp,
                w: MemW::W64,
            })
        }
        [k, off_s, w_s] if k.eq_ignore_ascii_case("spilled") => {
            let off_from_entry_sp = parse_i64_auto(off_s)
                .with_context(|| format!("invalid spilled offset in `{s}`"))?;
            let w = parse_mem_width(w_s)?;
            Ok(SavedLocState::Spilled {
                off_from_entry_sp,
                w,
            })
        }
        _ => bail!(
            "invalid SavedLocState `{s}` (expected `\"inReg\"`, `\"spilled:<off>\"`, or `\"spilled:<off>:<w>\"`)"
        ),
    }
}

/// Parse one `v4_entry_saved` / `v4_init_entry.saved` item:
/// - `"x19"` or `"x19:inReg"` -> `(X(19), InReg)`
/// - `"x19:spilled:-16"` / `"x19:spilled:-16:w64"` / `"x19:-16"` -> `(X(19), Spilled { .. })`
pub fn parse_entry_saved_item(s: &str) -> Result<(Arm64Loc, SavedLocState)> {
    let parts: Vec<&str> = s.trim().split(':').map(str::trim).collect();
    match parts.as_slice() {
        [reg] => Ok((parse_arm64_loc(reg)?, SavedLocState::InReg)),
        [reg, state] => {
            let loc = parse_arm64_loc(reg)?;
            if state.eq_ignore_ascii_case("inreg") || state.eq_ignore_ascii_case("in_reg") {
                Ok((loc, SavedLocState::InReg))
            } else {
                let off_from_entry_sp = parse_i64_auto(state).with_context(|| {
                    format!("invalid saved state in `{s}` (expected `inReg` or signed offset)")
                })?;
                Ok((
                    loc,
                    SavedLocState::Spilled {
                        off_from_entry_sp,
                        w: MemW::W64,
                    },
                ))
            }
        }
        [reg, mid, tail] => {
            let loc = parse_arm64_loc(reg)?;
            if mid.eq_ignore_ascii_case("spilled") {
                let off_from_entry_sp = parse_i64_auto(tail)
                    .with_context(|| format!("invalid spilled offset in `{s}`"))?;
                Ok((
                    loc,
                    SavedLocState::Spilled {
                        off_from_entry_sp,
                        w: MemW::W64,
                    },
                ))
            } else {
                let off_from_entry_sp = parse_i64_auto(mid)
                    .with_context(|| format!("invalid spilled offset in `{s}`"))?;
                let w = parse_mem_width(tail)?;
                Ok((
                    loc,
                    SavedLocState::Spilled {
                        off_from_entry_sp,
                        w,
                    },
                ))
            }
        }
        [reg, k, off_s, w_s] if k.eq_ignore_ascii_case("spilled") => {
            let loc = parse_arm64_loc(reg)?;
            let off_from_entry_sp = parse_i64_auto(off_s)
                .with_context(|| format!("invalid spilled offset in `{s}`"))?;
            let w = parse_mem_width(w_s)?;
            Ok((
                loc,
                SavedLocState::Spilled {
                    off_from_entry_sp,
                    w,
                },
            ))
        }
        _ => bail!(
            "invalid saved-register entry `{s}` (expected `\"<reg>\"`, `\"<reg>:inReg\"`, `\"<reg>:<off>\"`, or `\"<reg>:spilled:<off>[:<w>]\"`)"
        ),
    }
}

pub fn parse_abi_flavor(s: Option<&str>) -> Result<AbiFlavor> {
    match s.map(|v| v.trim().trim_start_matches('.')) {
        None | Some("") | Some("sysv") | Some("Sysv") => Ok(AbiFlavor::Sysv),
        Some("fixed_x18") | Some("fixedX18") | Some("fixed-x18") | Some("FixedX18") => {
            Ok(AbiFlavor::FixedX18)
        }
        Some(other) => bail!("invalid ABI flavor `{other}` (expected `\"sysv\"` or `\"fixed_x18\"`)"),
    }
}

pub fn parse_bridge_kind(
    s: Option<&str>,
    no_tpidr: bool,
    emit_with: bool,
    has_tail_alloc: bool,
) -> Result<Arm64BridgeKind> {
    match s.map(str::trim) {
        Some("none") => Ok(Arm64BridgeKind::None),
        Some("tpidr") => Ok(Arm64BridgeKind::Tpidr),
        Some("tpidr_with") => Ok(Arm64BridgeKind::TpidrWith),
        Some("tpidr_with_tail_alloc") => Ok(Arm64BridgeKind::TpidrWithTailAlloc),
        Some("no_tpidr") => Ok(Arm64BridgeKind::NoTpidr),
        Some(other) => bail!(
            "invalid `v4_bridge_kind = \"{other}\"` (expected `\"none\"`, `\"tpidr\"`, `\"tpidr_with\"`, `\"tpidr_with_tail_alloc\"`, or `\"no_tpidr\"`)"
        ),
        None => {
            if no_tpidr {
                Ok(Arm64BridgeKind::NoTpidr)
            } else if emit_with {
                if has_tail_alloc {
                    Ok(Arm64BridgeKind::TpidrWithTailAlloc)
                } else {
                    Ok(Arm64BridgeKind::TpidrWith)
                }
            } else {
                Ok(Arm64BridgeKind::None)
            }
        }
    }
}

// ============================================================================
// 2. Cached `*Atoms.lean` and `*BinPlacement.lean` Loaders
// ============================================================================

static ATOM_ID_ANGLE_DEF_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r#"^(?:@\[expose\]\s+)?(?:public\s+)?def\s+([A-Za-z0-9_']+)AtomId\s*:\s*(?:(?:AtomSep|Carbon)\.ObjLink\.)?AtomId\s*:=\s*⟨"([^"]*)"\s*,\s*(\d+)⟩"#,
    )
    .unwrap()
});

static ATOM_ID_BRACE_DEF_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r#"^(?:@\[expose\]\s+)?(?:public\s+)?def\s+([A-Za-z0-9_']+)AtomId\s*:\s*(?:(?:AtomSep|Carbon)\.ObjLink\.)?AtomId\s*:=\s*\{\s*unit\s*:=\s*"([^"]*)"\s*,\s*idx\s*:=\s*(\d+)\s*\}"#,
    )
    .unwrap()
});

static OBJ_ATOM_ID_DEF_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r#"^(?:@\[expose\]\s+)?(?:public\s+)?def\s+([A-Za-z0-9_']+)AtomId\s*:\s*(?:(?:AtomSep|Carbon)\.ObjLink\.)?ObjAtomId\s*:=\s*\{\s*obj\s*:=\s*(\d+)\s*,\s*sec\s*:=\s*(\d+)\s*\}"#,
    )
    .unwrap()
});

static INLINE_ID_ANGLE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"id\s*:=\s*⟨"([^"]*)"\s*,\s*(\d+)⟩"#).unwrap());

static INLINE_ID_BRACE_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"id\s*:=\s*\{\s*unit\s*:=\s*"([^"]*)"\s*,\s*idx\s*:=\s*(\d+)\s*\}"#).unwrap()
});

static CODE_OR_DATA_HDR_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"^(?:@\[expose\]\s+)?(?:public\s+)?def\s+([A-Za-z0-9_']+)Atom\s*:\s*(?:(?:AtomSep|Carbon)\.ObjLink\.)?(?:CodeAtom|ObjDataAtom)\s*:=",
    )
    .unwrap()
});

static LINK_PLACEMENT_DEF_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"^(?:@\[expose\]\s+)?(?:public\s+)?def\s+([A-Za-z0-9_']+)\s*:\s*(?:AtomSep\.ObjLink\.)?LinkPlacement\b",
    )
    .unwrap()
});

fn parse_atom_ids_from_lean(src: &str) -> HashMap<String, AtomId> {
    let mut map = HashMap::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut cur_atom: Option<String> = None;

    for line in &lines {
        let trimmed = line.trim();
        if let Some(c) = ATOM_ID_ANGLE_DEF_RE
            .captures(trimmed)
            .or_else(|| ATOM_ID_BRACE_DEF_RE.captures(trimmed))
        {
            if let Ok(idx) = c[3].parse::<usize>() {
                let ident = c[1].to_string();
                let id = AtomId::new(c[2].to_string(), idx);
                map.insert(format!("{ident}AtomId"), id.clone());
                map.insert(ident, id);
            }
            continue;
        }
        if let Some(c) = OBJ_ATOM_ID_DEF_RE.captures(trimmed) {
            if let (Ok(obj), Ok(sec)) = (c[2].parse::<usize>(), c[3].parse::<usize>()) {
                let ident = c[1].to_string();
                let id = AtomId::new(format!("obj{obj}"), sec);
                map.insert(format!("{ident}AtomId"), id.clone());
                map.insert(ident, id);
            }
            continue;
        }
        if let Some(c) = CODE_OR_DATA_HDR_RE.captures(trimmed) {
            cur_atom = Some(c[1].to_string());
        }
        if let Some(ref ident) = cur_atom {
            if let Some(c) = INLINE_ID_ANGLE_RE
                .captures(trimmed)
                .or_else(|| INLINE_ID_BRACE_RE.captures(trimmed))
            {
                if let Ok(idx) = c[2].parse::<usize>() {
                    let id = AtomId::new(c[1].to_string(), idx);
                    map.entry(format!("{ident}AtomId")).or_insert_with(|| id.clone());
                    map.entry(ident.clone()).or_insert(id);
                }
            }
            if trimmed == "}" || line.trim_end().ends_with("  }") {
                cur_atom = None;
            }
        }
    }
    map
}

fn infer_placement_expr_from_lean(src: &str) -> Option<String> {
    for line in src.lines() {
        if let Some(c) = LINK_PLACEMENT_DEF_RE.captures(line.trim()) {
            return Some(c[1].to_string());
        }
    }
    None
}

/// Cached parsed `*Atoms.lean` metadata reused across all targets in a batch.
pub struct ParsedAtomsCache {
    pub code_atoms: Vec<ParsedCodeAtom>,
    pub exports: BTreeMap<String, String>,
    pub atom_ids: HashMap<String, AtomId>,
    pub lean_dir: PathBuf,
}

impl ParsedAtomsCache {
    pub fn load(path: &Path) -> Result<Self> {
        let src = fs::read_to_string(path)
            .with_context(|| format!("failed to read atoms file `{}`", path.display()))?;
        let code_atoms = atoms::parse_atoms_str(&src)
            .with_context(|| format!("failed to parse code atoms in `{}`", path.display()))?;
        let exports = atoms::parse_export_sym_map(&src);
        let atom_ids = parse_atom_ids_from_lean(&src);
        let lean_dir = path.parent().unwrap_or_else(|| Path::new(".")).to_path_buf();
        Ok(Self {
            code_atoms,
            exports,
            atom_ids,
            lean_dir,
        })
    }

    pub fn resolve_atom_id(&self, query: &str) -> Option<AtomId> {
        let short = query.rsplit('.').next().unwrap_or(query);
        if let Some(id) = self.atom_ids.get(query).or_else(|| self.atom_ids.get(short)) {
            return Some(id.clone());
        }
        let stem = short
            .strip_suffix("AtomId")
            .or_else(|| short.strip_suffix("Atom"))
            .unwrap_or(short);
        if let Some(id) = self.atom_ids.get(stem) {
            return Some(id.clone());
        }
        if let Some(ident) = self.exports.get(query).or_else(|| self.exports.get(stem))
            && let Some(id) = self.atom_ids.get(ident)
        {
            return Some(id.clone());
        }
        if let Some((unit, idx_s)) = query.rsplit_once(':')
            && let Ok(idx) = idx_s.parse::<usize>()
        {
            return Some(AtomId::new(unit.to_string(), idx));
        }
        None
    }
}

struct CachedPlacement {
    placement: LinkPlacement,
    inferred_expr: Option<String>,
}

/// Shared batch cache for parsed `*Atoms.lean` and `*BinPlacement.lean` files.
#[derive(Default)]
pub struct V4SynthCache {
    atoms_files: HashMap<PathBuf, ParsedAtomsCache>,
    placements: HashMap<PathBuf, CachedPlacement>,
}

impl V4SynthCache {
    pub fn get_atoms(&mut self, path: &Path) -> Result<&ParsedAtomsCache> {
        let key = config::normalize_path(path);
        if !self.atoms_files.contains_key(&key) {
            let loaded = ParsedAtomsCache::load(&key)?;
            self.atoms_files.insert(key.clone(), loaded);
        }
        Ok(self.atoms_files.get(&key).unwrap())
    }

    fn get_placement(&mut self, path: &Path) -> Result<&CachedPlacement> {
        let key = config::normalize_path(path);
        if !self.placements.contains_key(&key) {
            let src = fs::read_to_string(&key).with_context(|| {
                format!("failed to read concrete placement file `{}`", key.display())
            })?;
            let placement = LinkPlacement::parse_from_lean(&src).with_context(|| {
                format!(
                    "failed to parse LinkPlacement decision trees in `{}`",
                    key.display()
                )
            })?;
            let inferred_expr = infer_placement_expr_from_lean(&src);
            self.placements.insert(
                key.clone(),
                CachedPlacement {
                    placement,
                    inferred_expr,
                },
            );
        }
        Ok(self.placements.get(&key).unwrap())
    }
}

// ============================================================================
// 3. Calling-Convention & TargetRef Conversion Helpers
// ============================================================================

fn parse_preserved_locs(items: &[String]) -> Result<Vec<Arm64Loc>> {
    let mut out = Vec::new();
    for s in items {
        match s.trim().to_ascii_lowercase().as_str() {
            "gpr" => {
                for n in 19..=29u8 {
                    out.push(Arm64Loc::X(n));
                }
            }
            "aapcs64" => {
                for n in 19..=29u8 {
                    out.push(Arm64Loc::X(n));
                }
                for n in 8..=15u8 {
                    out.push(Arm64Loc::V(n));
                }
                out.push(Arm64Loc::Sp);
            }
            _ => out.push(parse_arm64_loc(s)?),
        }
    }
    Ok(out)
}

fn build_cc_spec_ext(
    gpr_args: usize,
    gpr_rets: usize,
    v_args: usize,
    v_rets: usize,
    sret: bool,
    invoke: bool,
    arg_locs_opt: Option<&[String]>,
    ret_locs_opt: Option<&[String]>,
    preserved_locs_opt: Option<&[String]>,
) -> Result<CallConvSpec> {
    let arg_locs = if let Some(items) = arg_locs_opt {
        items
            .iter()
            .map(|s| parse_arm64_loc(s))
            .collect::<Result<Vec<_>>>()?
    } else {
        let mut a = Vec::with_capacity(gpr_args + usize::from(sret) + v_args);
        for i in 0..gpr_args.min(8) {
            a.push(Arm64Loc::X(i as u8));
        }
        if sret {
            a.push(Arm64Loc::X(8));
        }
        for i in 0..v_args.min(8) {
            a.push(Arm64Loc::V(i as u8));
        }
        a
    };

    let ret_locs = if let Some(items) = ret_locs_opt {
        items
            .iter()
            .map(|s| parse_arm64_loc(s))
            .collect::<Result<Vec<_>>>()?
    } else if invoke {
        vec![Arm64Loc::FlagZ, Arm64Loc::X(0), Arm64Loc::X(1)]
    } else {
        let mut r = Vec::with_capacity(gpr_rets + v_rets);
        for i in 0..gpr_rets.min(8) {
            r.push(Arm64Loc::X(i as u8));
        }
        for i in 0..v_rets.min(8) {
            r.push(Arm64Loc::V(i as u8));
        }
        r
    };

    let mut spec = CallConvSpec::aapcs64(arg_locs, ret_locs);
    if let Some(items) = preserved_locs_opt {
        spec.preserved_locs = parse_preserved_locs(items)?;
    }
    Ok(spec)
}

fn build_cc_spec(
    gpr_args: usize,
    gpr_rets: usize,
    v_args: usize,
    v_rets: usize,
    sret: bool,
    invoke: bool,
) -> CallConvSpec {
    build_cc_spec_ext(gpr_args, gpr_rets, v_args, v_rets, sret, invoke, None, None, None)
        .expect("default build_cc_spec cannot fail")
}

fn default_cc_lean_expr(
    gpr_args: usize,
    gpr_rets: usize,
    v_args: usize,
    v_rets: usize,
    sret: bool,
    invoke: bool,
    spec: &CallConvSpec,
) -> String {
    if invoke {
        spec.fmt_lean()
    } else {
        format!("(aapcs64CallConv {gpr_args} {gpr_rets} {v_args} {v_rets} {sret})")
    }
}

struct ResolvedCcInfo {
    cc_table: Vec<(u32, CallConvSpec)>,
    fn_cc_id: u32,
    cc_table_expr: String,
    cc_expr: String,
}

fn resolve_cc_info(target: &ResolvedTarget) -> Result<ResolvedCcInfo> {
    let vs = &target.v4_synth;
    let mut cc_map: BTreeMap<u32, (CallConvSpec, String)> = BTreeMap::new();

    for e in &vs.cc_entries {
        let spec = build_cc_spec_ext(
            e.gpr_args,
            e.gpr_rets,
            e.v_args,
            e.v_rets,
            e.sret,
            e.invoke,
            e.arg_locs.as_deref(),
            e.ret_locs.as_deref(),
            e.preserved_locs.as_deref(),
        )?;
        let expr = e
            .lean_expr
            .clone()
            .unwrap_or_else(|| default_cc_lean_expr(e.gpr_args, e.gpr_rets, e.v_args, e.v_rets, e.sret, e.invoke, &spec));
        cc_map.insert(e.id, (spec, expr));
    }

    if let Some(ref cc_cfg) = vs.cc {
        let id = cc_cfg.id.or(vs.cc_id).unwrap_or(0);
        let spec = build_cc_spec_ext(
            cc_cfg.gpr_args,
            cc_cfg.gpr_rets,
            cc_cfg.v_args,
            cc_cfg.v_rets,
            cc_cfg.sret,
            cc_cfg.invoke,
            cc_cfg.arg_locs.as_deref(),
            cc_cfg.ret_locs.as_deref(),
            cc_cfg.preserved_locs.as_deref(),
        )?;
        let expr = cc_cfg.lean_expr.clone().unwrap_or_else(|| {
            default_cc_lean_expr(
                cc_cfg.gpr_args,
                cc_cfg.gpr_rets,
                cc_cfg.v_args,
                cc_cfg.v_rets,
                cc_cfg.sret,
                cc_cfg.invoke,
                &spec,
            )
        });
        cc_map.insert(id, (spec, expr));
    }

    let fn_cc_id = vs
        .cc_id
        .or_else(|| vs.cc.as_ref().and_then(|c| c.id))
        .unwrap_or(0);

    if !cc_map.contains_key(&fn_cc_id) {
        if target.args.is_some() || target.ret.is_some() {
            let arg_parsed = match &target.args {
                Some(s) => config::parse_reg_list(s)?,
                None => config::ParsedRegList::default(),
            };
            let ret_parsed = match &target.ret {
                Some(s) => config::parse_reg_list(s)?,
                None => config::ParsedRegList::default(),
            };
            let mut arg_locs: Vec<Arm64Loc> =
                arg_parsed.gprs.iter().map(|&r| Arm64Loc::X(r)).collect();
            arg_locs.extend(arg_parsed.vregs.iter().map(|&r| Arm64Loc::V(r)));
            let mut ret_locs: Vec<Arm64Loc> =
                ret_parsed.gprs.iter().map(|&r| Arm64Loc::X(r)).collect();
            ret_locs.extend(ret_parsed.vregs.iter().map(|&r| Arm64Loc::V(r)));
            let spec = CallConvSpec::aapcs64(arg_locs, ret_locs);
            let expr = spec.fmt_lean();
            cc_map.insert(fn_cc_id, (spec, expr));
        } else if cc_map.is_empty() && fn_cc_id == 0 {
            let spec = build_cc_spec(2, 1, 0, 0, false, false);
            cc_map.insert(0, (spec, "aapcs64Default".to_string()));
        } else {
            bail!(
                "target `{}`: `v4_cc_id = {}` not found in `v4_cc_entries` or `v4_cc`",
                target.atom,
                fn_cc_id
            );
        }
    }

    let cc_table: Vec<(u32, CallConvSpec)> = cc_map
        .iter()
        .map(|(&id, (spec, _))| (id, spec.clone()))
        .collect();

    let cc_expr = vs
        .cc_expr
        .clone()
        .or_else(|| cc_map.get(&fn_cc_id).map(|(_, e)| e.clone()))
        .unwrap_or_else(|| "aapcs64Default".to_string());

    let cc_table_expr = match &vs.cc_table {
        Some(expr) => expr.clone(),
        None => {
            if cc_map.len() == 1
                && cc_map.get(&0).is_some_and(|(_, e)| e == "aapcs64Default")
            {
                "arm64DefaultCallConvTable".to_string()
            } else {
                let pairs: Vec<String> = cc_map
                    .iter()
                    .map(|(id, (_, expr))| format!("({id}, {expr})"))
                    .collect();
                format!("(arm64CallConvTableOf [{}])", pairs.join(", "))
            }
        }
    };

    Ok(ResolvedCcInfo {
        cc_table,
        fn_cc_id,
        cc_table_expr,
        cc_expr,
    })
}

fn lookup_cc_arg_locs(
    cc_table: &[(u32, CallConvSpec)],
    cc_id: usize,
    ctx_label: &str,
) -> Result<Vec<Arm64Loc>> {
    cc_table
        .iter()
        .find(|&&(id, _)| id as usize == cc_id)
        .map(|(_, spec)| spec.arg_locs.clone())
        .ok_or_else(|| anyhow::anyhow!("{ctx_label}: unknown cc_id {cc_id} in v4_cc_entries"))
}

fn lookup_cc_preserved_locs(
    cc_table: &[(u32, CallConvSpec)],
    cc_id: usize,
    ctx_label: &str,
) -> Result<Vec<Arm64Loc>> {
    cc_table
        .iter()
        .find(|&&(id, _)| id as usize == cc_id)
        .map(|(_, spec)| spec.preserved_locs.clone())
        .ok_or_else(|| anyhow::anyhow!("{ctx_label}: unknown cc_id {cc_id} in v4_cc_entries"))
}

#[allow(clippy::too_many_arguments)]
fn resolve_target_ref(
    target_kind: Option<&str>,
    sym: Option<&str>,
    atom_name: Option<&str>,
    is_external: Option<bool>,
    weak: Option<bool>,
    sec_off: Option<usize>,
    atoms_cache: &ParsedAtomsCache,
    ctx_label: &str,
) -> Result<TargetRef> {
    let is_atom = match target_kind.map(str::trim) {
        Some("atom") => true,
        Some("sym") => false,
        Some(other) => bail!(
            "{ctx_label}: invalid target_kind `{other}` (expected `\"sym\"` or `\"atom\"`)"
        ),
        None => atom_name.is_some() && (sym.is_none() || is_external == Some(false)),
    };
    if is_atom {
        let name = atom_name
            .or(sym)
            .ok_or_else(|| anyhow::anyhow!("{ctx_label}: atom target requires `atom_name` or `sym`"))?;
        let id = atoms_cache
            .resolve_atom_id(name)
            .unwrap_or_else(|| AtomId::new(name.to_string(), 0));
        Ok(TargetRef::Atom {
            id,
            sec_off: sec_off.unwrap_or(0),
        })
    } else {
        let name = sym
            .or(atom_name)
            .ok_or_else(|| anyhow::anyhow!("{ctx_label}: sym target requires `sym`"))?;
        Ok(TargetRef::Sym {
            name: name.to_string(),
            weak: weak.unwrap_or(false),
        })
    }
}

fn convert_callee(
    c: &V4CalleeConfig,
    atoms_cache: &ParsedAtomsCache,
    ctx_label: &str,
) -> Result<Arm64AtomCalleeDesc> {
    let target = resolve_target_ref(
        c.target_kind.as_deref(),
        c.sym.as_deref(),
        c.atom_name.as_deref(),
        c.is_external,
        c.weak,
        c.sec_off,
        atoms_cache,
        ctx_label,
    )?;
    let flavor = parse_abi_flavor(c.flavor.as_deref())
        .with_context(|| format!("{ctx_label}: callee sym_id {}", c.sym_id))?;
    Ok(Arm64AtomCalleeDesc {
        sym: c.sym_id,
        target,
        addend: c.addend,
        cc_id: c.cc_id,
        stack_need: c.stack_need,
        flavor,
        preserve_d_regs: c.preserve_d_regs.clone(),
    })
}

fn convert_jump_table_ext(
    jt: &V4JumpTableExtConfig,
    atom: &SynthAtom,
    ctx_label: &str,
) -> Result<Arm64JumpTableDesc> {
    let off = jt.off as usize;
    let entries = if !jt.entries.is_empty() {
        jt.entries.clone()
    } else if !jt.arm_offs.is_empty() {
        let anchor_off: u64 = match jt.base_off {
            Some(b) => b,
            None => {
                let w3 = word32_le(&atom.bytes, off + 12).ok_or_else(|| {
                    anyhow::anyhow!(
                        "{ctx_label}: jump table at 0x{off:x} missing ADR at +0x{:x} (set `base_off` or check offset)",
                        off + 12
                    )
                })?;
                match decode(w3) {
                    Some(Instr::Adr {
                        page: false,
                        offset,
                        ..
                    }) => ((off + 12) as u64).wrapping_add(offset),
                    _ => bail!(
                        "{ctx_label}: jump table at 0x{off:x} expected ADR at +0x{:x} to infer `base_off`",
                        off + 12
                    ),
                }
            }
        };
        let shift_amt: u32 = match word32_le(&atom.bytes, off + 16).and_then(decode) {
            Some(Instr::AddSubExt { amount, .. }) => amount as u32,
            _ => 2,
        };
        let step = 1i64 << shift_amt;
        let mut out = Vec::with_capacity(jt.arm_offs.len());
        for &arm_off in &jt.arm_offs {
            let diff = (arm_off as i64) - (anchor_off as i64);
            if diff % step != 0 {
                bail!(
                    "{ctx_label}: jump table arm offset 0x{arm_off:x} minus base 0x{anchor_off:x} ({diff}) is not divisible by {step}"
                );
            }
            let scaled = diff >> shift_amt;
            let entry = i16::try_from(scaled).with_context(|| {
                format!(
                    "{ctx_label}: jump table entry for arm 0x{arm_off:x} (scaled {scaled}) overflows i16"
                )
            })?;
            out.push(entry as u16);
        }
        out
    } else {
        bail!(
            "{ctx_label}: jump table at 0x{off:x} requires non-empty `arm_offs` or `entries`"
        );
    };

    Ok(Arm64JumpTableDesc {
        off,
        tbl_sym: jt.table_sym_id,
        tbl_addend: jt.tbl_addend,
        entries,
        arms: Vec::new(),
    })
}

fn convert_concrete_custom(
    c: &V4ConcreteCustomConfig,
    cc_table: &[(u32, CallConvSpec)],
    ctx_label: &str,
) -> Result<ConcreteCustomKind> {
    let off = c.off as usize;
    match c.kind.trim().to_ascii_lowercase().as_str() {
        "invoke_call26" | "invokecall26" => {
            let sym = c.sym_id.ok_or_else(|| {
                anyhow::anyhow!("{ctx_label}: invoke_call26 at 0x{off:x} requires `sym_id`")
            })?;
            let cc_id = c.cc_id.unwrap_or(0);
            let arg_locs = match &c.arg_locs {
                Some(v) => v.iter().map(|s| parse_arm64_loc(s)).collect::<Result<Vec<_>>>()?,
                None => lookup_cc_arg_locs(cc_table, cc_id, ctx_label)?,
            };
            let preserved_locs = match &c.preserved_locs {
                Some(v) => v.iter().map(|s| parse_arm64_loc(s)).collect::<Result<Vec<_>>>()?,
                None => lookup_cc_preserved_locs(cc_table, cc_id, ctx_label)?,
            };
            let norm_off = c.norm_off.map(|o| o as usize).unwrap_or(off + 4);
            let lp_off = c.lp_off.ok_or_else(|| {
                anyhow::anyhow!("{ctx_label}: invoke_call26 at 0x{off:x} requires `lp_off`")
            })? as usize;
            Ok(ConcreteCustomKind::InvokeCall26 {
                off,
                sym,
                cc_id,
                arg_locs,
                preserved_locs,
                norm_off,
                lp_off,
            })
        }
        "stop_at_off" | "stopatoff" => {
            let ret_locs = match &c.ret_locs {
                Some(v) => v.iter().map(|s| parse_arm64_loc(s)).collect::<Result<Vec<_>>>()?,
                None => Vec::new(),
            };
            Ok(ConcreteCustomKind::StopAtOff { off, ret_locs })
        }
        "and_sp_neg16" | "andspneg16" => {
            let next_off = c.next_off.map(|o| o as usize).unwrap_or(off + 4);
            Ok(ConcreteCustomKind::AndSpNeg16 { off, next_off })
        }
        other => bail!(
            "{ctx_label}: invalid `v4_custom_blocks` kind `{other}` (expected `\"invoke_call26\"`, `\"stop_at_off\"`, or `\"and_sp_neg16\"`)"
        ),
    }
}

fn convert_concrete_init_entry(
    ie: &V4ConcreteInitEntryConfig,
    ctx_label: &str,
) -> Result<ConcreteInitEntry> {
    let entry_locs = ie
        .entry_locs
        .iter()
        .map(|s| parse_arm64_loc(s))
        .collect::<Result<Vec<_>>>()
        .with_context(|| format!("{ctx_label}: invalid `v4_init_entry.entry_locs`"))?;
    let saved = ie
        .saved
        .iter()
        .map(|s| parse_entry_saved_item(s))
        .collect::<Result<Vec<_>>>()
        .with_context(|| format!("{ctx_label}: invalid `v4_init_entry.saved`"))?;
    let ret_state = match ie.ret_state.as_deref() {
        Some(s) => parse_saved_loc_state(s)
            .with_context(|| format!("{ctx_label}: invalid `v4_init_entry.ret_state`"))?,
        None => SavedLocState::InReg,
    };
    Ok(ConcreteInitEntry {
        entry_off: ie.entry_off as usize,
        entry_locs,
        sp_off: ie.sp_off,
        saved,
        ret_state,
        free_slots: ie.free_slots.clone(),
    })
}

fn parse_chunks_and_spills(
    target: &ResolvedTarget,
    ctx_label: &str,
) -> Result<(usize, Vec<FrameChunk>, Vec<SpillSlotDesc>)> {
    let chunks: Vec<FrameChunk> = target
        .v4_synth
        .chunks
        .iter()
        .map(|s| parse_v4_chunk(s))
        .collect::<Result<Vec<_>>>()
        .with_context(|| format!("{ctx_label}: failed to parse `v4_chunks`"))?;
    let chunks_bytes: usize = chunks.iter().map(|c| c.bytes()).sum();
    let frame_size = target
        .v4_synth
        .frame_size
        .map(|v| v as usize)
        .unwrap_or(chunks_bytes);
    let spills: Vec<SpillSlotDesc> = target
        .v4_synth
        .spills
        .iter()
        .enumerate()
        .map(|(i, s)| parse_v4_spill(s, i, &chunks, frame_size))
        .collect::<Result<Vec<_>>>()
        .with_context(|| format!("{ctx_label}: failed to parse `v4_spills`"))?;
    Ok((frame_size, chunks, spills))
}

fn resolve_max_callee_stack(
    target: &ResolvedTarget,
    callees: &[Arm64AtomCalleeDesc],
    ind_callees_ext: &[Arm64IndCalleeDesc],
    ind_callees: &[Arm64IndCallDesc],
) -> usize {
    if let Some(mcs) = target.v4_max_callee_stack {
        return mcs as usize;
    }
    if target.max_callee_stack > 0 {
        return target.max_callee_stack;
    }
    let max_need = callees
        .iter()
        .map(|c| c.stack_need)
        .chain(ind_callees_ext.iter().map(|c| c.stack_need))
        .chain(ind_callees.iter().map(|c| c.stack_need))
        .max()
        .unwrap_or(0);
    max_need.div_ceil(16) * 16
}

fn push_unique(vec: &mut Vec<String>, val: String) {
    let trimmed = val.trim();
    if !trimmed.is_empty() && !vec.iter().any(|x| x == trimmed) {
        vec.push(trimmed.to_string());
    }
}

// ============================================================================
// 4. Per-Target Synthesis & Grouped Batch Driver
// ============================================================================

fn synthesize_one_target(
    target: &ResolvedTarget,
    cache: &mut V4SynthCache,
    group_ns: &str,
    pub_imports: &mut Vec<String>,
    priv_imports: &mut Vec<String>,
    opens: &mut Vec<String>,
) -> Result<EmitItem> {
    let ctx_label = format!("v4_synth target `{}`", target.atom);
    let vs = &target.v4_synth;

    for imp in &target.extra_imports {
        push_unique(pub_imports, imp.clone());
    }
    for imp in &vs.private_imports {
        push_unique(priv_imports, imp.clone());
    }
    for op in &target.extra_opens {
        push_unique(opens, op.clone());
    }

    let atom_import = match &target.atom_import {
        Some(imp) => imp.clone(),
        None => infer::infer_lean_module(&target.atoms)
            .unwrap_or_else(|_| "Generated.Atoms".to_string()),
    };
    push_unique(pub_imports, atom_import);

    let (parsed_ident, parsed_ns, synth_atom, atom_ids_snapshot, exports_snapshot, lean_dir_snapshot) = {
        let atoms_cache = cache.get_atoms(&target.atoms)?;
        let parsed = atoms::find_atom_with_exports(
            &atoms_cache.code_atoms,
            &atoms_cache.exports,
            &target.atom,
        )
        .with_context(|| {
            format!(
                "{ctx_label}: failed to find atom `{}` in `{}`",
                target.atom,
                target.atoms.display()
            )
        })?;
        let atom_id = atoms_cache
            .resolve_atom_id(&parsed.ident)
            .unwrap_or_else(|| AtomId::new(parsed.ident.clone(), 0));
        let mut synth_atom = SynthAtom::from_parsed_atom(
            parsed,
            atom_id,
            &atoms_cache.lean_dir,
            &atoms_cache.atom_ids,
        )
        .map_err(|e| anyhow::anyhow!("{ctx_label}: {e}"))?;
        for extra_name in &vs.append_atoms {
            let extra_parsed = atoms::find_atom_with_exports(
                &atoms_cache.code_atoms,
                &atoms_cache.exports,
                extra_name,
            )
            .with_context(|| {
                format!(
                    "{ctx_label}: failed to find appended atom `{extra_name}` in `{}`",
                    target.atoms.display()
                )
            })?;
            let extra_id = atoms_cache
                .resolve_atom_id(&extra_parsed.ident)
                .unwrap_or_else(|| AtomId::new(extra_parsed.ident.clone(), 0));
            let extra_synth = SynthAtom::from_parsed_atom(
                extra_parsed,
                extra_id,
                &atoms_cache.lean_dir,
                &atoms_cache.atom_ids,
            )
            .map_err(|e| anyhow::anyhow!("{ctx_label}: {e}"))?;
            synth_atom.bytes.extend_from_slice(&extra_synth.bytes);
        }
        (
            parsed.ident.clone(),
            parsed.namespace.clone(),
            synth_atom,
            atoms_cache.atom_ids.clone(),
            atoms_cache.exports.clone(),
            atoms_cache.lean_dir.clone(),
        )
    };

    let atoms_view = ParsedAtomsCache {
        code_atoms: Vec::new(),
        exports: exports_snapshot,
        atom_ids: atom_ids_snapshot,
        lean_dir: lean_dir_snapshot,
    };

    let fn_name = target
        .fn_name
        .clone()
        .unwrap_or_else(|| parsed_ident.clone());
    let atom_expr = target
        .atom_expr
        .clone()
        .unwrap_or_else(|| format!("{parsed_ident}Atom"));
    if target.atom_expr.is_none()
        && let Some(atom_ns) = parsed_ns
        && atom_ns != group_ns
    {
        push_unique(opens, atom_ns);
    }

    let cc_info = resolve_cc_info(target)?;
    let (frame_size, chunks, spills) = parse_chunks_and_spills(target, &ctx_label)?;
    let dead_offsets: Vec<usize> = target.v4_dead_offsets.iter().map(|&o| o as usize).collect();
    let extra_block_starts: Vec<usize> = vs.extra_block_starts.iter().map(|&o| o as usize).collect();

    match vs.mode {
        V4SynthMode::Vdec => bail!("{ctx_label}: unexpected `v4_mode = \"vdec\"` in synth driver"),
        V4SynthMode::Synth => {
            let sliced_atom = if let Some(live_end) = vs.slice_prefix {
                let n = live_end as usize;
                let mut s = synth_atom;
                s.bytes.truncate(n);
                s.relocs.retain(|r| r.offset < n);
                s
            } else {
                synth_atom
            };
            let atom_expr = if let Some(live_end) = vs.slice_prefix {
                format!(
                    "({{ id := {atom_expr}.id, align := {atom_expr}.align, bytes := {atom_expr}.bytes.take {live_end}, relocs := {atom_expr}.relocs.filter (fun r => r.offset < {live_end}) }} : AtomSep.ObjLink.CodeAtom)"
                )
            } else {
                atom_expr
            };
            let effective_atom = if !vs.mask_dead_calls.is_empty() {
                sliced_atom.mask_dead_calls_atom(&vs.mask_dead_calls)
            } else {
                sliced_atom
            };
            let callees: Vec<Arm64AtomCalleeDesc> = vs
                .callees
                .iter()
                .map(|c| convert_callee(c, &atoms_view, &ctx_label))
                .collect::<Result<Vec<_>>>()?;
            let tail_alloc_callees: Vec<Arm64AtomCalleeDesc> = vs
                .tail_alloc_callees
                .iter()
                .map(|c| convert_callee(c, &atoms_view, &ctx_label))
                .collect::<Result<Vec<_>>>()?;
            let data_refs: Vec<Arm64DataRefDesc> = vs
                .data_refs
                .iter()
                .map(|dr| {
                    let is_atom = dr.target_kind.as_deref() == Some("atom");
                    let target_ref = resolve_target_ref(
                        dr.target_kind.as_deref(),
                        if is_atom { None } else { Some(&dr.target_name) },
                        if is_atom { Some(&dr.target_name) } else { None },
                        dr.is_external,
                        dr.weak,
                        dr.sec_off,
                        &atoms_view,
                        &ctx_label,
                    )?;
                    Ok(Arm64DataRefDesc {
                        sym: dr.sym_id,
                        target: target_ref,
                        addend: dr.addend,
                        sym_addend: dr.sym_addend,
                    })
                })
                .collect::<Result<Vec<_>>>()?;

            let got_pairs: Vec<Arm64GotPairDesc> = vs
                .got_pairs
                .iter()
                .map(|gp| {
                    let is_atom = gp.target_kind.as_deref() == Some("atom");
                    let target_ref = resolve_target_ref(
                        gp.target_kind.as_deref(),
                        if is_atom { None } else { Some(&gp.target_name) },
                        if is_atom { Some(&gp.target_name) } else { None },
                        gp.is_external,
                        gp.weak,
                        gp.sec_off,
                        &atoms_view,
                        &ctx_label,
                    )?;
                    Ok(Arm64GotPairDesc {
                        sym: gp.sym_id,
                        target: target_ref,
                        addend: gp.addend,
                        sym_addend: gp.sym_addend,
                    })
                })
                .collect::<Result<Vec<_>>>()?;

            let tls_desc_refs: Vec<Arm64TlsDescRefDesc> = vs
                .tls_desc_refs
                .iter()
                .map(|td| {
                    let is_atom = td.target_kind.as_deref() == Some("atom");
                    let target_ref = resolve_target_ref(
                        td.target_kind.as_deref(),
                        if is_atom { None } else { Some(&td.target_name) },
                        if is_atom { Some(&td.target_name) } else { None },
                        td.is_external,
                        td.weak,
                        td.sec_off,
                        &atoms_view,
                        &ctx_label,
                    )?;
                    Ok(Arm64TlsDescRefDesc {
                        sym: td.sym_id,
                        target: target_ref,
                        addend: td.addend,
                        sym_addend: td.sym_addend,
                    })
                })
                .collect::<Result<Vec<_>>>()?;

            let ind_callees: Vec<Arm64IndCallDesc> = vs
                .ind_callees
                .iter()
                .map(|ic| {
                    let flavor = parse_abi_flavor(ic.flavor.as_deref())?;
                    Ok(Arm64IndCallDesc {
                        offset: 0,
                        cc_id: ic.cc_id,
                        flavor,
                        is_tail: ic.is_tail,
                        off: ic.off as usize,
                        stack_need: ic.stack_need,
                    })
                })
                .collect::<Result<Vec<_>>>()?;

            let jump_tables: Vec<Arm64JumpTableHint> = vs
                .jump_tables
                .iter()
                .map(|jt| {
                    let scrut_loc = parse_arm64_loc(&jt.scrut_loc).with_context(|| {
                        format!("{ctx_label}: invalid `v4_jump_tables.scrut_loc` `{}`", jt.scrut_loc)
                    })?;
                    Ok(Arm64JumpTableHint {
                        off: jt.off as usize,
                        self_sym: jt.self_sym,
                        shift: jt.shift,
                        scrut_loc,
                        arm_offsets: jt.arm_offsets.iter().map(|&o| o as usize).collect(),
                        def_offset: jt.def_offset.map(|o| o as usize),
                        is_stride: jt.is_stride,
                    })
                })
                .collect::<Result<Vec<_>>>()?;

            let has_local_alloca = chunks
                .iter()
                .any(|c| matches!(c, FrameChunk::LocalAlloca { .. }));
            let mut ind_callees_ext = Vec::new();
            let mut tail_alloc_ind_callees = Vec::new();
            for ic in &vs.ind_callees_ext {
                let flavor = parse_abi_flavor(ic.flavor.as_deref())?;
                let desc = Arm64IndCalleeDesc {
                    off: ic.off as usize,
                    cc_id: ic.cc_id,
                    stack_need: ic.stack_need,
                    flavor,
                };
                if ic.is_tail && has_local_alloca {
                    tail_alloc_ind_callees.push(desc);
                } else {
                    ind_callees_ext.push(desc);
                }
            }

            let jump_tables_ext: Vec<Arm64JumpTableDesc> = vs
                .jump_tables_ext
                .iter()
                .map(|jt| convert_jump_table_ext(jt, &effective_atom, &ctx_label))
                .collect::<Result<Vec<_>>>()?;

            let block_undef_locs: Vec<(usize, Vec<Arm64Loc>)> = vs
                .block_undef_locs
                .iter()
                .map(|entry| {
                    let locs = entry
                        .locs
                        .iter()
                        .map(|s| parse_arm64_loc(s))
                        .collect::<Result<Vec<_>>>()
                        .with_context(|| {
                            format!(
                                "{ctx_label}: invalid `v4_block_undef_locs` entry at 0x{:x}",
                                entry.off
                            )
                        })?;
                    Ok((entry.off as usize, locs))
                })
                .collect::<Result<Vec<_>>>()?;

            let max_callee_stack =
                resolve_max_callee_stack(target, &callees, &ind_callees_ext, &ind_callees);

            let synth_cfg = Arm64AtomSynthConfig {
                fn_cc: cc_info.fn_cc_id as usize,
                frame_size,
                max_callee_stack,
                chunks,
                spills,
                callees,
                data_refs,
                got_pairs,
                tls_desc_refs,
                ind_callees,
                jump_tables,
                dead_offsets,
                extra_block_starts,
                block_undef_locs,
                tail_alloc_callees,
                ind_callees_ext,
                tail_alloc_ind_callees,
                jump_tables_ext,
                ..Default::default()
            };

            let (hints, l1, l2) = if target.v4_l2 {
                let (h, f1, f2) =
                    synth_arm64_atom_l2(&effective_atom, &cc_info.cc_table, &synth_cfg, &L2Hints::default())
                        .map_err(|e| anyhow::anyhow!("{ctx_label}: {e}"))?;
                (h, f1, Some(f2))
            } else {
                let (h, f1) = synth_arm64_atom(&effective_atom, &cc_info.cc_table, &synth_cfg)
                    .map_err(|e| anyhow::anyhow!("{ctx_label}: {e}"))?;
                (h, f1, None)
            };

            let bridge_kind = parse_bridge_kind(
                vs.bridge_kind.as_deref(),
                target.v4_no_tpidr,
                target.v4_emit_with,
                !hints.tail_alloc_callees.is_empty() || !hints.tail_alloc_ind_callees.is_empty(),
            )?;
            let flavor = parse_abi_flavor(vs.flavor.as_deref())?;
            let mask_dead_calls = if vs.mask_dead_calls.is_empty() {
                None
            } else {
                Some(MaskDeadCallsSpec {
                    masked_atom_name: vs.mask_dead_calls_name.clone(),
                    helper_fn: vs.mask_dead_calls_fn.clone(),
                    dead_offsets: vs.mask_dead_calls.iter().map(|&o| o as usize).collect(),
                })
            };

            let no_bridge = bridge_kind == Arm64BridgeKind::None;
            Ok(EmitItem::Arm64(EmitArm64Item {
                fn_name,
                hints_name: vs.hints_name.clone(),
                l1_name: vs.l1_name.clone(),
                l2_name: vs.l2_name.clone(),
                chunks_name: vs.chunks_name.clone(),
                callees_name: vs.callees_name.clone(),
                cert1_name: vs.cert1_name.clone(),
                cert2_name: vs.cert2_name.clone(),
                lower_name: vs.lower_name.clone(),
                atom_expr,
                cc_table_expr: cc_info.cc_table_expr,
                cc_expr: cc_info.cc_expr,
                max_callee_stack: max_callee_stack as u64,
                flavor,
                hints,
                l1,
                l2,
                l2_hints: None,
                mask_dead_calls,
                expose_hints: vs.expose_hints.unwrap_or(no_bridge),
                expose_l1: vs.expose_l1.unwrap_or(no_bridge || !target.v4_l2),
                expose_l2: vs.expose_l2.unwrap_or(true),
                expose_chunks: vs.expose_chunks.unwrap_or(false),
                expose_callees: vs.expose_callees.unwrap_or(false),
                expose_cert1: vs.expose_cert1.unwrap_or(no_bridge),
                expose_cert2: vs.expose_cert2.unwrap_or(no_bridge),
                emit_no_tpidr: bridge_kind == Arm64BridgeKind::NoTpidr
                    || (no_bridge && target.v4_no_tpidr),
                bridge_kind,
                inline_shards: vs.inline_shards.unwrap_or(0),
            }))
        }
        V4SynthMode::Cps => {
            let entry_arg_locs = match &vs.entry_arg_locs {
                Some(v) => Some(
                    v.iter()
                        .map(|s| parse_arm64_loc(s))
                        .collect::<Result<Vec<_>>>()
                        .with_context(|| format!("{ctx_label}: invalid `v4_entry_arg_locs`"))?,
                ),
                None => None,
            };
            let entry_saved = match &vs.entry_saved {
                Some(v) => Some(
                    v.iter()
                        .map(|s| parse_entry_saved_item(s))
                        .collect::<Result<Vec<_>>>()
                        .with_context(|| format!("{ctx_label}: invalid `v4_entry_saved`"))?,
                ),
                None => None,
            };
            let callees: Vec<Arm64AtomCalleeDesc> = vs
                .callees
                .iter()
                .map(|c| convert_callee(c, &atoms_view, &ctx_label))
                .collect::<Result<Vec<_>>>()?;
            let adrp_syms: Vec<CpsAdrpSymDesc> = vs
                .adrp_syms
                .iter()
                .map(|a| {
                    let is_atom = a.target_kind.as_deref() == Some("atom");
                    let target_ref = resolve_target_ref(
                        a.target_kind.as_deref(),
                        if is_atom { None } else { Some(&a.target_name) },
                        if is_atom { Some(&a.target_name) } else { None },
                        a.is_external,
                        a.weak,
                        a.sec_off,
                        &atoms_view,
                        &ctx_label,
                    )?;
                    Ok(CpsAdrpSymDesc {
                        off: a.off as usize,
                        sym: a.sym_id,
                        target: target_ref,
                        addend: a.addend,
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            let cps_calls: Vec<CpsNoreturnSpec> = vs
                .cps_calls
                .iter()
                .map(|c| {
                    let _ = parse_abi_flavor(c.flavor.as_deref())?;
                    let target_ref = resolve_target_ref(
                        c.target_kind.as_deref(),
                        c.sym.as_deref(),
                        c.atom_name.as_deref(),
                        c.is_external,
                        c.weak,
                        c.sec_off,
                        &atoms_view,
                        &ctx_label,
                    )?;
                    let arg_locs = match &c.arg_locs {
                        Some(v) => v
                            .iter()
                            .map(|s| parse_arm64_loc(s))
                            .collect::<Result<Vec<_>>>()?,
                        None => lookup_cc_arg_locs(&cc_info.cc_table, c.cc_id, &ctx_label)?,
                    };
                    Ok(CpsNoreturnSpec {
                        off: c.off as usize,
                        sym: c.sym_id,
                        target: target_ref,
                        addend: c.addend,
                        cc_id: c.cc_id,
                        arg_locs,
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            let invokes: Vec<CpsInvokeSpec> = vs
                .invokes
                .iter()
                .map(|inv| {
                    let _ = parse_abi_flavor(inv.flavor.as_deref())?;
                    let target_ref = resolve_target_ref(
                        inv.target_kind.as_deref(),
                        inv.sym.as_deref(),
                        inv.atom_name.as_deref(),
                        inv.is_external,
                        inv.weak,
                        inv.sec_off,
                        &atoms_view,
                        &ctx_label,
                    )?;
                    let arg_locs = match &inv.arg_locs {
                        Some(v) => v
                            .iter()
                            .map(|s| parse_arm64_loc(s))
                            .collect::<Result<Vec<_>>>()?,
                        None => lookup_cc_arg_locs(&cc_info.cc_table, inv.cc_id, &ctx_label)?,
                    };
                    Ok(CpsInvokeSpec {
                        off: inv.off as usize,
                        lp_off: inv.lp_off as usize,
                        sym: inv.sym_id,
                        target: target_ref,
                        addend: inv.addend,
                        cc_id: inv.cc_id,
                        arg_locs,
                    })
                })
                .collect::<Result<Vec<_>>>()?;

            let max_callee_stack = resolve_max_callee_stack(target, &callees, &[], &[]);
            let cps_cfg = CpsAtomSynthConfig {
                fn_cc: cc_info.fn_cc_id as usize,
                entry_off: target.entry_offset,
                entry_arg_locs,
                entry_saved,
                frame_size,
                max_callee_stack,
                chunks,
                spills,
                callees,
                adrp_syms,
                cps_calls,
                invokes,
                dead_offsets,
                extra_block_starts,
            };

            let (hints, l1, l2) = if target.v4_l2 {
                let (h, f1, f2) = synth_cps_atom_l2(
                    &synth_atom,
                    &cc_info.cc_table,
                    &cps_cfg,
                    &L2Hints::default(),
                )
                .map_err(|e| anyhow::anyhow!("{ctx_label}: {e}"))?;
                (h, f1, Some(f2))
            } else {
                let (h, f1) = synth_cps_atom(&synth_atom, &cc_info.cc_table, &cps_cfg)
                    .map_err(|e| anyhow::anyhow!("{ctx_label}: {e}"))?;
                (h, f1, None)
            };

            Ok(EmitItem::Cps(EmitCpsItem {
                fn_name,
                hints_name: vs.hints_name.clone(),
                l1_name: vs.l1_name.clone(),
                l2_name: vs.l2_name.clone(),
                cert1_name: vs.cert1_name.clone(),
                cert2_name: vs.cert2_name.clone(),
                sym_cert1_name: None,
                atom_expr,
                cc_table_expr: cc_info.cc_table_expr,
                cc_expr: cc_info.cc_expr,
                hints,
                l1,
                l2,
                l2_hints: None,
                expose_hints: vs.expose_hints.unwrap_or(true),
                expose_l1: vs.expose_l1.unwrap_or(true),
                expose_l2: vs.expose_l2.unwrap_or(true),
                expose_cert1: vs.expose_cert1.unwrap_or(true),
                expose_cert2: vs.expose_cert2.unwrap_or(true),
                emit_sym_callee_stacks: vs.sym_callee_stacks,
                sym_callee_stacks_helper: vs.sym_callee_stacks_helper.clone(),
                inline_shards: vs.inline_shards.unwrap_or(0),
            }))
        }
        V4SynthMode::Concrete => {
            let placement_path = vs.concrete_placement.as_deref().ok_or_else(|| {
                anyhow::anyhow!(
                    "{ctx_label}: `v4_mode = \"concrete\"` requires `v4_concrete_placement`"
                )
            })?;
            if let Some(ref bridge_imp) = vs.concrete_bridge_import {
                push_unique(pub_imports, bridge_imp.clone());
            }
            let pl_import = match &vs.concrete_placement_import {
                Some(imp) => imp.clone(),
                None => infer::infer_lean_module(placement_path).with_context(|| {
                    format!(
                        "{ctx_label}: failed to infer Lean import for `v4_concrete_placement = {}`",
                        placement_path.display()
                    )
                })?,
            };
            push_unique(pub_imports, pl_import);

            let cached_pl = cache.get_placement(placement_path)?;
            let placement_expr = vs
                .concrete_placement_expr
                .clone()
                .or_else(|| cached_pl.inferred_expr.clone())
                .ok_or_else(|| {
                    anyhow::anyhow!(
                        "{ctx_label}: could not infer `LinkPlacement` identifier from `{}`; set `v4_concrete_placement_expr`",
                        placement_path.display()
                    )
                })?;

            let to_sites = |xs: &[config::V4ConcreteCallSiteConfig]| -> Vec<ConcreteCallSite> {
                xs.iter()
                    .map(|c| ConcreteCallSite {
                        off: c.off as usize,
                        sym: c.sym_id,
                        cc_id: c.cc_id,
                    })
                    .collect()
            };
            let custom_blocks = vs
                .custom_blocks
                .iter()
                .map(|c| convert_concrete_custom(c, &cc_info.cc_table, &ctx_label))
                .collect::<Result<Vec<_>>>()?;
            let init_entry = match &vs.init_entry {
                Some(ie) => Some(convert_concrete_init_entry(ie, &ctx_label)?),
                None => None,
            };

            let concrete_cfg = ConcreteSynthConfig {
                fn_cc: cc_info.fn_cc_id as usize,
                frame_size,
                chunks,
                spills,
                callees: to_sites(&vs.concrete_callees),
                ind_callees: to_sites(&vs.concrete_ind_callees),
                tail_callees: to_sites(&vs.concrete_tail_callees),
                tail_ind_callees: to_sites(&vs.concrete_tail_ind_callees),
                dead_offsets,
                extra_block_starts,
                custom_blocks,
                init_entry,
            };

            let (hints, l1, l2) = if target.v4_l2 {
                let (h, f1, f2) = synth_concrete_atom_l2(
                    &synth_atom,
                    &cached_pl.placement,
                    &cc_info.cc_table,
                    &concrete_cfg,
                    &L2Hints::default(),
                )
                .map_err(|e| anyhow::anyhow!("{ctx_label}: {e}"))?;
                (h, f1, Some(f2))
            } else {
                let (h, f1) = synth_concrete_atom(
                    &synth_atom,
                    &cached_pl.placement,
                    &cc_info.cc_table,
                    &concrete_cfg,
                )
                .map_err(|e| anyhow::anyhow!("{ctx_label}: {e}"))?;
                (h, f1, None)
            };

            Ok(EmitItem::Concrete(EmitConcreteItem {
                fn_name,
                hints_name: vs.hints_name.clone(),
                l1_name: vs.l1_name.clone(),
                l2_name: vs.l2_name.clone(),
                l2_hints_name: None,
                cert1_name: vs.cert1_name.clone(),
                cert2_name: vs.cert2_name.clone(),
                facts_name: None,
                atom_expr,
                placement_expr,
                cc_table_expr: cc_info.cc_table_expr,
                cc_expr: cc_info.cc_expr,
                sym_addrs_expr: vs.concrete_sym_addrs_expr.clone().unwrap_or_default(),
                hints,
                l1,
                l2,
                l2_hints: None,
                emit_facts: vs.emit_facts,
            }))
        }
        V4SynthMode::Musl => {
            let mut effective_atom = synth_atom;
            if let Some(live_end) = vs.slice_prefix {
                let n = live_end as usize;
                effective_atom.bytes.truncate(n);
                effective_atom.relocs.retain(|r| r.offset < n);
            }
            for ren in &vs.reloc_renames {
                for r in &mut effective_atom.relocs {
                    if r.offset == ren.off as usize {
                        r.target = TargetRef::Sym {
                            name: ren.sym.clone(),
                            weak: ren.weak,
                        };
                    }
                }
            }
            if !vs.mask_dead_calls.is_empty() {
                effective_atom = effective_atom.mask_dead_calls_atom(&vs.mask_dead_calls);
            }
            let effective_atom_expr = vs.atom_expr.clone().unwrap_or(atom_expr);

            let callees: Vec<Arm64AtomCalleeDesc> = vs
                .callees
                .iter()
                .map(|c| convert_callee(c, &atoms_view, &ctx_label))
                .collect::<Result<Vec<_>>>()?;
            let data_refs: Vec<Arm64DataRefDesc> = vs
                .data_refs
                .iter()
                .map(|dr| {
                    let is_atom = dr.target_kind.as_deref() == Some("atom");
                    let target_ref = resolve_target_ref(
                        dr.target_kind.as_deref(),
                        if is_atom { None } else { Some(&dr.target_name) },
                        if is_atom { Some(&dr.target_name) } else { None },
                        dr.is_external,
                        dr.weak,
                        dr.sec_off,
                        &atoms_view,
                        &ctx_label,
                    )?;
                    Ok(Arm64DataRefDesc {
                        sym: dr.sym_id,
                        target: target_ref,
                        addend: dr.addend,
                        sym_addend: dr.sym_addend,
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            let got_refs: Vec<MuslGotRefDesc> = vs
                .musl_got_refs
                .iter()
                .map(|g| {
                    let is_atom = g.target_kind.as_deref() == Some("atom");
                    let target = resolve_target_ref(
                        g.target_kind.as_deref(),
                        if is_atom { None } else { Some(&g.target_name) },
                        if is_atom { Some(&g.target_name) } else { None },
                        None,
                        Some(g.weak),
                        None,
                        &atoms_view,
                        &ctx_label,
                    )?;
                    Ok(MuslGotRefDesc {
                        sym: g.sym_id as usize,
                        got_page_sym: g.got_page_sym as usize,
                        target,
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            let ind_calls: Vec<MuslIndCallDesc> = vs
                .musl_ind_calls
                .iter()
                .map(|c| {
                    Ok(MuslIndCallDesc {
                        off: c.off as usize,
                        cc_id: c.cc_id as usize,
                        stack_need: c.stack_need as usize,
                        flavor: parse_abi_flavor(c.flavor.as_deref())?,
                    })
                })
                .collect::<Result<Vec<_>>>()?;
            let svc_calls: Vec<MuslSvcCallDesc> = vs
                .musl_svc_calls
                .iter()
                .map(|s| {
                    let arg_locs = s
                        .arg_locs
                        .iter()
                        .map(|a| parse_arm64_loc(a))
                        .collect::<Result<Vec<_>>>()
                        .with_context(|| format!("{ctx_label}: invalid `v4_musl_svc_calls.arg_locs`"))?;
                    Ok(MuslSvcCallDesc {
                        off: s.off as usize,
                        sym: s.sym_id as usize,
                        cc_id: s.cc_id as usize,
                        arg_locs,
                        exiting: s.exiting,
                    })
                })
                .collect::<Result<Vec<_>>>()?;

            let max_callee_stack = if let Some(mcs) = target.v4_max_callee_stack {
                mcs as usize
            } else if target.max_callee_stack > 0 {
                target.max_callee_stack
            } else {
                callees
                    .iter()
                    .map(|c| c.stack_need)
                    .chain(ind_calls.iter().map(|c| c.stack_need))
                    .max()
                    .unwrap_or(0)
            };

            let musl_cfg = MuslAtomSynthConfig {
                fn_cc: cc_info.fn_cc_id as usize,
                frame_size,
                max_callee_stack,
                chunks,
                spills,
                callees,
                data_refs,
                got_refs,
                ind_calls,
                svc_calls,
                dead_offsets,
                extra_block_starts,
            };

            let (hints, l1, l2) = if target.v4_l2 {
                let (h, f1, f2) = synth_musl_atom_l2(
                    &effective_atom,
                    &cc_info.cc_table,
                    &musl_cfg,
                    &L2Hints::default(),
                )
                .map_err(|e| anyhow::anyhow!("{ctx_label}: {e}"))?;
                (h, f1, Some(f2))
            } else {
                let (h, f1) = synth_musl_atom(&effective_atom, &cc_info.cc_table, &musl_cfg)
                    .map_err(|e| anyhow::anyhow!("{ctx_label}: {e}"))?;
                (h, f1, None)
            };

            Ok(EmitItem::Musl(EmitMuslItem {
                fn_name,
                hints_name: vs.hints_name.clone(),
                l1_name: vs.l1_name.clone(),
                l2_name: vs.l2_name.clone(),
                cert1_name: vs.cert1_name.clone(),
                cert2_name: vs.cert2_name.clone(),
                atom_expr: effective_atom_expr,
                cc_table_expr: cc_info.cc_table_expr,
                hints,
                l1,
                l2,
                l2_hints: None,
                expose_hints: vs.expose_hints.unwrap_or(true),
                expose_l1: vs.expose_l1.unwrap_or(true),
                expose_l2: vs.expose_l2.unwrap_or(true),
                expose_cert1: vs.expose_cert1.unwrap_or(true),
                expose_cert2: vs.expose_cert2.unwrap_or(true),
                skip_cert1: vs.skip_cert1,
            }))
        }
    }
}

/// Run all `v4_mode` (`"synth"`, `"cps"`, `"concrete"`) targets in a `--config` batch,
/// grouping targets by resolved `out` path in first-seen order and returning every written
/// file path (for `--out-manifest`).
pub fn run_v4_synth_batch(
    targets: &[ResolvedTarget],
    base_dir: &Path,
    quiet: bool,
) -> Result<Vec<PathBuf>> {
    // Group by resolved `out` path while preserving first-seen order in `decompile.toml`.
    let mut group_order: Vec<PathBuf> = Vec::new();
    let mut groups: HashMap<PathBuf, Vec<&ResolvedTarget>> = HashMap::new();
    for t in targets {
        let key = config::normalize_path(&t.out);
        if !groups.contains_key(&key) {
            group_order.push(key.clone());
        }
        groups.entry(key).or_default().push(t);
    }

    let norm_base = config::normalize_path(base_dir);
    let mut cache = V4SynthCache::default();
    let mut all_outputs: Vec<PathBuf> = Vec::new();

    for out_path in group_order {
        let group = &groups[&out_path];

        // Resolve write root and relative output path for `emit_v4_synth_module`.
        let (write_root, out_rel_path) = match out_path.strip_prefix(&norm_base) {
            Ok(rel) => (
                norm_base.clone(),
                rel.to_string_lossy().replace('\\', "/"),
            ),
            Err(_) => {
                let parent = out_path
                    .parent()
                    .unwrap_or_else(|| Path::new("."))
                    .to_path_buf();
                let fname = out_path
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("Out.lean")
                    .to_string();
                (parent, fname)
            }
        };

        let explicit_prefix = group
            .iter()
            .find_map(|t| t.v4_synth.module_prefix.clone());
        let stem_mod = out_rel_path
            .strip_suffix(".lean")
            .unwrap_or(&out_rel_path)
            .replace('/', ".");
        let module_prefix = if let Some(p) = explicit_prefix {
            p
        } else if let Ok(inferred) = infer::infer_lean_module(&out_path) {
            if inferred == stem_mod || inferred.ends_with(&format!(".{stem_mod}")) {
                inferred
            } else {
                String::new()
            }
        } else {
            String::new()
        };

        let mut explicit_ns: Option<String> = None;
        for t in group {
            if let Some(ref ns) = t.namespace {
                let trimmed = ns.trim();
                if !trimmed.is_empty() {
                    if let Some(ref prev) = explicit_ns
                        && prev != trimmed
                    {
                        bail!(
                            "grouped output `{}` has conflicting `namespace` values (`{prev}` vs `{trimmed}`)",
                            out_path.display()
                        );
                    }
                    explicit_ns = Some(trimmed.to_string());
                }
            }
        }
        let namespace = explicit_ns.unwrap_or_else(|| {
            infer::infer_lean_module(&out_path).unwrap_or_else(|_| stem_mod.clone())
        });

        let max_shards = group.iter().map(|t| t.shards).max().unwrap_or(1);

        let mut pub_imports: Vec<String> = Vec::new();
        let mut priv_imports: Vec<String> = Vec::new();
        let mut opens: Vec<String> = Vec::new();
        let mut items: Vec<EmitItem> = Vec::with_capacity(group.len());

        for t in group {
            let item = synthesize_one_target(
                t,
                &mut cache,
                &namespace,
                &mut pub_imports,
                &mut priv_imports,
                &mut opens,
            )?;
            items.push(item);
        }

        let header = EmitModuleHeader {
            module_prefix,
            out_rel_path,
            namespace,
            public_imports: pub_imports,
            private_imports: priv_imports,
            opens,
        };

        let emitted = emit_v4_synth_module(&header, &items, max_shards)
            .map_err(|e| anyhow::anyhow!("failed to emit `{}`: {e}", out_path.display()))?;

        let shard_count = emitted
            .iter()
            .filter(|f| {
                Path::new(&f.rel_path)
                    .file_name()
                    .and_then(|s| s.to_str())
                    .is_some_and(|n| n.starts_with("Shard") && n.ends_with(".lean"))
            })
            .count();
        config::cleanup_stale_shards(
            &out_path,
            if shard_count > 0 {
                Some(shard_count)
            } else {
                None
            },
        )?;

        for file in emitted {
            let dest = config::normalize_path(&write_root.join(&file.rel_path));
            let changed = config::write_if_changed(&dest, &file.content)
                .with_context(|| format!("failed to write `{}`", dest.display()))?;
            if !quiet && changed {
                eprintln!("  wrote {}", dest.display());
            }
            all_outputs.push(dest);
        }
    }

    Ok(all_outputs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_compact_chunks_and_spills() {
        assert_eq!(parse_v4_chunk("saved").unwrap(), FrameChunk::Saved);
        assert_eq!(parse_v4_chunk("saved:x29").unwrap(), FrameChunk::Saved);
        assert_eq!(parse_v4_chunk("saved:d8").unwrap(), FrameChunk::Saved);
        assert_eq!(
            parse_v4_chunk("local:0:32").unwrap(),
            FrameChunk::LocalAlloca { slot: 0, size: 32 }
        );
        assert_eq!(
            parse_v4_chunk("local:1:0x40").unwrap(),
            FrameChunk::LocalAlloca { slot: 1, size: 64 }
        );
        assert_eq!(parse_v4_chunk("pad:8").unwrap(), FrameChunk::Pad(8));
        assert!(parse_v4_chunk("saved:bogus").is_err());
        assert!(parse_v4_chunk("unknown:1").is_err());

        let chunks = vec![
            FrameChunk::LocalAlloca { slot: 0, size: 16 },
            FrameChunk::Saved,
            FrameChunk::Saved,
        ];
        assert_eq!(
            parse_v4_spill("x19:-32", 2, &chunks, 32).unwrap(),
            SpillSlotDesc {
                slot: 0,
                offset_from_entry_sp: -32,
                size: 8
            }
        );
        assert_eq!(
            parse_v4_spill("d8:-16", 1, &chunks, 32).unwrap(),
            SpillSlotDesc {
                slot: 1,
                offset_from_entry_sp: -16,
                size: 8
            }
        );
        assert_eq!(
            parse_v4_spill("0:-32:16", 0, &chunks, 32).unwrap(),
            SpillSlotDesc {
                slot: 0,
                offset_from_entry_sp: -32,
                size: 16
            }
        );
        assert!(parse_v4_spill("bad", 0, &chunks, 32).is_err());
    }

    #[test]
    fn parses_saved_loc_and_entry_saved() {
        assert_eq!(
            parse_entry_saved_item("x19").unwrap(),
            (Arm64Loc::X(19), SavedLocState::InReg)
        );
        assert_eq!(
            parse_entry_saved_item("d8:inReg").unwrap(),
            (Arm64Loc::V(8), SavedLocState::InReg)
        );
        assert_eq!(
            parse_entry_saved_item("x29:spilled:-16").unwrap(),
            (
                Arm64Loc::X(29),
                SavedLocState::Spilled {
                    off_from_entry_sp: -16,
                    w: MemW::W64
                }
            )
        );
        assert_eq!(
            parse_entry_saved_item("x20:-24:w64").unwrap(),
            (
                Arm64Loc::X(20),
                SavedLocState::Spilled {
                    off_from_entry_sp: -24,
                    w: MemW::W64
                }
            )
        );
        assert!(parse_entry_saved_item("x99:inReg").is_err());
    }
}
