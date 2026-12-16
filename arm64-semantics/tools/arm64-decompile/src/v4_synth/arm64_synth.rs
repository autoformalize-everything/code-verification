// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Placement-generic AArch64 `CodeAtom` → ProofLib V4 L1/L2 certificate synthesizer.
//!
//! Bit-for-bit Rust port of `ProofLib/Arm64/V4/Arm64AtomSynth.lean` (plus shared `LocMap`,
//! `FrameState`, non-relocated instruction lowering, `.call26` lowering, and backward liveness
//! pruning infrastructure reused by CPS and concrete-ELF synthesizers).

use std::collections::HashMap;
use std::path::Path;

use crate::atoms::{
    ParsedCodeAtom, RelocKind as ParsedRelocKind, TargetRef as ParsedTargetRef,
};

use super::arm64_decode::{
    AddSubOp, AddrMode, AesOp, AtomicOp, BitfieldOp, CondCode, CondSelectOp, DataProc1Op,
    DataProc2Op, DataProc3Op, ExtendType, Instr, LogicalOp, MemWidth, MoveWideOp, Reg, RegWidth,
    RelocKind, RelocSite, ShiftType, SimdMemSize, decode, decode_lo12_mem_word, is_adrp_word,
    is_standalone_reloc_offset, relaxable_adrp_add_at, relaxable_got_pair_at, reloc_site_at,
    tls_desc_seq_at, word32_le,
};
use super::ir::{
    AllocaSlot, Arm64AtomBlockHint, Arm64AtomCalleeDesc, Arm64AtomHints, Arm64DataRefDesc,
    Arm64GotPairDesc, Arm64GotRefDesc, Arm64IndCallDesc, Arm64IndCalleeDesc, Arm64JumpTableDesc,
    Arm64JumpTableHint, Arm64Loc, Arm64TlsDescRefDesc, AtomId, AtomOrd, BinOp, BlockId,
    CallConvId, CallConvSpec, CmpPred, CorePureOp, FrameChunk, L2Hints, LeakModel, MemW, Op,
    OvfPred, RawEffect, RawId, RawTiming, RmwOp, SavedLocState, SpillSlotDesc, SymId, TargetRef,
    Term, Ty, UnOp, V4Block, V4Fn, VarId, W,
};
use super::l2_raise::{low_mask, op_used_vars, raise_fn};

// ============================================================================
// 1. Public Input Types (`SynthAtom`, `SynthReloc`, `Arm64AtomSynthConfig`)
// ============================================================================

/// Relocation site in a synthesizable code atom (alias of `arm64_decode::RelocSite`).
pub type SynthReloc = RelocSite;

/// Relocatable machine-code atom input to the V4 synthesizer (`AtomSep.ObjLink.CodeAtom`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SynthAtom {
    pub id: AtomId,
    pub bytes: Vec<u8>,
    pub relocs: Vec<SynthReloc>,
}

/// Canonical weak-symbol name used by `mask_dead_calls_atom` for a dead call/jump site at `off`.
pub fn dead_call_sym(off: usize) -> String {
    format!("__dead_{:04x}", off & 0xffff)
}

fn convert_parsed_reloc_kind(k: &ParsedRelocKind) -> Result<RelocKind, String> {
    match k {
        ParsedRelocKind::Call26 => Ok(RelocKind::Call26),
        ParsedRelocKind::Jump26 => Ok(RelocKind::Jump26),
        ParsedRelocKind::AdrpHi21 => Ok(RelocKind::AdrpHi21),
        ParsedRelocKind::AddLo12 => Ok(RelocKind::AddLo12),
        ParsedRelocKind::Ldst8Lo12 => Ok(RelocKind::Ldst8Lo12),
        ParsedRelocKind::Ldst16Lo12 => Ok(RelocKind::Ldst16Lo12),
        ParsedRelocKind::Ldst32Lo12 => Ok(RelocKind::Ldst32Lo12),
        ParsedRelocKind::Ldst64Lo12 => Ok(RelocKind::Ldst64Lo12),
        ParsedRelocKind::Ldst128Lo12 => Ok(RelocKind::Ldst128Lo12),
        ParsedRelocKind::AdrGotPage => Ok(RelocKind::AdrGotPage),
        ParsedRelocKind::Ld64GotLo12Nc => Ok(RelocKind::Ld64GotLo12Nc),
        ParsedRelocKind::Other(name) => RelocKind::from_lean_name(name)
            .ok_or_else(|| format!("unsupported relocation kind `.{name}`")),
    }
}

fn convert_parsed_target(
    t: &ParsedTargetRef,
    atom_ids: &HashMap<String, AtomId>,
) -> TargetRef {
    match t {
        ParsedTargetRef::Sym { name, weak } => TargetRef::Sym {
            name: name.clone(),
            weak: *weak,
        },
        ParsedTargetRef::Atom { id_expr, sec_off } => {
            let resolved = atom_ids
                .get(id_expr)
                .or_else(|| {
                    let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
                    atom_ids.get(short).or_else(|| {
                        short
                            .strip_suffix("AtomId")
                            .and_then(|stem| atom_ids.get(stem))
                    })
                })
                .cloned()
                .unwrap_or_else(|| AtomId::new(id_expr.clone(), 0));
            TargetRef::Atom {
                id: resolved,
                sec_off: *sec_off as usize,
            }
        }
    }
}

impl SynthAtom {
    /// Convert a parsed `*Atoms.lean` `ParsedCodeAtom` into a `SynthAtom`, loading companion
    /// binary slices relative to `lean_dir` and resolving `.atom <id_expr>` references via
    /// `atom_ids`.
    pub fn from_parsed_atom(
        parsed: &ParsedCodeAtom,
        id: AtomId,
        lean_dir: &Path,
        atom_ids: &HashMap<String, AtomId>,
    ) -> Result<Self, String> {
        let bytes = parsed
            .load_bytes(lean_dir)
            .map_err(|e| format!("failed to load bytes for atom `{}`: {e}", parsed.ident))?;
        let mut relocs = Vec::with_capacity(parsed.relocs.len());
        for pr in &parsed.relocs {
            let kind = convert_parsed_reloc_kind(&pr.kind)?;
            let target_ref = pr.target.as_ref().ok_or_else(|| {
                format!(
                    "missing relocation target at offset {} in atom `{}`",
                    pr.offset, parsed.ident
                )
            })?;
            relocs.push(RelocSite {
                offset: pr.offset,
                kind,
                target: convert_parsed_target(target_ref, atom_ids),
                addend: pr.addend,
            });
        }
        Ok(Self { id, bytes, relocs })
    }

    /// Mask `.call26` / `.jump26` relocations at `dead_call_offs` to weak `__dead_<hex4>` symbols
    /// with addend 0, matching Lean's `maskDeadCallsAtom`.
    pub fn mask_dead_calls_atom(&self, dead_call_offs: &[u64]) -> SynthAtom {
        let relocs = self
            .relocs
            .iter()
            .map(|r| {
                if matches!(r.kind, RelocKind::Call26 | RelocKind::Jump26)
                    && dead_call_offs.contains(&(r.offset as u64))
                {
                    RelocSite {
                        offset: r.offset,
                        kind: r.kind,
                        target: TargetRef::Sym {
                            name: dead_call_sym(r.offset),
                            weak: true,
                        },
                        addend: 0,
                    }
                } else {
                    r.clone()
                }
            })
            .collect();
        SynthAtom {
            id: self.id.clone(),
            bytes: self.bytes.clone(),
            relocs,
        }
    }
}

/// Configuration for synthesizing placement-generic V4 L1/L2 certificates from a `SynthAtom`,
/// mirroring all 20 fields of Lean `ProofLib.Arm64.V4.Arm64AtomSynthConfig`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Arm64AtomSynthConfig {
    pub fn_cc: CallConvId,
    pub frame_size: usize,
    pub max_callee_stack: usize,
    pub chunks: Vec<FrameChunk>,
    pub spills: Vec<SpillSlotDesc>,
    pub callees: Vec<Arm64AtomCalleeDesc>,
    pub data_refs: Vec<Arm64DataRefDesc>,
    pub got_refs: Vec<Arm64GotRefDesc>,
    pub ind_calls: Vec<Arm64IndCallDesc>,
    pub dead_offsets: Vec<usize>,
    pub extra_block_starts: Vec<usize>,
    pub block_undef_locs: Vec<(usize, Vec<Arm64Loc>)>,
    pub tls_desc_refs: Vec<Arm64TlsDescRefDesc>,
    pub ind_callees: Vec<Arm64IndCallDesc>,
    pub jump_tables: Vec<Arm64JumpTableHint>,
    pub got_pairs: Vec<Arm64GotPairDesc>,
    pub tail_alloc_callees: Vec<Arm64AtomCalleeDesc>,
    pub ind_callees_ext: Vec<Arm64IndCalleeDesc>,
    pub tail_alloc_ind_callees: Vec<Arm64IndCalleeDesc>,
    pub jump_tables_ext: Vec<Arm64JumpTableDesc>,
}

// ============================================================================
// 2. Shared `LocMap`, `PreservedMap`, `FrameState`, & Ordering Helpers
// ============================================================================

/// Insert `loc` into a strictly ascending `arm64_loc_rank`-sorted, deduplicated slice.
pub(crate) fn insert_loc_sorted(loc: Arm64Loc, ls: &mut Vec<Arm64Loc>) {
    let rank = loc.arm64_loc_rank();
    for (i, &x) in ls.iter().enumerate() {
        let xr = x.arm64_loc_rank();
        if xr == rank {
            return;
        }
        if rank < xr {
            ls.insert(i, loc);
            return;
        }
    }
    ls.push(loc);
}

/// Canonical sorted, deduplicated `Arm64Loc` list ordered by `arm64_loc_rank`.
pub(crate) fn canon_locs(ls: &[Arm64Loc]) -> Vec<Arm64Loc> {
    let mut acc = Vec::with_capacity(ls.len());
    for &l in ls {
        insert_loc_sorted(l, &mut acc);
    }
    acc
}

/// Insert `n` into a strictly ascending sorted, deduplicated `Vec<usize>`.
pub(crate) fn insert_nat_sorted(n: usize, ns: &mut Vec<usize>) {
    for (i, &x) in ns.iter().enumerate() {
        if x == n {
            return;
        }
        if n < x {
            ns.insert(i, n);
            return;
        }
    }
    ns.push(n);
}

/// Strictly ascending sorted, deduplicated `Vec<usize>`.
pub(crate) fn sort_dedup_nat(ns: &[usize]) -> Vec<usize> {
    let mut acc = Vec::with_capacity(ns.len());
    for &n in ns {
        insert_nat_sorted(n, &mut acc);
    }
    acc
}

/// Ordered De Bruijn location map matching Lean `LocMap Arm64Loc = List (Arm64Loc × VarId)`.
///
/// Exact list order is preserved because `checkArm64Atom` compares `entryLocs` structurally.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(crate) struct LocMap(pub(crate) Vec<(Arm64Loc, VarId)>);

impl LocMap {
    #[allow(dead_code)]
    pub(crate) fn new() -> Self {
        Self(Vec::new())
    }

    pub(crate) fn of_params(locs: &[Arm64Loc]) -> Self {
        Self(Vec::new()).push_locs(locs)
    }

    pub(crate) fn get(&self, loc: Arm64Loc) -> Option<VarId> {
        self.0
            .iter()
            .find_map(|&(l, v)| if l == loc { Some(v) } else { None })
    }

    pub(crate) fn kill(&self, loc: Arm64Loc) -> Self {
        Self(self.0.iter().copied().filter(|&(l, _)| l != loc).collect())
    }

    /// Prepend `(loc, var)` at head and remove any older binding for `loc`.
    pub(crate) fn set(&self, loc: Arm64Loc, var: VarId) -> Self {
        let mut out = Vec::with_capacity(self.0.len() + 1);
        out.push((loc, var));
        for &(l, v) in &self.0 {
            if l != loc {
                out.push((l, v));
            }
        }
        Self(out)
    }

    pub(crate) fn shift(&self, k: usize) -> Self {
        Self(self.0.iter().map(|&(l, v)| (l, v + k)).collect())
    }

    pub(crate) fn push_locs(&self, new_locs: &[Arm64Loc]) -> Self {
        let mut acc = self.clone();
        for &l in new_locs {
            acc = acc.shift(1).set(l, 0);
        }
        acc
    }

    pub(crate) fn lookup_locs_vars(&self, locs: &[Arm64Loc]) -> Option<Vec<VarId>> {
        locs.iter().map(|&l| self.get(l)).collect()
    }

    pub(crate) fn lookup_locs_prefix_vars(&self, locs: &[Arm64Loc]) -> Vec<VarId> {
        let mut out = Vec::new();
        for &l in locs {
            match self.get(l) {
                Some(v) => out.push(v),
                None => break,
            }
        }
        out
    }

    pub(crate) fn defined_locs_sorted(&self) -> Vec<Arm64Loc> {
        let raw: Vec<Arm64Loc> = self.0.iter().map(|&(l, _)| l).collect();
        canon_locs(&raw)
    }

    pub(crate) fn into_entries(self) -> Vec<(Arm64Loc, VarId)> {
        self.0
    }
}

/// Complete step/frame state threaded through block simulation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FrameState {
    pub(crate) loc_map: LocMap,
    pub(crate) sp_off: i64,
    pub(crate) saved: Vec<(Arm64Loc, SavedLocState)>,
    pub(crate) ret_state: SavedLocState,
    pub(crate) spills: Vec<SpillSlotDesc>,
    pub(crate) free_slots: Vec<i64>,
    pub(crate) d64_spills: Vec<(Arm64Loc, i64)>,
}

pub(crate) fn lookup_cc(
    cc_table: &[(u32, CallConvSpec)],
    cc_id: CallConvId,
) -> Option<&CallConvSpec> {
    cc_table
        .iter()
        .find_map(|(id, cc)| if *id as usize == cc_id { Some(cc) } else { None })
}

pub(crate) fn preserved_all_in_reg(cc: &CallConvSpec) -> Vec<(Arm64Loc, SavedLocState)> {
    cc.preserved_locs
        .iter()
        .copied()
        .filter(|&l| l != Arm64Loc::Sp)
        .map(|l| (l, SavedLocState::InReg))
        .collect()
}

pub(crate) fn preserved_lookup(
    pm: &[(Arm64Loc, SavedLocState)],
    loc: Arm64Loc,
) -> Option<SavedLocState> {
    pm.iter()
        .find_map(|&(l, st)| if l == loc { Some(st) } else { None })
}

pub(crate) fn preserved_set_state(
    pm: &[(Arm64Loc, SavedLocState)],
    loc: Arm64Loc,
    new_st: SavedLocState,
) -> Vec<(Arm64Loc, SavedLocState)> {
    let mut out = pm.to_vec();
    for entry in &mut out {
        if entry.0 == loc {
            entry.1 = new_st;
            break;
        }
    }
    out
}

pub(crate) fn preserved_has_in_reg(pm: &[(Arm64Loc, SavedLocState)], loc: Arm64Loc) -> bool {
    pm.iter()
        .any(|&(l, st)| st == SavedLocState::InReg && l == loc)
}

pub(crate) fn preserved_disjoint_in_reg(
    pm: &[(Arm64Loc, SavedLocState)],
    outs: &[Arm64Loc],
) -> bool {
    outs.iter().all(|&l| !preserved_has_in_reg(pm, l))
}

fn saved_map_remove_first(
    pm: &[(Arm64Loc, SavedLocState)],
    loc: Arm64Loc,
) -> Vec<(Arm64Loc, SavedLocState)> {
    let mut out = Vec::with_capacity(pm.len());
    let mut removed = false;
    for &entry in pm {
        if !removed && entry.0 == loc {
            removed = true;
        } else {
            out.push(entry);
        }
    }
    out
}

fn saved_map_has_loc(pm: &[(Arm64Loc, SavedLocState)], loc: Arm64Loc) -> bool {
    pm.iter().any(|&(l, _)| l == loc)
}

fn loc_order_idx(order: &[Arm64Loc], loc: Arm64Loc) -> usize {
    order
        .iter()
        .position(|&l| l == loc)
        .unwrap_or(order.len())
}

fn saved_map_insert_by_order(
    order: &[Arm64Loc],
    pm: &[(Arm64Loc, SavedLocState)],
    loc: Arm64Loc,
    st: SavedLocState,
) -> Vec<(Arm64Loc, SavedLocState)> {
    let target_idx = loc_order_idx(order, loc);
    let mut out = Vec::with_capacity(pm.len() + 1);
    let mut inserted = false;
    for &entry in pm {
        if !inserted && target_idx <= loc_order_idx(order, entry.0) {
            out.push((loc, st));
            inserted = true;
        }
        out.push(entry);
    }
    if !inserted {
        out.push((loc, st));
    }
    out
}

pub(crate) fn ret_addr_disjoint(
    cc: &CallConvSpec,
    ret_state: SavedLocState,
    outs: &[Arm64Loc],
) -> bool {
    if cc.caller_return_slot {
        true
    } else if ret_state == SavedLocState::InReg {
        outs.iter().all(|&l| l != Arm64Loc::X(30))
    } else {
        true
    }
}

pub(crate) fn can_clobber_loc(
    cc: &CallConvSpec,
    saved: &[(Arm64Loc, SavedLocState)],
    ret_state: SavedLocState,
    loc: Arm64Loc,
) -> bool {
    !preserved_has_in_reg(saved, loc) && ret_addr_disjoint(cc, ret_state, &[loc])
}

pub(crate) fn allocas_of_chunks(chunks: &[FrameChunk], align: usize) -> Vec<AllocaSlot> {
    chunks
        .iter()
        .filter_map(|&c| match c {
            FrameChunk::LocalAlloca { size, .. } => Some(AllocaSlot { size, align }),
            _ => None,
        })
        .collect()
}

pub(crate) fn has_local_alloca_chunk(chunks: &[FrameChunk]) -> bool {
    chunks
        .iter()
        .any(|c| matches!(c, FrameChunk::LocalAlloca { .. }))
}

pub(crate) fn frame_chunks_init_slots(mut cur_off: i64, chunks: &[FrameChunk]) -> Vec<i64> {
    let mut out = Vec::new();
    for &c in chunks {
        match c {
            FrameChunk::Saved => {
                out.push(cur_off);
                cur_off += 8;
            }
            FrameChunk::LocalAlloca { size, .. } | FrameChunk::Pad(size) => {
                cur_off += size as i64;
            }
        }
    }
    out
}

pub(crate) fn frame_chunks_local_base_off(frame_size: usize, chunks: &[FrameChunk]) -> i64 {
    let mut cur_off = -(frame_size as i64);
    for &c in chunks {
        match c {
            FrameChunk::Saved => cur_off += 8,
            FrameChunk::LocalAlloca { slot: 0, .. } => return cur_off,
            FrameChunk::LocalAlloca { size, .. } | FrameChunk::Pad(size) => {
                cur_off += size as i64;
            }
        }
    }
    -(frame_size as i64)
}

fn remove_slot(off: i64, slots: &[i64]) -> Option<Vec<i64>> {
    let idx = slots.iter().position(|&x| x == off)?;
    let mut out = Vec::with_capacity(slots.len() - 1);
    out.extend_from_slice(&slots[..idx]);
    out.extend_from_slice(&slots[idx + 1..]);
    Some(out)
}

pub(crate) fn perm_slots(xs: &[i64], ys: &[i64]) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    let mut rem = ys.to_vec();
    for &x in xs {
        match rem.iter().position(|&y| y == x) {
            Some(idx) => {
                rem.remove(idx);
            }
            None => return false,
        }
    }
    rem.is_empty()
}

fn remove_d64_spill(loc: Arm64Loc, off: i64, ds: &[(Arm64Loc, i64)]) -> Option<Vec<(Arm64Loc, i64)>> {
    let idx = ds.iter().position(|&(l, o)| l == loc && o == off)?;
    let mut out = Vec::with_capacity(ds.len() - 1);
    out.extend_from_slice(&ds[..idx]);
    out.extend_from_slice(&ds[idx + 1..]);
    Some(out)
}

pub(crate) fn perm_d64_spills(xs: &[(Arm64Loc, i64)], ys: &[(Arm64Loc, i64)]) -> bool {
    if xs.len() != ys.len() {
        return false;
    }
    let mut rem = ys.to_vec();
    for &x in xs {
        match rem.iter().position(|&y| y == x) {
            Some(idx) => {
                rem.remove(idx);
            }
            None => return false,
        }
    }
    rem.is_empty()
}

#[inline]
fn arm64_loc_is_reg_loc(l: Arm64Loc) -> bool {
    matches!(l, Arm64Loc::X(0..=8) | Arm64Loc::V(0..=7))
}

/// True iff `callConvToCallSig? cc stackNeed flavor` returns `some _`.
pub(crate) fn call_conv_to_call_sig_ok(cc: &CallConvSpec) -> bool {
    cc.arg_locs.iter().all(|&l| arm64_loc_is_reg_loc(l))
        && cc.ret_locs.iter().all(|&l| arm64_loc_is_reg_loc(l))
}

#[inline]
pub(crate) const fn arm64_is_zr(r: Reg) -> bool {
    matches!(r, Reg::Xzr | Reg::Gpr(31))
}

#[inline]
pub(crate) const fn arm64_gpr_loc(r: Reg) -> Option<Arm64Loc> {
    match r {
        Reg::Gpr(n) if n < 31 => Some(Arm64Loc::X(n)),
        _ => None,
    }
}

#[inline]
pub(crate) const fn arm64_reg_or_sp_loc(r: Reg) -> Option<Arm64Loc> {
    match r {
        Reg::Gpr(n) if n < 31 => Some(Arm64Loc::X(n)),
        Reg::Sp => Some(Arm64Loc::Sp),
        _ => None,
    }
}

#[inline]
const fn arm64_is_d8_to_15(vt: u8) -> bool {
    vt >= 8 && vt <= 15
}

#[inline]
const fn arm64_is_gpr_callee_saved(l: Arm64Loc) -> bool {
    matches!(l, Arm64Loc::X(19..=29))
}

#[inline]
const fn arm64_is_v8_to_15(l: Arm64Loc) -> bool {
    matches!(l, Arm64Loc::V(8..=15))
}

#[inline]
const fn v128_from_raw_id(sz: SimdMemSize) -> Option<RawId> {
    match sz {
        SimdMemSize::B8 => Some(0x100),
        SimdMemSize::H16 => Some(0x101),
        SimdMemSize::S32 => Some(0x102),
        SimdMemSize::D64 => Some(0x103),
        SimdMemSize::Q128 => None,
    }
}

#[inline]
const fn v128_to_raw_id(sz: SimdMemSize) -> Option<RawId> {
    match sz {
        SimdMemSize::B8 => Some(0x104),
        SimdMemSize::H16 => Some(0x105),
        SimdMemSize::S32 => Some(0x106),
        SimdMemSize::D64 => Some(0x107),
        SimdMemSize::Q128 => None,
    }
}

#[inline]
const fn fcsel_bitcast_ids(ftype: u8) -> Option<(RawId, RawId)> {
    match ftype {
        0b00 => Some((0x106, 0x102)),
        0b01 => Some((0x107, 0x103)),
        _ => None,
    }
}

#[inline]
const fn ldxr_reg_width(sz: MemWidth) -> RegWidth {
    match sz {
        MemWidth::X64 => RegWidth::W64,
        _ => RegWidth::W32,
    }
}

#[inline]
const fn acq_rel_to_atom_ord(acq: bool, rel: bool) -> AtomOrd {
    match (acq, rel) {
        (true, true) => AtomOrd::AcqRel,
        (true, false) => AtomOrd::Acquire,
        (false, true) => AtomOrd::Release,
        (false, false) => AtomOrd::Relaxed,
    }
}

#[inline]
const fn atomic_op_to_rmw_op(op: AtomicOp) -> RmwOp {
    match op {
        AtomicOp::Add => RmwOp::Add,
        AtomicOp::Clr => RmwOp::And,
        AtomicOp::Eor => RmwOp::Xor,
        AtomicOp::Set => RmwOp::Or,
        AtomicOp::Smax => RmwOp::Smax,
        AtomicOp::Smin => RmwOp::Smin,
        AtomicOp::Umax => RmwOp::Umax,
        AtomicOp::Umin => RmwOp::Umin,
        AtomicOp::Swp => RmwOp::Xchg,
    }
}

#[inline]
pub(crate) const fn lo12_reloc_scale(kind: RelocKind) -> Option<usize> {
    match kind {
        RelocKind::Ldst8Lo12 => Some(0),
        RelocKind::Ldst16Lo12 => Some(1),
        RelocKind::Ldst32Lo12 => Some(2),
        RelocKind::Ldst64Lo12 => Some(3),
        RelocKind::Ldst128Lo12 => Some(4),
        _ => None,
    }
}

#[inline]
const fn is_ldst_lo12_reloc_kind(kind: RelocKind) -> bool {
    matches!(
        kind,
        RelocKind::Ldst8Lo12
            | RelocKind::Ldst16Lo12
            | RelocKind::Ldst32Lo12
            | RelocKind::Ldst64Lo12
            | RelocKind::Ldst128Lo12
            | RelocKind::Ld64GotLo12Nc
    )
}

#[inline]
pub(crate) const fn is_term_insn(insn: &Instr) -> bool {
    matches!(
        insn,
        Instr::B { .. }
            | Instr::BCond { .. }
            | Instr::Cbz { .. }
            | Instr::Tbz { .. }
            | Instr::Ret { .. }
            | Instr::Br { .. }
            | Instr::System { is_brk: true, .. }
            | Instr::Udf { .. }
    )
}

#[inline]
pub(crate) const fn branch_target_off(cur_off: usize, offset: u64) -> usize {
    (cur_off as u64).wrapping_add(offset) as usize
}

pub(crate) fn arm64_atom_call_next_loc_map(lm: &LocMap, callee_cc: &CallConvSpec) -> LocMap {
    let kept = LocMap(
        lm.0.iter()
            .copied()
            .filter(|&(l, _)| l == Arm64Loc::Sp || arm64_is_gpr_callee_saved(l))
            .collect(),
    );
    kept.push_locs(&callee_cc.ret_locs)
}

pub(crate) fn arm64_saved_ok_across_call_d64(saved: &[(Arm64Loc, SavedLocState)]) -> bool {
    saved.iter().all(|&(l, st)| match st {
        SavedLocState::Spilled { w, .. } => {
            if arm64_is_v8_to_15(l) {
                w == MemW::W64 && !preserved_has_in_reg(saved, l)
            } else {
                true
            }
        }
        SavedLocState::InReg => arm64_is_gpr_callee_saved(l) || arm64_is_v8_to_15(l),
    })
}

pub(crate) fn arm64_v8_to_15_tracked(saved: &[(Arm64Loc, SavedLocState)]) -> bool {
    (8..=15u8).all(|n| {
        let vl = Arm64Loc::V(n);
        saved.iter().any(|&(l, st)| {
            l == vl
                && matches!(
                    st,
                    SavedLocState::InReg | SavedLocState::Spilled { w: MemW::W64, .. }
                )
        })
    })
}

// ============================================================================
// 3. Pure Raw Islands (`Arm64Raw.lean` + `Arm64RawSimd.lean`)
// ============================================================================

#[inline]
const fn simd_three_same_valid(q: bool, u: bool, size: u8, opcode: u8) -> bool {
    match opcode {
        0b00011 => true,
        0b00101 => u && size != 3,
        0b00110 | 0b00111 | 0b01000 | 0b10000 | 0b10001 => !(size == 3 && !q),
        0b01100 | 0b01101 => size != 3,
        0b10011 => (!u && size != 3) || (u && size == 0),
        0b10111 => !u && !(size == 3 && !q),
        _ => false,
    }
}

#[inline]
const fn simd_three_same_timing(size: u8, opcode: u8) -> RawTiming {
    if opcode == 0b00001
        || (opcode == 0b00010 && size != 3)
        || opcode == 0b00101
        || opcode == 0b01001
        || opcode == 0b01011
    {
        RawTiming::LeakInputs
    } else {
        RawTiming::DitSafe
    }
}

#[inline]
const fn simd_two_reg_misc_valid(q: bool, u: bool, size: u8, opcode: u8) -> bool {
    match opcode {
        0b00000 => (!u && size != 3) || (u && size < 2),
        0b00001 => !u && size == 0,
        0b00101 => size == 0 && (u || !q),
        0b01000 | 0b01001 | 0b01011 => !(size == 3 && !q),
        0b01010 => !u && !(size == 3 && !q),
        0b10010 => !u && size != 3,
        _ => false,
    }
}

#[inline]
const fn simd_across_lanes_valid(q: bool, u: bool, size: u8, opcode: u8) -> bool {
    size != 3
        && !(size == 2 && !q)
        && (matches!(opcode, 0b00011 | 0b01010 | 0b11010) || (!u && opcode == 0b11011))
}

#[inline]
const fn simd_permute_valid(q: bool, size: u8, opcode: u8) -> bool {
    matches!(opcode, 1 | 2 | 3 | 5 | 6 | 7) && !(size == 3 && !q)
}

#[inline]
const fn simd_ext_valid(q: bool, imm4: u8) -> bool {
    q || ((imm4 >> 3) & 1) == 0
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SimdInsDupKind {
    DupGpr,
    DupElem,
    InsGpr,
    Umov,
    Smov,
    InsElem,
}

#[inline]
const fn simd_ins_dup_kind(q: bool, op: bool, imm5: u8, imm4: u8) -> Option<SimdInsDupKind> {
    if (imm5 & 0xf) == 0 {
        return None;
    }
    let esize = if (imm5 & 1) == 1 {
        8
    } else if (imm5 & 3) == 2 {
        16
    } else if (imm5 & 7) == 4 {
        32
    } else {
        64
    };
    if !op && imm4 == 0b0001 && !(esize == 64 && !q) {
        Some(SimdInsDupKind::DupGpr)
    } else if !op && imm4 == 0b0000 && !(esize == 64 && !q) {
        Some(SimdInsDupKind::DupElem)
    } else if q && !op && imm4 == 0b0011 {
        Some(SimdInsDupKind::InsGpr)
    } else if !op && imm4 == 0b0111 && ((q && esize == 64) || (!q && esize < 64)) {
        Some(SimdInsDupKind::Umov)
    } else if !op && imm4 == 0b0101 && ((q && esize < 64) || (!q && esize < 32)) {
        Some(SimdInsDupKind::Smov)
    } else if q && op {
        Some(SimdInsDupKind::InsElem)
    } else {
        None
    }
}

#[inline]
const fn simd_imm_shift_valid(q: bool, op: bool, immh: u8, opc: u8) -> bool {
    if immh == 0 {
        return false;
    }
    let bit3 = ((immh >> 3) & 1) != 0;
    if !op && opc == 0b01010 && !(bit3 && !q) {
        true
    } else if opc == 0b10100 && !bit3 {
        true
    } else if matches!(opc, 0b00000 | 0b00010 | 0b00100 | 0b00110) && !(bit3 && !q) {
        true
    } else if op && matches!(opc, 0b01000 | 0b01010) && !(bit3 && !q) {
        true
    } else {
        !op && matches!(opc, 0b10000 | 0b10001) && !bit3
    }
}

#[inline]
const fn simd_mod_imm_rmw_valid(cmode: u8) -> bool {
    (cmode & 0b1001) == 0b0001 || (cmode & 0b1101) == 0b1001
}

#[inline]
const fn frint_valid(opc3: u8) -> bool {
    opc3 != 0b101
}

#[inline]
const fn fp_fixed_conv_scale_valid(sf: bool, scale: u8) -> bool {
    sf || ((scale >> 5) & 1) != 0
}

#[inline]
const fn fp2_op_valid(opcode: u8) -> bool {
    opcode <= 0b1000
}

/// Static metadata table matching `arm64RawTable` (`Arm64Raw.lean` + `Arm64RawSimd.lean`).
pub(crate) fn arm64_raw_table(r: RawId) -> Option<(RawEffect, RawTiming, Vec<Ty>)> {
    // Legacy IDs 0..11
    match r {
        0..=6 => return Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128])),
        7 | 8 => return Some((RawEffect::PureDet, RawTiming::VarTime, vec![Ty::V128])),
        9 | 10 => {
            return Some((
                RawEffect::PureDet,
                RawTiming::DitSafe,
                vec![Ty::Int(W::W64)],
            ));
        }
        11 => return Some((RawEffect::PureDet, RawTiming::LeakInputs, vec![Ty::V128])),
        0x100..=0x103 => return Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128])),
        0x104 => return Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::Int(W::W8)])),
        0x105 => {
            return Some((
                RawEffect::PureDet,
                RawTiming::DitSafe,
                vec![Ty::Int(W::W16)],
            ));
        }
        0x106 => {
            return Some((
                RawEffect::PureDet,
                RawTiming::DitSafe,
                vec![Ty::Int(W::W32)],
            ));
        }
        0x107 => {
            return Some((
                RawEffect::PureDet,
                RawTiming::DitSafe,
                vec![Ty::Int(W::W64)],
            ));
        }
        0x110..=0x112 => {
            return Some((
                RawEffect::PureDet,
                RawTiming::VarTime,
                vec![Ty::Int(W::W64)],
            ));
        }
        0x113..=0x117 | 0x119..=0x12f => {
            return Some((RawEffect::PureDet, RawTiming::VarTime, vec![Ty::V128]));
        }
        0x118 => return Some((RawEffect::PureUndef, RawTiming::DitSafe, vec![Ty::V128])),
        0x140..=0x14f | 0x188..=0x19f => {
            return Some((
                RawEffect::PureDet,
                RawTiming::VarTime,
                vec![Ty::Int(W::W64)],
            ));
        }
        0x150..=0x157 => {
            let opc3 = (r - 0x150) as u8;
            return frint_valid(opc3)
                .then(|| (RawEffect::PureDet, RawTiming::VarTime, vec![Ty::V128]));
        }
        0x158..=0x15b | 0x1a8..=0x1ab => {
            return Some((
                RawEffect::PureDet,
                RawTiming::VarTime,
                vec![Ty::Bool, Ty::Bool, Ty::Bool, Ty::Bool],
            ));
        }
        0x160..=0x17f => {
            let opcode = ((r - 0x160) & 15) as u8;
            return fp2_op_valid(opcode)
                .then(|| (RawEffect::PureDet, RawTiming::VarTime, vec![Ty::V128]));
        }
        0x180..=0x187 => {
            return Some((RawEffect::PureDet, RawTiming::VarTime, vec![Ty::V128]));
        }
        0x1a0..=0x1a7 => {
            let opc3 = (r - 0x1a0) as u8;
            return frint_valid(opc3)
                .then(|| (RawEffect::PureDet, RawTiming::VarTime, vec![Ty::V128]));
        }
        0x1ac..=0x1ad | 0x1b0..=0x1b7 => {
            return Some((RawEffect::PureDet, RawTiming::VarTime, vec![Ty::V128]));
        }
        _ => {}
    }

    if (0x200..0x400).contains(&r) {
        let d = r - 0x200;
        let q = (d / 256) != 0;
        let u = ((d / 128) & 1) != 0;
        let size = ((d / 32) & 3) as u8;
        let opcode = (d & 31) as u8;
        if simd_three_same_valid(q, u, size, opcode) {
            Some((
                RawEffect::PureDet,
                simd_three_same_timing(size, opcode),
                vec![Ty::V128],
            ))
        } else {
            None
        }
    } else if (0x400..0x600).contains(&r) {
        let d = r - 0x400;
        let q = (d / 256) != 0;
        let u = ((d / 128) & 1) != 0;
        let size = ((d / 32) & 3) as u8;
        let opcode = (d & 31) as u8;
        if simd_two_reg_misc_valid(q, u, size, opcode) {
            Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128]))
        } else {
            None
        }
    } else if (0x600..0x800).contains(&r) {
        let d = r - 0x600;
        let q = (d / 256) != 0;
        let u = ((d / 128) & 1) != 0;
        let size = ((d / 32) & 3) as u8;
        let opcode = (d & 31) as u8;
        if simd_across_lanes_valid(q, u, size, opcode) {
            Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128]))
        } else {
            None
        }
    } else if (0x800..0x840).contains(&r) {
        let d = r - 0x800;
        let q = (d / 32) != 0;
        let size = ((d / 8) & 3) as u8;
        let opcode = (d & 7) as u8;
        if simd_permute_valid(q, size, opcode) {
            Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128]))
        } else {
            None
        }
    } else if (0x840..0x860).contains(&r) {
        let d = r - 0x840;
        let q = (d / 16) != 0;
        let imm4 = (d & 15) as u8;
        if simd_ext_valid(q, imm4) {
            Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128]))
        } else {
            None
        }
    } else if r == 0x860 {
        Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128]))
    } else if (0x880..0x890).contains(&r) {
        Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128]))
    } else if (0xc00..0xd00).contains(&r) {
        let d = r - 0xc00;
        let sf = (d / 128) != 0;
        let scale = (d & 63) as u8;
        fp_fixed_conv_scale_valid(sf, scale)
            .then(|| (RawEffect::PureDet, RawTiming::VarTime, vec![Ty::V128]))
    } else if (0xd00..0xe00).contains(&r) {
        let d = r - 0xd00;
        let sf = (d / 128) != 0;
        let scale = (d & 63) as u8;
        fp_fixed_conv_scale_valid(sf, scale)
            .then(|| (RawEffect::PureDet, RawTiming::VarTime, vec![Ty::Int(W::W64)]))
    } else if (0xe00..0x1000).contains(&r) {
        Some((RawEffect::PureDet, RawTiming::VarTime, vec![Ty::V128]))
    } else if (0x1000..0x1800).contains(&r) {
        let d = r - 0x1000;
        let q = (d / 1024) != 0;
        let op = ((d / 512) & 1) != 0;
        let imm5 = ((d / 16) & 31) as u8;
        let imm4 = (d & 15) as u8;
        match simd_ins_dup_kind(q, op, imm5, imm4)? {
            SimdInsDupKind::Umov | SimdInsDupKind::Smov => Some((
                RawEffect::PureDet,
                RawTiming::DitSafe,
                vec![Ty::Int(W::W64)],
            )),
            _ => Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128])),
        }
    } else if (0x1800..0x1900).contains(&r) {
        let d = r - 0x1800;
        let sf = (d / 128) != 0;
        let scale = (d & 63) as u8;
        fp_fixed_conv_scale_valid(sf, scale)
            .then(|| (RawEffect::PureDet, RawTiming::VarTime, vec![Ty::V128]))
    } else if (0x1900..0x1a00).contains(&r) {
        let d = r - 0x1900;
        let sf = (d / 128) != 0;
        let scale = (d & 63) as u8;
        fp_fixed_conv_scale_valid(sf, scale)
            .then(|| (RawEffect::PureDet, RawTiming::VarTime, vec![Ty::Int(W::W64)]))
    } else if (0x2000..0x2400).contains(&r) {
        Some((
            RawEffect::PureDet,
            RawTiming::VarTime,
            vec![Ty::Bool, Ty::Bool, Ty::Bool, Ty::Bool],
        ))
    } else if (0x4000..0x8000).contains(&r) {
        let d = r - 0x4000;
        let q = (d / 8192) != 0;
        let op = ((d / 4096) & 1) != 0;
        let immh = ((d / 256) & 15) as u8;
        let opcode = (d & 31) as u8;
        if simd_imm_shift_valid(q, op, immh, opcode) {
            Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128]))
        } else {
            None
        }
    } else if (0x8000..0xc000).contains(&r) {
        let d = r - 0x8000;
        let cmode = ((d / 256) & 15) as u8;
        if simd_mod_imm_rmw_valid(cmode) {
            Some((RawEffect::PureDet, RawTiming::DitSafe, vec![Ty::V128]))
        } else {
            None
        }
    } else {
        None
    }
}

fn arm64_raw_classify_legacy(insn: &Instr) -> Option<(RawId, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    match *insn {
        Instr::Aes {
            op: AesOp::Aese,
            rd,
            rn,
        } => Some((0, vec![Arm64Loc::V(rd), Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)])),
        Instr::Aes {
            op: AesOp::Aesd,
            rd,
            rn,
        } => Some((1, vec![Arm64Loc::V(rd), Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)])),
        Instr::Aes {
            op: AesOp::Aesmc,
            rd,
            rn,
        } => Some((2, vec![Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)])),
        Instr::Aes {
            op: AesOp::Aesimc,
            rd,
            rn,
        } => Some((3, vec![Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)])),
        Instr::SimdPmull {
            q: false,
            is_64: true,
            rm,
            rn,
            rd,
        } => Some((4, vec![Arm64Loc::V(rn), Arm64Loc::V(rm)], vec![Arm64Loc::V(rd)])),
        Instr::CryptoSha3Reg {
            opcode: 4,
            rm,
            rn,
            rd,
        } => Some((
            5,
            vec![Arm64Loc::V(rd), Arm64Loc::V(rn), Arm64Loc::V(rm)],
            vec![Arm64Loc::V(rd)],
        )),
        Instr::SimdTwoRegMisc {
            q: true,
            u: false,
            size: 0,
            opcode: 0b00101,
            rn,
            rd,
        } => Some((6, vec![Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)])),
        Instr::FpDataProc2 {
            ftype: 0b01,
            rm,
            opcode: 0b0001,
            rn,
            rd,
        } => Some((7, vec![Arm64Loc::V(rn), Arm64Loc::V(rm)], vec![Arm64Loc::V(rd)])),
        Instr::FpDataProc1 {
            ftype: 0b01,
            opcode: 0b000011,
            rn,
            rd,
        } => Some((8, vec![Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)])),
        Instr::DataProc3 {
            w: RegWidth::W64,
            op: DataProc3Op::Smulh,
            rd: Reg::Gpr(rd),
            rn: Reg::Gpr(rn),
            rm: Reg::Gpr(rm),
            ..
        } if rd < 31 && rn < 31 && rm < 31 => {
            Some((9, vec![Arm64Loc::X(rn), Arm64Loc::X(rm)], vec![Arm64Loc::X(rd)]))
        }
        Instr::DataProc3 {
            w: RegWidth::W64,
            op: DataProc3Op::Umulh,
            rd: Reg::Gpr(rd),
            rn: Reg::Gpr(rn),
            rm: Reg::Gpr(rm),
            ..
        } if rd < 31 && rn < 31 && rm < 31 => Some((
            10,
            vec![Arm64Loc::X(rn), Arm64Loc::X(rm)],
            vec![Arm64Loc::X(rd)],
        )),
        Instr::SimdThreeSame {
            q: true,
            u: false,
            size: 0,
            rm,
            opcode: 0b00001,
            rn,
            rd,
        } => Some((
            11,
            vec![Arm64Loc::V(rn), Arm64Loc::V(rm), Arm64Loc::V(rd)],
            vec![Arm64Loc::V(rd)],
        )),
        _ => None,
    }
}

fn arm64_raw_simd_classify(insn: &Instr) -> Option<(RawId, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    let b = |x: bool| -> usize { if x { 1 } else { 0 } };
    match *insn {
        Instr::FmovGprVec {
            sf,
            ftype,
            rmode,
            opcode,
            rn,
            rd,
        } => {
            if opcode == 0b110 && rd < 31 {
                let id = match (sf, ftype, rmode) {
                    (false, 0b00, 0b00) => 0x110,
                    (true, 0b01, 0b00) => 0x111,
                    (true, 0b10, 0b01) => 0x112,
                    _ => return None,
                };
                Some((id, vec![Arm64Loc::V(rn)], vec![Arm64Loc::X(rd)]))
            } else if opcode == 0b111 {
                if rn < 31 {
                    match (sf, ftype, rmode) {
                        (false, 0b00, 0b00) => {
                            Some((0x113, vec![Arm64Loc::X(rn)], vec![Arm64Loc::V(rd)]))
                        }
                        (true, 0b01, 0b00) => {
                            Some((0x114, vec![Arm64Loc::X(rn)], vec![Arm64Loc::V(rd)]))
                        }
                        (true, 0b10, 0b01) => Some((
                            0x115,
                            vec![Arm64Loc::V(rd), Arm64Loc::X(rn)],
                            vec![Arm64Loc::V(rd)],
                        )),
                        _ => None,
                    }
                } else {
                    match (sf, ftype, rmode) {
                        (false, 0b00, 0b00) | (true, 0b01, 0b00) => {
                            Some((0x127, vec![], vec![Arm64Loc::V(rd)]))
                        }
                        (true, 0b10, 0b01) => {
                            Some((0x128, vec![Arm64Loc::V(rd)], vec![Arm64Loc::V(rd)]))
                        }
                        _ => None,
                    }
                }
            } else if rmode == 0b00 && opcode == 0b011 && rn < 31 {
                let id = match (sf, ftype) {
                    (false, 0b00) => 0x11c,
                    (true, 0b00) => 0x11d,
                    (false, 0b01) => 0x11e,
                    (true, 0b01) => 0x11f,
                    _ => return None,
                };
                Some((id, vec![Arm64Loc::X(rn)], vec![Arm64Loc::V(rd)]))
            } else if rmode == 0b00 && opcode == 0b010 && rn < 31 {
                let id = match (sf, ftype) {
                    (false, 0b00) => 0x12e,
                    (true, 0b00) => 0x12f,
                    (false, 0b01) => 0x125,
                    (true, 0b01) => 0x126,
                    _ => return None,
                };
                Some((id, vec![Arm64Loc::X(rn)], vec![Arm64Loc::V(rd)]))
            } else if (opcode == 0b000 || opcode == 0b001) && (ftype == 0b00 || ftype == 0b01) && rd < 31 {
                let base = if ftype == 0b00 { 0x190 } else { 0x140 };
                let id = base + b(sf) * 8 + b(opcode == 0b001) * 4 + (rmode as usize);
                Some((id, vec![Arm64Loc::V(rn)], vec![Arm64Loc::X(rd)]))
            } else if rmode == 0b00
                && (opcode == 0b100 || opcode == 0b101)
                && (ftype == 0b00 || ftype == 0b01)
                && rd < 31
            {
                let id = 0x188 + b(ftype == 0b01) * 4 + b(sf) * 2 + b(opcode == 0b101);
                Some((id, vec![Arm64Loc::V(rn)], vec![Arm64Loc::X(rd)]))
            } else {
                None
            }
        }
        Instr::FpDataProc1 {
            ftype,
            opcode,
            rn,
            rd,
        } => {
            let id = match (opcode, ftype) {
                (0b000000, 0b00) => 0x116,
                (0b000000, 0b01) => 0x117,
                (0b000001, 0b00) => 0x129,
                (0b000001, 0b01) => 0x12a,
                (0b000010, 0b00) => 0x122,
                (0b000010, 0b01) => 0x119,
                (0b000011, 0b00) => 0x12b,
                (0b000101, 0b00) => 0x12c,
                (0b000100, 0b01) => 0x12d,
                (opc, 0b00) if (opc >> 3) == 0b001 && frint_valid(opc & 7) => {
                    0x1a0 + ((opc & 7) as usize)
                }
                (opc, 0b01) if (opc >> 3) == 0b001 && frint_valid(opc & 7) => {
                    0x150 + ((opc & 7) as usize)
                }
                _ => return None,
            };
            Some((id, vec![Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)]))
        }
        Instr::FpDataProc2 {
            ftype,
            rm,
            opcode,
            rn,
            rd,
        } => {
            let id = match (opcode, ftype) {
                (0b0000, 0b00) => 0x120,
                (0b0000, 0b01) => 0x121,
                (0b0001, 0b01) => return None, // legacy ID 7 (`fdivF64`)
                (0b0010, 0b01) => 0x123,
                (0b0011, 0b01) => 0x124,
                (opc, 0b00) if fp2_op_valid(opc) => 0x160 + (opc as usize),
                (opc, 0b01) if fp2_op_valid(opc) => 0x170 + (opc as usize),
                _ => return None,
            };
            Some((
                id,
                vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
                vec![Arm64Loc::V(rd)],
            ))
        }
        Instr::FpDataProc3 {
            ftype,
            o1,
            rm,
            o0,
            ra,
            rn,
            rd,
        } => {
            if ftype != 0b00 && ftype != 0b01 {
                return None;
            }
            let id = 0x180 + b(ftype == 0b01) * 4 + b(o1) * 2 + b(o0);
            Some((
                id,
                vec![Arm64Loc::V(rn), Arm64Loc::V(rm), Arm64Loc::V(ra)],
                vec![Arm64Loc::V(rd)],
            ))
        }
        Instr::FpImm { ftype, imm8, rd } => {
            if ftype != 0b00 && ftype != 0b01 {
                return None;
            }
            let id = 0xe00 + b(ftype == 0b01) * 256 + (imm8 as usize);
            Some((id, vec![], vec![Arm64Loc::V(rd)]))
        }
        Instr::FpCompare {
            ftype,
            rm,
            op,
            rn,
            opcode2,
        } => {
            if (ftype != 0b00 && ftype != 0b01)
                || op != 0b00
                || !matches!(opcode2, 0b00000 | 0b01000 | 0b10000 | 0b11000)
            {
                return None;
            }
            let with_zero = ((opcode2 >> 3) & 1) != 0;
            let signal_nan = ((opcode2 >> 4) & 1) != 0;
            let base = if ftype == 0b00 { 0x1a8 } else { 0x158 };
            let id = base + b(with_zero) * 2 + b(signal_nan);
            let in_locs = if with_zero {
                vec![Arm64Loc::V(rn)]
            } else {
                vec![Arm64Loc::V(rn), Arm64Loc::V(rm)]
            };
            Some((
                id,
                in_locs,
                vec![
                    Arm64Loc::FlagN,
                    Arm64Loc::FlagZ,
                    Arm64Loc::FlagC,
                    Arm64Loc::FlagV,
                ],
            ))
        }
        Instr::FpCondCompare {
            ftype,
            rm,
            cond,
            rn,
            op,
            nzcv,
        } => {
            if ftype != 0b00 && ftype != 0b01 {
                return None;
            }
            let id = 0x2000
                + b(ftype == 0b01) * 512
                + (cond as usize) * 32
                + b(op) * 16
                + (nzcv as usize);
            Some((
                id,
                vec![
                    Arm64Loc::V(rn),
                    Arm64Loc::V(rm),
                    Arm64Loc::FlagN,
                    Arm64Loc::FlagZ,
                    Arm64Loc::FlagC,
                    Arm64Loc::FlagV,
                ],
                vec![
                    Arm64Loc::FlagN,
                    Arm64Loc::FlagZ,
                    Arm64Loc::FlagC,
                    Arm64Loc::FlagV,
                ],
            ))
        }
        Instr::FpFixedConv {
            sf,
            ftype,
            rmode,
            opcode,
            scale,
            rn,
            rd,
        } => {
            if (ftype != 0b00 && ftype != 0b01) || !fp_fixed_conv_scale_valid(sf, scale) {
                return None;
            }
            if rmode == 0b00 && (opcode == 0b010 || opcode == 0b011) && rn < 31 {
                let base = if ftype == 0b00 { 0x1800 } else { 0xc00 };
                let id = base + b(sf) * 128 + b(opcode == 0b011) * 64 + (scale as usize);
                Some((id, vec![Arm64Loc::X(rn)], vec![Arm64Loc::V(rd)]))
            } else if rmode == 0b11 && (opcode == 0b000 || opcode == 0b001) && rd < 31 {
                let base = if ftype == 0b00 { 0x1900 } else { 0xd00 };
                let id = base + b(sf) * 128 + b(opcode == 0b001) * 64 + (scale as usize);
                Some((id, vec![Arm64Loc::V(rn)], vec![Arm64Loc::X(rd)]))
            } else {
                None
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
            if !simd_three_same_valid(q, u, size, opcode) {
                return None;
            }
            let id = 0x200 + b(q) * 256 + b(u) * 128 + (size as usize) * 32 + (opcode as usize);
            let in_locs = if opcode == 0b00011 && u && size != 0 {
                vec![Arm64Loc::V(rd), Arm64Loc::V(rn), Arm64Loc::V(rm)]
            } else if opcode == 0b00101 {
                vec![Arm64Loc::V(rn), Arm64Loc::V(rm), Arm64Loc::V(rd)]
            } else {
                vec![Arm64Loc::V(rn), Arm64Loc::V(rm)]
            };
            Some((id, in_locs, vec![Arm64Loc::V(rd)]))
        }
        Instr::SimdTwoRegMisc {
            q,
            u,
            size,
            opcode,
            rn,
            rd,
        } => {
            if !simd_two_reg_misc_valid(q, u, size, opcode) {
                return None;
            }
            let id = 0x400 + b(q) * 256 + b(u) * 128 + (size as usize) * 32 + (opcode as usize);
            let in_locs = if q && opcode == 0b10010 {
                vec![Arm64Loc::V(rd), Arm64Loc::V(rn)]
            } else {
                vec![Arm64Loc::V(rn)]
            };
            Some((id, in_locs, vec![Arm64Loc::V(rd)]))
        }
        Instr::SimdAcrossLanes {
            q,
            u,
            size,
            opcode,
            rn,
            rd,
        } => {
            if !simd_across_lanes_valid(q, u, size, opcode) {
                return None;
            }
            let id = 0x600 + b(q) * 256 + b(u) * 128 + (size as usize) * 32 + (opcode as usize);
            Some((id, vec![Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)]))
        }
        Instr::SimdPermute {
            q,
            size,
            rm,
            opcode,
            rn,
            rd,
        } => {
            if !simd_permute_valid(q, size, opcode) {
                return None;
            }
            let id = 0x800 + b(q) * 32 + (size as usize) * 8 + (opcode as usize);
            Some((
                id,
                vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
                vec![Arm64Loc::V(rd)],
            ))
        }
        Instr::SimdExt {
            q,
            rm,
            imm4,
            rn,
            rd,
        } => {
            if !simd_ext_valid(q, imm4) {
                return None;
            }
            let id = 0x840 + b(q) * 16 + (imm4 as usize);
            Some((
                id,
                vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
                vec![Arm64Loc::V(rd)],
            ))
        }
        Instr::SimdAddpScalar { rn, rd } => {
            Some((0x860, vec![Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)]))
        }
        Instr::SimdFabdScalar { is64, rm, rn, rd } => {
            let id = if is64 { 0x1ad } else { 0x1ac };
            Some((
                id,
                vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
                vec![Arm64Loc::V(rd)],
            ))
        }
        Instr::SimdIntToFpScalar {
            unsigned,
            is64,
            rn,
            rd,
        } => {
            let id = 0x1b0 + b(unsigned) * 2 + b(is64);
            Some((id, vec![Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)]))
        }
        Instr::SimdFpToIntScalar {
            unsigned,
            is64,
            rn,
            rd,
        } => {
            let id = 0x1b4 + b(unsigned) * 2 + b(is64);
            Some((id, vec![Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)]))
        }
        Instr::SimdTbl {
            q,
            rm,
            len,
            is_tbx,
            rn,
            rd,
        } => {
            let id = 0x880 + b(q) * 8 + (len as usize) * 2 + b(is_tbx);
            let mut in_locs = Vec::with_capacity(6);
            if is_tbx {
                in_locs.push(Arm64Loc::V(rd));
            }
            for i in 0..=len {
                in_locs.push(Arm64Loc::V(rn.wrapping_add(i) & 31));
            }
            in_locs.push(Arm64Loc::V(rm));
            Some((id, in_locs, vec![Arm64Loc::V(rd)]))
        }
        Instr::SimdInsDup {
            q,
            op,
            imm5,
            imm4,
            rn,
            rd,
        } => {
            let kind = simd_ins_dup_kind(q, op, imm5, imm4)?;
            let id = 0x1000
                + b(q) * 1024
                + b(op) * 512
                + (imm5 as usize) * 16
                + (imm4 as usize);
            match kind {
                SimdInsDupKind::DupGpr => {
                    if rn < 31 {
                        Some((id, vec![Arm64Loc::X(rn)], vec![Arm64Loc::V(rd)]))
                    } else {
                        None
                    }
                }
                SimdInsDupKind::DupElem => {
                    Some((id, vec![Arm64Loc::V(rn)], vec![Arm64Loc::V(rd)]))
                }
                SimdInsDupKind::InsGpr => {
                    if rn < 31 {
                        Some((
                            id,
                            vec![Arm64Loc::V(rd), Arm64Loc::X(rn)],
                            vec![Arm64Loc::V(rd)],
                        ))
                    } else {
                        None
                    }
                }
                SimdInsDupKind::Umov | SimdInsDupKind::Smov => {
                    if rd < 31 {
                        Some((id, vec![Arm64Loc::V(rn)], vec![Arm64Loc::X(rd)]))
                    } else {
                        None
                    }
                }
                SimdInsDupKind::InsElem => Some((
                    id,
                    vec![Arm64Loc::V(rd), Arm64Loc::V(rn)],
                    vec![Arm64Loc::V(rd)],
                )),
            }
        }
        Instr::SimdImmShift {
            q,
            op,
            immh,
            immb,
            opcode,
            rn,
            rd,
        } => {
            if simd_imm_shift_valid(q, op, immh, opcode) {
                let id = 0x4000
                    + b(q) * 8192
                    + b(op) * 4096
                    + (immh as usize) * 256
                    + (immb as usize) * 32
                    + (opcode as usize);
                let reads_rd = matches!(opcode, 0b00010 | 0b00110)
                    || (op && matches!(opcode, 0b01000 | 0b01010))
                    || (q && !op && matches!(opcode, 0b10000 | 0b10001));
                let in_locs = if reads_rd {
                    vec![Arm64Loc::V(rd), Arm64Loc::V(rn)]
                } else {
                    vec![Arm64Loc::V(rn)]
                };
                Some((id, in_locs, vec![Arm64Loc::V(rd)]))
            } else if immh == 0 && (opcode & 1) == 0 {
                let cmode = (opcode >> 1) & 0xf;
                if simd_mod_imm_rmw_valid(cmode) {
                    let imm8 = ((immb & 7) << 5) | (rn & 0x1f);
                    let id = 0x8000
                        + b(q) * 8192
                        + b(op) * 4096
                        + (cmode as usize) * 256
                        + (imm8 as usize);
                    Some((id, vec![Arm64Loc::V(rd)], vec![Arm64Loc::V(rd)]))
                } else {
                    None
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn arm64_raw_classify(insn: &Instr) -> Option<(RawId, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    arm64_raw_classify_legacy(insn).or_else(|| arm64_raw_simd_classify(insn))
}

fn synth_island_op(
    lm: LeakModel,
    cc: &CallConvSpec,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let (r, in_locs, out_locs) = arm64_raw_classify(insn)?;
    if !in_locs.iter().all(|l| l.is_eligible_island_loc())
        || !out_locs.iter().all(|l| l.is_eligible_island_loc())
        || !preserved_disjoint_in_reg(&fs.saved, &out_locs)
        || !ret_addr_disjoint(cc, fs.ret_state, &out_locs)
    {
        return None;
    }
    let (_eff, timing, ret_tys) = arm64_raw_table(r)?;
    let arg_vars = fs.loc_map.lookup_locs_vars(&in_locs)?;
    if out_locs.len() != ret_tys.len() {
        return None;
    }
    if lm == LeakModel::Traced && timing == RawTiming::VarTime {
        return None;
    }
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.push_locs(&out_locs);
    Some((vec![Op::IsaRaw(r, arg_vars)], next))
}

// ============================================================================
// 4. Single-Instruction L1 Emitters (ALU, Flags, Mem, SimdMem, MemExt, Ctrl)
// ============================================================================

#[derive(Debug, Clone, Copy)]
enum AluRef {
    Orig(VarId),
    Pushed(usize),
}

impl AluRef {
    #[inline]
    fn to_var(self, depth: usize) -> VarId {
        match self {
            AluRef::Orig(v) => v + depth,
            AluRef::Pushed(idx) => depth - 1 - idx,
        }
    }
}

fn alu_emit(ops: &mut Vec<Op>, pop: CorePureOp, args: &[AluRef]) -> AluRef {
    let d = ops.len();
    let v_args = args.iter().map(|a| a.to_var(d)).collect();
    ops.push(Op::Pure(pop, v_args));
    AluRef::Pushed(d)
}

fn alu_read_reg(
    w: W,
    allow_sp: bool,
    r: Reg,
    loc_map: &LocMap,
    ops: &mut Vec<Op>,
) -> Option<AluRef> {
    if arm64_is_zr(r) {
        Some(alu_emit(ops, CorePureOp::Const(w, 0), &[]))
    } else {
        let loc = if allow_sp {
            arm64_reg_or_sp_loc(r)?
        } else {
            arm64_gpr_loc(r)?
        };
        let v = loc_map.get(loc)?;
        if w == W::W64 {
            Some(AluRef::Orig(v))
        } else {
            Some(alu_emit(ops, CorePureOp::Trunc(W::W64, w), &[AluRef::Orig(v)]))
        }
    }
}

fn shift_to_bin_op(sh: ShiftType) -> BinOp {
    match sh {
        ShiftType::Lsl => BinOp::Shl,
        ShiftType::Lsr => BinOp::Lshr,
        ShiftType::Asr => BinOp::Ashr,
        ShiftType::Ror => BinOp::Ror,
    }
}

fn alu_apply_shift(w: W, ops: &mut Vec<Op>, val: AluRef, sh: ShiftType, amt: usize) -> AluRef {
    if amt == 0 {
        val
    } else {
        let sh_v = alu_emit(ops, CorePureOp::Const(w, (amt as u64) & w.mask()), &[]);
        alu_emit(ops, CorePureOp::Bin(shift_to_bin_op(sh), w), &[val, sh_v])
    }
}

fn extend_src_w(ext: ExtendType, dst_w: W) -> (W, bool) {
    match ext {
        ExtendType::Uxtb => (W::W8, false),
        ExtendType::Uxth => (W::W16, false),
        ExtendType::Uxtw => (W::W32, false),
        ExtendType::Uxtx => (dst_w, false),
        ExtendType::Sxtb => (W::W8, true),
        ExtendType::Sxth => (W::W16, true),
        ExtendType::Sxtw => (W::W32, true),
        ExtendType::Sxtx => (dst_w, true),
    }
}

fn alu_extend_reg(
    dst_w: W,
    r: Reg,
    ext: ExtendType,
    loc_map: &LocMap,
    ops: &mut Vec<Op>,
) -> Option<AluRef> {
    let (src_w, signed) = extend_src_w(ext, dst_w);
    let raw = alu_read_reg(src_w, false, r, loc_map, ops)?;
    if src_w == dst_w {
        Some(raw)
    } else {
        let pop = if signed {
            CorePureOp::Sext(src_w, dst_w)
        } else {
            CorePureOp::Zext(src_w, dst_w)
        };
        Some(alu_emit(ops, pop, &[raw]))
    }
}

fn alu_finish_gpr(w: RegWidth, ops: &mut Vec<Op>, res: AluRef) {
    if w == RegWidth::W32 {
        alu_emit(ops, CorePureOp::Zext(W::W32, W::W64), &[res]);
    }
}

fn alu_logical_combine(
    w: RegWidth,
    op: LogicalOp,
    ops: &mut Vec<Op>,
    lhs: AluRef,
    rhs: AluRef,
) -> Option<()> {
    let iw = w.to_w();
    let (bop, invert) = match op {
        LogicalOp::And => (BinOp::And, false),
        LogicalOp::Orr => (BinOp::Or, false),
        LogicalOp::Eor => (BinOp::Xor, false),
        LogicalOp::Bic => (BinOp::And, true),
        LogicalOp::Orn => (BinOp::Or, true),
        LogicalOp::Eon => (BinOp::Xor, true),
        LogicalOp::Ands | LogicalOp::Bics => return None,
    };
    let rhs_eff = if invert {
        alu_emit(ops, CorePureOp::Un(UnOp::Not, iw), &[rhs])
    } else {
        rhs
    };
    let res = alu_emit(ops, CorePureOp::Bin(bop, iw), &[lhs, rhs_eff]);
    alu_finish_gpr(w, ops, res);
    Some(())
}

fn finish_alu_gpr_synth(
    cc: &CallConvSpec,
    rd: Reg,
    fs: &FrameState,
    exp_ops: Option<Vec<Op>>,
) -> Option<(Vec<Op>, FrameState)> {
    if arm64_is_zr(rd) {
        return Some((Vec::new(), fs.clone()));
    }
    let dst = arm64_gpr_loc(rd)?;
    let ops = exp_ops?;
    if can_clobber_loc(cc, &fs.saved, fs.ret_state, dst) {
        let mut next = fs.clone();
        next.loc_map = fs.loc_map.shift(ops.len()).set(dst, 0);
        Some((ops, next))
    } else {
        None
    }
}

fn simd_mod_imm_const(
    q: bool,
    op: bool,
    immh: u8,
    immb: u8,
    opc: u8,
    rn: u8,
) -> Option<u128> {
    if immh != 0 || (opc & 1) != 0 {
        return None;
    }
    let imm8 = ((immb & 7) << 5) | (rn & 0x1f);
    let cmode = (opc >> 1) & 0xf;
    let to_v128 = |d64: u64| -> u128 {
        if q {
            ((d64 as u128) << 64) | (d64 as u128)
        } else {
            d64 as u128
        }
    };
    if !op && cmode == 0b1110 {
        let d64 = u64::from_ne_bytes([imm8; 8]);
        Some(to_v128(d64))
    } else if op && cmode == 0b1110 {
        let mut d64 = 0u64;
        for i in 0..8u32 {
            if ((imm8 >> i) & 1) != 0 {
                d64 |= 0xffu64 << (i * 8);
            }
        }
        Some(to_v128(d64))
    } else if !op && (cmode & 0b1001) == 0b0000 {
        let sh = (((cmode >> 1) & 3) as u32) * 8;
        let w32 = (imm8 as u32) << sh;
        let d64 = ((w32 as u64) << 32) | (w32 as u64);
        Some(to_v128(d64))
    } else if !op && (cmode & 0b1101) == 0b1000 {
        let sh = (((cmode >> 1) & 1) as u32) * 8;
        let h16 = (imm8 as u16) << sh;
        let h = h16 as u64;
        let d64 = (h << 48) | (h << 32) | (h << 16) | h;
        Some(to_v128(d64))
    } else {
        None
    }
}

fn synth_alu_insn(
    lm: LeakModel,
    cc: &CallConvSpec,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    match *insn {
        Instr::Nop | Instr::Hint { .. } | Instr::Barrier { .. } => Some((Vec::new(), fs.clone())),
        Instr::SysReg {
            is_read: true,
            sysreg: 0x5e82,
            rt,
        } => finish_alu_gpr_synth(cc, rt, fs, Some(vec![Op::Pure(CorePureOp::TlsBase, vec![])])),
        Instr::AddSubImm {
            w,
            op,
            rd,
            rn,
            imm12,
            shift12,
        } => {
            let bop = match op {
                AddSubOp::Add => BinOp::Add,
                AddSubOp::Sub => BinOp::Sub,
                _ => return None,
            };
            let iw = w.to_w();
            let exp = (|| {
                let mut ops = Vec::new();
                let lhs = alu_read_reg(iw, true, rn, &fs.loc_map, &mut ops)?;
                let imm64 = if shift12 {
                    (imm12 as u64) << 12
                } else {
                    imm12 as u64
                };
                let rhs = alu_emit(&mut ops, CorePureOp::Const(iw, imm64 & iw.mask()), &[]);
                let res = alu_emit(&mut ops, CorePureOp::Bin(bop, iw), &[lhs, rhs]);
                alu_finish_gpr(w, &mut ops, res);
                Some(ops)
            })();
            finish_alu_gpr_synth(cc, rd, fs, exp)
        }
        Instr::AddSubShift {
            w,
            op,
            rd,
            rn,
            rm,
            shift,
            amount,
        } => {
            let bop = match op {
                AddSubOp::Add => BinOp::Add,
                AddSubOp::Sub => BinOp::Sub,
                _ => return None,
            };
            let iw = w.to_w();
            let exp = (|| {
                let mut ops = Vec::new();
                let lhs = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                let rhs_raw = alu_read_reg(iw, false, rm, &fs.loc_map, &mut ops)?;
                let rhs = alu_apply_shift(iw, &mut ops, rhs_raw, shift, amount);
                let res = alu_emit(&mut ops, CorePureOp::Bin(bop, iw), &[lhs, rhs]);
                alu_finish_gpr(w, &mut ops, res);
                Some(ops)
            })();
            finish_alu_gpr_synth(cc, rd, fs, exp)
        }
        Instr::AddSubExt {
            w,
            op,
            rd,
            rn,
            rm,
            ext,
            amount,
        } => {
            let bop = match op {
                AddSubOp::Add => BinOp::Add,
                AddSubOp::Sub => BinOp::Sub,
                _ => return None,
            };
            let iw = w.to_w();
            if amount >= iw.bits() {
                return None;
            }
            let exp = (|| {
                let mut ops = Vec::new();
                let lhs = alu_read_reg(iw, true, rn, &fs.loc_map, &mut ops)?;
                let ext_v = alu_extend_reg(iw, rm, ext, &fs.loc_map, &mut ops)?;
                let rhs = alu_apply_shift(iw, &mut ops, ext_v, ShiftType::Lsl, amount);
                let res = alu_emit(&mut ops, CorePureOp::Bin(bop, iw), &[lhs, rhs]);
                alu_finish_gpr(w, &mut ops, res);
                Some(ops)
            })();
            finish_alu_gpr_synth(cc, rd, fs, exp)
        }
        Instr::LogicalImm { w, op, rd, rn, mask } => {
            if matches!(op, LogicalOp::Ands | LogicalOp::Bics) {
                return None;
            }
            let iw = w.to_w();
            let exp = (|| {
                let mut ops = Vec::new();
                let lhs = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                let rhs = alu_emit(&mut ops, CorePureOp::Const(iw, mask & iw.mask()), &[]);
                alu_logical_combine(w, op, &mut ops, lhs, rhs)?;
                Some(ops)
            })();
            finish_alu_gpr_synth(cc, rd, fs, exp)
        }
        Instr::LogicalShift {
            w,
            op,
            rd,
            rn,
            rm,
            shift,
            amount,
        } => {
            if matches!(op, LogicalOp::Ands | LogicalOp::Bics) {
                return None;
            }
            let iw = w.to_w();
            let exp = (|| {
                let mut ops = Vec::new();
                let lhs = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                let rhs_raw = alu_read_reg(iw, false, rm, &fs.loc_map, &mut ops)?;
                let rhs = alu_apply_shift(iw, &mut ops, rhs_raw, shift, amount);
                alu_logical_combine(w, op, &mut ops, lhs, rhs)?;
                Some(ops)
            })();
            finish_alu_gpr_synth(cc, rd, fs, exp)
        }
        Instr::DataProc2 { w, op, rd, rn, rm } => {
            let iw = w.to_w();
            let bop = match op {
                DataProc2Op::Udiv => BinOp::Udiv,
                DataProc2Op::Sdiv => BinOp::Sdiv,
                DataProc2Op::Lslv => BinOp::Shl,
                DataProc2Op::Lsrv => BinOp::Lshr,
                DataProc2Op::Asrv => BinOp::Ashr,
                DataProc2Op::Rorv => BinOp::Ror,
            };
            let exp = (|| {
                let mut ops = Vec::new();
                let lhs = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                let rhs = alu_read_reg(iw, false, rm, &fs.loc_map, &mut ops)?;
                let res = alu_emit(&mut ops, CorePureOp::Bin(bop, iw), &[lhs, rhs]);
                alu_finish_gpr(w, &mut ops, res);
                Some(ops)
            })();
            finish_alu_gpr_synth(cc, rd, fs, exp)
        }
        Instr::DataProc3 {
            w,
            op,
            rd,
            rn,
            rm,
            ra,
        } => match op {
            DataProc3Op::Madd | DataProc3Op::Msub => {
                let iw = w.to_w();
                let bop = if op == DataProc3Op::Msub {
                    BinOp::Sub
                } else {
                    BinOp::Add
                };
                let exp = (|| {
                    let mut ops = Vec::new();
                    let n = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                    let m = alu_read_reg(iw, false, rm, &fs.loc_map, &mut ops)?;
                    let a = alu_read_reg(iw, false, ra, &fs.loc_map, &mut ops)?;
                    let prod = alu_emit(&mut ops, CorePureOp::Bin(BinOp::Mul, iw), &[n, m]);
                    let res = alu_emit(&mut ops, CorePureOp::Bin(bop, iw), &[a, prod]);
                    alu_finish_gpr(w, &mut ops, res);
                    Some(ops)
                })();
                finish_alu_gpr_synth(cc, rd, fs, exp)
            }
            DataProc3Op::Smaddl
            | DataProc3Op::Smsubl
            | DataProc3Op::Umaddl
            | DataProc3Op::Umsubl => {
                if w != RegWidth::W64 {
                    return None;
                }
                let signed = matches!(op, DataProc3Op::Smaddl | DataProc3Op::Smsubl);
                let bop = if matches!(op, DataProc3Op::Smsubl | DataProc3Op::Umsubl) {
                    BinOp::Sub
                } else {
                    BinOp::Add
                };
                let ext_op = if signed {
                    CorePureOp::Sext(W::W32, W::W64)
                } else {
                    CorePureOp::Zext(W::W32, W::W64)
                };
                let exp = (|| {
                    let mut ops = Vec::new();
                    let n32 = alu_read_reg(W::W32, false, rn, &fs.loc_map, &mut ops)?;
                    let m32 = alu_read_reg(W::W32, false, rm, &fs.loc_map, &mut ops)?;
                    let n64 = alu_emit(&mut ops, ext_op.clone(), &[n32]);
                    let m64 = alu_emit(&mut ops, ext_op, &[m32]);
                    let a64 = alu_read_reg(W::W64, false, ra, &fs.loc_map, &mut ops)?;
                    let prod = alu_emit(&mut ops, CorePureOp::Bin(BinOp::Mul, W::W64), &[n64, m64]);
                    let res = alu_emit(&mut ops, CorePureOp::Bin(bop, W::W64), &[a64, prod]);
                    alu_finish_gpr(RegWidth::W64, &mut ops, res);
                    Some(ops)
                })();
                finish_alu_gpr_synth(cc, rd, fs, exp)
            }
            DataProc3Op::Smulh | DataProc3Op::Umulh => synth_island_op(lm, cc, insn, fs),
        },
        Instr::MoveWide {
            w,
            op,
            rd,
            imm16,
            hw,
        } => {
            let iw = w.to_w();
            let shifted64 = (imm16 as u64).wrapping_shl(hw as u32);
            let exp = match op {
                MoveWideOp::Movz => {
                    let mut ops = Vec::new();
                    let res = alu_emit(&mut ops, CorePureOp::Const(iw, shifted64 & iw.mask()), &[]);
                    alu_finish_gpr(w, &mut ops, res);
                    Some(ops)
                }
                MoveWideOp::Movn => {
                    let mut ops = Vec::new();
                    let res =
                        alu_emit(&mut ops, CorePureOp::Const(iw, (!shifted64) & iw.mask()), &[]);
                    alu_finish_gpr(w, &mut ops, res);
                    Some(ops)
                }
                MoveWideOp::Movk => {
                    if hw + 16 > iw.bits() {
                        None
                    } else {
                        (|| {
                            let mut ops = Vec::new();
                            let base = alu_read_reg(iw, false, rd, &fs.loc_map, &mut ops)?;
                            let piece = alu_emit(
                                &mut ops,
                                CorePureOp::Const(iw, (imm16 as u64) & iw.mask()),
                                &[],
                            );
                            let res =
                                alu_emit(&mut ops, CorePureOp::InsertBits(iw, hw, 16), &[base, piece]);
                            alu_finish_gpr(w, &mut ops, res);
                            Some(ops)
                        })()
                    }
                }
            };
            finish_alu_gpr_synth(cc, rd, fs, exp)
        }
        Instr::Bitfield {
            w,
            op,
            rd,
            rn,
            immr,
            imms,
        } => {
            let iw = w.to_w();
            let n = iw.bits();
            let r = immr % n;
            let s = imms % n;
            let exp = match op {
                BitfieldOp::Ubfm => (|| {
                    let mut ops = Vec::new();
                    let src = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                    let res = if s + 1 == n {
                        let sh_v = alu_emit(&mut ops, CorePureOp::Const(iw, r as u64), &[]);
                        alu_emit(&mut ops, CorePureOp::Bin(BinOp::Lshr, iw), &[src, sh_v])
                    } else if r > s && s + 1 == r {
                        let sh_v = alu_emit(&mut ops, CorePureOp::Const(iw, (n - r) as u64), &[]);
                        alu_emit(&mut ops, CorePureOp::Bin(BinOp::Shl, iw), &[src, sh_v])
                    } else if s >= r {
                        let len = s - r + 1;
                        let mask = low_mask(len) & iw.mask();
                        let base = if r == 0 {
                            src
                        } else {
                            let sh_v = alu_emit(&mut ops, CorePureOp::Const(iw, r as u64), &[]);
                            alu_emit(&mut ops, CorePureOp::Bin(BinOp::Lshr, iw), &[src, sh_v])
                        };
                        let m_v = alu_emit(&mut ops, CorePureOp::Const(iw, mask), &[]);
                        alu_emit(&mut ops, CorePureOp::Bin(BinOp::And, iw), &[base, m_v])
                    } else {
                        let len = s + 1;
                        let pos = n - r;
                        let mask = low_mask(len) & iw.mask();
                        let m_v = alu_emit(&mut ops, CorePureOp::Const(iw, mask), &[]);
                        let masked =
                            alu_emit(&mut ops, CorePureOp::Bin(BinOp::And, iw), &[src, m_v]);
                        let p_v = alu_emit(&mut ops, CorePureOp::Const(iw, pos as u64), &[]);
                        alu_emit(&mut ops, CorePureOp::Bin(BinOp::Shl, iw), &[masked, p_v])
                    };
                    alu_finish_gpr(w, &mut ops, res);
                    Some(ops)
                })(),
                BitfieldOp::Sbfm => (|| {
                    let mut ops = Vec::new();
                    let src = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                    let res = if s + 1 == n {
                        let sh_v = alu_emit(&mut ops, CorePureOp::Const(iw, r as u64), &[]);
                        alu_emit(&mut ops, CorePureOp::Bin(BinOp::Ashr, iw), &[src, sh_v])
                    } else {
                        let shl_amt = n - 1 - s;
                        let ashr_amt = if s >= r {
                            n - (s - r + 1)
                        } else {
                            r - s - 1
                        };
                        let l_v = alu_emit(&mut ops, CorePureOp::Const(iw, shl_amt as u64), &[]);
                        let shifted =
                            alu_emit(&mut ops, CorePureOp::Bin(BinOp::Shl, iw), &[src, l_v]);
                        let r_v = alu_emit(&mut ops, CorePureOp::Const(iw, ashr_amt as u64), &[]);
                        alu_emit(&mut ops, CorePureOp::Bin(BinOp::Ashr, iw), &[shifted, r_v])
                    };
                    alu_finish_gpr(w, &mut ops, res);
                    Some(ops)
                })(),
                BitfieldOp::Bfm => (|| {
                    let mut ops = Vec::new();
                    let dst = alu_read_reg(iw, false, rd, &fs.loc_map, &mut ops)?;
                    let src = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                    let res = if s >= r {
                        let len = s - r + 1;
                        let shifted = if r == 0 {
                            src
                        } else {
                            let sh_v = alu_emit(&mut ops, CorePureOp::Const(iw, r as u64), &[]);
                            alu_emit(&mut ops, CorePureOp::Bin(BinOp::Lshr, iw), &[src, sh_v])
                        };
                        alu_emit(&mut ops, CorePureOp::InsertBits(iw, 0, len), &[dst, shifted])
                    } else {
                        let len = s + 1;
                        let pos = n - r;
                        alu_emit(&mut ops, CorePureOp::InsertBits(iw, pos, len), &[dst, src])
                    };
                    alu_finish_gpr(w, &mut ops, res);
                    Some(ops)
                })(),
            };
            finish_alu_gpr_synth(cc, rd, fs, exp)
        }
        Instr::Extr { w, rd, rn, rm, lsb } => {
            let iw = w.to_w();
            let n = iw.bits();
            let k = lsb % n;
            let exp = (|| {
                let mut ops = Vec::new();
                let res = if k == 0 {
                    let m = alu_read_reg(iw, false, rm, &fs.loc_map, &mut ops)?;
                    let c0 = alu_emit(&mut ops, CorePureOp::Const(iw, 0), &[]);
                    alu_emit(&mut ops, CorePureOp::Bin(BinOp::Ror, iw), &[m, c0])
                } else if rn == rm {
                    let nv = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                    let ck = alu_emit(&mut ops, CorePureOp::Const(iw, k as u64), &[]);
                    alu_emit(&mut ops, CorePureOp::Bin(BinOp::Ror, iw), &[nv, ck])
                } else {
                    let nv = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                    let mv = alu_read_reg(iw, false, rm, &fs.loc_map, &mut ops)?;
                    let ck = alu_emit(&mut ops, CorePureOp::Const(iw, k as u64), &[]);
                    let lo = alu_emit(&mut ops, CorePureOp::Bin(BinOp::Lshr, iw), &[mv, ck]);
                    let cnk = alu_emit(&mut ops, CorePureOp::Const(iw, (n - k) as u64), &[]);
                    let hi = alu_emit(&mut ops, CorePureOp::Bin(BinOp::Shl, iw), &[nv, cnk]);
                    alu_emit(&mut ops, CorePureOp::Bin(BinOp::Or, iw), &[lo, hi])
                };
                alu_finish_gpr(w, &mut ops, res);
                Some(ops)
            })();
            finish_alu_gpr_synth(cc, rd, fs, exp)
        }
        Instr::DataProc1 { w, op, rd, rn } => {
            let iw = w.to_w();
            let exp = (|| {
                let mut ops = Vec::new();
                let v = alu_read_reg(iw, false, rn, &fs.loc_map, &mut ops)?;
                match op {
                    DataProc1Op::Rbit => {
                        let res = alu_emit(&mut ops, CorePureOp::Un(UnOp::Rbit, iw), &[v]);
                        alu_finish_gpr(w, &mut ops, res);
                        Some(ops)
                    }
                    DataProc1Op::Clz => {
                        let res = alu_emit(&mut ops, CorePureOp::Un(UnOp::Clz, iw), &[v]);
                        alu_finish_gpr(w, &mut ops, res);
                        Some(ops)
                    }
                    DataProc1Op::Rev => {
                        let res = alu_emit(&mut ops, CorePureOp::Un(UnOp::Bswap, iw), &[v]);
                        alu_finish_gpr(w, &mut ops, res);
                        Some(ops)
                    }
                    DataProc1Op::Rev32 => match w {
                        RegWidth::W32 => {
                            let res =
                                alu_emit(&mut ops, CorePureOp::Un(UnOp::Bswap, W::W32), &[v]);
                            alu_finish_gpr(RegWidth::W32, &mut ops, res);
                            Some(ops)
                        }
                        RegWidth::W64 => {
                            let lo32 =
                                alu_emit(&mut ops, CorePureOp::Trunc(W::W64, W::W32), &[v]);
                            let lo_sw =
                                alu_emit(&mut ops, CorePureOp::Un(UnOp::Bswap, W::W32), &[lo32]);
                            let c32 = alu_emit(&mut ops, CorePureOp::Const(W::W64, 32), &[]);
                            let hi64 =
                                alu_emit(&mut ops, CorePureOp::Bin(BinOp::Lshr, W::W64), &[v, c32]);
                            let hi32 =
                                alu_emit(&mut ops, CorePureOp::Trunc(W::W64, W::W32), &[hi64]);
                            let hi_sw =
                                alu_emit(&mut ops, CorePureOp::Un(UnOp::Bswap, W::W32), &[hi32]);
                            let lo_ext =
                                alu_emit(&mut ops, CorePureOp::Zext(W::W32, W::W64), &[lo_sw]);
                            let hi_ext =
                                alu_emit(&mut ops, CorePureOp::Zext(W::W32, W::W64), &[hi_sw]);
                            let _ = alu_emit(
                                &mut ops,
                                CorePureOp::InsertBits(W::W64, 32, 32),
                                &[lo_ext, hi_ext],
                            );
                            Some(ops)
                        }
                    },
                    DataProc1Op::Rev16 => {
                        let mask = alu_emit(
                            &mut ops,
                            CorePureOp::Const(iw, 0x00ff_00ff_00ff_00ffu64 & iw.mask()),
                            &[],
                        );
                        let eight = alu_emit(&mut ops, CorePureOp::Const(iw, 8), &[]);
                        let lo_b = alu_emit(&mut ops, CorePureOp::Bin(BinOp::And, iw), &[v, mask]);
                        let lo_shl =
                            alu_emit(&mut ops, CorePureOp::Bin(BinOp::Shl, iw), &[lo_b, eight]);
                        let hi_shr =
                            alu_emit(&mut ops, CorePureOp::Bin(BinOp::Lshr, iw), &[v, eight]);
                        let hi_b =
                            alu_emit(&mut ops, CorePureOp::Bin(BinOp::And, iw), &[hi_shr, mask]);
                        let res =
                            alu_emit(&mut ops, CorePureOp::Bin(BinOp::Or, iw), &[lo_shl, hi_b]);
                        alu_finish_gpr(w, &mut ops, res);
                        Some(ops)
                    }
                    DataProc1Op::Cls => None,
                }
            })();
            finish_alu_gpr_synth(cc, rd, fs, exp)
        }
        Instr::SimdImmShift {
            q,
            op,
            immh,
            immb,
            opcode,
            rn,
            rd,
        } => {
            if let Some(c) = simd_mod_imm_const(q, op, immh, immb, opcode, rn) {
                let dst = Arm64Loc::V(rd);
                if can_clobber_loc(cc, &fs.saved, fs.ret_state, dst) {
                    let mut next = fs.clone();
                    next.loc_map = fs.loc_map.shift(1).set(dst, 0);
                    Some((vec![Op::Pure(CorePureOp::Const128(c), vec![])], next))
                } else {
                    None
                }
            } else {
                synth_island_op(lm, cc, insn, fs)
            }
        }
        _ => synth_island_op(lm, cc, insn, fs),
    }
}

// ============================================================================
// 5. Condition Code & Flag-Setting Lowering (`Arm64RulesFlags.lean`, `Ctrl.lean`)
// ============================================================================

/// Synthesize condition-evaluation ops and resulting boolean `VarId` matching `arm64CondOps`.
pub(crate) fn arm64_cond_ops(cond: CondCode, lm: &LocMap) -> Option<(Vec<Op>, VarId)> {
    match cond {
        CondCode::Eq => Some((vec![], lm.get(Arm64Loc::FlagZ)?)),
        CondCode::Ne => {
            let z = lm.get(Arm64Loc::FlagZ)?;
            Some((vec![Op::Pure(CorePureOp::BoolNot, vec![z])], 0))
        }
        CondCode::Cs => Some((vec![], lm.get(Arm64Loc::FlagC)?)),
        CondCode::Cc => {
            let c = lm.get(Arm64Loc::FlagC)?;
            Some((vec![Op::Pure(CorePureOp::BoolNot, vec![c])], 0))
        }
        CondCode::Mi => Some((vec![], lm.get(Arm64Loc::FlagN)?)),
        CondCode::Pl => {
            let n = lm.get(Arm64Loc::FlagN)?;
            Some((vec![Op::Pure(CorePureOp::BoolNot, vec![n])], 0))
        }
        CondCode::Vs => Some((vec![], lm.get(Arm64Loc::FlagV)?)),
        CondCode::Vc => {
            let v = lm.get(Arm64Loc::FlagV)?;
            Some((vec![Op::Pure(CorePureOp::BoolNot, vec![v])], 0))
        }
        CondCode::Hi => {
            let c = lm.get(Arm64Loc::FlagC)?;
            let z = lm.get(Arm64Loc::FlagZ)?;
            Some((
                vec![
                    Op::Pure(CorePureOp::BoolNot, vec![z]),
                    Op::Pure(CorePureOp::BoolAnd, vec![c + 1, 0]),
                ],
                0,
            ))
        }
        CondCode::Ls => {
            let c = lm.get(Arm64Loc::FlagC)?;
            let z = lm.get(Arm64Loc::FlagZ)?;
            Some((
                vec![
                    Op::Pure(CorePureOp::BoolNot, vec![z]),
                    Op::Pure(CorePureOp::BoolAnd, vec![c + 1, 0]),
                    Op::Pure(CorePureOp::BoolNot, vec![0]),
                ],
                0,
            ))
        }
        CondCode::Ge => {
            let n = lm.get(Arm64Loc::FlagN)?;
            let v = lm.get(Arm64Loc::FlagV)?;
            Some((
                vec![
                    Op::Pure(CorePureOp::BoolXor, vec![n, v]),
                    Op::Pure(CorePureOp::BoolNot, vec![0]),
                ],
                0,
            ))
        }
        CondCode::Lt => {
            let n = lm.get(Arm64Loc::FlagN)?;
            let v = lm.get(Arm64Loc::FlagV)?;
            Some((vec![Op::Pure(CorePureOp::BoolXor, vec![n, v])], 0))
        }
        CondCode::Gt => {
            let z = lm.get(Arm64Loc::FlagZ)?;
            let n = lm.get(Arm64Loc::FlagN)?;
            let v = lm.get(Arm64Loc::FlagV)?;
            Some((
                vec![
                    Op::Pure(CorePureOp::BoolNot, vec![z]),
                    Op::Pure(CorePureOp::BoolXor, vec![n + 1, v + 1]),
                    Op::Pure(CorePureOp::BoolNot, vec![0]),
                    Op::Pure(CorePureOp::BoolAnd, vec![2, 0]),
                ],
                0,
            ))
        }
        CondCode::Le => {
            let z = lm.get(Arm64Loc::FlagZ)?;
            let n = lm.get(Arm64Loc::FlagN)?;
            let v = lm.get(Arm64Loc::FlagV)?;
            Some((
                vec![
                    Op::Pure(CorePureOp::BoolNot, vec![z]),
                    Op::Pure(CorePureOp::BoolXor, vec![n + 1, v + 1]),
                    Op::Pure(CorePureOp::BoolNot, vec![0]),
                    Op::Pure(CorePureOp::BoolAnd, vec![2, 0]),
                    Op::Pure(CorePureOp::BoolNot, vec![0]),
                ],
                0,
            ))
        }
        CondCode::Al | CondCode::Nv => Some((vec![Op::Pure(CorePureOp::ConstBool(true), vec![])], 0)),
    }
}

/// Synthesize `CBZ`/`CBNZ` condition ops matching `arm64CbzOps`.
pub(crate) fn arm64_cbz_ops(
    w: RegWidth,
    is_nz: bool,
    rt: Reg,
    lm: &LocMap,
) -> Option<(Vec<Op>, VarId)> {
    let pred = if is_nz { CmpPred::Ne } else { CmpPred::Eq };
    match rt {
        Reg::Xzr | Reg::Gpr(31) => Some((vec![Op::Pure(CorePureOp::ConstBool(!is_nz), vec![])], 0)),
        Reg::Sp => None,
        Reg::Gpr(n) => {
            let rt_var = lm.get(Arm64Loc::X(n))?;
            match w {
                RegWidth::W64 => Some((
                    vec![
                        Op::Pure(CorePureOp::Const(W::W64, 0), vec![]),
                        Op::Pure(CorePureOp::Cmp(pred, W::W64), vec![rt_var + 1, 0]),
                    ],
                    0,
                )),
                RegWidth::W32 => Some((
                    vec![
                        Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![rt_var]),
                        Op::Pure(CorePureOp::Const(W::W32, 0), vec![]),
                        Op::Pure(CorePureOp::Cmp(pred, W::W32), vec![1, 0]),
                    ],
                    0,
                )),
            }
        }
    }
}

/// Synthesize `TBZ`/`TBNZ` condition ops matching `arm64TbzOps`.
pub(crate) fn arm64_tbz_ops(
    is_nz: bool,
    rt: Reg,
    bit_pos: usize,
    lm: &LocMap,
) -> Option<(Vec<Op>, VarId)> {
    if bit_pos >= 64 {
        return None;
    }
    let pred = if is_nz { CmpPred::Ne } else { CmpPred::Eq };
    match rt {
        Reg::Xzr | Reg::Gpr(31) => Some((vec![Op::Pure(CorePureOp::ConstBool(!is_nz), vec![])], 0)),
        Reg::Sp => None,
        Reg::Gpr(n) => {
            let rt_var = lm.get(Arm64Loc::X(n))?;
            let mask = 1u64 << bit_pos;
            Some((
                vec![
                    Op::Pure(CorePureOp::Const(W::W64, mask), vec![]),
                    Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![rt_var + 1, 0]),
                    Op::Pure(CorePureOp::Const(W::W64, 0), vec![]),
                    Op::Pure(CorePureOp::Cmp(pred, W::W64), vec![1, 0]),
                ],
                0,
            ))
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum FlagHandle {
    Base(VarId),
    Step(usize),
}

impl FlagHandle {
    #[inline]
    fn to_var(self, depth: usize) -> VarId {
        match self {
            FlagHandle::Base(v) => v + depth,
            FlagHandle::Step(k) => depth - 1 - k,
        }
    }
}

#[derive(Default)]
struct FlagEmit {
    ops: Vec<Op>,
}

impl FlagEmit {
    #[inline]
    fn depth(&self) -> usize {
        self.ops.len()
    }

    fn push(&mut self, pop: CorePureOp, args: &[FlagHandle]) -> FlagHandle {
        let d = self.ops.len();
        let v_args = args.iter().map(|h| h.to_var(d)).collect();
        self.ops.push(Op::Pure(pop, v_args));
        FlagHandle::Step(d)
    }

    fn emit_read_reg(&mut self, m: &LocMap, r: Reg, w: W) -> Option<FlagHandle> {
        match arm64_reg_or_sp_loc(r) {
            None => Some(self.push(CorePureOp::Const(w, 0), &[])),
            Some(loc) => {
                let v = m.get(loc)?;
                if w == W::W64 {
                    Some(FlagHandle::Base(v))
                } else {
                    Some(self.push(CorePureOp::Trunc(W::W64, w), &[FlagHandle::Base(v)]))
                }
            }
        }
    }

    fn emit_shift(&mut self, w: W, val: FlagHandle, sh: ShiftType, amt: usize) -> FlagHandle {
        if amt == 0 {
            val
        } else {
            let p1 = self.push(CorePureOp::Const(w, (amt as u64) & w.mask()), &[]);
            self.push(CorePureOp::Bin(shift_to_bin_op(sh), w), &[val, p1])
        }
    }

    fn emit_extend(
        &mut self,
        m: &LocMap,
        rm: Reg,
        ext: ExtendType,
        dst_w: W,
    ) -> Option<FlagHandle> {
        let (src_w, signed) = extend_src_w(ext, dst_w);
        let raw = self.emit_read_reg(m, rm, src_w)?;
        if src_w == dst_w {
            Some(raw)
        } else {
            let pop = if signed {
                CorePureOp::Sext(src_w, dst_w)
            } else {
                CorePureOp::Zext(src_w, dst_w)
            };
            Some(self.push(pop, &[raw]))
        }
    }

    fn emit_write_gpr(
        &mut self,
        rd: Reg,
        w: W,
        val: FlagHandle,
    ) -> Option<Vec<(Arm64Loc, FlagHandle)>> {
        if let Some(dst) = arm64_gpr_loc(rd) {
            if w == W::W64 {
                Some(vec![(dst, val)])
            } else {
                let p1 = self.push(CorePureOp::Zext(w, W::W64), &[val]);
                Some(vec![(dst, p1)])
            }
        } else if arm64_is_zr(rd) {
            Some(Vec::new())
        } else {
            None
        }
    }

    fn emit_nz_flags(&mut self, w: W, res: FlagHandle) -> (FlagHandle, FlagHandle) {
        let z0 = self.push(CorePureOp::Const(w, 0), &[]);
        let n = self.push(CorePureOp::Cmp(CmpPred::Slt, w), &[res, z0]);
        let z = self.push(CorePureOp::Cmp(CmpPred::Eq, w), &[res, z0]);
        (n, z)
    }

    fn emit_add_sub_flags(
        &mut self,
        w: W,
        is_sub: bool,
        rd: Reg,
        lhs: FlagHandle,
        rhs: FlagHandle,
    ) -> Option<Vec<(Arm64Loc, FlagHandle)>> {
        let bop = if is_sub { BinOp::Sub } else { BinOp::Add };
        let res = self.push(CorePureOp::Bin(bop, w), &[lhs, rhs]);
        let mut updates = self.emit_write_gpr(rd, w, res)?;
        let (n, z) = self.emit_nz_flags(w, res);
        let (c, v) = if is_sub {
            (
                self.push(CorePureOp::Cmp(CmpPred::Uge, w), &[lhs, rhs]),
                self.push(CorePureOp::Ovf(OvfPred::SubS, w), &[lhs, rhs]),
            )
        } else {
            (
                self.push(CorePureOp::Ovf(OvfPred::AddU, w), &[lhs, rhs]),
                self.push(CorePureOp::Ovf(OvfPred::AddS, w), &[lhs, rhs]),
            )
        };
        updates.extend([
            (Arm64Loc::FlagN, n),
            (Arm64Loc::FlagZ, z),
            (Arm64Loc::FlagC, c),
            (Arm64Loc::FlagV, v),
        ]);
        Some(updates)
    }

    fn emit_logical_flags(
        &mut self,
        w: W,
        invert_rhs: bool,
        rd: Reg,
        lhs: FlagHandle,
        rhs: FlagHandle,
    ) -> Option<Vec<(Arm64Loc, FlagHandle)>> {
        let rhs_eff = if invert_rhs {
            self.push(CorePureOp::Un(UnOp::Not, w), &[rhs])
        } else {
            rhs
        };
        let res = self.push(CorePureOp::Bin(BinOp::And, w), &[lhs, rhs_eff]);
        let mut updates = self.emit_write_gpr(rd, w, res)?;
        let (n, z) = self.emit_nz_flags(w, res);
        let f = self.push(CorePureOp::ConstBool(false), &[]);
        updates.extend([
            (Arm64Loc::FlagN, n),
            (Arm64Loc::FlagZ, z),
            (Arm64Loc::FlagC, f),
            (Arm64Loc::FlagV, f),
        ]);
        Some(updates)
    }

    fn emit_cond_compare_flags(
        &mut self,
        w: W,
        is_sub: bool,
        cond_h: FlagHandle,
        lhs: FlagHandle,
        rhs: FlagHandle,
        nzcv: u8,
    ) -> Vec<(Arm64Loc, FlagHandle)> {
        let bop = if is_sub { BinOp::Sub } else { BinOp::Add };
        let res = self.push(CorePureOp::Bin(bop, w), &[lhs, rhs]);
        let (n, z) = self.emit_nz_flags(w, res);
        let c = self.push(
            if is_sub {
                CorePureOp::Cmp(CmpPred::Uge, w)
            } else {
                CorePureOp::Ovf(OvfPred::AddU, w)
            },
            &[lhs, rhs],
        );
        let v = self.push(
            if is_sub {
                CorePureOp::Ovf(OvfPred::SubS, w)
            } else {
                CorePureOp::Ovf(OvfPred::AddS, w)
            },
            &[lhs, rhs],
        );
        let f_n = self.push(CorePureOp::ConstBool(((nzcv >> 3) & 1) != 0), &[]);
        let f_z = self.push(CorePureOp::ConstBool(((nzcv >> 2) & 1) != 0), &[]);
        let f_c = self.push(CorePureOp::ConstBool(((nzcv >> 1) & 1) != 0), &[]);
        let f_v = self.push(CorePureOp::ConstBool((nzcv & 1) != 0), &[]);
        let s_n = self.push(CorePureOp::Select(Ty::Bool), &[cond_h, n, f_n]);
        let s_z = self.push(CorePureOp::Select(Ty::Bool), &[cond_h, z, f_z]);
        let s_c = self.push(CorePureOp::Select(Ty::Bool), &[cond_h, c, f_c]);
        let s_v = self.push(CorePureOp::Select(Ty::Bool), &[cond_h, v, f_v]);
        vec![
            (Arm64Loc::FlagN, s_n),
            (Arm64Loc::FlagZ, s_z),
            (Arm64Loc::FlagC, s_c),
            (Arm64Loc::FlagV, s_v),
        ]
    }
}

fn finish_flag_synth(
    cc: &CallConvSpec,
    fs: &FrameState,
    mut prefix_ops: Vec<Op>,
    m_base: &LocMap,
    e: FlagEmit,
    updates: &[(Arm64Loc, FlagHandle)],
) -> Option<(Vec<Op>, FrameState)> {
    let written_locs: Vec<Arm64Loc> = updates.iter().map(|&(l, _)| l).collect();
    if !preserved_disjoint_in_reg(&fs.saved, &written_locs)
        || !ret_addr_disjoint(cc, fs.ret_state, &written_locs)
    {
        return None;
    }
    let depth = e.depth();
    let mut lm = m_base.shift(depth);
    for &(loc, h) in updates {
        lm = lm.set(loc, h.to_var(depth));
    }
    prefix_ops.extend(e.ops);
    let mut next = fs.clone();
    next.loc_map = lm;
    Some((prefix_ops, next))
}

fn synth_flags_insn(
    cc: &CallConvSpec,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    match *insn {
        Instr::AddSubImm {
            w,
            op,
            rd,
            rn,
            imm12,
            shift12,
        } if op.sets_flags() => {
            let iw = w.to_w();
            let mut e = FlagEmit::default();
            let lhs = e.emit_read_reg(&fs.loc_map, rn, iw)?;
            let imm64 = if shift12 {
                (imm12 as u64) << 12
            } else {
                imm12 as u64
            };
            let rhs = e.push(CorePureOp::Const(iw, imm64 & iw.mask()), &[]);
            let updates = e.emit_add_sub_flags(iw, op == AddSubOp::Subs, rd, lhs, rhs)?;
            finish_flag_synth(cc, fs, Vec::new(), &fs.loc_map, e, &updates)
        }
        Instr::AddSubShift {
            w,
            op,
            rd,
            rn,
            rm,
            shift,
            amount,
        } if op.sets_flags() => {
            let iw = w.to_w();
            let mut e = FlagEmit::default();
            let lhs = e.emit_read_reg(&fs.loc_map, rn, iw)?;
            let rhs_raw = e.emit_read_reg(&fs.loc_map, rm, iw)?;
            let rhs = e.emit_shift(iw, rhs_raw, shift, amount);
            let updates = e.emit_add_sub_flags(iw, op == AddSubOp::Subs, rd, lhs, rhs)?;
            finish_flag_synth(cc, fs, Vec::new(), &fs.loc_map, e, &updates)
        }
        Instr::AddSubExt {
            w,
            op,
            rd,
            rn,
            rm,
            ext,
            amount,
        } if op.sets_flags() => {
            let iw = w.to_w();
            if amount >= iw.bits() {
                return None;
            }
            let mut e = FlagEmit::default();
            let lhs = e.emit_read_reg(&fs.loc_map, rn, iw)?;
            let rhs_ext = e.emit_extend(&fs.loc_map, rm, ext, iw)?;
            let rhs = e.emit_shift(iw, rhs_ext, ShiftType::Lsl, amount);
            let updates = e.emit_add_sub_flags(iw, op == AddSubOp::Subs, rd, lhs, rhs)?;
            finish_flag_synth(cc, fs, Vec::new(), &fs.loc_map, e, &updates)
        }
        Instr::LogicalImm { w, op, rd, rn, mask }
            if matches!(op, LogicalOp::Ands | LogicalOp::Bics) =>
        {
            let iw = w.to_w();
            let mut e = FlagEmit::default();
            let lhs = e.emit_read_reg(&fs.loc_map, rn, iw)?;
            let rhs = e.push(CorePureOp::Const(iw, mask & iw.mask()), &[]);
            let updates = e.emit_logical_flags(iw, op == LogicalOp::Bics, rd, lhs, rhs)?;
            finish_flag_synth(cc, fs, Vec::new(), &fs.loc_map, e, &updates)
        }
        Instr::LogicalShift {
            w,
            op,
            rd,
            rn,
            rm,
            shift,
            amount,
        } if matches!(op, LogicalOp::Ands | LogicalOp::Bics) => {
            let iw = w.to_w();
            let mut e = FlagEmit::default();
            let lhs = e.emit_read_reg(&fs.loc_map, rn, iw)?;
            let rhs_raw = e.emit_read_reg(&fs.loc_map, rm, iw)?;
            let rhs = e.emit_shift(iw, rhs_raw, shift, amount);
            let updates = e.emit_logical_flags(iw, op == LogicalOp::Bics, rd, lhs, rhs)?;
            finish_flag_synth(cc, fs, Vec::new(), &fs.loc_map, e, &updates)
        }
        Instr::AddSubCarry { w, op, rd, rn, rm } => {
            let iw = w.to_w();
            let mut e = FlagEmit::default();
            let lhs = e.emit_read_reg(&fs.loc_map, rn, iw)?;
            let rhs = e.emit_read_reg(&fs.loc_map, rm, iw)?;
            let c_var = fs.loc_map.get(Arm64Loc::FlagC)?;
            let c_in = FlagHandle::Base(c_var);
            let updates = match op {
                AddSubOp::Add | AddSubOp::Adds => {
                    let res = e.push(CorePureOp::Adc(iw), &[lhs, rhs, c_in]);
                    let mut upd = e.emit_write_gpr(rd, iw, res)?;
                    if op.sets_flags() {
                        let c = e.push(CorePureOp::AdcCarry(iw), &[lhs, rhs, c_in]);
                        let v = e.push(CorePureOp::AdcOvf(iw), &[lhs, rhs, c_in]);
                        let (n, z) = e.emit_nz_flags(iw, res);
                        upd.extend([
                            (Arm64Loc::FlagN, n),
                            (Arm64Loc::FlagZ, z),
                            (Arm64Loc::FlagC, c),
                            (Arm64Loc::FlagV, v),
                        ]);
                    }
                    upd
                }
                AddSubOp::Sub | AddSubOp::Subs => {
                    let b_in = e.push(CorePureOp::BoolNot, &[c_in]);
                    let res = e.push(CorePureOp::Sbb(iw), &[lhs, rhs, b_in]);
                    let mut upd = e.emit_write_gpr(rd, iw, res)?;
                    if op.sets_flags() {
                        let bo = e.push(CorePureOp::SbbBorrow(iw), &[lhs, rhs, b_in]);
                        let co = e.push(CorePureOp::BoolNot, &[bo]);
                        let vo = e.push(CorePureOp::SbbOvf(iw), &[lhs, rhs, b_in]);
                        let (n, z) = e.emit_nz_flags(iw, res);
                        upd.extend([
                            (Arm64Loc::FlagN, n),
                            (Arm64Loc::FlagZ, z),
                            (Arm64Loc::FlagC, co),
                            (Arm64Loc::FlagV, vo),
                        ]);
                    }
                    upd
                }
            };
            finish_flag_synth(cc, fs, Vec::new(), &fs.loc_map, e, &updates)
        }
        Instr::CondCompareReg {
            w,
            is_sub,
            rn,
            rm,
            nzcv,
            cond,
        } => {
            let iw = w.to_w();
            let (c_ops, cond_var) = arm64_cond_ops(cond, &fs.loc_map)?;
            let m1 = fs.loc_map.shift(c_ops.len());
            let mut e = FlagEmit::default();
            let lhs = e.emit_read_reg(&m1, rn, iw)?;
            let rhs = e.emit_read_reg(&m1, rm, iw)?;
            let updates =
                e.emit_cond_compare_flags(iw, is_sub, FlagHandle::Base(cond_var), lhs, rhs, nzcv);
            finish_flag_synth(cc, fs, c_ops, &m1, e, &updates)
        }
        Instr::CondCompareImm {
            w,
            is_sub,
            rn,
            imm5,
            nzcv,
            cond,
        } => {
            let iw = w.to_w();
            let (c_ops, cond_var) = arm64_cond_ops(cond, &fs.loc_map)?;
            let m1 = fs.loc_map.shift(c_ops.len());
            let mut e = FlagEmit::default();
            let lhs = e.emit_read_reg(&m1, rn, iw)?;
            let rhs = e.push(CorePureOp::Const(iw, imm5 as u64), &[]);
            let updates =
                e.emit_cond_compare_flags(iw, is_sub, FlagHandle::Base(cond_var), lhs, rhs, nzcv);
            finish_flag_synth(cc, fs, c_ops, &m1, e, &updates)
        }
        Instr::CondSelect {
            w,
            op,
            rd,
            rn,
            rm,
            cond,
        } => {
            let iw = w.to_w();
            let (c_ops, cond_var) = arm64_cond_ops(cond, &fs.loc_map)?;
            let m1 = fs.loc_map.shift(c_ops.len());
            let mut e = FlagEmit::default();
            let t_val = e.emit_read_reg(&m1, rn, iw)?;
            let m_val = e.emit_read_reg(&m1, rm, iw)?;
            let f_val = match op {
                CondSelectOp::Csel => m_val,
                CondSelectOp::Csinc => {
                    let one = e.push(CorePureOp::Const(iw, 1), &[]);
                    e.push(CorePureOp::Bin(BinOp::Add, iw), &[m_val, one])
                }
                CondSelectOp::Csinv => e.push(CorePureOp::Un(UnOp::Not, iw), &[m_val]),
                CondSelectOp::Csneg => e.push(CorePureOp::Un(UnOp::Neg, iw), &[m_val]),
            };
            let sel = e.push(
                CorePureOp::Select(Ty::Int(iw)),
                &[FlagHandle::Base(cond_var), t_val, f_val],
            );
            let updates = e.emit_write_gpr(rd, iw, sel)?;
            finish_flag_synth(cc, fs, c_ops, &m1, e, &updates)
        }
        Instr::FpCondSelect {
            ftype,
            rm,
            cond,
            rn,
            rd,
        } => {
            let (to_scalar_id, from_scalar_id) = fcsel_bitcast_ids(ftype)?;
            let (mut c_ops, cond_var) = arm64_cond_ops(CondCode::of_bits(cond as u32), &fs.loc_map)?;
            let m1 = fs.loc_map.shift(c_ops.len());
            let rn_var = m1.get(Arm64Loc::V(rn))?;
            let rm_var = m1.get(Arm64Loc::V(rm))?;
            let dst = Arm64Loc::V(rd);
            if !can_clobber_loc(cc, &fs.saved, fs.ret_state, dst) {
                return None;
            }
            c_ops.push(Op::Pure(
                CorePureOp::Select(Ty::V128),
                vec![cond_var, rn_var, rm_var],
            ));
            if ftype == 0b01 {
                c_ops.push(Op::Pure(CorePureOp::Const128(0), vec![]));
                c_ops.push(Op::Pure(CorePureOp::InsertLane128(64, 64), vec![1, 0]));
            } else {
                c_ops.push(Op::IsaRaw(to_scalar_id, vec![0]));
                c_ops.push(Op::IsaRaw(from_scalar_id, vec![0]));
            }
            let mut next = fs.clone();
            next.loc_map = m1.shift(3).set(dst, 0);
            Some((c_ops, next))
        }
        _ => None,
    }
}

// ============================================================================
// 6. Memory, SIMD Memory, MemExt, & Prologue/Epilogue Spill Lowering
// ============================================================================

pub(crate) fn lookup_reg_ops(lm: &LocMap, r: Reg) -> Option<(Vec<Op>, usize, VarId)> {
    if arm64_is_zr(r) {
        Some((vec![Op::Pure(CorePureOp::Const(W::W64, 0), vec![])], 1, 0))
    } else {
        let loc = arm64_reg_or_sp_loc(r)?;
        let v = lm.get(loc)?;
        Some((Vec::new(), 0, v))
    }
}

fn sp_align_assert_ops(sp_var: VarId) -> Vec<Op> {
    vec![
        Op::Pure(CorePureOp::Const(W::W64, 15), vec![]),
        Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![sp_var + 1, 0]),
        Op::Pure(CorePureOp::Const(W::W64, 0), vec![]),
        Op::Pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![1, 0]),
        Op::Assert(0),
    ]
}

pub(crate) fn base_sp_ops(base: Reg, b_var: VarId) -> (Vec<Op>, usize, VarId) {
    if base == Reg::Sp {
        (sp_align_assert_ops(b_var), 4, b_var + 4)
    } else {
        (Vec::new(), 0, b_var)
    }
}

pub(crate) fn nat_align_assert_ops(ea_var: VarId, sz: MemWidth) -> (Vec<Op>, usize) {
    let mask = match sz {
        MemWidth::B8 => return (Vec::new(), 0),
        MemWidth::H16 => 1u64,
        MemWidth::W32 => 3u64,
        MemWidth::X64 => 7u64,
    };
    (
        vec![
            Op::Pure(CorePureOp::Const(W::W64, mask), vec![]),
            Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![ea_var + 1, 0]),
            Op::Pure(CorePureOp::Const(W::W64, 0), vec![]),
            Op::Pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![1, 0]),
            Op::Assert(0),
        ],
        4,
    )
}

fn extend_idx_ops(idx_var: VarId, ext: ExtendType, amount: usize) -> (Vec<Op>, usize, VarId) {
    let (mut ops, mut k1, mut v1) = match ext {
        ExtendType::Uxtb => (
            vec![
                Op::Pure(CorePureOp::Trunc(W::W64, W::W8), vec![idx_var]),
                Op::Pure(CorePureOp::Zext(W::W8, W::W64), vec![0]),
            ],
            2,
            0,
        ),
        ExtendType::Uxth => (
            vec![
                Op::Pure(CorePureOp::Trunc(W::W64, W::W16), vec![idx_var]),
                Op::Pure(CorePureOp::Zext(W::W16, W::W64), vec![0]),
            ],
            2,
            0,
        ),
        ExtendType::Uxtw => (
            vec![
                Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![idx_var]),
                Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
            ],
            2,
            0,
        ),
        ExtendType::Sxtb => (
            vec![
                Op::Pure(CorePureOp::Trunc(W::W64, W::W8), vec![idx_var]),
                Op::Pure(CorePureOp::Sext(W::W8, W::W64), vec![0]),
            ],
            2,
            0,
        ),
        ExtendType::Sxth => (
            vec![
                Op::Pure(CorePureOp::Trunc(W::W64, W::W16), vec![idx_var]),
                Op::Pure(CorePureOp::Sext(W::W16, W::W64), vec![0]),
            ],
            2,
            0,
        ),
        ExtendType::Sxtw => (
            vec![
                Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![idx_var]),
                Op::Pure(CorePureOp::Sext(W::W32, W::W64), vec![0]),
            ],
            2,
            0,
        ),
        ExtendType::Uxtx | ExtendType::Sxtx => (Vec::new(), 0, idx_var),
    };
    if amount > 0 {
        ops.push(Op::Pure(CorePureOp::Const(W::W64, amount as u64), vec![]));
        ops.push(Op::Pure(
            CorePureOp::Bin(BinOp::Shl, W::W64),
            vec![v1 + 1, 0],
        ));
        k1 += 2;
        v1 = 0;
    }
    (ops, k1, v1)
}

struct SynthAddrRes {
    ops: Vec<Op>,
    pushed: usize,
    ea_var: VarId,
    wb_var: Option<VarId>,
}

fn synth_addr_ops(fs: &FrameState, addr: AddrMode) -> Option<SynthAddrRes> {
    match addr {
        AddrMode::Offset(base, imm) | AddrMode::UnscaledOffset(base, imm) => {
            let (mut ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, base)?;
            let (sp_ops, ks, b_var1) = base_sp_ops(base, b_var);
            ops.extend(sp_ops);
            if imm == 0 {
                Some(SynthAddrRes {
                    ops,
                    pushed: kb + ks,
                    ea_var: b_var1,
                    wb_var: None,
                })
            } else {
                ops.push(Op::Pure(CorePureOp::Const(W::W64, imm), vec![]));
                ops.push(Op::Pure(
                    CorePureOp::Bin(BinOp::Add, W::W64),
                    vec![b_var1 + 1, 0],
                ));
                Some(SynthAddrRes {
                    ops,
                    pushed: kb + ks + 2,
                    ea_var: 0,
                    wb_var: None,
                })
            }
        }
        AddrMode::PreIndex(base, imm) => {
            let (mut ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, base)?;
            let (sp_ops, ks, b_var1) = base_sp_ops(base, b_var);
            ops.extend(sp_ops);
            ops.push(Op::Pure(CorePureOp::Const(W::W64, imm), vec![]));
            ops.push(Op::Pure(
                CorePureOp::Bin(BinOp::Add, W::W64),
                vec![b_var1 + 1, 0],
            ));
            Some(SynthAddrRes {
                ops,
                pushed: kb + ks + 2,
                ea_var: 0,
                wb_var: Some(0),
            })
        }
        AddrMode::PostIndex(base, imm) => {
            let (mut ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, base)?;
            let (sp_ops, ks, b_var1) = base_sp_ops(base, b_var);
            ops.extend(sp_ops);
            ops.push(Op::Pure(CorePureOp::Const(W::W64, imm), vec![]));
            ops.push(Op::Pure(
                CorePureOp::Bin(BinOp::Add, W::W64),
                vec![b_var1 + 1, 0],
            ));
            Some(SynthAddrRes {
                ops,
                pushed: kb + ks + 2,
                ea_var: b_var1 + 2,
                wb_var: Some(0),
            })
        }
        AddrMode::RegOffset(base, index, ext, amount) => {
            if amount >= 64 {
                return None;
            }
            let (mut ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, base)?;
            let (i_ops, ki, i_var0) = lookup_reg_ops(&fs.loc_map, index)?;
            let (sp_ops, ks, b_var1) = base_sp_ops(base, b_var);
            let i_var = if ki == 0 { i_var0 + kb + ks } else { i_var0 };
            let (e_ops, ke, e_var) = extend_idx_ops(i_var, ext, amount);
            ops.extend(sp_ops);
            ops.extend(i_ops);
            ops.extend(e_ops);
            ops.push(Op::Pure(
                CorePureOp::Bin(BinOp::Add, W::W64),
                vec![b_var1 + ki + ke, e_var],
            ));
            Some(SynthAddrRes {
                ops,
                pushed: kb + ks + ki + ke + 1,
                ea_var: 0,
                wb_var: None,
            })
        }
    }
}

fn load_ext_ops(w: RegWidth, sz: MemWidth, signed: bool) -> Vec<Op> {
    match sz {
        MemWidth::X64 => match w {
            RegWidth::W64 => Vec::new(),
            RegWidth::W32 => vec![
                Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![0]),
                Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
            ],
        },
        MemWidth::W32 => {
            if signed && w == RegWidth::W64 {
                vec![Op::Pure(CorePureOp::Sext(W::W32, W::W64), vec![0])]
            } else {
                vec![Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0])]
            }
        }
        MemWidth::H16 => {
            if signed {
                match w {
                    RegWidth::W64 => vec![Op::Pure(CorePureOp::Sext(W::W16, W::W64), vec![0])],
                    RegWidth::W32 => vec![
                        Op::Pure(CorePureOp::Sext(W::W16, W::W32), vec![0]),
                        Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
                    ],
                }
            } else {
                vec![Op::Pure(CorePureOp::Zext(W::W16, W::W64), vec![0])]
            }
        }
        MemWidth::B8 => {
            if signed {
                match w {
                    RegWidth::W64 => vec![Op::Pure(CorePureOp::Sext(W::W8, W::W64), vec![0])],
                    RegWidth::W32 => vec![
                        Op::Pure(CorePureOp::Sext(W::W8, W::W32), vec![0]),
                        Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
                    ],
                }
            } else {
                vec![Op::Pure(CorePureOp::Zext(W::W8, W::W64), vec![0])]
            }
        }
    }
}

struct StrTruncInfo {
    ops: Vec<Op>,
    kt: usize,
    val_var: VarId,
    ea_var_out: VarId,
}

fn str_trunc_info(sz: MemWidth, ea_var: VarId, v_var: VarId, kv: usize) -> StrTruncInfo {
    match sz {
        MemWidth::X64 => StrTruncInfo {
            ops: Vec::new(),
            kt: 0,
            val_var: v_var,
            ea_var_out: ea_var + kv,
        },
        MemWidth::B8 | MemWidth::H16 | MemWidth::W32 => StrTruncInfo {
            ops: vec![Op::Pure(CorePureOp::Trunc(W::W64, sz.to_w()), vec![v_var])],
            kt: 1,
            val_var: 0,
            ea_var_out: ea_var + kv + 1,
        },
    }
}

fn check_addr_wb_update(
    cc: &CallConvSpec,
    fs: &FrameState,
    addr: AddrMode,
    lm_cur: LocMap,
    wb_var: Option<VarId>,
) -> Option<(LocMap, i64)> {
    match (addr, wb_var) {
        (AddrMode::PreIndex(base, imm) | AddrMode::PostIndex(base, imm), Some(wb_v)) => {
            match base {
                Reg::Sp => {
                    if preserved_has_in_reg(&fs.saved, Arm64Loc::Sp) {
                        None
                    } else {
                        Some((lm_cur.set(Arm64Loc::Sp, wb_v), fs.sp_off + (imm as i64)))
                    }
                }
                Reg::Xzr | Reg::Gpr(31) => Some((lm_cur, fs.sp_off)),
                Reg::Gpr(idx) => {
                    let loc = Arm64Loc::X(idx);
                    if can_clobber_loc(cc, &fs.saved, fs.ret_state, loc) {
                        Some((lm_cur.set(loc, wb_v), fs.sp_off))
                    } else {
                        None
                    }
                }
            }
        }
        (
            AddrMode::Offset(..) | AddrMode::UnscaledOffset(..) | AddrMode::RegOffset(..),
            None,
        ) => Some((lm_cur, fs.sp_off)),
        _ => None,
    }
}

pub(crate) fn check_gpr_write_update(
    cc: &CallConvSpec,
    fs: &FrameState,
    rt: Reg,
    lm_cur: LocMap,
    val_var: VarId,
) -> Option<LocMap> {
    match rt {
        Reg::Sp => None,
        Reg::Xzr | Reg::Gpr(31) => Some(lm_cur),
        Reg::Gpr(idx) => {
            let loc = Arm64Loc::X(idx);
            if can_clobber_loc(cc, &fs.saved, fs.ret_state, loc) {
                Some(lm_cur.set(loc, val_var))
            } else {
                None
            }
        }
    }
}

fn check_vreg_write_update(
    cc: &CallConvSpec,
    fs: &FrameState,
    vt: u8,
    lm_cur: LocMap,
    val_var: VarId,
) -> Option<LocMap> {
    let loc = Arm64Loc::V(vt);
    if can_clobber_loc(cc, &fs.saved, fs.ret_state, loc) {
        Some(lm_cur.set(loc, val_var))
    } else {
        None
    }
}

fn synth_mem_insn(
    cc: &CallConvSpec,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    match *insn {
        Instr::Ldr {
            w,
            sz,
            signed,
            rt,
            addr,
        } => {
            let res = synth_addr_ops(fs, addr)?;
            let ext_ops = load_ext_ops(w, sz, signed);
            let mut ops = res.ops;
            ops.push(Op::Load(sz.to_mem_w(), res.ea_var));
            let tail_pushed = 1 + ext_ops.len();
            ops.extend(ext_ops);
            let total_shift = res.pushed + tail_pushed;
            let (lm1, sp_off1) = check_addr_wb_update(
                cc,
                fs,
                addr,
                fs.loc_map.shift(total_shift),
                res.wb_var.map(|v| v + tail_pushed),
            )?;
            let lm2 = check_gpr_write_update(cc, fs, rt, lm1, 0)?;
            let mut next = fs.clone();
            next.loc_map = lm2;
            next.sp_off = sp_off1;
            Some((ops, next))
        }
        Instr::Str { sz, rt, addr } => {
            let res = synth_addr_ops(fs, addr)?;
            let (v_ops, kv, v_var) = lookup_reg_ops(&fs.loc_map.shift(res.pushed), rt)?;
            let ti = str_trunc_info(sz, res.ea_var, v_var, kv);
            let mut ops = res.ops;
            ops.extend(v_ops);
            ops.extend(ti.ops);
            ops.push(Op::Store(sz.to_mem_w(), ti.ea_var_out, ti.val_var));
            let tail_pushed = kv + ti.kt;
            let total_shift = res.pushed + tail_pushed;
            let (lm1, sp_off1) = check_addr_wb_update(
                cc,
                fs,
                addr,
                fs.loc_map.shift(total_shift),
                res.wb_var.map(|v| v + tail_pushed),
            )?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            next.sp_off = sp_off1;
            Some((ops, next))
        }
        Instr::Ldp {
            w,
            signed,
            rt1,
            rt2,
            addr,
        } if (w == RegWidth::W32 && !signed) || (w == RegWidth::W64 && signed) => {
            let res = synth_addr_ops(fs, addr)?;
            let ext_op = if signed {
                CorePureOp::Sext(W::W32, W::W64)
            } else {
                CorePureOp::Zext(W::W32, W::W64)
            };
            let mut ops = res.ops;
            ops.extend([
                Op::Load(MemW::W64, res.ea_var),
                Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![0]),
                Op::Pure(ext_op.clone(), vec![0]),
                Op::Pure(CorePureOp::Const(W::W64, 32), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::Lshr, W::W64), vec![3, 0]),
                Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![0]),
                Op::Pure(ext_op, vec![0]),
            ]);
            let (lm1, sp_off1) = check_addr_wb_update(
                cc,
                fs,
                addr,
                fs.loc_map.shift(res.pushed + 7),
                res.wb_var.map(|v| v + 7),
            )?;
            let lm2 = check_gpr_write_update(cc, fs, rt1, lm1, 4)?;
            let lm3 = check_gpr_write_update(cc, fs, rt2, lm2, 0)?;
            let mut next = fs.clone();
            next.loc_map = lm3;
            next.sp_off = sp_off1;
            Some((ops, next))
        }
        Instr::Stp {
            w: RegWidth::W32,
            rt1,
            rt2,
            addr,
        } => {
            let res = synth_addr_ops(fs, addr)?;
            let (v1_ops, k1, v1_var) = lookup_reg_ops(&fs.loc_map.shift(res.pushed), rt1)?;
            let (v2_ops, k2, v2_var) = lookup_reg_ops(&fs.loc_map.shift(res.pushed + k1), rt2)?;
            let v1_p = v1_var + k2;
            let ea_p = res.ea_var + k1 + k2;
            let mut ops = res.ops;
            ops.extend(v1_ops);
            ops.extend(v2_ops);
            ops.extend([
                Op::Pure(CorePureOp::Const(W::W64, 0xffff_ffff), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![v1_p + 1, 0]),
                Op::Pure(CorePureOp::Const(W::W64, 32), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::Shl, W::W64), vec![v2_var + 3, 0]),
                Op::Pure(CorePureOp::Bin(BinOp::Or, W::W64), vec![2, 0]),
                Op::Store(MemW::W64, ea_p + 5, 0),
            ]);
            let tail_pushed = k1 + k2 + 5;
            let (lm1, sp_off1) = check_addr_wb_update(
                cc,
                fs,
                addr,
                fs.loc_map.shift(res.pushed + tail_pushed),
                res.wb_var.map(|v| v + tail_pushed),
            )?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            next.sp_off = sp_off1;
            Some((ops, next))
        }
        Instr::AddSubImm {
            w: RegWidth::W64,
            op,
            rd: Reg::Sp,
            rn: Reg::Sp,
            imm12,
            shift12,
        } => {
            if preserved_has_in_reg(&fs.saved, Arm64Loc::Sp) {
                return None;
            }
            let imm64 = if shift12 {
                (imm12 as u64) << 12
            } else {
                imm12 as u64
            } as i64;
            let new_sp = match op {
                AddSubOp::Sub => fs.sp_off - imm64,
                AddSubOp::Add => fs.sp_off + imm64,
                AddSubOp::Adds | AddSubOp::Subs => return None,
            };
            let mut next = fs.clone();
            next.loc_map = fs.loc_map.kill(Arm64Loc::Sp);
            next.sp_off = new_sp;
            Some((Vec::new(), next))
        }
        Instr::Ldxr { sz, acq, rn, rt } => {
            let (mut ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, rn)?;
            let (sp_ops, ks, b_var1) = base_sp_ops(rn, b_var);
            let (al_ops, ka) = nat_align_assert_ops(b_var1, sz);
            let b_var2 = b_var1 + ka;
            let ord = if acq {
                AtomOrd::Acquire
            } else {
                AtomOrd::Relaxed
            };
            let ext_ops = load_ext_ops(ldxr_reg_width(sz), sz, false);
            ops.extend(sp_ops);
            ops.extend(al_ops);
            ops.push(Op::LoadAtm(sz.to_mem_w(), ord, b_var2));
            let total_shift = kb + ks + ka + 1 + ext_ops.len();
            ops.extend(ext_ops);
            let lm1 = check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(total_shift), 0)?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            Some((ops, next))
        }
        Instr::Stxr { sz, rel, rs, rn, rt } => {
            let (mut ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, rn)?;
            let (sp_ops, ks, b_var1) = base_sp_ops(rn, b_var);
            let (al_ops, ka) = nat_align_assert_ops(b_var1, sz);
            let b_var2 = b_var1 + ka;
            let (v_ops, kv, v_var) = lookup_reg_ops(&fs.loc_map.shift(kb + ks + ka), rt)?;
            let ti = str_trunc_info(sz, b_var2, v_var, kv);
            let ord = if rel {
                AtomOrd::Release
            } else {
                AtomOrd::Relaxed
            };
            ops.extend(sp_ops);
            ops.extend(al_ops);
            ops.extend(v_ops);
            ops.extend(ti.ops);
            ops.extend([
                Op::StoreExcl(sz.to_mem_w(), ord, ti.ea_var_out, ti.val_var),
                Op::Pure(CorePureOp::Const(W::W64, 0), vec![]),
                Op::Pure(CorePureOp::Const(W::W64, 1), vec![]),
                Op::Pure(CorePureOp::Select(Ty::Int(W::W64)), vec![2, 1, 0]),
            ]);
            let total_shift = kb + ks + ka + kv + ti.kt + 4;
            let lm1 = check_gpr_write_update(cc, fs, rs, fs.loc_map.shift(total_shift), 0)?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            Some((ops, next))
        }
        Instr::LdarStlr {
            sz,
            is_load: true,
            rn,
            rt,
        } => {
            let (mut ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, rn)?;
            let (sp_ops, ks, b_var1) = base_sp_ops(rn, b_var);
            let (al_ops, ka) = nat_align_assert_ops(b_var1, sz);
            let b_var2 = b_var1 + ka;
            let ext_ops = load_ext_ops(ldxr_reg_width(sz), sz, false);
            ops.extend(sp_ops);
            ops.extend(al_ops);
            ops.push(Op::LoadAtm(sz.to_mem_w(), AtomOrd::Acquire, b_var2));
            let total_shift = kb + ks + ka + 1 + ext_ops.len();
            ops.extend(ext_ops);
            let lm1 = check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(total_shift), 0)?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            Some((ops, next))
        }
        Instr::LdarStlr {
            sz,
            is_load: false,
            rn,
            rt,
        } => {
            let (mut ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, rn)?;
            let (sp_ops, ks, b_var1) = base_sp_ops(rn, b_var);
            let (al_ops, ka) = nat_align_assert_ops(b_var1, sz);
            let b_var2 = b_var1 + ka;
            let (v_ops, kv, v_var) = lookup_reg_ops(&fs.loc_map.shift(kb + ks + ka), rt)?;
            let ti = str_trunc_info(sz, b_var2, v_var, kv);
            ops.extend(sp_ops);
            ops.extend(al_ops);
            ops.extend(v_ops);
            ops.extend(ti.ops);
            ops.push(Op::StoreAtm(
                sz.to_mem_w(),
                AtomOrd::Release,
                ti.ea_var_out,
                ti.val_var,
            ));
            let total_shift = kb + ks + ka + kv + ti.kt;
            let mut next = fs.clone();
            next.loc_map = fs.loc_map.shift(total_shift);
            Some((ops, next))
        }
        Instr::Cas {
            sz,
            acq,
            rel,
            rs,
            rn,
            rt,
        } => {
            let (mut ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, rn)?;
            let (sp_ops, ks, b_var1) = base_sp_ops(rn, b_var);
            let (al_ops, ka) = nat_align_assert_ops(b_var1, sz);
            let b_var2 = b_var1 + ka;
            let (e_ops, ke, e_var0) = lookup_reg_ops(&fs.loc_map.shift(kb + ks + ka), rs)?;
            let e_ti = str_trunc_info(sz, b_var2, e_var0, ke);
            let (d_ops, kd, d_var0) =
                lookup_reg_ops(&fs.loc_map.shift(kb + ks + ka + ke + e_ti.kt), rt)?;
            let d_ti = str_trunc_info(sz, e_ti.ea_var_out, d_var0, kd);
            let e_var2 = e_ti.val_var + kd + d_ti.kt;
            let ord_succ = acq_rel_to_atom_ord(acq, rel);
            let ord_fail = if acq {
                AtomOrd::Acquire
            } else {
                AtomOrd::Relaxed
            };
            let ext_ops = load_ext_ops(ldxr_reg_width(sz), sz, false);
            ops.extend(sp_ops);
            ops.extend(al_ops);
            ops.extend(e_ops);
            ops.extend(e_ti.ops);
            ops.extend(d_ops);
            ops.extend(d_ti.ops);
            ops.push(Op::CasAtm(
                sz.to_mem_w(),
                ord_succ,
                ord_fail,
                d_ti.ea_var_out,
                e_var2,
                d_ti.val_var,
            ));
            let total_shift = kb + ks + ka + ke + e_ti.kt + kd + d_ti.kt + 1 + ext_ops.len();
            ops.extend(ext_ops);
            let lm1 = check_gpr_write_update(cc, fs, rs, fs.loc_map.shift(total_shift), 0)?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            Some((ops, next))
        }
        Instr::AtomicRmw {
            op,
            sz,
            acq,
            rel,
            rs,
            rn,
            rt,
        } => {
            let (mut ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, rn)?;
            let (sp_ops, ks, b_var1) = base_sp_ops(rn, b_var);
            let (al_ops, ka) = nat_align_assert_ops(b_var1, sz);
            let b_var2 = b_var1 + ka;
            let (v_ops, kv, v_var) = lookup_reg_ops(&fs.loc_map.shift(kb + ks + ka), rs)?;
            let ti = str_trunc_info(sz, b_var2, v_var, kv);
            let (clr_ops, kc, v_var2, ea_var2) = if op == AtomicOp::Clr {
                (
                    vec![Op::Pure(CorePureOp::Un(UnOp::Not, sz.to_w()), vec![ti.val_var])],
                    1,
                    0,
                    ti.ea_var_out + 1,
                )
            } else {
                (Vec::new(), 0, ti.val_var, ti.ea_var_out)
            };
            let ext_ops = load_ext_ops(ldxr_reg_width(sz), sz, false);
            ops.extend(sp_ops);
            ops.extend(al_ops);
            ops.extend(v_ops);
            ops.extend(ti.ops);
            ops.extend(clr_ops);
            ops.push(Op::RmwAtm(
                atomic_op_to_rmw_op(op),
                sz.to_mem_w(),
                acq_rel_to_atom_ord(acq, rel),
                ea_var2,
                v_var2,
            ));
            let total_shift = kb + ks + ka + kv + ti.kt + kc + 1 + ext_ops.len();
            ops.extend(ext_ops);
            let lm1 = check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(total_shift), 0)?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            Some((ops, next))
        }
        _ => None,
    }
}

fn synth_simd_mem_insn(
    cc: &CallConvSpec,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    match *insn {
        Instr::LdrSimd { sz, vt, addr } => {
            let res = synth_addr_ops(fs, addr)?;
            let mw = sz.to_mem_w();
            let mut ops = res.ops;
            let tail_pushed = match v128_from_raw_id(sz) {
                None => {
                    ops.push(Op::Load(MemW::W128, res.ea_var));
                    1
                }
                Some(rid) => {
                    ops.push(Op::Load(mw, res.ea_var));
                    ops.push(Op::IsaRaw(rid, vec![0]));
                    2
                }
            };
            let (lm1, sp_off1) = check_addr_wb_update(
                cc,
                fs,
                addr,
                fs.loc_map.shift(res.pushed + tail_pushed),
                res.wb_var.map(|v| v + tail_pushed),
            )?;
            let lm2 = check_vreg_write_update(cc, fs, vt, lm1, 0)?;
            let mut next = fs.clone();
            next.loc_map = lm2;
            next.sp_off = sp_off1;
            Some((ops, next))
        }
        Instr::StrSimd { sz, vt, addr } => {
            let res = synth_addr_ops(fs, addr)?;
            let mw = sz.to_mem_w();
            let v_var = fs.loc_map.shift(res.pushed).get(Arm64Loc::V(vt))?;
            let mut ops = res.ops;
            let tail_pushed = match v128_to_raw_id(sz) {
                None => {
                    ops.push(Op::Store(MemW::W128, res.ea_var, v_var));
                    0
                }
                Some(rid) => {
                    ops.push(Op::IsaRaw(rid, vec![v_var]));
                    ops.push(Op::Store(mw, res.ea_var + 1, 0));
                    1
                }
            };
            let (lm1, sp_off1) = check_addr_wb_update(
                cc,
                fs,
                addr,
                fs.loc_map.shift(res.pushed + tail_pushed),
                res.wb_var.map(|v| v + tail_pushed),
            )?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            next.sp_off = sp_off1;
            Some((ops, next))
        }
        Instr::LdpSimd { sz, vt1, vt2, addr } => {
            let res = synth_addr_ops(fs, addr)?;
            let mw = sz.to_mem_w();
            let step = sz.bytes() as u64;
            let mut ops = res.ops;
            let (tail_pushed, v1_idx) = match v128_from_raw_id(sz) {
                None => {
                    ops.extend([
                        Op::Load(MemW::W128, res.ea_var),
                        Op::Pure(CorePureOp::Const(W::W64, 16), vec![]),
                        Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![res.ea_var + 2, 0]),
                        Op::Load(MemW::W128, 0),
                    ]);
                    (4, 3)
                }
                Some(rid) => {
                    ops.extend([
                        Op::Load(mw, res.ea_var),
                        Op::IsaRaw(rid, vec![0]),
                        Op::Pure(CorePureOp::Const(W::W64, step), vec![]),
                        Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![res.ea_var + 3, 0]),
                        Op::Load(mw, 0),
                        Op::IsaRaw(rid, vec![0]),
                    ]);
                    (6, 4)
                }
            };
            let (lm1, sp_off1) = check_addr_wb_update(
                cc,
                fs,
                addr,
                fs.loc_map.shift(res.pushed + tail_pushed),
                res.wb_var.map(|v| v + tail_pushed),
            )?;
            let lm2 = check_vreg_write_update(cc, fs, vt1, lm1, v1_idx)?;
            let lm3 = check_vreg_write_update(cc, fs, vt2, lm2, 0)?;
            let mut next = fs.clone();
            next.loc_map = lm3;
            next.sp_off = sp_off1;
            Some((ops, next))
        }
        Instr::StpSimd { sz, vt1, vt2, addr } => {
            let res = synth_addr_ops(fs, addr)?;
            let mw = sz.to_mem_w();
            let step = sz.bytes() as u64;
            let lm0 = fs.loc_map.shift(res.pushed);
            let v1_var = lm0.get(Arm64Loc::V(vt1))?;
            let v2_var = lm0.get(Arm64Loc::V(vt2))?;
            let mut ops = res.ops;
            let tail_pushed = match v128_to_raw_id(sz) {
                None => {
                    ops.extend([
                        Op::Store(MemW::W128, res.ea_var, v1_var),
                        Op::Pure(CorePureOp::Const(W::W64, 16), vec![]),
                        Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![res.ea_var + 1, 0]),
                        Op::Store(MemW::W128, 0, v2_var + 2),
                    ]);
                    2
                }
                Some(rid) => {
                    ops.extend([
                        Op::IsaRaw(rid, vec![v1_var]),
                        Op::Store(mw, res.ea_var + 1, 0),
                        Op::Pure(CorePureOp::Const(W::W64, step), vec![]),
                        Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![res.ea_var + 2, 0]),
                        Op::IsaRaw(rid, vec![v2_var + 3]),
                        Op::Store(mw, 1, 0),
                    ]);
                    4
                }
            };
            let (lm1, sp_off1) = check_addr_wb_update(
                cc,
                fs,
                addr,
                fs.loc_map.shift(res.pushed + tail_pushed),
                res.wb_var.map(|v| v + tail_pushed),
            )?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            next.sp_off = sp_off1;
            Some((ops, next))
        }
        Instr::SimdLdStMulti {
            is_load: true,
            q: true,
            size: 3,
            selem: 4,
            rn,
            post_idx: false,
            vt,
            ..
        } => {
            let rn_loc = arm64_gpr_loc(rn)?;
            let ea_var = fs.loc_map.get(rn_loc)?;
            let ops = vec![
                Op::Load(MemW::W128, ea_var),
                Op::Pure(CorePureOp::Const(W::W64, 16), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![ea_var + 2, 0]),
                Op::Load(MemW::W128, 0),
                Op::Pure(CorePureOp::Const(W::W64, 32), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![ea_var + 5, 0]),
                Op::Load(MemW::W128, 0),
                Op::Pure(CorePureOp::Const(W::W64, 48), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![ea_var + 8, 0]),
                Op::Load(MemW::W128, 0),
                Op::IsaRaw(0x83b, vec![9, 3]),
                Op::IsaRaw(0x83f, vec![10, 4]),
                Op::IsaRaw(0x83b, vec![8, 2]),
                Op::IsaRaw(0x83f, vec![9, 3]),
            ];
            let lm0 = fs.loc_map.shift(14);
            let lm1 = check_vreg_write_update(cc, fs, vt, lm0, 3)?;
            let lm2 = check_vreg_write_update(cc, fs, vt.wrapping_add(1) & 31, lm1, 2)?;
            let lm3 = check_vreg_write_update(cc, fs, vt.wrapping_add(2) & 31, lm2, 1)?;
            let lm4 = check_vreg_write_update(cc, fs, vt.wrapping_add(3) & 31, lm3, 0)?;
            let mut next = fs.clone();
            next.loc_map = lm4;
            Some((ops, next))
        }
        _ => None,
    }
}

fn synth_mem_ext_insn(
    cc: &CallConvSpec,
    local_base_off: Option<i64>,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    if let Some(local_base) = local_base_off {
        let sp_ext = match *insn {
            Instr::AddSubImm {
                w: RegWidth::W64,
                op,
                rd,
                rn: Reg::Sp,
                imm12,
                shift12,
            } if matches!(op, AddSubOp::Add | AddSubOp::Sub)
                && matches!(rd, Reg::Gpr(_) | Reg::Xzr) =>
            {
                let imm64 = if shift12 {
                    (imm12 as u64) << 12
                } else {
                    imm12 as u64
                } as i64;
                let signed_imm = if op == AddSubOp::Sub { -imm64 } else { imm64 };
                let off = fs.sp_off + signed_imm - local_base;
                let lm1 = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(1), 0)?;
                let mut next = fs.clone();
                next.loc_map = lm1;
                Some((vec![Op::Pure(CorePureOp::AllocaAddr(0, off), vec![])], next))
            }
            Instr::Ldr {
                w,
                sz,
                signed,
                rt,
                addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
            } if fs.sp_off % 16 == 0 => {
                let off = fs.sp_off + (imm as i64) - local_base;
                let ext_ops = load_ext_ops(w, sz, signed);
                let total_shift = 2 + ext_ops.len();
                let mut ops = vec![
                    Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                    Op::Load(sz.to_mem_w(), 0),
                ];
                ops.extend(ext_ops);
                let lm1 = check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(total_shift), 0)?;
                let mut next = fs.clone();
                next.loc_map = lm1;
                Some((ops, next))
            }
            Instr::Str {
                sz,
                rt,
                addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
            } if fs.sp_off % 16 == 0 => {
                let off = fs.sp_off + (imm as i64) - local_base;
                let (v_ops, kv, v_var) = lookup_reg_ops(&fs.loc_map.shift(1), rt)?;
                let ti = str_trunc_info(sz, 0, v_var, kv);
                let mut ops = vec![Op::Pure(CorePureOp::AllocaAddr(0, off), vec![])];
                ops.extend(v_ops);
                ops.extend(ti.ops);
                ops.push(Op::Store(sz.to_mem_w(), ti.ea_var_out, ti.val_var));
                let mut next = fs.clone();
                next.loc_map = fs.loc_map.shift(1 + kv + ti.kt);
                Some((ops, next))
            }
            Instr::Ldp {
                w: RegWidth::W32,
                signed: false,
                rt1,
                rt2,
                addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
            } if fs.sp_off % 16 == 0 => {
                let off = fs.sp_off + (imm as i64) - local_base;
                let ops = vec![
                    Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                    Op::Load(MemW::W32, 0),
                    Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
                    Op::Pure(CorePureOp::Const(W::W64, 4), vec![]),
                    Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![3, 0]),
                    Op::Load(MemW::W32, 0),
                    Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
                ];
                let lm1 = check_gpr_write_update(cc, fs, rt1, fs.loc_map.shift(7), 4)?;
                let lm2 = check_gpr_write_update(cc, fs, rt2, lm1, 0)?;
                let mut next = fs.clone();
                next.loc_map = lm2;
                Some((ops, next))
            }
            Instr::Ldp {
                w: RegWidth::W64,
                signed: false,
                rt1,
                rt2,
                addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
            } if fs.sp_off % 16 == 0 => {
                let off = fs.sp_off + (imm as i64) - local_base;
                let ops = vec![
                    Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                    Op::Load(MemW::W64, 0),
                    Op::Pure(CorePureOp::Const(W::W64, 8), vec![]),
                    Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![2, 0]),
                    Op::Load(MemW::W64, 0),
                ];
                let lm1 = check_gpr_write_update(cc, fs, rt1, fs.loc_map.shift(5), 3)?;
                let lm2 = check_gpr_write_update(cc, fs, rt2, lm1, 0)?;
                let mut next = fs.clone();
                next.loc_map = lm2;
                Some((ops, next))
            }
            Instr::Stp {
                w: RegWidth::W32,
                rt1,
                rt2,
                addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
            } if fs.sp_off % 16 == 0 => {
                let off = fs.sp_off + (imm as i64) - local_base;
                let (v1_ops, k1, v1_var) = lookup_reg_ops(&fs.loc_map.shift(1), rt1)?;
                let (v2_ops, k2, v2_var) = lookup_reg_ops(&fs.loc_map.shift(1 + k1), rt2)?;
                let ea1 = k1 + k2;
                let v1_p = v1_var + k2;
                let v2_p = v2_var;
                let mut ops = vec![Op::Pure(CorePureOp::AllocaAddr(0, off), vec![])];
                ops.extend(v1_ops);
                ops.extend(v2_ops);
                ops.extend([
                    Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![v1_p]),
                    Op::Store(MemW::W32, ea1 + 1, 0),
                    Op::Pure(CorePureOp::Const(W::W64, 4), vec![]),
                    Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![ea1 + 2, 0]),
                    Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![v2_p + 3]),
                    Op::Store(MemW::W32, 1, 0),
                ]);
                let mut next = fs.clone();
                next.loc_map = fs.loc_map.shift(1 + k1 + k2 + 4);
                Some((ops, next))
            }
            Instr::Stp {
                w: RegWidth::W64,
                rt1,
                rt2,
                addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
            } if fs.sp_off % 16 == 0 => {
                let off = fs.sp_off + (imm as i64) - local_base;
                let (v1_ops, k1, v1_var) = lookup_reg_ops(&fs.loc_map.shift(1), rt1)?;
                let (v2_ops, k2, v2_var) = lookup_reg_ops(&fs.loc_map.shift(1 + k1), rt2)?;
                let ea1 = k1 + k2;
                let v1_p = v1_var + k2;
                let mut ops = vec![Op::Pure(CorePureOp::AllocaAddr(0, off), vec![])];
                ops.extend(v1_ops);
                ops.extend(v2_ops);
                ops.extend([
                    Op::Store(MemW::W64, ea1, v1_p),
                    Op::Pure(CorePureOp::Const(W::W64, 8), vec![]),
                    Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![ea1 + 1, 0]),
                    Op::Store(MemW::W64, 0, v2_var + 2),
                ]);
                let mut next = fs.clone();
                next.loc_map = fs.loc_map.shift(1 + k1 + k2 + 2);
                Some((ops, next))
            }
            Instr::LdrSimd {
                sz,
                vt,
                addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
            } if fs.sp_off % 16 == 0 => {
                let off = fs.sp_off + (imm as i64) - local_base;
                let mw = sz.to_mem_w();
                let (ops, shift) = match v128_from_raw_id(sz) {
                    None => (
                        vec![
                            Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                            Op::Load(MemW::W128, 0),
                        ],
                        2,
                    ),
                    Some(rid) => (
                        vec![
                            Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                            Op::Load(mw, 0),
                            Op::IsaRaw(rid, vec![0]),
                        ],
                        3,
                    ),
                };
                let lm1 = check_vreg_write_update(cc, fs, vt, fs.loc_map.shift(shift), 0)?;
                let mut next = fs.clone();
                next.loc_map = lm1;
                Some((ops, next))
            }
            Instr::StrSimd {
                sz,
                vt,
                addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
            } if fs.sp_off % 16 == 0 => {
                let off = fs.sp_off + (imm as i64) - local_base;
                let mw = sz.to_mem_w();
                let v_var = fs.loc_map.shift(1).get(Arm64Loc::V(vt))?;
                let (ops, shift) = match v128_to_raw_id(sz) {
                    None => (
                        vec![
                            Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                            Op::Store(MemW::W128, 0, v_var),
                        ],
                        1,
                    ),
                    Some(rid) => (
                        vec![
                            Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                            Op::IsaRaw(rid, vec![v_var]),
                            Op::Store(mw, 1, 0),
                        ],
                        2,
                    ),
                };
                let mut next = fs.clone();
                next.loc_map = fs.loc_map.shift(shift);
                Some((ops, next))
            }
            Instr::LdpSimd {
                sz,
                vt1,
                vt2,
                addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
            } if fs.sp_off % 16 == 0 => {
                let off = fs.sp_off + (imm as i64) - local_base;
                let mw = sz.to_mem_w();
                let step = sz.bytes() as u64;
                let (ops, shift, v1_idx) = match v128_from_raw_id(sz) {
                    None => (
                        vec![
                            Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                            Op::Load(MemW::W128, 0),
                            Op::Pure(CorePureOp::Const(W::W64, 16), vec![]),
                            Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![2, 0]),
                            Op::Load(MemW::W128, 0),
                        ],
                        5,
                        3,
                    ),
                    Some(rid) => (
                        vec![
                            Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                            Op::Load(mw, 0),
                            Op::IsaRaw(rid, vec![0]),
                            Op::Pure(CorePureOp::Const(W::W64, step), vec![]),
                            Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![3, 0]),
                            Op::Load(mw, 0),
                            Op::IsaRaw(rid, vec![0]),
                        ],
                        7,
                        4,
                    ),
                };
                let lm1 = check_vreg_write_update(cc, fs, vt1, fs.loc_map.shift(shift), v1_idx)?;
                let lm2 = check_vreg_write_update(cc, fs, vt2, lm1, 0)?;
                let mut next = fs.clone();
                next.loc_map = lm2;
                Some((ops, next))
            }
            Instr::StpSimd {
                sz,
                vt1,
                vt2,
                addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
            } if fs.sp_off % 16 == 0 => {
                let off = fs.sp_off + (imm as i64) - local_base;
                let mw = sz.to_mem_w();
                let step = sz.bytes() as u64;
                let lm1 = fs.loc_map.shift(1);
                let v1_var = lm1.get(Arm64Loc::V(vt1))?;
                let v2_var = lm1.get(Arm64Loc::V(vt2))?;
                let (ops, shift) = match v128_to_raw_id(sz) {
                    None => (
                        vec![
                            Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                            Op::Store(MemW::W128, 0, v1_var),
                            Op::Pure(CorePureOp::Const(W::W64, 16), vec![]),
                            Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![1, 0]),
                            Op::Store(MemW::W128, 0, v2_var + 2),
                        ],
                        3,
                    ),
                    Some(rid) => (
                        vec![
                            Op::Pure(CorePureOp::AllocaAddr(0, off), vec![]),
                            Op::IsaRaw(rid, vec![v1_var]),
                            Op::Store(mw, 1, 0),
                            Op::Pure(CorePureOp::Const(W::W64, step), vec![]),
                            Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![2, 0]),
                            Op::IsaRaw(rid, vec![v2_var + 3]),
                            Op::Store(mw, 1, 0),
                        ],
                        5,
                    ),
                };
                let mut next = fs.clone();
                next.loc_map = fs.loc_map.shift(shift);
                Some((ops, next))
            }
            _ => None,
        };
        if sp_ext.is_some() {
            return sp_ext;
        }
    }

    match *insn {
        Instr::Ldp {
            w: RegWidth::W64,
            signed: false,
            rt1,
            rt2,
            addr,
        } => {
            let res = synth_addr_ops(fs, addr)?;
            let mut ops = res.ops;
            ops.extend([
                Op::Load(MemW::W64, res.ea_var),
                Op::Pure(CorePureOp::Const(W::W64, 8), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![res.ea_var + 2, 0]),
                Op::Load(MemW::W64, 0),
            ]);
            let (lm1, sp_off1) = check_addr_wb_update(
                cc,
                fs,
                addr,
                fs.loc_map.shift(res.pushed + 4),
                res.wb_var.map(|v| v + 4),
            )?;
            let lm2 = check_gpr_write_update(cc, fs, rt1, lm1, 3)?;
            let lm3 = check_gpr_write_update(cc, fs, rt2, lm2, 0)?;
            let mut next = fs.clone();
            next.loc_map = lm3;
            next.sp_off = sp_off1;
            Some((ops, next))
        }
        Instr::AddSubImm {
            w: RegWidth::W64,
            op: AddSubOp::Add,
            rd: Reg::Gpr(29),
            rn: Reg::Sp,
            ..
        } if local_base_off.is_none() => {
            if can_clobber_loc(cc, &fs.saved, fs.ret_state, Arm64Loc::X(29)) {
                let mut next = fs.clone();
                next.loc_map = fs.loc_map.kill(Arm64Loc::X(29));
                Some((Vec::new(), next))
            } else {
                None
            }
        }
        Instr::Stp {
            w: RegWidth::W64,
            rt1,
            rt2,
            addr,
        } => {
            let res = synth_addr_ops(fs, addr)?;
            let (v1_ops, k1, v1_var) = lookup_reg_ops(&fs.loc_map.shift(res.pushed), rt1)?;
            let (v2_ops, k2, v2_var) = lookup_reg_ops(&fs.loc_map.shift(res.pushed + k1), rt2)?;
            let ea1 = res.ea_var + k1 + k2;
            let v1_p = v1_var + k2;
            let mut ops = res.ops;
            ops.extend(v1_ops);
            ops.extend(v2_ops);
            ops.extend([
                Op::Store(MemW::W64, ea1, v1_p),
                Op::Pure(CorePureOp::Const(W::W64, 8), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![ea1 + 1, 0]),
                Op::Store(MemW::W64, 0, v2_var + 2),
            ]);
            let tail_pushed = k1 + k2 + 2;
            let (lm1, sp_off1) = check_addr_wb_update(
                cc,
                fs,
                addr,
                fs.loc_map.shift(res.pushed + tail_pushed),
                res.wb_var.map(|v| v + tail_pushed),
            )?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            next.sp_off = sp_off1;
            Some((ops, next))
        }
        _ => None,
    }
}

// --- Prologue / Epilogue / Mixed Spill-Reload & SVC Helpers ---

fn spill_single_reg(cc: &CallConvSpec, r: Reg, off: i64, fs: &FrameState) -> Option<FrameState> {
    let loc = arm64_gpr_loc(r)?;
    if !cc.caller_return_slot && loc == Arm64Loc::X(30) && fs.ret_state == SavedLocState::InReg {
        let mut next = fs.clone();
        next.ret_state = SavedLocState::Spilled {
            off_from_entry_sp: off,
            w: MemW::W64,
        };
        Some(next)
    } else if preserved_lookup(&fs.saved, loc) == Some(SavedLocState::InReg) {
        let mut next = fs.clone();
        next.saved = preserved_set_state(
            &fs.saved,
            loc,
            SavedLocState::Spilled {
                off_from_entry_sp: off,
                w: MemW::W64,
            },
        );
        Some(next)
    } else {
        None
    }
}

fn reload_single_reg(cc: &CallConvSpec, r: Reg, off: i64, fs: &FrameState) -> Option<FrameState> {
    let loc = arm64_gpr_loc(r)?;
    let expected = SavedLocState::Spilled {
        off_from_entry_sp: off,
        w: MemW::W64,
    };
    if !cc.caller_return_slot && loc == Arm64Loc::X(30) && fs.ret_state == expected {
        let mut next = fs.clone();
        next.ret_state = SavedLocState::InReg;
        Some(next)
    } else if preserved_lookup(&fs.saved, loc) == Some(expected) {
        let mut next = fs.clone();
        next.saved = preserved_set_state(&fs.saved, loc, SavedLocState::InReg);
        Some(next)
    } else {
        None
    }
}

fn sp_store_addr_info(sp_off: i64, addr: AddrMode) -> Option<(i64, i64, bool)> {
    match addr {
        AddrMode::PreIndex(Reg::Sp, imm) => {
            let off = sp_off + (imm as i64);
            Some((off, off, true))
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            Some((sp_off + (imm as i64), sp_off, false))
        }
        _ => None,
    }
}

fn sp_load_addr_info(sp_off: i64, addr: AddrMode) -> Option<(i64, i64, bool)> {
    match addr {
        AddrMode::PostIndex(Reg::Sp, imm) => Some((sp_off, sp_off + (imm as i64), true)),
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            Some((sp_off + (imm as i64), sp_off, false))
        }
        _ => None,
    }
}

/// Check a callee-saved `STP Dt1, Dt2, [SP, #imm]` (`d8..d15`, keeping `saved` as `.spilled` and
/// leaving `d64_spills` unchanged), matching `checkArm64AtomStpD64Spill`.
pub(crate) fn check_arm64_atom_stp_d64_spill(insn: &Instr, fs: &FrameState) -> Option<FrameState> {
    let Instr::StpSimd {
        sz: SimdMemSize::D64,
        vt1,
        vt2,
        addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
    } = *insn
    else {
        return None;
    };
    if vt1 == vt2 || !arm64_is_d8_to_15(vt1) || !arm64_is_d8_to_15(vt2) || fs.sp_off % 16 != 0 {
        return None;
    }
    let ea_off = fs.sp_off + (imm as i64);
    let l1 = Arm64Loc::V(vt1);
    let l2 = Arm64Loc::V(vt2);
    if preserved_lookup(&fs.saved, l1) != Some(SavedLocState::InReg) {
        return None;
    }
    let sm1 = preserved_set_state(
        &fs.saved,
        l1,
        SavedLocState::Spilled {
            off_from_entry_sp: ea_off,
            w: MemW::W64,
        },
    );
    if preserved_lookup(&sm1, l2) != Some(SavedLocState::InReg) {
        return None;
    }
    let sm2 = preserved_set_state(
        &sm1,
        l2,
        SavedLocState::Spilled {
            off_from_entry_sp: ea_off + 8,
            w: MemW::W64,
        },
    );
    let fs1 = remove_slot(ea_off, &fs.free_slots)?;
    let fs2 = remove_slot(ea_off + 8, &fs1)?;
    let mut next = fs.clone();
    next.saved = sm2;
    next.free_slots = fs2;
    Some(next)
}

/// Check a callee-saved `LDP Dt1, Dt2, [SP, #imm]` (`d8..d15`), matching
/// `checkArm64AtomLdpD64Reload`.
pub(crate) fn check_arm64_atom_ldp_d64_reload(insn: &Instr, fs: &FrameState) -> Option<FrameState> {
    let Instr::LdpSimd {
        sz: SimdMemSize::D64,
        vt1,
        vt2,
        addr: AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm),
    } = *insn
    else {
        return None;
    };
    if vt1 == vt2 || !arm64_is_d8_to_15(vt1) || !arm64_is_d8_to_15(vt2) || fs.sp_off % 16 != 0 {
        return None;
    }
    let ea_off = fs.sp_off + (imm as i64);
    let l1 = Arm64Loc::V(vt1);
    let l2 = Arm64Loc::V(vt2);
    let all_spilled_w64 = fs.saved.iter().all(|&(l, sl)| {
        (l != l1 && l != l2) || matches!(sl, SavedLocState::Spilled { w: MemW::W64, .. })
    });
    if !all_spilled_w64 {
        return None;
    }
    if preserved_lookup(&fs.saved, l1)
        != Some(SavedLocState::Spilled {
            off_from_entry_sp: ea_off,
            w: MemW::W64,
        })
    {
        return None;
    }
    let sm1 = preserved_set_state(&fs.saved, l1, SavedLocState::InReg);
    if preserved_lookup(&sm1, l2)
        != Some(SavedLocState::Spilled {
            off_from_entry_sp: ea_off + 8,
            w: MemW::W64,
        })
    {
        return None;
    }
    let sm2 = preserved_set_state(&sm1, l2, SavedLocState::InReg);
    let mut new_slots = Vec::with_capacity(fs.free_slots.len() + 2);
    new_slots.push(ea_off);
    new_slots.push(ea_off + 8);
    new_slots.extend_from_slice(&fs.free_slots);
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.kill(l1).kill(l2);
    next.saved = sm2;
    next.free_slots = new_slots;
    Some(next)
}

fn synth_mixed_stp_spill(
    cc: &CallConvSpec,
    local_base_off: i64,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    if fs.sp_off % 16 != 0 {
        return None;
    }
    let Instr::Stp {
        w: RegWidth::W64,
        rt1,
        rt2,
        addr,
    } = *insn
    else {
        return None;
    };
    let (ea_off, new_sp_off, is_pre) = sp_store_addr_info(fs.sp_off, addr)?;
    if is_pre && preserved_has_in_reg(&fs.saved, Arm64Loc::Sp) {
        return None;
    }
    let try_half = |rt_saved: Reg, rt_local: Reg, saved_ea: i64, local_ea: i64| {
        let mut st1 = spill_single_reg(cc, rt_saved, saved_ea, fs)?;
        let fs1 = remove_slot(saved_ea, &fs.free_slots)?;
        let (v_ops, kv, v_var) = lookup_reg_ops(&fs.loc_map.shift(1), rt_local)?;
        let mut ops = vec![Op::Pure(
            CorePureOp::AllocaAddr(0, local_ea - local_base_off),
            vec![],
        )];
        ops.extend(v_ops);
        ops.push(Op::Store(MemW::W64, kv, v_var));
        let lm1 = st1.loc_map.shift(1 + kv);
        st1.loc_map = if is_pre { lm1.kill(Arm64Loc::Sp) } else { lm1 };
        st1.sp_off = new_sp_off;
        st1.free_slots = fs1;
        Some((ops, st1))
    };
    try_half(rt1, rt2, ea_off, ea_off + 8).or_else(|| try_half(rt2, rt1, ea_off + 8, ea_off))
}

fn synth_mixed_ldp_reload(
    cc: &CallConvSpec,
    local_base_off: i64,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    if fs.sp_off % 16 != 0 {
        return None;
    }
    let Instr::Ldp {
        w: RegWidth::W64,
        signed: false,
        rt1,
        rt2,
        addr,
    } = *insn
    else {
        return None;
    };
    if rt1 == rt2 {
        return None;
    }
    let (ea_off, new_sp_off, is_post) = sp_load_addr_info(fs.sp_off, addr)?;
    if is_post && preserved_has_in_reg(&fs.saved, Arm64Loc::Sp) {
        return None;
    }
    let try_half = |rt_saved: Reg, rt_local: Reg, saved_ea: i64, local_ea: i64| {
        let l_saved = arm64_gpr_loc(rt_saved)?;
        if preserved_has_in_reg(&fs.saved, l_saved)
            || !ret_addr_disjoint(cc, fs.ret_state, &[l_saved])
        {
            return None;
        }
        let mut st1 = reload_single_reg(cc, rt_saved, saved_ea, fs)?;
        let ops = vec![
            Op::Pure(CorePureOp::AllocaAddr(0, local_ea - local_base_off), vec![]),
            Op::Load(MemW::W64, 0),
        ];
        let lm1 = st1.loc_map.shift(2).kill(l_saved);
        let lm2 = if is_post { lm1.kill(Arm64Loc::Sp) } else { lm1 };
        let lm3 = check_gpr_write_update(cc, fs, rt_local, lm2, 0)?;
        st1.loc_map = lm3;
        st1.sp_off = new_sp_off;
        let mut new_slots = Vec::with_capacity(fs.free_slots.len() + 1);
        new_slots.push(saved_ea);
        new_slots.extend_from_slice(&fs.free_slots);
        st1.free_slots = new_slots;
        Some((ops, st1))
    };
    try_half(rt1, rt2, ea_off, ea_off + 8).or_else(|| try_half(rt2, rt1, ea_off + 8, ea_off))
}

fn synth_svc(cc: &CallConvSpec, insn: &Instr, fs: &FrameState) -> Option<(Vec<Op>, FrameState)> {
    let Instr::System {
        is_brk: false,
        imm16: 0,
    } = *insn
    else {
        return None;
    };
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, Arm64Loc::X(0)) {
        return None;
    }
    const ARG_LOCS: [Arm64Loc; 6] = [
        Arm64Loc::X(0),
        Arm64Loc::X(1),
        Arm64Loc::X(2),
        Arm64Loc::X(3),
        Arm64Loc::X(4),
        Arm64Loc::X(5),
    ];
    // 1. Direct path when live syscall args form a contiguous prefix of x0..x5.
    if let Some(nr_var) = fs.loc_map.get(Arm64Loc::X(8)) {
        let sys_args = fs.loc_map.lookup_locs_prefix_vars(&ARG_LOCS);
        let has_gap = ARG_LOCS[sys_args.len()..]
            .iter()
            .any(|&l| fs.loc_map.get(l).is_some());
        if !has_gap {
            let mut next = fs.clone();
            next.loc_map = fs.loc_map.shift(1).set(Arm64Loc::X(0), 0);
            return Some((vec![Op::Syscall(nr_var, sys_args)], next));
        }
    }
    // 2. Gap-binding path: bind missing args in x0..x5 via leading Op::Undef.
    let mut bind_ops = Vec::new();
    let mut lm_bind = fs.loc_map.clone();
    let mut n_bound = 0usize;
    for &l in &ARG_LOCS {
        if lm_bind.get(l).is_none() {
            bind_ops.push(Op::Undef(Ty::Int(W::W64)));
            lm_bind = lm_bind.shift(1).set(l, 0);
            n_bound += 1;
        }
    }
    let nr_var = lm_bind.get(Arm64Loc::X(8))?;
    let sys_args = lm_bind.lookup_locs_vars(&ARG_LOCS)?;
    bind_ops.push(Op::Syscall(nr_var, sys_args));
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.shift(n_bound + 1).set(Arm64Loc::X(0), 0);
    Some((bind_ops, next))
}

/// Exact Rust port of `synthArm64AtomNoRelocStepD64` (and `synthArm64AtomNoRelocStep`).
///
/// Priority order: 1 (prologue GPR STP) -> 1b (STR) -> 1c (D64 STP) -> 1d (D64 STR)
/// -> 2 (epilogue GPR LDP) -> 2b (LDR) -> 2c (D64 LDP) -> 2d (D64 LDR)
/// -> 2e (mixed STP) -> 2f (mixed LDP) -> 2g (`SVC #0`)
/// -> 3 (PC-irrelevant ALU -> Flags -> Mem -> SimdMem -> MemExt).
pub(crate) fn synth_no_reloc_step(
    cc: &CallConvSpec,
    local_base_off: Option<i64>,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    // 1. Prologue 64-bit STP spill (0 ops)
    if let Instr::Stp {
        w: RegWidth::W64,
        rt1,
        rt2,
        addr,
    } = *insn
    {
        if rt1 != rt2 && fs.sp_off % 16 == 0 {
            if let Some((ea_off, new_sp_off, is_pre)) = sp_store_addr_info(fs.sp_off, addr) {
                if !(is_pre && preserved_has_in_reg(&fs.saved, Arm64Loc::Sp)) {
                    if let Some(st1) = spill_single_reg(cc, rt1, ea_off, fs) {
                        if let Some(mut st2) = spill_single_reg(cc, rt2, ea_off + 8, &st1) {
                            if let Some(fs1) = remove_slot(ea_off, &fs.free_slots) {
                                if let Some(fs2) = remove_slot(ea_off + 8, &fs1) {
                                    if is_pre {
                                        st2.loc_map = st2.loc_map.kill(Arm64Loc::Sp);
                                    }
                                    st2.sp_off = new_sp_off;
                                    st2.free_slots = fs2;
                                    return Some((Vec::new(), st2));
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 1b. Prologue 64-bit STR spill (0 ops)
    if let Instr::Str {
        sz: MemWidth::X64,
        rt,
        addr,
    } = *insn
    {
        if fs.sp_off % 16 == 0 {
            if let Some((ea_off, new_sp_off, is_pre)) = sp_store_addr_info(fs.sp_off, addr) {
                if !(is_pre && preserved_has_in_reg(&fs.saved, Arm64Loc::Sp)) {
                    if let Some(mut st1) = spill_single_reg(cc, rt, ea_off, fs) {
                        if let Some(fs1) = remove_slot(ea_off, &fs.free_slots) {
                            if is_pre {
                                st1.loc_map = st1.loc_map.kill(Arm64Loc::Sp);
                            }
                            st1.sp_off = new_sp_off;
                            st1.free_slots = fs1;
                            return Some((Vec::new(), st1));
                        }
                    }
                }
            }
        }
    }

    // 1c. Prologue D8..D15 STP spill (0 ops)
    if let Instr::StpSimd {
        sz: SimdMemSize::D64,
        vt1,
        vt2,
        addr,
    } = *insn
    {
        if vt1 != vt2 && arm64_is_d8_to_15(vt1) && arm64_is_d8_to_15(vt2) && fs.sp_off % 16 == 0 {
            if let Some((ea_off, new_sp_off, is_pre)) = sp_store_addr_info(fs.sp_off, addr) {
                let l1 = Arm64Loc::V(vt1);
                let l2 = Arm64Loc::V(vt2);
                if !(is_pre && preserved_has_in_reg(&fs.saved, Arm64Loc::Sp))
                    && preserved_lookup(&fs.saved, l1) == Some(SavedLocState::InReg)
                {
                    let pm1 = saved_map_remove_first(&fs.saved, l1);
                    if preserved_lookup(&pm1, l2) == Some(SavedLocState::InReg) {
                        let pm2 = saved_map_remove_first(&pm1, l2);
                        if let Some(fs1) = remove_slot(ea_off, &fs.free_slots) {
                            if let Some(fs2) = remove_slot(ea_off + 8, &fs1) {
                                let mut next = fs.clone();
                                if is_pre {
                                    next.loc_map = next.loc_map.kill(Arm64Loc::Sp);
                                }
                                next.saved = pm2;
                                next.sp_off = new_sp_off;
                                next.free_slots = fs2;
                                let mut d64 = Vec::with_capacity(fs.d64_spills.len() + 2);
                                d64.push((l1, ea_off));
                                d64.push((l2, ea_off + 8));
                                d64.extend_from_slice(&fs.d64_spills);
                                next.d64_spills = d64;
                                return Some((Vec::new(), next));
                            }
                        }
                    }
                }
            }
        }
    }

    // 1d. Prologue D8..D15 STR spill (0 ops)
    if let Instr::StrSimd {
        sz: SimdMemSize::D64,
        vt,
        addr,
    } = *insn
    {
        if arm64_is_d8_to_15(vt) && fs.sp_off % 16 == 0 {
            if let Some((ea_off, new_sp_off, is_pre)) = sp_store_addr_info(fs.sp_off, addr) {
                let loc = Arm64Loc::V(vt);
                if !(is_pre && preserved_has_in_reg(&fs.saved, Arm64Loc::Sp))
                    && preserved_lookup(&fs.saved, loc) == Some(SavedLocState::InReg)
                {
                    if let Some(fs1) = remove_slot(ea_off, &fs.free_slots) {
                        let mut next = fs.clone();
                        if is_pre {
                            next.loc_map = next.loc_map.kill(Arm64Loc::Sp);
                        }
                        next.saved = saved_map_remove_first(&fs.saved, loc);
                        next.sp_off = new_sp_off;
                        next.free_slots = fs1;
                        let mut d64 = Vec::with_capacity(fs.d64_spills.len() + 1);
                        d64.push((loc, ea_off));
                        d64.extend_from_slice(&fs.d64_spills);
                        next.d64_spills = d64;
                        return Some((Vec::new(), next));
                    }
                }
            }
        }
    }

    // 2. Epilogue 64-bit LDP reload (0 ops)
    if let Instr::Ldp {
        w: RegWidth::W64,
        signed: false,
        rt1,
        rt2,
        addr,
    } = *insn
    {
        if rt1 != rt2 && fs.sp_off % 16 == 0 {
            if let Some((ea_off, new_sp_off, is_post)) = sp_load_addr_info(fs.sp_off, addr) {
                if let (Some(l1), Some(l2)) = (arm64_gpr_loc(rt1), arm64_gpr_loc(rt2)) {
                    if !preserved_has_in_reg(&fs.saved, l1)
                        && !preserved_has_in_reg(&fs.saved, l2)
                        && !(is_post && preserved_has_in_reg(&fs.saved, Arm64Loc::Sp))
                        && ret_addr_disjoint(cc, fs.ret_state, &[l1, l2])
                    {
                        if let Some(st1) = reload_single_reg(cc, rt1, ea_off, fs) {
                            if let Some(mut st2) = reload_single_reg(cc, rt2, ea_off + 8, &st1) {
                                let lm = st2.loc_map.kill(l1).kill(l2);
                                st2.loc_map = if is_post { lm.kill(Arm64Loc::Sp) } else { lm };
                                st2.sp_off = new_sp_off;
                                let mut slots = Vec::with_capacity(fs.free_slots.len() + 2);
                                slots.push(ea_off);
                                slots.push(ea_off + 8);
                                slots.extend_from_slice(&fs.free_slots);
                                st2.free_slots = slots;
                                return Some((Vec::new(), st2));
                            }
                        }
                    }
                }
            }
        }
    }

    // 2b. Epilogue 64-bit LDR reload (0 ops)
    if let Instr::Ldr {
        w: RegWidth::W64,
        sz: MemWidth::X64,
        signed: false,
        rt,
        addr,
    } = *insn
    {
        if fs.sp_off % 16 == 0 {
            if let Some((ea_off, new_sp_off, is_post)) = sp_load_addr_info(fs.sp_off, addr) {
                if let Some(l) = arm64_gpr_loc(rt) {
                    if !preserved_has_in_reg(&fs.saved, l)
                        && !(is_post && preserved_has_in_reg(&fs.saved, Arm64Loc::Sp))
                        && ret_addr_disjoint(cc, fs.ret_state, &[l])
                    {
                        if let Some(mut st1) = reload_single_reg(cc, rt, ea_off, fs) {
                            let lm = st1.loc_map.kill(l);
                            st1.loc_map = if is_post { lm.kill(Arm64Loc::Sp) } else { lm };
                            st1.sp_off = new_sp_off;
                            let mut slots = Vec::with_capacity(fs.free_slots.len() + 1);
                            slots.push(ea_off);
                            slots.extend_from_slice(&fs.free_slots);
                            st1.free_slots = slots;
                            return Some((Vec::new(), st1));
                        }
                    }
                }
            }
        }
    }

    // 2c. Epilogue D8..D15 LDP reload (0 ops)
    if let Instr::LdpSimd {
        sz: SimdMemSize::D64,
        vt1,
        vt2,
        addr,
    } = *insn
    {
        if vt1 != vt2 && arm64_is_d8_to_15(vt1) && arm64_is_d8_to_15(vt2) && fs.sp_off % 16 == 0 {
            if let Some((ea_off, new_sp_off, is_post)) = sp_load_addr_info(fs.sp_off, addr) {
                let l1 = Arm64Loc::V(vt1);
                let l2 = Arm64Loc::V(vt2);
                if !saved_map_has_loc(&fs.saved, l1)
                    && !saved_map_has_loc(&fs.saved, l2)
                    && !(is_post && preserved_has_in_reg(&fs.saved, Arm64Loc::Sp))
                    && ret_addr_disjoint(cc, fs.ret_state, &[l1, l2])
                {
                    if let Some(d1) = remove_d64_spill(l1, ea_off, &fs.d64_spills) {
                        if let Some(d2) = remove_d64_spill(l2, ea_off + 8, &d1) {
                            let pm1 = saved_map_insert_by_order(
                                &cc.preserved_locs,
                                &fs.saved,
                                l1,
                                SavedLocState::InReg,
                            );
                            let pm2 = saved_map_insert_by_order(
                                &cc.preserved_locs,
                                &pm1,
                                l2,
                                SavedLocState::InReg,
                            );
                            let mut next = fs.clone();
                            let lm = fs.loc_map.kill(l1).kill(l2);
                            next.loc_map = if is_post { lm.kill(Arm64Loc::Sp) } else { lm };
                            next.saved = pm2;
                            next.sp_off = new_sp_off;
                            let mut slots = Vec::with_capacity(fs.free_slots.len() + 2);
                            slots.push(ea_off);
                            slots.push(ea_off + 8);
                            slots.extend_from_slice(&fs.free_slots);
                            next.free_slots = slots;
                            next.d64_spills = d2;
                            return Some((Vec::new(), next));
                        }
                    }
                }
            }
        }
    }

    // 2d. Epilogue D8..D15 LDR reload (0 ops)
    if let Instr::LdrSimd {
        sz: SimdMemSize::D64,
        vt,
        addr,
    } = *insn
    {
        if arm64_is_d8_to_15(vt) && fs.sp_off % 16 == 0 {
            if let Some((ea_off, new_sp_off, is_post)) = sp_load_addr_info(fs.sp_off, addr) {
                let loc = Arm64Loc::V(vt);
                if !saved_map_has_loc(&fs.saved, loc)
                    && !(is_post && preserved_has_in_reg(&fs.saved, Arm64Loc::Sp))
                    && ret_addr_disjoint(cc, fs.ret_state, &[loc])
                {
                    if let Some(d1) = remove_d64_spill(loc, ea_off, &fs.d64_spills) {
                        let pm = saved_map_insert_by_order(
                            &cc.preserved_locs,
                            &fs.saved,
                            loc,
                            SavedLocState::InReg,
                        );
                        let mut next = fs.clone();
                        let lm = fs.loc_map.kill(loc);
                        next.loc_map = if is_post { lm.kill(Arm64Loc::Sp) } else { lm };
                        next.saved = pm;
                        next.sp_off = new_sp_off;
                        let mut slots = Vec::with_capacity(fs.free_slots.len() + 1);
                        slots.push(ea_off);
                        slots.extend_from_slice(&fs.free_slots);
                        next.free_slots = slots;
                        next.d64_spills = d1;
                        return Some((Vec::new(), next));
                    }
                }
            }
        }
    }

    // 2e. Mixed 64-bit `(saved/x30, local)` / `(local, saved/x30)` STP spill
    if let Some(lb) = local_base_off {
        if let Some(res) = synth_mixed_stp_spill(cc, lb, insn, fs) {
            return Some(res);
        }
        // 2f. Mixed 64-bit LDP reload
        if let Some(res) = synth_mixed_ldp_reload(cc, lb, insn, fs) {
            return Some(res);
        }
    }

    // 2g. Non-exiting `SVC #0`
    if let Some(res) = synth_svc(cc, insn, fs) {
        return Some(res);
    }

    // 3. PC-irrelevant standard AArch64 instructions (everything except ADR/ADRP)
    if !matches!(insn, Instr::Adr { .. }) {
        return synth_alu_insn(LeakModel::Erased, cc, insn, fs)
            .or_else(|| synth_flags_insn(cc, insn, fs))
            .or_else(|| synth_mem_insn(cc, insn, fs))
            .or_else(|| synth_simd_mem_insn(cc, insn, fs))
            .or_else(|| synth_mem_ext_insn(cc, local_base_off, insn, fs));
    }

    None
}

// ============================================================================
// 7. Relocated Steps, Indirect Calls, Self-ADR, & Jump Tables
// ============================================================================

fn synth_preserve_low64_ops(
    pre_loc_map: &LocMap,
    mut shift: usize,
    mut cur_loc_map: LocMap,
    preserve_d_regs: &[usize],
) -> Option<(Vec<Op>, LocMap)> {
    let mut ops = Vec::new();
    for &k in preserve_d_regs {
        if !(8..=15).contains(&k) {
            return None;
        }
        let loc = Arm64Loc::V(k as u8);
        if let Some(var0) = pre_loc_map.get(loc) {
            ops.push(Op::IsaRaw(0x118, vec![var0 + shift]));
            cur_loc_map = cur_loc_map.shift(1).set(loc, 0);
            shift += 1;
        }
    }
    Some((ops, cur_loc_map))
}

/// Synthesize a relocated `.call26` `BL` step (plus trailing `0x118` `preserve_d_regs` ops),
/// matching `synthArm64AtomCall26`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn synth_call26(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    frame_size: usize,
    max_callee_stack: usize,
    callees: &[Arm64AtomCalleeDesc],
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    let desc = callees
        .iter()
        .find(|c| c.target == r.target && c.addend == r.addend)?;
    let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
    let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
    let w0 = word32_le(&atom.bytes, off)?;
    if r.kind != RelocKind::Call26
        || r.offset != off
        || (w0 & 0xfc00_0000) != 0x9400_0000
        || callee_cc.caller_return_slot
        || callee_cc.stack_align != 16
        || fs.sp_off != -(frame_size as i64)
        || desc.stack_need > max_callee_stack
        || !call_conv_to_call_sig_ok(callee_cc)
        || callee_cc.arg_locs.contains(&Arm64Loc::X(30))
        || !ret_addr_disjoint(cc, fs.ret_state, &[Arm64Loc::X(30)])
        || !arm64_saved_ok_across_call_d64(&fs.saved)
    {
        return None;
    }
    let base_lm = arm64_atom_call_next_loc_map(&fs.loc_map, callee_cc);
    let (pres_ops, final_lm) = synth_preserve_low64_ops(
        &fs.loc_map,
        callee_cc.ret_locs.len(),
        base_lm,
        &desc.preserve_d_regs,
    )?;
    let mut ops = Vec::with_capacity(1 + pres_ops.len());
    ops.push(Op::Call(desc.sym, desc.cc_id, arg_vars));
    ops.extend(pres_ops);
    let mut next = fs.clone();
    next.loc_map = final_lm;
    Some((ops, next))
}

fn synth_self_call(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    disp: u64,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    if (off as u64).wrapping_add(disp) != 0 {
        return None;
    }
    let self_target = TargetRef::Atom {
        id: atom.id.clone(),
        sec_off: 0,
    };
    let desc = cfg
        .callees
        .iter()
        .find(|c| c.target == self_target && c.addend == 0)?;
    let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
    let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
    if callee_cc.caller_return_slot
        || callee_cc.stack_align != 16
        || fs.sp_off != -(cfg.frame_size as i64)
        || desc.stack_need > cfg.max_callee_stack
        || !call_conv_to_call_sig_ok(callee_cc)
        || callee_cc.arg_locs.contains(&Arm64Loc::X(30))
        || !ret_addr_disjoint(cc, fs.ret_state, &[Arm64Loc::X(30)])
        || !arm64_saved_ok_across_call_d64(&fs.saved)
    {
        return None;
    }
    let mut next = fs.clone();
    next.loc_map = arm64_atom_call_next_loc_map(&fs.loc_map, callee_cc);
    Some((vec![Op::Call(desc.sym, desc.cc_id, arg_vars)], next))
}

fn standalone_reloc_ops(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    off: usize,
    r: &RelocSite,
    sym: SymId,
    sym_addend: i64,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    if !is_standalone_reloc_offset(&atom.bytes, &atom.relocs, off) {
        if r.kind == RelocKind::AddLo12 && off >= 4 {
            let (rd_bits, r1) = relaxable_adrp_add_at(&atom.bytes, &atom.relocs, off - 4)?;
            if r1.target == r.target && r1.addend == r.addend {
                let rd = Reg::from_zr_bits(rd_bits as u8);
                let rd_loc = arm64_gpr_loc(rd)?;
                let rn_var = fs.loc_map.get(rd_loc)?;
                let ops = vec![
                    Op::Pure(CorePureOp::SymAddr(sym, sym_addend), vec![]),
                    Op::Pure(CorePureOp::Const(W::W64, !0xfffu64), vec![]),
                    Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
                    Op::Pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![rn_var + 3, 0]),
                    Op::Assert(0),
                ];
                let lm = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(4), 3)?;
                let mut next = fs.clone();
                next.loc_map = lm;
                return Some((ops, next));
            }
        }
        return None;
    }
    let w0 = word32_le(&atom.bytes, off)?;
    match r.kind {
        RelocKind::AdrpHi21 => {
            if is_adrp_word(w0) {
                let rd = Reg::from_zr_bits((w0 & 0x1f) as u8);
                let ops = vec![
                    Op::Pure(CorePureOp::SymAddr(sym, sym_addend), vec![]),
                    Op::Pure(CorePureOp::Const(W::W64, !0xfffu64), vec![]),
                    Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
                ];
                let lm = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(3), 0)?;
                let mut next = fs.clone();
                next.loc_map = lm;
                Some((ops, next))
            } else {
                None
            }
        }
        RelocKind::AddLo12 => {
            if (w0 & 0xffc0_0000) == 0x9100_0000 {
                let rd = Reg::from_sp_bits((w0 & 0x1f) as u8);
                let rn = Reg::from_sp_bits(((w0 >> 5) & 0x1f) as u8);
                let rn_loc = arm64_gpr_loc(rn)?;
                let rn_var = fs.loc_map.get(rn_loc)?;
                let ops = vec![
                    Op::Pure(CorePureOp::SymAddr(sym, sym_addend), vec![]),
                    Op::Pure(CorePureOp::Const(W::W64, 0xfff), vec![]),
                    Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
                    Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![rn_var + 3, 0]),
                ];
                let lm = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(4), 0)?;
                let mut next = fs.clone();
                next.loc_map = lm;
                Some((ops, next))
            } else {
                None
            }
        }
        RelocKind::Ldst64Lo12 => {
            let rt = Reg::from_zr_bits((w0 & 0x1f) as u8);
            let rn = Reg::from_sp_bits(((w0 >> 5) & 0x1f) as u8);
            let rn_loc = arm64_gpr_loc(rn)?;
            let rn_var = fs.loc_map.get(rn_loc)?;
            let mut ops = vec![
                Op::Pure(CorePureOp::SymAddr(sym, sym_addend), vec![]),
                Op::Pure(CorePureOp::Const(W::W64, 0xfff), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![rn_var + 3, 0]),
            ];
            let hdr = w0 & 0xffc0_0000;
            if hdr == 0xf940_0000 {
                ops.push(Op::Load(MemW::W64, 0));
                let lm = check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(5), 0)?;
                let mut next = fs.clone();
                next.loc_map = lm;
                Some((ops, next))
            } else if hdr == 0xf900_0000 {
                let (v_ops, kv, v_var) = lookup_reg_ops(&fs.loc_map.shift(4), rt)?;
                ops.extend(v_ops);
                ops.push(Op::Store(MemW::W64, kv, v_var));
                let mut next = fs.clone();
                next.loc_map = fs.loc_map.shift(4 + kv);
                Some((ops, next))
            } else {
                None
            }
        }
        RelocKind::Ldst32Lo12 => {
            let rt = Reg::from_zr_bits((w0 & 0x1f) as u8);
            let rn = Reg::from_sp_bits(((w0 >> 5) & 0x1f) as u8);
            let rn_loc = arm64_gpr_loc(rn)?;
            let rn_var = fs.loc_map.get(rn_loc)?;
            let mut ops = vec![
                Op::Pure(CorePureOp::SymAddr(sym, sym_addend), vec![]),
                Op::Pure(CorePureOp::Const(W::W64, 0xfff), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![rn_var + 3, 0]),
            ];
            let hdr = w0 & 0xffc0_0000;
            if hdr == 0xb940_0000 {
                ops.push(Op::Load(MemW::W32, 0));
                ops.push(Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]));
                let lm = check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(6), 0)?;
                let mut next = fs.clone();
                next.loc_map = lm;
                Some((ops, next))
            } else if hdr == 0xb900_0000 {
                let (v_ops, kv, v_var) = lookup_reg_ops(&fs.loc_map.shift(4), rt)?;
                ops.extend(v_ops);
                ops.push(Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![v_var]));
                ops.push(Op::Store(MemW::W32, kv + 1, 0));
                let mut next = fs.clone();
                next.loc_map = fs.loc_map.shift(4 + kv + 1);
                Some((ops, next))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn synth_standalone_reloc(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    r: &RelocSite,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let desc = cfg
        .data_refs
        .iter()
        .find(|d| d.target == r.target && d.addend == r.addend)?;
    standalone_reloc_ops(atom, cc, off, r, desc.sym, desc.sym_addend, fs)
}

pub(crate) fn synth_adrp_add(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let (rd_bits, r1) = relaxable_adrp_add_at(&atom.bytes, &atom.relocs, off)?;
    let desc = cfg
        .data_refs
        .iter()
        .find(|d| d.target == r1.target && d.addend == r1.addend)?;
    let loc = arm64_gpr_loc(Reg::from_zr_bits(rd_bits as u8))?;
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, loc) {
        return None;
    }
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.shift(1).set(loc, 0);
    Some((
        vec![Op::Pure(CorePureOp::SymAddr(desc.sym, desc.sym_addend), vec![])],
        next,
    ))
}

fn synth_got_pair(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let (rd_bits, r1) = relaxable_got_pair_at(&atom.bytes, &atom.relocs, off)?;
    let desc = cfg
        .got_pairs
        .iter()
        .find(|g| g.target == r1.target && g.addend == r1.addend)?;
    let loc = arm64_gpr_loc(Reg::from_zr_bits(rd_bits as u8))?;
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, loc) {
        return None;
    }
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.shift(2).set(loc, 0);
    Some((
        vec![
            Op::Pure(CorePureOp::SymAddr(desc.sym, desc.sym_addend), vec![]),
            Op::Load(MemW::W64, 0),
        ],
        next,
    ))
}

fn synth_tls_desc(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r0 = tls_desc_seq_at(&atom.relocs, off)?;
    let desc = cfg
        .tls_desc_refs
        .iter()
        .find(|d| d.target == r0.target && d.addend == r0.addend)?;
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, Arm64Loc::X(0)) {
        return None;
    }
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.shift(1).set(Arm64Loc::X(0), 0);
    Some((
        vec![Op::Pure(CorePureOp::SymAddr(desc.sym, desc.sym_addend), vec![])],
        next,
    ))
}

fn synth_single_adrp(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    let w0 = word32_le(&atom.bytes, off)?;
    if !is_standalone_reloc_offset(&atom.bytes, &atom.relocs, off) || !is_adrp_word(w0) {
        return None;
    }
    let (sym, sym_addend) = match r.kind {
        RelocKind::AdrpHi21 => cfg
            .data_refs
            .iter()
            .find(|d| d.target == r.target && d.addend == r.addend)
            .map(|d| (d.sym, d.sym_addend))?,
        RelocKind::AdrGotPage => cfg
            .got_pairs
            .iter()
            .find(|g| g.target == r.target && g.addend == r.addend)
            .map(|g| (g.sym, g.sym_addend))?,
        _ => return None,
    };
    let loc = arm64_gpr_loc(Reg::from_zr_bits((w0 & 0x1f) as u8))?;
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, loc) {
        return None;
    }
    let ops = vec![
        Op::Pure(CorePureOp::SymAddr(sym, sym_addend), vec![]),
        Op::Pure(CorePureOp::Const(W::W64, 0xffff_ffff_ffff_f000), vec![]),
        Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
    ];
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.shift(3).set(loc, 0);
    Some((ops, next))
}

fn synth_single_add_lo12(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    let w0 = word32_le(&atom.bytes, off)?;
    if r.kind != RelocKind::AddLo12
        || !is_standalone_reloc_offset(&atom.bytes, &atom.relocs, off)
        || (w0 & 0xffc0_0000) != 0x9100_0000
    {
        return None;
    }
    let rd_loc = arm64_gpr_loc(Reg::from_sp_bits((w0 & 0x1f) as u8))?;
    let rn_loc = arm64_gpr_loc(Reg::from_sp_bits(((w0 >> 5) & 0x1f) as u8))?;
    let rn_var = fs.loc_map.get(rn_loc)?;
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, rd_loc) {
        return None;
    }
    let desc = cfg
        .data_refs
        .iter()
        .find(|d| d.target == r.target && d.addend == r.addend)?;
    let ops = vec![
        Op::Pure(CorePureOp::SymAddr(desc.sym, desc.sym_addend), vec![]),
        Op::Pure(CorePureOp::Const(W::W64, 0xfff), vec![]),
        Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
        Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![rn_var + 3, 0]),
    ];
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.shift(4).set(rd_loc, 0);
    Some((ops, next))
}

fn synth_ldst_lo12(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    let scale = lo12_reloc_scale(r.kind)?;
    if scale > 4 || !is_standalone_reloc_offset(&atom.bytes, &atom.relocs, off) {
        return None;
    }
    let desc = cfg
        .data_refs
        .iter()
        .find(|d| d.target == r.target && d.addend == r.addend)?;
    let w0 = word32_le(&atom.bytes, off)?;
    let tmpl = decode_lo12_mem_word(scale, w0, 0)?;
    match tmpl {
        Instr::Ldr {
            w,
            sz,
            signed,
            rt,
            addr: AddrMode::Offset(rn, _),
        } => {
            let rn_loc = arm64_gpr_loc(rn)?;
            let rn_var = fs.loc_map.get(rn_loc)?;
            let ext_ops = load_ext_ops(w, sz, signed);
            let total_shift = 5 + ext_ops.len();
            let mut ops = vec![
                Op::Pure(CorePureOp::SymAddr(desc.sym, desc.sym_addend), vec![]),
                Op::Pure(CorePureOp::Const(W::W64, 0xfff), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![rn_var + 3, 0]),
                Op::Load(sz.to_mem_w(), 0),
            ];
            ops.extend(ext_ops);
            let lm = check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(total_shift), 0)?;
            let mut next = fs.clone();
            next.loc_map = lm;
            Some((ops, next))
        }
        Instr::Str {
            sz,
            rt,
            addr: AddrMode::Offset(rn, _),
        } => {
            let rn_loc = arm64_gpr_loc(rn)?;
            let rn_var = fs.loc_map.get(rn_loc)?;
            let mut ops = vec![
                Op::Pure(CorePureOp::SymAddr(desc.sym, desc.sym_addend), vec![]),
                Op::Pure(CorePureOp::Const(W::W64, 0xfff), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![rn_var + 3, 0]),
            ];
            let mw = sz.to_mem_w();
            let iw = sz.to_w();
            match rt {
                Reg::Xzr => {
                    ops.push(Op::Pure(CorePureOp::Const(iw, 0), vec![]));
                    ops.push(Op::Store(mw, 1, 0));
                    let mut next = fs.clone();
                    next.loc_map = fs.loc_map.shift(5);
                    Some((ops, next))
                }
                Reg::Gpr(_) => {
                    let rt_loc = arm64_gpr_loc(rt)?;
                    let rt_var = fs.loc_map.get(rt_loc)?;
                    match sz {
                        MemWidth::X64 => {
                            ops.push(Op::Store(MemW::W64, 0, rt_var + 4));
                            let mut next = fs.clone();
                            next.loc_map = fs.loc_map.shift(4);
                            Some((ops, next))
                        }
                        MemWidth::B8 | MemWidth::H16 | MemWidth::W32 => {
                            ops.push(Op::Pure(CorePureOp::Trunc(W::W64, iw), vec![rt_var + 4]));
                            ops.push(Op::Store(mw, 1, 0));
                            let mut next = fs.clone();
                            next.loc_map = fs.loc_map.shift(5);
                            Some((ops, next))
                        }
                    }
                }
                Reg::Sp => None,
            }
        }
        Instr::LdrSimd {
            sz: SimdMemSize::Q128,
            vt,
            addr: AddrMode::Offset(rn, _),
        } => {
            let rn_loc = arm64_gpr_loc(rn)?;
            let rn_var = fs.loc_map.get(rn_loc)?;
            let ops = vec![
                Op::Pure(CorePureOp::SymAddr(desc.sym, desc.sym_addend), vec![]),
                Op::Pure(CorePureOp::Const(W::W64, 0xfff), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![rn_var + 3, 0]),
                Op::Load(MemW::W128, 0),
            ];
            let lm = check_vreg_write_update(cc, fs, vt, fs.loc_map.shift(5), 0)?;
            let mut next = fs.clone();
            next.loc_map = lm;
            Some((ops, next))
        }
        Instr::StrSimd {
            sz: SimdMemSize::Q128,
            vt,
            addr: AddrMode::Offset(rn, _),
        } => {
            let rn_loc = arm64_gpr_loc(rn)?;
            let rn_var = fs.loc_map.get(rn_loc)?;
            let vt_var = fs.loc_map.get(Arm64Loc::V(vt))?;
            let ops = vec![
                Op::Pure(CorePureOp::SymAddr(desc.sym, desc.sym_addend), vec![]),
                Op::Pure(CorePureOp::Const(W::W64, 0xfff), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![rn_var + 3, 0]),
                Op::Store(MemW::W128, 0, vt_var + 4),
            ];
            let mut next = fs.clone();
            next.loc_map = fs.loc_map.shift(4);
            Some((ops, next))
        }
        _ => None,
    }
}

fn ldst_lo12_decode_template(kind: RelocKind, w0: u32) -> Option<Instr> {
    let hdr = w0 & 0xffc0_0000;
    let rt = Reg::from_zr_bits((w0 & 0x1f) as u8);
    let vt = (w0 & 0x1f) as u8;
    let rn = Reg::from_sp_bits(((w0 >> 5) & 0x1f) as u8);
    let addr = AddrMode::Offset(rn, 0);
    Some(match (kind, hdr) {
        (RelocKind::Ldst8Lo12, 0x3940_0000) => Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::B8,
            signed: false,
            rt,
            addr,
        },
        (RelocKind::Ldst8Lo12, 0x3900_0000) => Instr::Str {
            sz: MemWidth::B8,
            rt,
            addr,
        },
        (RelocKind::Ldst8Lo12, 0x3980_0000) => Instr::Ldr {
            w: RegWidth::W64,
            sz: MemWidth::B8,
            signed: true,
            rt,
            addr,
        },
        (RelocKind::Ldst8Lo12, 0x39c0_0000) => Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::B8,
            signed: true,
            rt,
            addr,
        },
        (RelocKind::Ldst8Lo12, 0x3d40_0000) => Instr::LdrSimd {
            sz: SimdMemSize::B8,
            vt,
            addr,
        },
        (RelocKind::Ldst8Lo12, 0x3d00_0000) => Instr::StrSimd {
            sz: SimdMemSize::B8,
            vt,
            addr,
        },
        (RelocKind::Ldst16Lo12, 0x7940_0000) => Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::H16,
            signed: false,
            rt,
            addr,
        },
        (RelocKind::Ldst16Lo12, 0x7900_0000) => Instr::Str {
            sz: MemWidth::H16,
            rt,
            addr,
        },
        (RelocKind::Ldst16Lo12, 0x7980_0000) => Instr::Ldr {
            w: RegWidth::W64,
            sz: MemWidth::H16,
            signed: true,
            rt,
            addr,
        },
        (RelocKind::Ldst16Lo12, 0x79c0_0000) => Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::H16,
            signed: true,
            rt,
            addr,
        },
        (RelocKind::Ldst16Lo12, 0x7d40_0000) => Instr::LdrSimd {
            sz: SimdMemSize::H16,
            vt,
            addr,
        },
        (RelocKind::Ldst16Lo12, 0x7d00_0000) => Instr::StrSimd {
            sz: SimdMemSize::H16,
            vt,
            addr,
        },
        (RelocKind::Ldst32Lo12, 0xb940_0000) => Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::W32,
            signed: false,
            rt,
            addr,
        },
        (RelocKind::Ldst32Lo12, 0xb900_0000) => Instr::Str {
            sz: MemWidth::W32,
            rt,
            addr,
        },
        (RelocKind::Ldst32Lo12, 0xb980_0000) => Instr::Ldr {
            w: RegWidth::W64,
            sz: MemWidth::W32,
            signed: true,
            rt,
            addr,
        },
        (RelocKind::Ldst32Lo12, 0xbd40_0000) => Instr::LdrSimd {
            sz: SimdMemSize::S32,
            vt,
            addr,
        },
        (RelocKind::Ldst32Lo12, 0xbd00_0000) => Instr::StrSimd {
            sz: SimdMemSize::S32,
            vt,
            addr,
        },
        (RelocKind::Ldst64Lo12, 0xf940_0000) => Instr::Ldr {
            w: RegWidth::W64,
            sz: MemWidth::X64,
            signed: false,
            rt,
            addr,
        },
        (RelocKind::Ldst64Lo12, 0xf900_0000) => Instr::Str {
            sz: MemWidth::X64,
            rt,
            addr,
        },
        (RelocKind::Ldst64Lo12, 0xfd40_0000) => Instr::LdrSimd {
            sz: SimdMemSize::D64,
            vt,
            addr,
        },
        (RelocKind::Ldst64Lo12, 0xfd00_0000) => Instr::StrSimd {
            sz: SimdMemSize::D64,
            vt,
            addr,
        },
        (RelocKind::Ldst128Lo12, 0x3dc0_0000) => Instr::LdrSimd {
            sz: SimdMemSize::Q128,
            vt,
            addr,
        },
        (RelocKind::Ldst128Lo12, 0x3d80_0000) => Instr::StrSimd {
            sz: SimdMemSize::Q128,
            vt,
            addr,
        },
        (RelocKind::Ld64GotLo12Nc, 0xf940_0000) => Instr::Ldr {
            w: RegWidth::W64,
            sz: MemWidth::X64,
            signed: false,
            rt,
            addr,
        },
        _ => return None,
    })
}

fn synth_ldst_lo12_ext(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    if !is_ldst_lo12_reloc_kind(r.kind) || !is_standalone_reloc_offset(&atom.bytes, &atom.relocs, off)
    {
        return None;
    }
    let w0 = word32_le(&atom.bytes, off)?;
    let (sym, sym_addend) = if r.kind == RelocKind::Ld64GotLo12Nc {
        cfg.got_pairs
            .iter()
            .find(|g| g.target == r.target && g.addend == r.addend)
            .map(|g| (g.sym, g.sym_addend))?
    } else {
        cfg.data_refs
            .iter()
            .find(|d| d.target == r.target && d.addend == r.addend)
            .map(|d| (d.sym, d.sym_addend))?
    };
    let tmpl = ldst_lo12_decode_template(r.kind, w0)?;
    let rn = Reg::from_sp_bits(((w0 >> 5) & 0x1f) as u8);
    let rn_loc = arm64_gpr_loc(rn)?;
    let rn_var = fs.loc_map.get(rn_loc)?;
    let mut ops = vec![
        Op::Pure(CorePureOp::SymAddr(sym, sym_addend), vec![]),
        Op::Pure(CorePureOp::Const(W::W64, 0xfff), vec![]),
        Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
        Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![rn_var + 3, 0]),
    ];
    let next_lm = match tmpl {
        Instr::Ldr {
            w,
            sz,
            signed,
            rt,
            ..
        } => {
            let ext_ops = load_ext_ops(w, sz, signed);
            ops.push(Op::Load(sz.to_mem_w(), 0));
            let total_shift = 5 + ext_ops.len();
            ops.extend(ext_ops);
            check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(total_shift), 0)?
        }
        Instr::Str { sz, rt, .. } => {
            let (v_ops, kv, v_var) = lookup_reg_ops(&fs.loc_map.shift(4), rt)?;
            let ti = str_trunc_info(sz, 0, v_var, kv);
            ops.extend(v_ops);
            ops.extend(ti.ops);
            ops.push(Op::Store(sz.to_mem_w(), ti.ea_var_out, ti.val_var));
            fs.loc_map.shift(4 + kv + ti.kt)
        }
        Instr::LdrSimd { sz, vt, .. } => {
            let mw = sz.to_mem_w();
            match v128_from_raw_id(sz) {
                None => {
                    ops.push(Op::Load(mw, 0));
                    check_vreg_write_update(cc, fs, vt, fs.loc_map.shift(5), 0)?
                }
                Some(rid) => {
                    ops.push(Op::Load(mw, 0));
                    ops.push(Op::IsaRaw(rid, vec![0]));
                    check_vreg_write_update(cc, fs, vt, fs.loc_map.shift(6), 0)?
                }
            }
        }
        Instr::StrSimd { sz, vt, .. } => {
            let mw = sz.to_mem_w();
            let lm0 = fs.loc_map.shift(4);
            let v_var = lm0.get(Arm64Loc::V(vt))?;
            match v128_to_raw_id(sz) {
                None => {
                    ops.push(Op::Store(mw, 0, v_var));
                    lm0
                }
                Some(rid) => {
                    ops.push(Op::IsaRaw(rid, vec![v_var]));
                    ops.push(Op::Store(mw, 1, 0));
                    fs.loc_map.shift(5)
                }
            }
        }
        _ => return None,
    };
    let mut next = fs.clone();
    next.loc_map = next_lm;
    Some((ops, next))
}

fn synth_adrp_got(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    let w0 = word32_le(&atom.bytes, off)?;
    if r.kind != RelocKind::AdrGotPage
        || !is_standalone_reloc_offset(&atom.bytes, &atom.relocs, off)
        || !is_adrp_word(w0)
    {
        return None;
    }
    let desc = cfg.got_refs.iter().find(|d| d.target == r.target)?;
    let loc = arm64_gpr_loc(Reg::from_zr_bits((w0 & 0x1f) as u8))?;
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, loc) {
        return None;
    }
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.shift(1).set(loc, 0);
    Some((
        vec![Op::Pure(CorePureOp::SymAddr(desc.page_sym, 0), vec![])],
        next,
    ))
}

fn synth_got_ldr(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    let w0 = word32_le(&atom.bytes, off)?;
    if r.kind != RelocKind::Ld64GotLo12Nc
        || !is_standalone_reloc_offset(&atom.bytes, &atom.relocs, off)
        || (w0 & 0xffc0_0000) != 0xf940_0000
    {
        return None;
    }
    let rn_loc = arm64_gpr_loc(Reg::from_sp_bits(((w0 >> 5) & 0x1f) as u8))?;
    let rt_loc = arm64_gpr_loc(Reg::from_zr_bits((w0 & 0x1f) as u8))?;
    let rn_var = fs.loc_map.get(rn_loc)?;
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, rt_loc) {
        return None;
    }
    let desc = cfg.got_refs.iter().find(|d| d.target == r.target)?;
    let ops = vec![
        Op::Pure(CorePureOp::SymAddr(desc.page_sym, 0), vec![]),
        Op::Pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![rn_var + 1, 0]),
        Op::Assert(0),
        Op::Pure(CorePureOp::SymAddr(desc.target_sym, 0), vec![]),
    ];
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.shift(3).set(rt_loc, 0);
    Some((ops, next))
}

pub(crate) fn synth_tail_jump26(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(SymId, CallConvId, Vec<VarId>)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    let pool = if has_local_alloca_chunk(&cfg.chunks) && !cfg.tail_alloc_callees.is_empty() {
        &cfg.tail_alloc_callees
    } else {
        &cfg.callees
    };
    let desc = pool
        .iter()
        .find(|c| {
            c.target == r.target && c.addend == r.addend && c.stack_need > cfg.max_callee_stack
        })
        .or_else(|| pool.iter().find(|c| c.target == r.target && c.addend == r.addend))?;
    let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
    let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
    let w0 = word32_le(&atom.bytes, off)?;
    if r.kind == RelocKind::Jump26
        && r.offset == off
        && (w0 & 0xfc00_0000) == 0x1400_0000
        && !cc.caller_return_slot
        && !callee_cc.caller_return_slot
        && callee_cc.stack_align == 16
        && fs.sp_off == 0
        && desc.stack_need <= cfg.frame_size + cfg.max_callee_stack
        && call_conv_to_call_sig_ok(callee_cc)
        && fs.ret_state == SavedLocState::InReg
        && fs.saved == preserved_all_in_reg(cc)
        && callee_cc.ret_locs == cc.ret_locs
    {
        Some((desc.sym, desc.cc_id, arg_vars))
    } else {
        None
    }
}

fn synth_blr(
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let Instr::Blr { rn } = *insn else {
        return None;
    };
    let fn_loc = arm64_gpr_loc(rn)?;
    let fn_ptr_var = fs.loc_map.get(fn_loc)?;
    let check_common = |callee_cc: &CallConvSpec| -> bool {
        !callee_cc.caller_return_slot
            && callee_cc.stack_align == 16
            && fs.sp_off == -(cfg.frame_size as i64)
            && call_conv_to_call_sig_ok(callee_cc)
            && !callee_cc.arg_locs.contains(&Arm64Loc::X(30))
            && ret_addr_disjoint(cc, fs.ret_state, &[Arm64Loc::X(30)])
            && arm64_saved_ok_across_call_d64(&fs.saved)
    };
    if let Some(desc) = cfg
        .ind_calls
        .iter()
        .find(|c| c.offset == off && !c.is_tail)
    {
        let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
        let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
        if check_common(callee_cc) && arm64_v8_to_15_tracked(&fs.saved) {
            let mut next = fs.clone();
            next.loc_map = arm64_atom_call_next_loc_map(&fs.loc_map, callee_cc);
            return Some((vec![Op::CallInd(fn_ptr_var, desc.cc_id, arg_vars)], next));
        }
        return None;
    }
    if let Some(desc) = cfg.ind_callees.iter().find(|c| c.off == off) {
        let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
        let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
        if check_common(callee_cc) && desc.stack_need <= cfg.max_callee_stack {
            let mut next = fs.clone();
            next.loc_map = arm64_atom_call_next_loc_map(&fs.loc_map, callee_cc);
            return Some((vec![Op::CallInd(fn_ptr_var, desc.cc_id, arg_vars)], next));
        }
        return None;
    }
    if let Some(desc) = cfg.ind_callees_ext.iter().find(|c| c.off == off) {
        if desc.stack_need > cfg.max_callee_stack {
            return None;
        }
        let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
        let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
        if check_common(callee_cc) {
            let mut next = fs.clone();
            next.loc_map = arm64_atom_call_next_loc_map(&fs.loc_map, callee_cc);
            return Some((vec![Op::CallInd(fn_ptr_var, desc.cc_id, arg_vars)], next));
        }
    }
    None
}

fn synth_tail_br(
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(VarId, CallConvId, Vec<VarId>)> {
    let Instr::Br { rn } = *insn else {
        return None;
    };
    let fn_loc = arm64_gpr_loc(rn)?;
    let fn_ptr_var = fs.loc_map.get(fn_loc)?;
    let check_common = |callee_cc: &CallConvSpec| -> bool {
        !cc.caller_return_slot
            && !callee_cc.caller_return_slot
            && callee_cc.stack_align == 16
            && fs.sp_off == 0
            && call_conv_to_call_sig_ok(callee_cc)
            && fs.ret_state == SavedLocState::InReg
            && fs.saved == preserved_all_in_reg(cc)
            && callee_cc.ret_locs == cc.ret_locs
    };
    let has_alloc = has_local_alloca_chunk(&cfg.chunks);
    if let Some(desc) = cfg.ind_calls.iter().find(|c| c.offset == off && c.is_tail) {
        let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
        let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
        if !has_alloc && check_common(callee_cc) {
            return Some((fn_ptr_var, desc.cc_id, arg_vars));
        }
        return None;
    }
    if let Some(desc) = cfg.ind_callees.iter().find(|c| c.off == off) {
        let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
        let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
        if !has_alloc
            && desc.stack_need <= cfg.frame_size + cfg.max_callee_stack
            && check_common(callee_cc)
        {
            return Some((fn_ptr_var, desc.cc_id, arg_vars));
        }
        return None;
    }
    let pool = if has_alloc {
        &cfg.tail_alloc_ind_callees
    } else {
        &cfg.ind_callees_ext
    };
    if let Some(desc) = pool.iter().find(|c| c.off == off) {
        if desc.stack_need > cfg.frame_size + cfg.max_callee_stack {
            return None;
        }
        let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
        let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
        if check_common(callee_cc) {
            return Some((fn_ptr_var, desc.cc_id, arg_vars));
        }
    }
    None
}

fn synth_self_adr(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let Instr::Adr {
        page: false,
        rd,
        offset,
    } = *insn
    else {
        return None;
    };
    let self_target = TargetRef::Atom {
        id: atom.id.clone(),
        sec_off: 0,
    };
    let desc = cfg
        .data_refs
        .iter()
        .find(|d| d.target == self_target && d.addend == d.sym_addend)?;
    let loc = arm64_gpr_loc(rd)?;
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, loc) {
        return None;
    }
    let sym_addend = (off as u64).wrapping_add(offset) as i64;
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.shift(1).set(loc, 0);
    Some((
        vec![Op::Pure(CorePureOp::SymAddr(desc.sym, sym_addend), vec![])],
        next,
    ))
}

fn switch_stride_ops(
    sym: SymId,
    anchor_addend: i64,
    shift: usize,
    rn: Reg,
    scrut_loc: Arm64Loc,
    lm: &LocMap,
) -> Option<(Vec<Op>, VarId, usize)> {
    if shift >= 64 || !matches!(scrut_loc, Arm64Loc::X(_)) {
        return None;
    }
    let rn_loc = arm64_gpr_loc(rn)?;
    let tgt_var = lm.get(rn_loc)?;
    let scrut_var = lm.get(scrut_loc)?;
    if shift == 0 {
        Some((
            vec![
                Op::Pure(CorePureOp::SymAddr(sym, anchor_addend), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![0, scrut_var + 1]),
                Op::Pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![tgt_var + 2, 0]),
                Op::Assert(0),
            ],
            scrut_var + 3,
            3,
        ))
    } else {
        Some((
            vec![
                Op::Pure(CorePureOp::SymAddr(sym, anchor_addend), vec![]),
                Op::Pure(CorePureOp::Const(W::W64, shift as u64), vec![]),
                Op::Pure(
                    CorePureOp::Bin(BinOp::Shl, W::W64),
                    vec![scrut_var + 2, 0],
                ),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![2, 0]),
                Op::Pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![tgt_var + 4, 0]),
                Op::Assert(0),
            ],
            scrut_var + 5,
            5,
        ))
    }
}

fn switch_table_ops(
    arm_addrs: &[(SymId, i64)],
    def_addr: Option<(SymId, i64)>,
    rn: Reg,
    scrut_loc: Arm64Loc,
    lm: &LocMap,
) -> Option<(Vec<Op>, VarId, usize)> {
    if !matches!(scrut_loc, Arm64Loc::X(_)) {
        return None;
    }
    let rn_loc = arm64_gpr_loc(rn)?;
    let tgt_var = lm.get(rn_loc)?;
    let scrut_var = lm.get(scrut_loc)?;

    let emit_chain = |start_idx: usize, rest: &[(SymId, i64)], ops: &mut Vec<Op>| -> usize {
        let mut pushed = 1usize;
        for (offset, &(s, a)) in rest.iter().enumerate() {
            let i = start_idx + offset;
            ops.push(Op::Pure(CorePureOp::Const(W::W64, i as u64), vec![]));
            ops.push(Op::Pure(
                CorePureOp::Cmp(CmpPred::Eq, W::W64),
                vec![scrut_var + pushed + 1, 0],
            ));
            ops.push(Op::Pure(CorePureOp::SymAddr(s, a), vec![]));
            ops.push(Op::Pure(CorePureOp::Select(Ty::Int(W::W64)), vec![1, 0, 3]));
            pushed += 4;
        }
        pushed
    };

    match (def_addr, arm_addrs) {
        (None, []) => Some((Vec::new(), scrut_var, 0)),
        (None, [(s0, a0), rest @ ..]) => {
            let mut ops = vec![Op::Pure(CorePureOp::SymAddr(*s0, *a0), vec![])];
            let pushed = emit_chain(1, rest, &mut ops);
            ops.push(Op::Pure(
                CorePureOp::Cmp(CmpPred::Eq, W::W64),
                vec![tgt_var + pushed, 0],
            ));
            ops.push(Op::Assert(0));
            Some((ops, scrut_var + pushed + 1, pushed + 1))
        }
        (Some((ds, da)), all_arms) => {
            let mut ops = vec![Op::Pure(CorePureOp::SymAddr(ds, da), vec![])];
            let pushed = emit_chain(0, all_arms, &mut ops);
            ops.push(Op::Pure(
                CorePureOp::Cmp(CmpPred::Eq, W::W64),
                vec![tgt_var + pushed, 0],
            ));
            ops.push(Op::Assert(0));
            Some((ops, scrut_var + pushed + 1, pushed + 1))
        }
    }
}

struct DecodedJumpTable<'a> {
    desc: &'a Arm64JumpTableDesc,
    tbl_loc: Arm64Loc,
    idx_loc: Arm64Loc,
    off_loc: Arm64Loc,
    anchor_loc: Arm64Loc,
    tgt_loc: Arm64Loc,
    anchor_off: u64,
    shift_amt: usize,
}

fn decode_jump_table_at<'a>(
    atom: &SynthAtom,
    cfg: &'a Arm64AtomSynthConfig,
    off: usize,
) -> Option<DecodedJumpTable<'a>> {
    let d = cfg.jump_tables_ext.iter().find(|jt| jt.off == off)?;
    let (tbl_rd_bits, r1) = relaxable_adrp_add_at(&atom.bytes, &atom.relocs, off)?;
    let _dr = cfg.data_refs.iter().find(|dr| {
        dr.sym == d.tbl_sym
            && dr.sym_addend == d.tbl_addend
            && dr.target == r1.target
            && dr.addend == r1.addend
    })?;
    if off % 4 != 0 || off + 24 > atom.bytes.len() {
        return None;
    }
    if reloc_site_at(&atom.relocs, off + 8).is_some()
        || reloc_site_at(&atom.relocs, off + 12).is_some()
        || reloc_site_at(&atom.relocs, off + 16).is_some()
        || reloc_site_at(&atom.relocs, off + 20).is_some()
    {
        return None;
    }
    let x_tbl = Reg::from_zr_bits(tbl_rd_bits as u8);
    let i2 = decode(word32_le(&atom.bytes, off + 8)?)?;
    let i3 = decode(word32_le(&atom.bytes, off + 12)?)?;
    let i4 = decode(word32_le(&atom.bytes, off + 16)?)?;
    let i5 = decode(word32_le(&atom.bytes, off + 20)?)?;
    let (
        Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::H16,
            signed: false,
            rt: rt_off,
            addr: AddrMode::RegOffset(base_tbl, idx_reg, ext_idx, 1),
        },
        Instr::Adr {
            page: false,
            rd: x_anchor,
            offset: adr_imm,
        },
        Instr::AddSubExt {
            w: RegWidth::W64,
            op: AddSubOp::Add,
            rd: x_tgt,
            rn: rn_add,
            rm: rm_add,
            ext: ExtendType::Sxth,
            amount: shift_amt,
        },
        Instr::Br { rn: br_rn },
    ) = (i2, i3, i4, i5)
    else {
        return None;
    };
    let tbl_loc = arm64_gpr_loc(x_tbl)?;
    let idx_loc = arm64_gpr_loc(idx_reg)?;
    let off_loc = arm64_gpr_loc(rt_off)?;
    let anchor_loc = arm64_gpr_loc(x_anchor)?;
    let tgt_loc = arm64_gpr_loc(x_tgt)?;
    if matches!(ext_idx, ExtendType::Uxtw | ExtendType::Uxtx)
        && base_tbl == x_tbl
        && idx_reg != x_tbl
        && x_anchor != rt_off
        && rn_add == x_anchor
        && rm_add == rt_off
        && br_rn == x_tgt
        && shift_amt < 64
        && d.entries.len() < (1usize << 30)
    {
        Some(DecodedJumpTable {
            desc: d,
            tbl_loc,
            idx_loc,
            off_loc,
            anchor_loc,
            tgt_loc,
            anchor_off: ((off + 12) as u64).wrapping_add(adr_imm),
            shift_amt,
        })
    } else {
        None
    }
}

fn jump_table_arm_offsets(jt: &DecodedJumpTable<'_>) -> Vec<usize> {
    jt.desc
        .entries
        .iter()
        .map(|&e| {
            let sext = (e as i16) as i64 as u64;
            jt.anchor_off
                .wrapping_add(sext.wrapping_shl(jt.shift_amt as u32)) as usize
        })
        .collect()
}

// ============================================================================
// 8. CFG Discovery, Raw Block Splitting, Block Simulation, & Liveness Pruning
// ============================================================================

#[derive(Debug, Clone, Copy)]
struct RawBlock {
    off: usize,
    insns_len: usize,
    dead: bool,
    stop: bool,
}

#[derive(Debug, Clone)]
struct EntryState {
    locs: Vec<Arm64Loc>,
    sp_off: i64,
    saved: Vec<(Arm64Loc, SavedLocState)>,
    ret_state: SavedLocState,
    free_slots: Vec<i64>,
    d64_spills: Vec<(Arm64Loc, i64)>,
}

fn find_block_idx(raws: &[RawBlock], off: usize) -> Option<BlockId> {
    raws.iter().position(|rb| rb.off == off)
}

fn discover_block_starts_from(
    atom: &SynthAtom,
    cfg: &Arm64AtomSynthConfig,
    entry_off: usize,
    stop_offsets: &[usize],
) -> Result<Vec<usize>, String> {
    let mut visited: Vec<usize> = Vec::new();
    let mut starts: Vec<usize> = Vec::with_capacity(1 + cfg.extra_block_starts.len());
    starts.push(entry_off);
    starts.extend_from_slice(&cfg.extra_block_starts);
    let mut work: Vec<usize> = vec![entry_off];
    let max_steps = atom.bytes.len() + 64;
    for _ in 0..max_steps {
        if work.is_empty() {
            break;
        }
        let off = work.remove(0);
        if cfg.dead_offsets.contains(&off) || stop_offsets.contains(&off) {
            insert_nat_sorted(off, &mut starts);
        } else if visited.contains(&off) {
            continue;
        } else {
            if off % 4 != 0 || off + 4 > atom.bytes.len() {
                return Err(format!("discoverBlockStarts: out-of-bounds offset 0x{off:x}"));
            }
            visited.insert(0, off);
            if let Some(r) = reloc_site_at(&atom.relocs, off) {
                if r.kind == RelocKind::Jump26 {
                    // Terminal tail call
                } else if r.kind == RelocKind::AdrpHi21
                    && cfg.jump_tables_ext.iter().any(|jt| jt.off == off)
                {
                    let jt = decode_jump_table_at(atom, cfg, off).ok_or_else(|| {
                        format!("discoverBlockStarts: jump table decode failed at offset {off}")
                    })?;
                    for tgt in jump_table_arm_offsets(&jt) {
                        insert_nat_sorted(tgt, &mut starts);
                        work.insert(0, tgt);
                    }
                } else if relaxable_adrp_add_at(&atom.bytes, &atom.relocs, off).is_some()
                    || relaxable_got_pair_at(&atom.bytes, &atom.relocs, off).is_some()
                {
                    work.insert(0, off + 8);
                } else if tls_desc_seq_at(&atom.relocs, off).is_some() {
                    work.insert(0, off + 16);
                } else {
                    work.insert(0, off + 4);
                }
            } else {
                let w = word32_le(&atom.bytes, off).ok_or_else(|| {
                    format!("discoverBlockStarts: out-of-bounds word at offset {off}")
                })?;
                let insn = decode(w).ok_or_else(|| {
                    format!("discoverBlockStarts: undecodable word at offset {off}")
                })?;
                match insn {
                    Instr::B { offset } => {
                        let tgt = branch_target_off(off, offset);
                        insert_nat_sorted(tgt, &mut starts);
                        work.insert(0, tgt);
                    }
                    Instr::BCond { offset, .. }
                    | Instr::Cbz { offset, .. }
                    | Instr::Tbz { offset, .. } => {
                        let tgt = branch_target_off(off, offset);
                        let fall = off + 4;
                        insert_nat_sorted(fall, &mut starts);
                        insert_nat_sorted(tgt, &mut starts);
                        work.insert(0, fall);
                        work.insert(0, tgt);
                    }
                    Instr::Ret { .. } | Instr::System { is_brk: true, .. } | Instr::Udf { .. } => {}
                    Instr::Br { .. } => {
                        if let Some(jt) = cfg.jump_tables.iter().find(|jt| jt.off == off) {
                            for &a_off in &jt.arm_offsets {
                                insert_nat_sorted(a_off, &mut starts);
                                work.insert(0, a_off);
                            }
                            if let Some(d_off) = jt.def_offset {
                                insert_nat_sorted(d_off, &mut starts);
                                work.insert(0, d_off);
                            }
                        }
                    }
                    _ => {
                        work.insert(0, off + 4);
                    }
                }
            }
        }
    }
    Ok(sort_dedup_nat(&starts))
}

fn build_raw_blocks_from(
    atom: &SynthAtom,
    cfg: &Arm64AtomSynthConfig,
    starts: &[usize],
    stop_offsets: &[usize],
) -> Result<Vec<RawBlock>, String> {
    let mut out = Vec::with_capacity(starts.len());
    let max_len = atom.bytes.len() / 4 + 1;
    for &off in starts {
        if cfg.dead_offsets.contains(&off) {
            out.push(RawBlock {
                off,
                insns_len: 0,
                dead: true,
                stop: false,
            });
        } else if stop_offsets.contains(&off) {
            out.push(RawBlock {
                off,
                insns_len: 0,
                dead: false,
                stop: true,
            });
        } else {
            let mut cur = off;
            let mut count = 0usize;
            for _ in 0..max_len {
                count += 1;
                if let Some(r) = reloc_site_at(&atom.relocs, cur) {
                    if r.kind == RelocKind::Jump26 {
                        break;
                    } else if r.kind == RelocKind::AdrpHi21
                        && cfg.jump_tables_ext.iter().any(|jt| jt.off == cur)
                    {
                        count += 5;
                        break;
                    } else if relaxable_adrp_add_at(&atom.bytes, &atom.relocs, cur).is_some()
                        || relaxable_got_pair_at(&atom.bytes, &atom.relocs, cur).is_some()
                    {
                        count += 1;
                        let next = cur + 8;
                        if starts.contains(&next) {
                            break;
                        }
                        cur = next;
                    } else if tls_desc_seq_at(&atom.relocs, cur).is_some() {
                        count += 3;
                        let next = cur + 16;
                        if starts.contains(&next) {
                            break;
                        }
                        cur = next;
                    } else {
                        let next = cur + 4;
                        if starts.contains(&next) {
                            break;
                        }
                        cur = next;
                    }
                } else {
                    let w = word32_le(&atom.bytes, cur).ok_or_else(|| {
                        format!("buildRawBlocks: out-of-bounds word at offset {cur}")
                    })?;
                    let insn = decode(w).ok_or_else(|| {
                        format!("buildRawBlocks: undecodable word at offset {cur}")
                    })?;
                    if is_term_insn(&insn) {
                        break;
                    }
                    let next = cur + 4;
                    if starts.contains(&next) {
                        break;
                    }
                    cur = next;
                }
            }
            out.push(RawBlock {
                off,
                insns_len: count,
                dead: false,
                stop: false,
            });
        }
    }
    Ok(out)
}

type SimEdge = (BlockId, LocMap, FrameState);

struct SimBlockResult {
    undef_locs: Vec<Arm64Loc>,
    ops: Vec<Op>,
    end_loc_map: LocMap,
    edge1: Option<SimEdge>,
    edge2: Option<SimEdge>,
    cond_var: Option<VarId>,
    is_ret: bool,
    is_unreachable: bool,
    tail_call: Option<(SymId, CallConvId, Vec<VarId>)>,
    tail_call_ind: Option<(VarId, CallConvId, Vec<VarId>)>,
    switch_data: Option<(VarId, Vec<SimEdge>, Option<SimEdge>)>,
}

fn apply_block_undef_locs(
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    off: usize,
    fs0: &FrameState,
) -> (Vec<Arm64Loc>, Vec<Op>, FrameState) {
    let requested = cfg
        .block_undef_locs
        .iter()
        .find(|(o, _)| *o == off)
        .map(|(_, ls)| ls.as_slice())
        .unwrap_or(&[]);
    let mut undef_locs = Vec::new();
    let mut ops = Vec::new();
    let mut fs = fs0.clone();
    for &l in requested {
        if fs.loc_map.get(l).is_none() && can_clobber_loc(cc, &fs.saved, fs.ret_state, l) {
            undef_locs.push(l);
            ops.push(Op::Undef(l.ty()));
            fs.loc_map = fs.loc_map.shift(1).set(l, 0);
        }
    }
    (undef_locs, ops, fs)
}

#[allow(clippy::too_many_arguments)]
fn atom_uses_d64_spill_list(atom: &SynthAtom) -> bool {
    let mut off = 0usize;
    while off + 4 <= atom.bytes.len() {
        if let Some(w) = word32_le(&atom.bytes, off)
            && let Some(insn) = decode(w)
        {
            match insn {
                Instr::StrSimd {
                    sz: SimdMemSize::D64,
                    vt,
                    addr:
                        AddrMode::Offset(Reg::Sp, _)
                        | AddrMode::UnscaledOffset(Reg::Sp, _)
                        | AddrMode::PreIndex(Reg::Sp, _),
                } if arm64_is_d8_to_15(vt) => return true,
                Instr::StpSimd {
                    sz: SimdMemSize::D64,
                    vt1,
                    vt2,
                    addr: AddrMode::PreIndex(Reg::Sp, _),
                } if arm64_is_d8_to_15(vt1) && arm64_is_d8_to_15(vt2) => return true,
                _ => {}
            }
        }
        off += 4;
    }
    false
}

fn sim_block_full(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    raws: &[RawBlock],
    rb: RawBlock,
    fs0: &FrameState,
) -> Result<SimBlockResult, String> {
    let use_d64_list = atom_uses_d64_spill_list(atom);
    let local_base_off = if has_local_alloca_chunk(&cfg.chunks) {
        Some(frame_chunks_local_base_off(cfg.frame_size, &cfg.chunks))
    } else {
        None
    };
    let (undef_locs, mut ops, mut fs) = apply_block_undef_locs(cc, cfg, rb.off, fs0);
    let mut cur_off = rb.off;
    let mut rem = rb.insns_len;

    let fallthrough = |cur_off: usize,
                       undef_locs: Vec<Arm64Loc>,
                       ops: Vec<Op>,
                       fs: FrameState|
     -> Result<SimBlockResult, String> {
        let fall_blk = find_block_idx(raws, cur_off).ok_or_else(|| {
            format!("simBlock: missing fallthrough block at offset {cur_off}")
        })?;
        let end_lm = fs.loc_map.clone();
        Ok(SimBlockResult {
            undef_locs,
            ops,
            end_loc_map: end_lm.clone(),
            edge1: Some((fall_blk, end_lm, fs)),
            edge2: None,
            cond_var: None,
            is_ret: false,
            is_unreachable: false,
            tail_call: None,
            tail_call_ind: None,
            switch_data: None,
        })
    };

    for _ in 0..rb.insns_len {
        if rem == 0 {
            break;
        }
        let is_last = rem == 1;
        if let Some(r) = reloc_site_at(&atom.relocs, cur_off) {
            if r.kind == RelocKind::Jump26 {
                if !is_last {
                    return Err(format!("simBlock: non-terminal jump26 at offset {cur_off}"));
                }
                let tc = synth_tail_jump26(atom, cc_table, cc, cfg, cur_off, &fs).ok_or_else(
                    || format!("simBlock: jump26 tail call failed at offset {cur_off}"),
                )?;
                return Ok(SimBlockResult {
                    undef_locs,
                    ops,
                    end_loc_map: fs.loc_map,
                    edge1: None,
                    edge2: None,
                    cond_var: None,
                    is_ret: false,
                    is_unreachable: false,
                    tail_call: Some(tc),
                    tail_call_ind: None,
                    switch_data: None,
                });
            } else if r.kind == RelocKind::AdrpHi21
                && cfg.jump_tables_ext.iter().any(|jt| jt.off == cur_off)
            {
                if rem != 6 {
                    return Err(format!(
                        "simBlock: jump table at offset {cur_off} expected 6 remaining insns (got {rem})"
                    ));
                }
                let jt = decode_jump_table_at(atom, cfg, cur_off).ok_or_else(|| {
                    format!("simBlock: jump table decode failed at offset {cur_off}")
                })?;
                let clob_locs = [jt.tbl_loc, jt.off_loc, jt.anchor_loc, jt.tgt_loc];
                if !clob_locs
                    .iter()
                    .all(|&l| can_clobber_loc(cc, &fs.saved, fs.ret_state, l))
                {
                    return Err(format!(
                        "simBlock: jump table scratch register preserved at offset {cur_off}"
                    ));
                }
                let scrut = fs.loc_map.get(jt.idx_loc).ok_or_else(|| {
                    format!("simBlock: jump table index register missing at offset {cur_off}")
                })?;
                let post_lm = LocMap(
                    fs.loc_map
                        .0
                        .iter()
                        .copied()
                        .filter(|&(l, _)| !clob_locs.contains(&l))
                        .collect(),
                );
                let mut sw_edges = Vec::new();
                for tgt_off in jump_table_arm_offsets(&jt) {
                    let tgt_blk = find_block_idx(raws, tgt_off).ok_or_else(|| {
                        format!("simBlock: missing jump table arm block at offset {tgt_off}")
                    })?;
                    sw_edges.push((tgt_blk, post_lm.clone(), fs.clone()));
                }
                return Ok(SimBlockResult {
                    undef_locs,
                    ops,
                    end_loc_map: post_lm,
                    edge1: None,
                    edge2: None,
                    cond_var: None,
                    is_ret: false,
                    is_unreachable: false,
                    tail_call: None,
                    tail_call_ind: None,
                    switch_data: Some((scrut, sw_edges, None)),
                });
            } else if r.kind == RelocKind::AdrpHi21
                && relaxable_adrp_add_at(&atom.bytes, &atom.relocs, cur_off).is_some()
            {
                if rem < 2 {
                    return Err(format!(
                        "simBlock: truncated adrpHi21 pair at offset {cur_off}"
                    ));
                }
                let (a_ops, fs_next) = synth_adrp_add(atom, cc, cfg, cur_off, &fs).ok_or_else(
                    || format!("simBlock: adrpHi21+addLo12 failed at offset {cur_off}"),
                )?;
                ops.extend(a_ops);
                fs = fs_next;
                cur_off += 8;
                rem -= 2;
                if rem == 0 {
                    return fallthrough(cur_off, undef_locs, ops, fs);
                }
            } else if relaxable_got_pair_at(&atom.bytes, &atom.relocs, cur_off).is_some() {
                if rem < 2 {
                    return Err(format!("simBlock: truncated GOT pair at offset {cur_off}"));
                }
                let (g_ops, fs_next) = synth_got_pair(atom, cc, cfg, cur_off, &fs)
                    .ok_or_else(|| format!("simBlock: GOT pair failed at offset {cur_off}"))?;
                ops.extend(g_ops);
                fs = fs_next;
                cur_off += 8;
                rem -= 2;
                if rem == 0 {
                    return fallthrough(cur_off, undef_locs, ops, fs);
                }
            } else if tls_desc_seq_at(&atom.relocs, cur_off).is_some() {
                if rem < 4 {
                    return Err(format!(
                        "simBlock: truncated TLSDESC sequence at offset {cur_off}"
                    ));
                }
                let (t_ops, fs_next) = synth_tls_desc(atom, cc, cfg, cur_off, &fs).ok_or_else(
                    || format!("simBlock: TLSDESC sequence failed at offset {cur_off}"),
                )?;
                ops.extend(t_ops);
                fs = fs_next;
                cur_off += 16;
                rem -= 4;
                if rem == 0 {
                    return fallthrough(cur_off, undef_locs, ops, fs);
                }
            } else {
                let step = match r.kind {
                    RelocKind::AdrpHi21 => synth_single_adrp(atom, cc, cfg, cur_off, &fs),
                    RelocKind::AddLo12 => synth_single_add_lo12(atom, cc, cfg, cur_off, &fs)
                        .or_else(|| synth_standalone_reloc(atom, cc, cfg, cur_off, r, &fs)),
                    RelocKind::AdrGotPage => synth_adrp_got(atom, cc, cfg, cur_off, &fs)
                        .or_else(|| synth_single_adrp(atom, cc, cfg, cur_off, &fs)),
                    RelocKind::Ld64GotLo12Nc => synth_got_ldr(atom, cc, cfg, cur_off, &fs)
                        .or_else(|| synth_ldst_lo12_ext(atom, cc, cfg, cur_off, &fs)),
                    k if is_ldst_lo12_reloc_kind(k) => synth_ldst_lo12(atom, cc, cfg, cur_off, &fs)
                        .or_else(|| synth_ldst_lo12_ext(atom, cc, cfg, cur_off, &fs))
                        .or_else(|| synth_standalone_reloc(atom, cc, cfg, cur_off, r, &fs)),
                    _ => synth_call26(
                        atom,
                        cc_table,
                        cc,
                        cfg.frame_size,
                        cfg.max_callee_stack,
                        &cfg.callees,
                        cur_off,
                        &fs,
                    ),
                };
                let (c_ops, fs_next) = step.ok_or_else(|| {
                    format!(
                        "simBlock: relocated step ({:?}) failed at offset {cur_off}",
                        r.kind
                    )
                })?;
                ops.extend(c_ops);
                fs = fs_next;
                cur_off += 4;
                rem -= 1;
                if rem == 0 {
                    return fallthrough(cur_off, undef_locs, ops, fs);
                }
            }
        } else {
            let w = word32_le(&atom.bytes, cur_off)
                .ok_or_else(|| format!("simBlock: out-of-bounds word at offset {cur_off}"))?;
            let insn = decode(w)
                .ok_or_else(|| format!("simBlock: undecodable word at offset {cur_off}"))?;
            if is_last && is_term_insn(&insn) {
                match insn {
                    Instr::B { offset } => {
                        let tgt_off = branch_target_off(cur_off, offset);
                        let tgt_blk = find_block_idx(raws, tgt_off).ok_or_else(|| {
                            format!("simBlock: missing B target at offset {tgt_off}")
                        })?;
                        let lm = fs.loc_map.clone();
                        return Ok(SimBlockResult {
                            undef_locs,
                            ops,
                            end_loc_map: lm.clone(),
                            edge1: Some((tgt_blk, lm, fs)),
                            edge2: None,
                            cond_var: None,
                            is_ret: false,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: None,
                            switch_data: None,
                        });
                    }
                    Instr::BCond { cond, offset } => {
                        let (c_ops, cond_var) = arm64_cond_ops(cond, &fs.loc_map).ok_or_else(
                            || format!("simBlock: bCond flags missing at offset {cur_off}"),
                        )?;
                        let shifted = fs.loc_map.shift(c_ops.len());
                        let t_blk =
                            find_block_idx(raws, branch_target_off(cur_off, offset)).ok_or_else(
                                || format!("simBlock: missing bCond target at offset {cur_off}"),
                            )?;
                        let e_blk = find_block_idx(raws, cur_off + 4).ok_or_else(|| {
                            format!("simBlock: missing bCond fallthrough at offset {cur_off}")
                        })?;
                        ops.extend(c_ops);
                        return Ok(SimBlockResult {
                            undef_locs,
                            ops,
                            end_loc_map: shifted.clone(),
                            edge1: Some((t_blk, shifted.clone(), fs.clone())),
                            edge2: Some((e_blk, shifted, fs)),
                            cond_var: Some(cond_var),
                            is_ret: false,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: None,
                            switch_data: None,
                        });
                    }
                    Instr::Cbz {
                        w,
                        is_non_zero,
                        rt,
                        offset,
                    } => {
                        let (c_ops, cond_var) = arm64_cbz_ops(w, is_non_zero, rt, &fs.loc_map)
                            .ok_or_else(|| {
                                format!("simBlock: cbz reg missing at offset {cur_off}")
                            })?;
                        let shifted = fs.loc_map.shift(c_ops.len());
                        let t_blk =
                            find_block_idx(raws, branch_target_off(cur_off, offset)).ok_or_else(
                                || format!("simBlock: missing cbz target at offset {cur_off}"),
                            )?;
                        let e_blk = find_block_idx(raws, cur_off + 4).ok_or_else(|| {
                            format!("simBlock: missing cbz fallthrough at offset {cur_off}")
                        })?;
                        ops.extend(c_ops);
                        return Ok(SimBlockResult {
                            undef_locs,
                            ops,
                            end_loc_map: shifted.clone(),
                            edge1: Some((t_blk, shifted.clone(), fs.clone())),
                            edge2: Some((e_blk, shifted, fs)),
                            cond_var: Some(cond_var),
                            is_ret: false,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: None,
                            switch_data: None,
                        });
                    }
                    Instr::Tbz {
                        is_non_zero,
                        rt,
                        bit,
                        offset,
                        ..
                    } => {
                        let (c_ops, cond_var) = arm64_tbz_ops(is_non_zero, rt, bit, &fs.loc_map)
                            .ok_or_else(|| {
                                format!("simBlock: tbz reg missing at offset {cur_off}")
                            })?;
                        let shifted = fs.loc_map.shift(c_ops.len());
                        let t_blk =
                            find_block_idx(raws, branch_target_off(cur_off, offset)).ok_or_else(
                                || format!("simBlock: missing tbz target at offset {cur_off}"),
                            )?;
                        let e_blk = find_block_idx(raws, cur_off + 4).ok_or_else(|| {
                            format!("simBlock: missing tbz fallthrough at offset {cur_off}")
                        })?;
                        ops.extend(c_ops);
                        return Ok(SimBlockResult {
                            undef_locs,
                            ops,
                            end_loc_map: shifted.clone(),
                            edge1: Some((t_blk, shifted.clone(), fs.clone())),
                            edge2: Some((e_blk, shifted, fs)),
                            cond_var: Some(cond_var),
                            is_ret: false,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: None,
                            switch_data: None,
                        });
                    }
                    Instr::Ret { .. } => {
                        return Ok(SimBlockResult {
                            undef_locs,
                            ops,
                            end_loc_map: fs.loc_map,
                            edge1: None,
                            edge2: None,
                            cond_var: None,
                            is_ret: true,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: None,
                            switch_data: None,
                        });
                    }
                    Instr::Br { rn } => {
                        if let Some(jt) = cfg.jump_tables.iter().find(|jt| jt.off == cur_off) {
                            let (sw_ops, scrut_var, pushed) = if jt.is_stride {
                                let anchor_off = jt.arm_offsets.first().copied().unwrap_or(0) as i64;
                                switch_stride_ops(
                                    jt.self_sym,
                                    anchor_off,
                                    jt.shift,
                                    rn,
                                    jt.scrut_loc,
                                    &fs.loc_map,
                                )
                            } else {
                                let arm_addrs: Vec<(SymId, i64)> = jt
                                    .arm_offsets
                                    .iter()
                                    .map(|&a_off| (jt.self_sym, a_off as i64))
                                    .collect();
                                let def_addr =
                                    jt.def_offset.map(|d_off| (jt.self_sym, d_off as i64));
                                switch_table_ops(
                                    &arm_addrs,
                                    def_addr,
                                    rn,
                                    jt.scrut_loc,
                                    &fs.loc_map,
                                )
                            }
                            .ok_or_else(|| {
                                format!(
                                    "simBlock: jump-table switch ops failed at offset {cur_off}"
                                )
                            })?;
                            let shifted = fs.loc_map.shift(pushed);
                            let mut arm_edges = Vec::with_capacity(jt.arm_offsets.len());
                            for &a_off in &jt.arm_offsets {
                                let a_blk = find_block_idx(raws, a_off).ok_or_else(|| {
                                    format!("simBlock: missing switch arm block at offset {a_off}")
                                })?;
                                arm_edges.push((a_blk, shifted.clone(), fs.clone()));
                            }
                            let def_edge = match jt.def_offset {
                                None => None,
                                Some(d_off) => {
                                    let d_blk = find_block_idx(raws, d_off).ok_or_else(|| {
                                        format!(
                                            "simBlock: missing switch default block at offset {d_off}"
                                        )
                                    })?;
                                    Some((d_blk, shifted.clone(), fs.clone()))
                                }
                            };
                            ops.extend(sw_ops);
                            return Ok(SimBlockResult {
                                undef_locs,
                                ops,
                                end_loc_map: shifted,
                                edge1: None,
                                edge2: None,
                                cond_var: None,
                                is_ret: false,
                                is_unreachable: false,
                                tail_call: None,
                                tail_call_ind: None,
                                switch_data: Some((scrut_var, arm_edges, def_edge)),
                            });
                        } else {
                            let tci = synth_tail_br(cc_table, cc, cfg, cur_off, &insn, &fs)
                                .ok_or_else(|| {
                                    format!(
                                        "simBlock: br indirect tail call failed at offset {cur_off}"
                                    )
                                })?;
                            return Ok(SimBlockResult {
                                undef_locs,
                                ops,
                                end_loc_map: fs.loc_map,
                                edge1: None,
                                edge2: None,
                                cond_var: None,
                                is_ret: false,
                                is_unreachable: false,
                                tail_call: None,
                                tail_call_ind: Some(tci),
                                switch_data: None,
                            });
                        }
                    }
                    Instr::System { is_brk: true, .. } | Instr::Udf { .. } => {
                        return Ok(SimBlockResult {
                            undef_locs,
                            ops,
                            end_loc_map: fs.loc_map,
                            edge1: None,
                            edge2: None,
                            cond_var: None,
                            is_ret: false,
                            is_unreachable: true,
                            tail_call: None,
                            tail_call_ind: None,
                            switch_data: None,
                        });
                    }
                    _ => {
                        return Err(format!(
                            "simBlock: unexpected terminator at offset {cur_off}"
                        ));
                    }
                }
            } else {
                match insn {
                    Instr::Bl { offset } => {
                        let (c_ops, fs_next) =
                            synth_self_call(atom, cc_table, cc, cfg, cur_off, offset, &fs)
                                .ok_or_else(|| {
                                    format!("simBlock: self-recursive bl failed at offset {cur_off}")
                                })?;
                        ops.extend(c_ops);
                        fs = fs_next;
                        cur_off += 4;
                        rem -= 1;
                        if rem == 0 {
                            return fallthrough(cur_off, undef_locs, ops, fs);
                        }
                    }
                    Instr::Blr { .. } => {
                        let (i_ops, fs_next) =
                            synth_blr(cc_table, cc, cfg, cur_off, &insn, &fs).ok_or_else(|| {
                                format!("simBlock: blr indirect call failed at offset {cur_off}")
                            })?;
                        ops.extend(i_ops);
                        fs = fs_next;
                        cur_off += 4;
                        rem -= 1;
                        if rem == 0 {
                            return fallthrough(cur_off, undef_locs, ops, fs);
                        }
                    }
                    _ => {
                        let step = synth_self_adr(atom, cc, cfg, cur_off, &insn, &fs)
                            .or_else(|| {
                                if !use_d64_list && fs.d64_spills.is_empty() {
                                    check_arm64_atom_stp_d64_spill(&insn, &fs)
                                        .map(|fs_next| (Vec::new(), fs_next))
                                } else {
                                    None
                                }
                            })
                            .or_else(|| {
                                if !use_d64_list && fs.d64_spills.is_empty() {
                                    check_arm64_atom_ldp_d64_reload(&insn, &fs)
                                        .map(|fs_next| (Vec::new(), fs_next))
                                } else {
                                    None
                                }
                            })
                            .or_else(|| synth_no_reloc_step(cc, local_base_off, &insn, &fs));
                        let (i_ops, fs_next) = step.ok_or_else(|| {
                            format!(
                                "simBlock: unsupported instruction at offset {cur_off}: {insn:?}"
                            )
                        })?;
                        ops.extend(i_ops);
                        fs = fs_next;
                        cur_off += 4;
                        rem -= 1;
                        if rem == 0 {
                            return fallthrough(cur_off, undef_locs, ops, fs);
                        }
                    }
                }
            }
        }
    }

    Err(format!("simBlock: empty live block at offset {}", rb.off))
}

/// Number of SSA values pushed onto the De Bruijn stack by one `Op`.
pub(crate) fn op_pushes(cc_table: &[(u32, CallConvSpec)], op: &Op) -> usize {
    match op {
        Op::Pure(..)
        | Op::Undef(_)
        | Op::Load(..)
        | Op::LoadAtm(..)
        | Op::RmwAtm(..)
        | Op::CasAtm(..)
        | Op::StoreExcl(..)
        | Op::Syscall(..) => 1,
        Op::Assert(_) | Op::Store(..) | Op::StoreAtm(..) => 0,
        Op::Call(_, cc_id, _) | Op::CallInd(_, cc_id, _) => lookup_cc(cc_table, *cc_id)
            .map(|cc| cc.ret_locs.len())
            .unwrap_or(0),
        Op::IsaRaw(r, _) => arm64_raw_table(*r)
            .map(|(_, _, tys)| tys.len())
            .unwrap_or(0),
    }
}

fn init_var_to_loc(locs: &[Arm64Loc], idx: usize) -> Option<Arm64Loc> {
    if idx < locs.len() {
        Some(locs[locs.len() - 1 - idx])
    } else {
        None
    }
}

/// Exact backward liveness fixpoint over synthesized SSA blocks.
///
/// `extra_final_op_pushes`: optional per-block override for the push count of the final op in
/// `blk.ops` (e.g., `Some(3)` for CPS invoke blocks whose final op pushes `(isErr, x0, x1)`).
pub(crate) fn prune_entry_locs_by_liveness(
    cc_table: &[(u32, CallConvSpec)],
    entry_idx: BlockId,
    entry_arg_locs: &[Arm64Loc],
    dead_flags: &[bool],
    entry_locs: &[Vec<Arm64Loc>],
    fn1: &V4Fn,
    extra_final_op_pushes: Option<&[Option<usize>]>,
) -> Vec<Vec<Arm64Loc>> {
    let n = dead_flags.len();
    let mut live: Vec<Vec<Arm64Loc>> = vec![Vec::new(); n];
    let mut dep_edges: Vec<Vec<(BlockId, Arm64Loc, Arm64Loc)>> = vec![Vec::new(); n];

    for i in 0..n {
        if i == entry_idx {
            live[i] = entry_arg_locs.to_vec();
        } else if dead_flags[i] {
            live[i] = Vec::new();
        } else {
            let es_locs = &entry_locs[i];
            let blk = &fn1.blocks[i];
            let n_ops = blk.ops.len();
            let final_override = extra_final_op_pushes.and_then(|arr| arr.get(i).copied().flatten());
            let mut used: Vec<Arm64Loc> = Vec::new();
            let mut depth = 0usize;
            for (idx, op) in blk.ops.iter().enumerate() {
                for v in op_used_vars(op) {
                    if v >= depth {
                        if let Some(loc) = init_var_to_loc(es_locs, v - depth) {
                            insert_loc_sorted(loc, &mut used);
                        }
                    }
                }
                let pushed = if idx + 1 == n_ops {
                    final_override.unwrap_or_else(|| op_pushes(cc_table, op))
                } else {
                    op_pushes(cc_table, op)
                };
                depth += pushed;
            }
            let add_direct = |used: &mut Vec<Arm64Loc>, v: VarId| {
                if v >= depth {
                    if let Some(loc) = init_var_to_loc(es_locs, v - depth) {
                        insert_loc_sorted(loc, used);
                    }
                }
            };
            let mut edges: Vec<(BlockId, Arm64Loc, Arm64Loc)> = Vec::new();
            let mut add_branch_args = |tgt: BlockId, args: &[VarId]| {
                let tgt_locs = &entry_locs[tgt];
                for (&v, &tgt_loc) in args.iter().zip(tgt_locs.iter()) {
                    if v >= depth {
                        if let Some(src_loc) = init_var_to_loc(es_locs, v - depth) {
                            edges.push((tgt, tgt_loc, src_loc));
                        }
                    }
                }
            };
            match &blk.term {
                Term::Ret(vs) | Term::TailCall(_, _, vs) => {
                    for &v in vs {
                        add_direct(&mut used, v);
                    }
                }
                Term::TailCallInd(fn_ptr, _, vs) => {
                    add_direct(&mut used, *fn_ptr);
                    for &v in vs {
                        add_direct(&mut used, v);
                    }
                }
                Term::Br(tgt, args) => {
                    add_branch_args(*tgt, args);
                }
                Term::CondBr(cond, t_blk, t_args, e_blk, e_args) => {
                    add_direct(&mut used, *cond);
                    add_branch_args(*t_blk, t_args);
                    add_branch_args(*e_blk, e_args);
                }
                Term::Switch(scrut, arms, def_tgt) => {
                    add_direct(&mut used, *scrut);
                    for (tgt, args) in arms {
                        add_branch_args(*tgt, args);
                    }
                    if let Some((d_blk, d_args)) = def_tgt {
                        add_branch_args(*d_blk, d_args);
                    }
                }
                Term::Unreachable => {}
            }
            live[i] = used;
            dep_edges[i] = edges;
        }
    }

    for _ in 0..(n * 40 + 16) {
        let mut changed = false;
        for i in 0..n {
            if i != entry_idx && !dead_flags[i] {
                let mut cur = live[i].clone();
                let mut block_changed = false;
                for &(tgt, tgt_loc, src_loc) in &dep_edges[i] {
                    if live[tgt].contains(&tgt_loc) && !cur.contains(&src_loc) {
                        insert_loc_sorted(src_loc, &mut cur);
                        block_changed = true;
                        changed = true;
                    }
                }
                if block_changed {
                    live[i] = cur;
                }
            }
        }
        if !changed {
            break;
        }
    }

    live
}

#[allow(clippy::too_many_arguments)]
fn emit_fn_from_entries(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &Arm64AtomSynthConfig,
    raws: &[RawBlock],
    entries: &[EntryState],
    entry_idx: BlockId,
    stop_locs: Option<&[Arm64Loc]>,
) -> Result<(Arm64AtomHints, V4Fn), String> {
    let mut hint_blocks = Vec::with_capacity(raws.len());
    let mut v4_blocks = Vec::with_capacity(raws.len());

    for i in 0..raws.len() {
        let rb = raws[i];
        let es = &entries[i];
        if rb.dead {
            hint_blocks.push(Arm64AtomBlockHint {
                off: rb.off,
                insns_len: 0,
                entry_locs: Vec::new(),
                sp_off: es.sp_off,
                saved: es.saved.clone(),
                ret_state: es.ret_state,
                free_slots: es.free_slots.clone(),
                dead: true,
                stop: false,
                undef_locs: Vec::new(),
                d64_spills: es.d64_spills.clone(),
            });
            v4_blocks.push(V4Block {
                params: Vec::new(),
                ops: Vec::new(),
                term: Term::Unreachable,
            });
        } else if rb.stop {
            let entry_locs = LocMap::of_params(&es.locs);
            let ret_locs = stop_locs.unwrap_or(&es.locs);
            let ret_vars = entry_locs.lookup_locs_vars(ret_locs).ok_or_else(|| {
                format!(
                    "emitFn: missing stop-block return loc at block {i} (offset {})",
                    rb.off
                )
            })?;
            hint_blocks.push(Arm64AtomBlockHint {
                off: rb.off,
                insns_len: 0,
                entry_locs: entry_locs.into_entries(),
                sp_off: es.sp_off,
                saved: es.saved.clone(),
                ret_state: es.ret_state,
                free_slots: es.free_slots.clone(),
                dead: false,
                stop: true,
                undef_locs: Vec::new(),
                d64_spills: es.d64_spills.clone(),
            });
            v4_blocks.push(V4Block {
                params: es.locs.iter().map(|l| l.ty()).collect(),
                ops: Vec::new(),
                term: Term::Ret(ret_vars),
            });
        } else {
            let entry_locs = LocMap::of_params(&es.locs);
            let fs0 = FrameState {
                loc_map: entry_locs.clone(),
                sp_off: es.sp_off,
                saved: es.saved.clone(),
                ret_state: es.ret_state,
                spills: cfg.spills.clone(),
                free_slots: es.free_slots.clone(),
                d64_spills: es.d64_spills.clone(),
            };
            let res = sim_block_full(atom, cc_table, cc, cfg, raws, rb, &fs0)?;
            let term = if res.is_ret {
                let ret_vars = res
                    .end_loc_map
                    .lookup_locs_vars(&cc.ret_locs)
                    .ok_or_else(|| {
                        format!(
                            "emitFn: missing return register at block {i} (offset {})",
                            rb.off
                        )
                    })?;
                Term::Ret(ret_vars)
            } else if res.is_unreachable {
                Term::Unreachable
            } else if let Some((sym, cc_id, arg_vars)) = res.tail_call {
                Term::TailCall(sym, cc_id, arg_vars)
            } else if let Some((fn_ptr, cc_id, arg_vars)) = res.tail_call_ind {
                Term::TailCallInd(fn_ptr, cc_id, arg_vars)
            } else if let Some((scrut_var, arm_edges, def_edge)) = res.switch_data {
                let mut arms = Vec::with_capacity(arm_edges.len());
                for (a_blk, a_lm, _) in arm_edges {
                    let a_args = a_lm
                        .lookup_locs_vars(&entries[a_blk].locs)
                        .ok_or_else(|| {
                            format!(
                                "emitFn: missing switch arm arg at block {i} (offset {})",
                                rb.off
                            )
                        })?;
                    arms.push((a_blk, a_args));
                }
                let def_tgt = match def_edge {
                    None => None,
                    Some((d_blk, d_lm, _)) => {
                        let d_args = d_lm
                            .lookup_locs_vars(&entries[d_blk].locs)
                            .ok_or_else(|| {
                                format!(
                                    "emitFn: missing switch default arg at block {i} (offset {})",
                                    rb.off
                                )
                            })?;
                        Some((d_blk, d_args))
                    }
                };
                Term::Switch(scrut_var, arms, def_tgt)
            } else {
                match (res.cond_var, res.edge1, res.edge2) {
                    (Some(cond_var), Some((t_blk, t_lm, _)), Some((e_blk, e_lm, _))) => {
                        let t_args = t_lm
                            .lookup_locs_vars(&entries[t_blk].locs)
                            .ok_or_else(|| {
                                format!(
                                    "emitFn: missing condBr then arg at block {i} (offset {})",
                                    rb.off
                                )
                            })?;
                        let e_args = e_lm
                            .lookup_locs_vars(&entries[e_blk].locs)
                            .ok_or_else(|| {
                                format!(
                                    "emitFn: missing condBr else arg at block {i} (offset {})",
                                    rb.off
                                )
                            })?;
                        Term::CondBr(cond_var, t_blk, t_args, e_blk, e_args)
                    }
                    (None, Some((tgt_blk, lm, _)), None) => {
                        let args = lm
                            .lookup_locs_vars(&entries[tgt_blk].locs)
                            .ok_or_else(|| {
                                format!(
                                    "emitFn: missing br target arg at block {i} (offset {})",
                                    rb.off
                                )
                            })?;
                        Term::Br(tgt_blk, args)
                    }
                    _ => {
                        return Err(format!(
                            "emitFn: malformed edges at block {i} (offset {})",
                            rb.off
                        ));
                    }
                }
            };
            hint_blocks.push(Arm64AtomBlockHint {
                off: rb.off,
                insns_len: rb.insns_len,
                entry_locs: entry_locs.into_entries(),
                sp_off: es.sp_off,
                saved: es.saved.clone(),
                ret_state: es.ret_state,
                free_slots: es.free_slots.clone(),
                dead: false,
                stop: false,
                undef_locs: res.undef_locs,
                d64_spills: es.d64_spills.clone(),
            });
            v4_blocks.push(V4Block {
                params: es.locs.iter().map(|l| l.ty()).collect(),
                ops: res.ops,
                term,
            });
        }
    }

    let resolved_jump_tables_ext: Vec<Arm64JumpTableDesc> = cfg
        .jump_tables_ext
        .iter()
        .map(|d| {
            if let Some(jt) = decode_jump_table_at(atom, cfg, d.off) {
                let arm_blks: Option<Vec<BlockId>> = jump_table_arm_offsets(&jt)
                    .into_iter()
                    .map(|off| find_block_idx(raws, off))
                    .collect();
                if let Some(arms) = arm_blks {
                    let mut resolved = d.clone();
                    resolved.arms = arms;
                    return resolved;
                }
            }
            d.clone()
        })
        .collect();

    let hints = Arm64AtomHints {
        frame_size: cfg.frame_size,
        max_callee_stack: cfg.max_callee_stack,
        chunks: cfg.chunks.clone(),
        spills: cfg.spills.clone(),
        callees: cfg.callees.clone(),
        blocks: hint_blocks,
        data_refs: cfg.data_refs.clone(),
        got_refs: cfg.got_refs.clone(),
        ind_calls: cfg.ind_calls.clone(),
        syms: Vec::new(),
        ind_callees: cfg.ind_callees.clone(),
        jump_tables: cfg.jump_tables.clone(),
        got_pairs: cfg.got_pairs.clone(),
        tls_desc_refs: cfg.tls_desc_refs.clone(),
        tail_alloc_callees: cfg.tail_alloc_callees.clone(),
        ind_callees_ext: cfg.ind_callees_ext.clone(),
        tail_alloc_ind_callees: cfg.tail_alloc_ind_callees.clone(),
        jump_tables_ext: resolved_jump_tables_ext,
    };

    let fn_ir = V4Fn {
        cc: cfg.fn_cc,
        entry: entry_idx,
        allocas: allocas_of_chunks(&cfg.chunks, 8),
        blocks: v4_blocks,
    };

    Ok((hints, fn_ir))
}

#[allow(clippy::too_many_arguments)]
fn synth_arm64_atom_core(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cfg: &Arm64AtomSynthConfig,
    entry_off: usize,
    entry_locs: Option<&[Arm64Loc]>,
    entry_sp_off: i64,
    entry_saved: Option<&[(Arm64Loc, SavedLocState)]>,
    entry_ret_state: SavedLocState,
    entry_free_slots: Option<&[i64]>,
    stop_offsets: &[usize],
    stop_locs: Option<&[Arm64Loc]>,
) -> Result<(Arm64AtomHints, V4Fn), String> {
    let cc = lookup_cc(cc_table, cfg.fn_cc)
        .ok_or_else(|| format!("synthArm64Atom: unknown call convention {}", cfg.fn_cc))?;
    let starts = discover_block_starts_from(atom, cfg, entry_off, stop_offsets)?;
    let raws = build_raw_blocks_from(atom, cfg, &starts, stop_offsets)?;
    let entry_idx = find_block_idx(&raws, entry_off)
        .ok_or_else(|| format!("synthArm64Atom: missing entry block at offset {entry_off}"))?;
    let n = raws.len();
    let init_free_slots = match entry_free_slots {
        Some(s) => s.to_vec(),
        None => frame_chunks_init_slots(-(cfg.frame_size as i64), &cfg.chunks),
    };
    let init_saved = match entry_saved {
        Some(s) => s.to_vec(),
        None => preserved_all_in_reg(cc),
    };
    let init_locs = match entry_locs {
        Some(l) => l.to_vec(),
        None => cc.arg_locs.clone(),
    };

    let mut entries_opt: Vec<Option<EntryState>> = vec![None; n];
    entries_opt[entry_idx] = Some(EntryState {
        locs: init_locs,
        sp_off: entry_sp_off,
        saved: init_saved,
        ret_state: entry_ret_state,
        free_slots: init_free_slots,
        d64_spills: Vec::new(),
    });

    let mut work: Vec<BlockId> = vec![entry_idx];
    let max_iters = n * 64 + 64;
    for _ in 0..max_iters {
        if work.is_empty() {
            break;
        }
        let b = work.remove(0);
        let rb = raws[b];
        if rb.dead || rb.stop {
            continue;
        }
        let Some(es) = entries_opt[b].clone() else {
            continue;
        };
        let fs0 = FrameState {
            loc_map: LocMap::of_params(&es.locs),
            sp_off: es.sp_off,
            saved: es.saved,
            ret_state: es.ret_state,
            spills: cfg.spills.clone(),
            free_slots: es.free_slots,
            d64_spills: es.d64_spills,
        };
        let res = sim_block_full(atom, cc_table, cc, cfg, &raws, rb, &fs0)?;

        let mut edges_to_process: Vec<SimEdge> = Vec::new();
        if let Some(e1) = res.edge1 {
            edges_to_process.push(e1);
        }
        if let Some(e2) = res.edge2 {
            edges_to_process.push(e2);
        }
        if let Some((_, arm_edges, def_edge)) = res.switch_data {
            edges_to_process.extend(arm_edges);
            if let Some(de) = def_edge {
                edges_to_process.push(de);
            }
        }

        for (tgt, lm, fs_end) in edges_to_process {
            let tgt_rb = raws[tgt];
            let out_locs = if tgt_rb.dead {
                Vec::new()
            } else {
                lm.defined_locs_sorted()
            };
            match &mut entries_opt[tgt] {
                None => {
                    entries_opt[tgt] = Some(EntryState {
                        locs: out_locs,
                        sp_off: fs_end.sp_off,
                        saved: fs_end.saved,
                        ret_state: fs_end.ret_state,
                        free_slots: fs_end.free_slots,
                        d64_spills: fs_end.d64_spills,
                    });
                    if !(tgt_rb.dead || tgt_rb.stop) {
                        work.insert(0, tgt);
                    }
                }
                Some(cur_es) => {
                    if cur_es.sp_off != fs_end.sp_off
                        || cur_es.saved != fs_end.saved
                        || cur_es.ret_state != fs_end.ret_state
                        || !perm_slots(&cur_es.free_slots, &fs_end.free_slots)
                        || !perm_d64_spills(&cur_es.d64_spills, &fs_end.d64_spills)
                    {
                        return Err(format!(
                            "synthArm64Atom: mismatched stack/saved state at block {tgt} (offset {})",
                            tgt_rb.off
                        ));
                    }
                    if !tgt_rb.dead {
                        let inter: Vec<Arm64Loc> = cur_es
                            .locs
                            .iter()
                            .copied()
                            .filter(|l| out_locs.contains(l))
                            .collect();
                        if inter.len() < cur_es.locs.len() {
                            cur_es.locs = inter;
                            if !tgt_rb.stop {
                                work.insert(0, tgt);
                            }
                        }
                    }
                }
            }
        }
    }

    let mut full_entries = Vec::with_capacity(n);
    for (i, opt) in entries_opt.into_iter().enumerate() {
        match opt {
            Some(es) => full_entries.push(es),
            None => {
                return Err(format!(
                    "synthArm64Atom: unreachable block {i} at offset {}",
                    raws[i].off
                ));
            }
        }
    }

    // Pass 1: emit with full defined locations
    let (_hints1, fn1_full) =
        emit_fn_from_entries(atom, cc_table, cc, cfg, &raws, &full_entries, entry_idx, stop_locs)?;

    // Pass 2: prune non-entry block params via exact backward liveness
    let dead_flags: Vec<bool> = raws.iter().map(|rb| rb.dead).collect();
    let entry_loc_lists: Vec<Vec<Arm64Loc>> = full_entries.iter().map(|e| e.locs.clone()).collect();
    let pruned_locs = prune_entry_locs_by_liveness(
        cc_table,
        entry_idx,
        &full_entries[entry_idx].locs,
        &dead_flags,
        &entry_loc_lists,
        &fn1_full,
        None,
    );
    let mut pruned_entries = full_entries;
    for (es, locs) in pruned_entries.iter_mut().zip(pruned_locs) {
        es.locs = locs;
    }

    emit_fn_from_entries(
        atom,
        cc_table,
        cc,
        cfg,
        &raws,
        &pruned_entries,
        entry_idx,
        stop_locs,
    )
}

// ============================================================================
// 9. Public Entry Points
// ============================================================================

/// Synthesize `(Arm64AtomHints, l1Fn)` for `atom` under `cc_table` and `cfg`, matching
/// `ProofLib.Arm64.V4.synthArm64Atom`.
pub fn synth_arm64_atom(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cfg: &Arm64AtomSynthConfig,
) -> Result<(Arm64AtomHints, V4Fn), String> {
    synth_arm64_atom_core(
        atom,
        cc_table,
        cfg,
        0,
        None,
        0,
        None,
        SavedLocState::InReg,
        None,
        &[],
        None,
    )
}

/// Synthesize `(Arm64AtomHints, l1Fn, l2Fn)` for `atom`, raising `l1Fn` through canonical L2
/// passes under `l2_hints`, matching `ProofLib.Arm64.V4.synthArm64AtomL2`.
pub fn synth_arm64_atom_l2(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cfg: &Arm64AtomSynthConfig,
    l2_hints: &L2Hints,
) -> Result<(Arm64AtomHints, V4Fn, V4Fn), String> {
    let (hints, l1_fn) = synth_arm64_atom(atom, cc_table, cfg)?;
    let l2_fn = raise_fn(LeakModel::Erased, &l1_fn, l2_hints);
    Ok((hints, l1_fn, l2_fn))
}

/// Synthesize `(Arm64AtomHints, l1Fn)` for a mid-atom segment starting at `entry_off` and
/// optionally terminating at `stop_offsets`, matching `ProofLib.Arm64.V4.synthArm64AtomSegment`.
#[allow(clippy::too_many_arguments)]
pub fn synth_arm64_atom_segment(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cfg: &Arm64AtomSynthConfig,
    entry_off: usize,
    entry_locs: Option<&[Arm64Loc]>,
    entry_sp_off: i64,
    entry_saved: Option<&[(Arm64Loc, SavedLocState)]>,
    entry_ret_state: SavedLocState,
    entry_free_slots: Option<&[i64]>,
    stop_offsets: &[usize],
    stop_locs: Option<&[Arm64Loc]>,
) -> Result<(Arm64AtomHints, V4Fn), String> {
    synth_arm64_atom_core(
        atom,
        cc_table,
        cfg,
        entry_off,
        entry_locs,
        entry_sp_off,
        entry_saved,
        entry_ret_state,
        entry_free_slots,
        stop_offsets,
        stop_locs,
    )
}

// ============================================================================
// 10. Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::atoms::parse_atoms_str;
    use crate::v4_synth::ir::AbiFlavor;

    fn words_to_bytes(words: &[u32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(words.len() * 4);
        for &w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    #[test]
    fn leaf_function_mov_add_ret_and_l2_raise() {
        // add x0, x0, x1  => 0x8b010000
        // add x0, x0, #5  => 0x91001400
        // ret             => 0xd65f03c0
        let atom = SynthAtom {
            id: AtomId::new("alpha.o", 0),
            bytes: words_to_bytes(&[0x8b01_0000, 0x9100_1400, 0xd65f_03c0]),
            relocs: vec![],
        };
        let cc_table = vec![(
            0u32,
            CallConvSpec::aapcs64(vec![Arm64Loc::X(0), Arm64Loc::X(1)], vec![Arm64Loc::X(0)]),
        )];
        let cfg = Arm64AtomSynthConfig {
            fn_cc: 0,
            frame_size: 0,
            max_callee_stack: 0,
            chunks: vec![],
            ..Default::default()
        };
        let (hints, l1_fn, l2_fn) =
            synth_arm64_atom_l2(&atom, &cc_table, &cfg, &L2Hints::default()).unwrap();
        assert_eq!(hints.blocks.len(), 1);
        assert_eq!(hints.blocks[0].off, 0);
        assert_eq!(hints.blocks[0].insns_len, 3);
        // Entry locs: [X(0), X(1)] -> LocMap::of_params => [(X(1), 0), (X(0), 1)]
        assert_eq!(
            hints.blocks[0].entry_locs,
            vec![(Arm64Loc::X(1), 0), (Arm64Loc::X(0), 1)]
        );
        assert_eq!(l1_fn.blocks.len(), 1);
        assert_eq!(
            l1_fn.blocks[0].ops,
            vec![
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![1, 0]),
                Op::Pure(CorePureOp::Const(W::W64, 5), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![1, 0]),
            ]
        );
        assert_eq!(l1_fn.blocks[0].term, Term::Ret(vec![0]));
        assert_eq!(l2_fn.blocks.len(), 1);
        assert_eq!(l2_fn.blocks[0].term, Term::Ret(vec![0]));
    }

    #[test]
    fn prologue_epilogue_saved_alloca_call26_and_tail_alloc_callee() {
        // Frame: 48 bytes = [LocalAlloca(0, 32), Saved (x29 @ -16), Saved (x30 @ -8)]
        // 0x00: sub sp, sp, #48            => 0xd100c3ff
        // 0x04: stp x29, x30, [sp, #32]    => 0xa9027bfd
        // 0x08: str x0, [sp, #8]           => 0xf90007e0  (localAlloca 0 + 8)
        // 0x0c: bl helper                  => 0x94000000  (Call26 reloc)
        // 0x10: ldr x1, [sp, #8]           => 0xf94007e1  (localAlloca 0 + 8)
        // 0x14: add x0, x0, x1             => 0x8b010000
        // 0x18: ldp x29, x30, [sp, #32]    => 0xa9427bfd
        // 0x1c: add sp, sp, #48            => 0x9100c3ff
        // 0x20: b tail_fn                  => 0x14000000  (Jump26 reloc)
        let helper_target = TargetRef::Sym {
            name: "widget_helper".to_string(),
            weak: false,
        };
        let tail_target = TargetRef::Sym {
            name: "widget_tail".to_string(),
            weak: false,
        };
        let atom = SynthAtom {
            id: AtomId::new("widget.o", 1),
            bytes: words_to_bytes(&[
                0xd100_c3ff,
                0xa902_7bfd,
                0xf900_07e0,
                0x9400_0000,
                0xf940_07e1,
                0x8b01_0000,
                0xa942_7bfd,
                0x9100_c3ff,
                0x1400_0000,
            ]),
            relocs: vec![
                RelocSite {
                    offset: 0x0c,
                    kind: RelocKind::Call26,
                    target: helper_target.clone(),
                    addend: 0,
                },
                RelocSite {
                    offset: 0x20,
                    kind: RelocKind::Jump26,
                    target: tail_target.clone(),
                    addend: 0,
                },
            ],
        };
        let cc1 = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let cc_table = vec![(0u32, cc1)];
        let cfg = Arm64AtomSynthConfig {
            fn_cc: 0,
            frame_size: 48,
            max_callee_stack: 64,
            chunks: vec![
                FrameChunk::LocalAlloca { slot: 0, size: 32 },
                FrameChunk::Saved,
                FrameChunk::Saved,
            ],
            callees: vec![Arm64AtomCalleeDesc {
                sym: 1,
                target: helper_target,
                addend: 0,
                cc_id: 0,
                stack_need: 16,
                flavor: AbiFlavor::Sysv,
                preserve_d_regs: vec![],
            }],
            tail_alloc_callees: vec![Arm64AtomCalleeDesc {
                sym: 2,
                target: tail_target,
                addend: 0,
                cc_id: 0,
                stack_need: 32,
                flavor: AbiFlavor::Sysv,
                preserve_d_regs: vec![],
            }],
            ..Default::default()
        };

        let (hints, l1_fn) = synth_arm64_atom(&atom, &cc_table, &cfg).unwrap();
        assert_eq!(l1_fn.allocas, vec![AllocaSlot { size: 32, align: 8 }]);
        assert_eq!(hints.blocks.len(), 1);
        assert_eq!(hints.blocks[0].free_slots, vec![-16, -8]);
        let ops = &l1_fn.blocks[0].ops;
        assert!(ops.contains(&Op::Pure(CorePureOp::AllocaAddr(0, 8), vec![])));
        assert!(ops.iter().any(|o| matches!(o, Op::Call(1, 0, _))));
        assert_eq!(l1_fn.blocks[0].term, Term::TailCall(2, 0, vec![0]));
    }

    #[test]
    fn jump_table_ext_ind_callees_ext_data_refs_fp64_islands_and_dead_offsets() {
        // Test 6-insn jumpTablesExt + dataRefs (ADRP+ADD) + indCalleesExt (BLR) +
        // FP64 raw islands (FMOV D<-X, UCVTF D<-X, FMUL D, FNEG D, FMOV X<-D) + deadOffsets.
        //
        // 0x00: sub sp, sp, #16                => 0xd10043ff
        // 0x04: stp x29, x30, [sp]             => 0xa9007bfd
        // 0x08: cbz x0, #0x40 (dead @ 0x48)    => 0xb4000200
        // 0x0c: adrp x8, tbl                   => 0x90000008 (AdrpHi21)
        // 0x10: add x8, x8, :lo12:tbl          => 0x91000108 (AddLo12)
        // 0x14: ldrh w9, [x8, w0, uxtw #1]     => 0x78605909
        // 0x18: adr x10, #0xc (anchor=0x24)    => 0x1000006a
        // 0x1c: add x10, x10, w9, sxth #2      => 0x8b29a94a
        // 0x20: br x10                         => 0xd61f0140
        //
        // Arm 0 (anchor + (0 << 2) = 0x24):
        // 0x24: adrp x9, g_data                => 0x90000009 (AdrpHi21)
        // 0x28: add x9, x9, :lo12:g_data       => 0x91000129 (AddLo12)
        // 0x2c: blr x1                         => 0xd63f0020 (indCalleesExt)
        // 0x30: b #0x10 (-> 0x40)              => 0x14000004
        //
        // Arm 1 (anchor + (4 << 2) = 0x34):
        // 0x34: ucvtf d0, x0                   => 0x9e630000 (RawId 0x11f)
        // 0x38: fmul d0, d0, d0                => 0x1e600800 (RawId 0x121)
        // 0x3c: fneg d0, d0                    => 0x1e614000 (RawId 0x119)
        //       (fallthrough to 0x40)
        //
        // Wait: 0x3c falls through to 0x40, let's put fmov x0, d0 at 0x40? No, arm0 jumps to 0x40
        // where x0 is defined and d0 is NOT defined in arm0; so put fmov x0, d0 at 0x40 inside arm1
        // and epilogue at 0x44, dead block at 0x50!
        //
        // Let's lay out exact offsets:
        // 0x00: sub sp, sp, #16                => 0xd10043ff
        // 0x04: stp x29, x30, [sp]             => 0xa9007bfd
        // 0x08: cbz x0, +0x48 (dead @ 0x50)    => imm19 = 0x48/4 = 18 => 0xb4000240
        // 0x0c: adrp x8, tbl                   => 0x90000008
        // 0x10: add x8, x8, :lo12:tbl          => 0x91000108
        // 0x14: ldrh w9, [x8, w0, uxtw #1]     => 0x78605909
        // 0x18: adr x10, #0xc (anchor=0x24)    => 0x1000006a
        // 0x1c: add x10, x10, w9, sxth #2      => 0x8b29a94a
        // 0x20: br x10                         => 0xd61f0140
        //
        // Arm 0 @ 0x24 (entry = 0):
        // 0x24: adrp x0, g_data                => 0x90000000
        // 0x28: add x0, x0, :lo12:g_data       => 0x91000000
        // 0x2c: blr x1                         => 0xd63f0020
        // 0x30: b +0x14 (-> 0x44)              => imm26 = 5 => 0x14000005
        //
        // Arm 1 @ 0x34 (entry = 4, 0x24 + 4*4 = 0x34):
        // 0x34: ucvtf d0, x0                   => 0x9e630000 (RawId 0x11f)
        // 0x38: fmul d0, d0, d0                => 0x1e600800 (RawId 0x121)
        // 0x3c: fneg d0, d0                    => 0x1e614000 (RawId 0x119)
        // 0x40: fmov x0, d0                    => 0x9e660000 (RawId 0x111)
        //
        // Join / Epilogue @ 0x44:
        // 0x44: ldp x29, x30, [sp]             => 0xa9407bfd
        // 0x48: add sp, sp, #16                => 0x910043ff
        // 0x4c: ret                            => 0xd65f03c0
        //
        // Dead cold block @ 0x50:
        // 0x50: brk #1                         => 0xd4200020
        let tbl_target = TargetRef::Sym {
            name: ".rodata.jt".to_string(),
            weak: false,
        };
        let data_target = TargetRef::Sym {
            name: "g_data".to_string(),
            weak: false,
        };
        let atom = SynthAtom {
            id: AtomId::new("dispatch.o", 0),
            bytes: words_to_bytes(&[
                0xd100_43ff, // 0x00
                0xa900_7bfd, // 0x04
                0xb400_0240, // 0x08: cbz x0, #0x48 (-> 0x50)
                0x9000_0008, // 0x0c: adrp x8, tbl
                0x9100_0108, // 0x10: add x8, x8, :lo12:tbl
                0x7860_5909, // 0x14: ldrh w9, [x8, w0, uxtw #1]
                0x1000_006a, // 0x18: adr x10, #0xc (anchor = 0x24)
                0x8b29_a94a, // 0x1c: add x10, x10, w9, sxth #2
                0xd61f_0140, // 0x20: br x10
                0x9000_0000, // 0x24: adrp x0, g_data
                0x9100_0000, // 0x28: add x0, x0, :lo12:g_data
                0xd63f_0020, // 0x2c: blr x1
                0x1400_0005, // 0x30: b #0x14 (-> 0x44)
                0x9e63_0000, // 0x34: ucvtf d0, x0
                0x1e60_0800, // 0x38: fmul d0, d0, d0
                0x1e61_4000, // 0x3c: fneg d0, d0
                0x9e66_0000, // 0x40: fmov x0, d0
                0xa940_7bfd, // 0x44: ldp x29, x30, [sp]
                0x9100_43ff, // 0x48: add sp, sp, #16
                0xd65f_03c0, // 0x4c: ret
                0xd420_0020, // 0x50: brk #1
            ]),
            relocs: vec![
                RelocSite {
                    offset: 0x0c,
                    kind: RelocKind::AdrpHi21,
                    target: tbl_target.clone(),
                    addend: 0,
                },
                RelocSite {
                    offset: 0x10,
                    kind: RelocKind::AddLo12,
                    target: tbl_target.clone(),
                    addend: 0,
                },
                RelocSite {
                    offset: 0x24,
                    kind: RelocKind::AdrpHi21,
                    target: data_target.clone(),
                    addend: 0,
                },
                RelocSite {
                    offset: 0x28,
                    kind: RelocKind::AddLo12,
                    target: data_target.clone(),
                    addend: 0,
                },
            ],
        };
        let cc_fn = CallConvSpec::aapcs64(vec![Arm64Loc::X(0), Arm64Loc::X(1)], vec![Arm64Loc::X(0)]);
        let cc_cb = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let cc_table = vec![(0u32, cc_fn), (1u32, cc_cb)];
        let cfg = Arm64AtomSynthConfig {
            fn_cc: 0,
            frame_size: 16,
            max_callee_stack: 32,
            chunks: vec![FrameChunk::Saved, FrameChunk::Saved],
            data_refs: vec![
                Arm64DataRefDesc {
                    sym: 10,
                    target: tbl_target,
                    addend: 0,
                    sym_addend: 0,
                },
                Arm64DataRefDesc {
                    sym: 11,
                    target: data_target,
                    addend: 0,
                    sym_addend: 0,
                },
            ],
            ind_callees_ext: vec![Arm64IndCalleeDesc {
                off: 0x2c,
                cc_id: 1,
                stack_need: 16,
                flavor: AbiFlavor::Sysv,
            }],
            jump_tables_ext: vec![Arm64JumpTableDesc {
                off: 0x0c,
                tbl_sym: 10,
                tbl_addend: 0,
                entries: vec![0, 4],
                arms: vec![],
            }],
            dead_offsets: vec![0x50],
            ..Default::default()
        };

        let (hints, l1_fn) = synth_arm64_atom(&atom, &cc_table, &cfg).unwrap();
        // Blocks at offsets: 0x00, 0x0c, 0x24, 0x34, 0x44, 0x50
        let offs: Vec<usize> = hints.blocks.iter().map(|b| b.off).collect();
        assert_eq!(offs, vec![0x00, 0x0c, 0x24, 0x34, 0x44, 0x50]);
        // Resolved jumpTablesExt arms point to block 2 (0x24) and block 3 (0x34).
        assert_eq!(hints.jump_tables_ext[0].arms, vec![2, 3]);
        assert!(matches!(l1_fn.blocks[1].term, Term::Switch(_, ref arms, None) if arms.len() == 2));
        // Arm 0 has SymAddr(11, 0) + CallInd
        assert!(
            l1_fn.blocks[2]
                .ops
                .contains(&Op::Pure(CorePureOp::SymAddr(11, 0), vec![]))
        );
        assert!(
            l1_fn.blocks[2]
                .ops
                .iter()
                .any(|o| matches!(o, Op::CallInd(_, 1, _)))
        );
        // Arm 1 has FP64 raw islands: 0x11f (UCVTF), 0x121 (FMUL), 0x119 (FNEG), 0x111 (FMOV X<-D)
        let raw_ids: Vec<RawId> = l1_fn.blocks[3]
            .ops
            .iter()
            .filter_map(|o| match o {
                Op::IsaRaw(id, _) => Some(*id),
                _ => None,
            })
            .collect();
        assert_eq!(raw_ids, vec![0x11f, 0x121, 0x119, 0x111]);
        // Dead block 5 @ 0x50
        assert!(hints.blocks[5].dead);
        assert_eq!(l1_fn.blocks[5].term, Term::Unreachable);
    }

    #[test]
    fn parsed_atom_fixture_and_mask_dead_calls_roundtrip() {
        // Self-contained `*Atoms.lean` snippet exercising `parse_atoms_str`,
        // `SynthAtom::from_parsed_atom`, `mask_dead_calls_atom`, and `synth_arm64_atom_l2`.
        let lean_src = r#"
@[expose] def alpha_fnAtom : AtomSep.ObjLink.CodeAtom := {
  id := { unit := "alpha.o", idx := 0 }
  debugName := ".text.alpha_fn"
  align := 4
  bytes := [
    0x3f#8, 0x00#8, 0x00#8, 0xf1#8,
    0x60#8, 0x00#8, 0x00#8, 0x54#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ]
  relocs := [
    { offset := 0x10, kind := .call26, target := .sym "cold_panic" false, addend := 0 }
  ]
}
"#;
        // 0x00: subs xzr, x0, #0   (0xf100001f -> wait, 0xf100003f is cmp x1, #0; let's check:
        //       0x3f, 0x00, 0x00, 0xf1 = 0xf100_003f = subs xzr, x1, #0)
        // 0x04: b.eq +0xc (-> 0x10) (0x54000060)
        // 0x08: add x0, x0, #1      (0x91000400)
        // 0x0c: ret                 (0xd65f03c0)
        // 0x10: bl cold_panic       (0x94000000, dead!)
        let parsed = parse_atoms_str(lean_src).unwrap();
        assert_eq!(parsed.len(), 1);
        let atom = SynthAtom::from_parsed_atom(
            &parsed[0],
            AtomId::new("alpha.o", 0),
            Path::new("."),
            &HashMap::new(),
        )
        .unwrap();
        let masked = atom.mask_dead_calls_atom(&[0x10]);
        assert_eq!(
            masked.relocs[0].target,
            TargetRef::Sym {
                name: "__dead_0010".to_string(),
                weak: true
            }
        );
        let cc_table = vec![(
            0u32,
            CallConvSpec::aapcs64(vec![Arm64Loc::X(0), Arm64Loc::X(1)], vec![Arm64Loc::X(0)]),
        )];
        let cfg = Arm64AtomSynthConfig {
            fn_cc: 0,
            frame_size: 0,
            max_callee_stack: 0,
            chunks: vec![],
            dead_offsets: vec![0x10],
            ..Default::default()
        };
        let (hints, l1_fn, l2_fn) =
            synth_arm64_atom_l2(&masked, &cc_table, &cfg, &L2Hints::default()).unwrap();
        assert_eq!(hints.blocks.len(), 3);
        assert_eq!(hints.blocks[0].off, 0x00);
        assert_eq!(hints.blocks[1].off, 0x08);
        assert_eq!(hints.blocks[2].off, 0x10);
        assert!(hints.blocks[2].dead);
        // Liveness pruning on block 1 (0x08) keeps only X(0), dropping unused X(1) and flags!
        assert_eq!(hints.blocks[1].entry_locs, vec![(Arm64Loc::X(0), 0)]);
        assert_eq!(l1_fn.blocks[1].params, vec![Ty::Int(W::W64)]);
        // L2 fused `subs xzr, x1, #0; b.eq` into a single `cmp .eq` in block 0!
        assert!(
            l2_fn.blocks[0]
                .ops
                .iter()
                .any(|o| matches!(o, Op::Pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), _)))
        );
        assert_eq!(l2_fn.blocks[2].term, Term::Unreachable);
    }

    #[test]
    fn d64_spills_preserve_d_regs_svc_gap_ccmp_csel_and_bitfield() {
        // 0x00: sub sp, sp, #32                => 0xd10083ff
        // 0x04: stp x29, x30, [sp, #16]        => 0xa9017bfd
        // 0x08: stp d8, d9, [sp]               => 0x6d0027e8 (D8..D15 pair spill)
        // 0x0c: fmov d8, x0                    => 0x9e670008 (RawId 0x114)
        // 0x10: bl helper                      => 0x94000000 (Call26 with preserve_d_regs: [8])
        // 0x14: fmov x1, d8                    => 0x9e660101 (RawId 0x111)
        // 0x18: subs xzr, x0, x1               => 0xeb01001f
        // 0x1c: ccmp x0, #0, #4, ne            => 0xfa401804
        // 0x20: csel x0, x0, x1, eq            => 0x9a810000
        // 0x24: lsr x0, x0, #3 (UBFM 64, 3, 63)=> 0xd343fc00
        // 0x28: mov x8, #64                    => 0xd2800808
        // 0x2c: mov x2, #1                     => 0xd2800022 (x1 defined, x2 defined; gap in x3..x5? no, x0,x1,x2 contiguous; let's define x3 to trigger gap!)
        //       Actually mov x3, #1            => 0xd2800023 (x0,x1 defined, x2 missing, x3 defined -> gap-binding!)
        // 0x30: svc #0                         => 0xd4000001
        // 0x34: ldp d8, d9, [sp]               => 0x6d4027e8
        // 0x38: ldp x29, x30, [sp, #16]        => 0xa9417bfd
        // 0x3c: add sp, sp, #32                => 0x910083ff
        // 0x40: ret                            => 0xd65f03c0
        let helper_target = TargetRef::Sym {
            name: "alpha_callee".to_string(),
            weak: false,
        };
        let atom = SynthAtom {
            id: AtomId::new("beta.o", 2),
            bytes: words_to_bytes(&[
                0xd100_83ff, // 0x00: sub sp, sp, #32
                0xa901_7bfd, // 0x04: stp x29, x30, [sp, #16]
                0x6d00_27e8, // 0x08: stp d8, d9, [sp]
                0x9e67_0008, // 0x0c: fmov d8, x0
                0x9400_0000, // 0x10: bl helper
                0x9e66_0101, // 0x14: fmov x1, d8
                0xeb01_001f, // 0x18: subs xzr, x0, x1
                0xfa40_1804, // 0x1c: ccmp x0, #0, #4, ne
                0x9a81_0000, // 0x20: csel x0, x0, x1, eq
                0xd343_fc00, // 0x24: lsr x0, x0, #3
                0xd280_0808, // 0x28: mov x8, #64
                0xd280_0023, // 0x2c: mov x3, #1 (leaves x2 undef -> gap-binding!)
                0xd400_0001, // 0x30: svc #0
                0x6d40_27e8, // 0x34: ldp d8, d9, [sp]
                0xa941_7bfd, // 0x38: ldp x29, x30, [sp, #16]
                0x9100_83ff, // 0x3c: add sp, sp, #32
                0xd65f_03c0, // 0x40: ret
            ]),
            relocs: vec![RelocSite {
                offset: 0x10,
                kind: RelocKind::Call26,
                target: helper_target.clone(),
                addend: 0,
            }],
        };
        let cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let cc_table = vec![(0u32, cc)];
        let cfg = Arm64AtomSynthConfig {
            fn_cc: 0,
            frame_size: 32,
            max_callee_stack: 32,
            chunks: vec![
                FrameChunk::Saved,
                FrameChunk::Saved,
                FrameChunk::Saved,
                FrameChunk::Saved,
            ],
            callees: vec![Arm64AtomCalleeDesc {
                sym: 1,
                target: helper_target,
                addend: 0,
                cc_id: 0,
                stack_need: 16,
                flavor: AbiFlavor::Sysv,
                preserve_d_regs: vec![8],
            }],
            ..Default::default()
        };
        let (hints, l1_fn) = synth_arm64_atom(&atom, &cc_table, &cfg).unwrap();
        assert_eq!(hints.blocks.len(), 1);
        let ops = &l1_fn.blocks[0].ops;
        // Must contain trailing 0x118 preserveLow64 op right after Call
        assert!(ops.iter().any(|o| matches!(o, Op::IsaRaw(0x118, _))));
        // Must contain gap-binding Undef + 6-arg Syscall
        assert!(ops.iter().any(|o| matches!(o, Op::Undef(Ty::Int(W::W64)))));
        assert!(
            ops.iter()
                .any(|o| matches!(o, Op::Syscall(_, args) if args.len() == 6))
        );
        // Must contain Select for CCMP & CSEL and Lshr for UBFM
        assert!(
            ops.iter()
                .any(|o| matches!(o, Op::Pure(CorePureOp::Select(Ty::Int(W::W64)), _)))
        );
        assert!(
            ops.iter()
                .any(|o| matches!(o, Op::Pure(CorePureOp::Bin(BinOp::Lshr, W::W64), _)))
        );
        assert_eq!(l1_fn.blocks[0].term, Term::Ret(vec![0]));
    }

    #[test]
    fn mixed_str_and_stp_d64_spills_route_all_through_d64_spills() {
        // When an atom uses STR D10 alongside STP D9, D8 (so `atom_uses_d64_spill_list`
        // is true), all D8..D15 spills must go through `d64_spills` rather than splitting
        // STP into `saved` and STR into `d64_spills`, matching `Arm64AtomBridge`.
        // 0x00: str d10, [sp, #-32]!     => 0xfc1e0fea
        // 0x04: stp d9, d8, [sp, #16]    => 0x6d0123e9
        // 0x08: add x0, x0, #1           => 0x91000400
        // 0x0c: ldp d9, d8, [sp, #16]    => 0x6d4123e9
        // 0x10: ldr d10, [sp], #32       => 0xfc4207ea
        // 0x14: ret                      => 0xd65f03c0
        let atom = SynthAtom {
            id: AtomId::new("widget.o", 1),
            bytes: words_to_bytes(&[
                0xfc1e_0fea,
                0x6d01_23e9,
                0x9100_0400,
                0x6d41_23e9,
                0xfc42_07ea,
                0xd65f_03c0,
            ]),
            relocs: vec![],
        };
        let cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let cc_table = vec![(0u32, cc)];
        let cfg = Arm64AtomSynthConfig {
            fn_cc: 0,
            frame_size: 32,
            max_callee_stack: 0,
            chunks: vec![
                FrameChunk::Saved,
                FrameChunk::Pad(8),
                FrameChunk::Saved,
                FrameChunk::Saved,
            ],
            ..Default::default()
        };
        let (hints, l1_fn) = synth_arm64_atom(&atom, &cc_table, &cfg).unwrap();
        assert_eq!(hints.blocks.len(), 1);
        assert_eq!(l1_fn.blocks[0].term, Term::Ret(vec![0]));
        // None of v8/v9/v10 should be misclassified into `saved` with Spilled.
        assert!(
            !hints.blocks[0]
                .saved
                .iter()
                .any(|(loc, st)| matches!(loc, Arm64Loc::V(8..=10))
                    && matches!(st, SavedLocState::Spilled { .. }))
        );
    }

    #[test]
    fn frame_ptr_setup_without_local_alloca_emits_zero_ops() {
        // Without a LocalAlloca chunk, `mov x29, sp` (`add x29, sp, #0`) after spilling
        // x29/x30 must match `checkArm64FramePtrSetup` (0 ops) rather than `AllocaAddr`.
        // 0x00: stp x29, x30, [sp, #-16]!  => 0xa9bf7bfd
        // 0x04: mov x29, sp                => 0x910003fd
        // 0x08: add x0, x0, #1             => 0x91000400
        // 0x0c: ldp x29, x30, [sp], #16    => 0xa8c17bfd
        // 0x10: ret                        => 0xd65f03c0
        let atom = SynthAtom {
            id: AtomId::new("widget.o", 2),
            bytes: words_to_bytes(&[
                0xa9bf_7bfd,
                0x9100_03fd,
                0x9100_0400,
                0xa8c1_7bfd,
                0xd65f_03c0,
            ]),
            relocs: vec![],
        };
        let cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let cc_table = vec![(0u32, cc)];
        let cfg = Arm64AtomSynthConfig {
            fn_cc: 0,
            frame_size: 16,
            max_callee_stack: 0,
            chunks: vec![FrameChunk::Saved, FrameChunk::Saved],
            ..Default::default()
        };
        let (_hints, l1_fn) = synth_arm64_atom(&atom, &cc_table, &cfg).unwrap();
        assert!(l1_fn.allocas.is_empty());
        assert!(
            !l1_fn.blocks[0]
                .ops
                .iter()
                .any(|o| matches!(o, Op::Pure(CorePureOp::AllocaAddr(..), _)))
        );
    }

    #[test]
    fn scalar_fp_f32_f64_raw_classify_and_table_coverage() {
        let cases: &[(&str, u32, RawId, usize, usize)] = &[
            // (label, word, expected_raw_id, in_locs.len, out_locs.len)
            ("fmov s0, #1.0", 0x1e2e_1000, 0xe70, 0, 1),
            ("fmov d1, #2.0", 0x1e60_1001, 0xf00, 0, 1),
            ("fmov s2, wzr", 0x1e27_03e2, 0x127, 0, 1),
            ("fmov d3, xzr", 0x9e67_03e3, 0x127, 0, 1),
            ("fmov v3.d[1], xzr", 0x9eaf_03e3, 0x128, 1, 1),
            ("fabs s0, s0", 0x1e20_c000, 0x129, 1, 1),
            ("fabs d0, d0", 0x1e60_c000, 0x12a, 1, 1),
            ("fsqrt s0, s0", 0x1e21_c000, 0x12b, 1, 1),
            ("fsqrt d0, d0", 0x1e61_c000, 8, 1, 1),
            ("fcvt d0, s0", 0x1e22_c000, 0x12c, 1, 1),
            ("fcvt s0, d0", 0x1e62_4000, 0x12d, 1, 1),
            ("scvtf s4, w0", 0x1e22_0004, 0x12e, 1, 1),
            ("scvtf s5, x1", 0x9e22_0025, 0x12f, 1, 1),
            ("scvtf d0, w0", 0x1e62_0000, 0x125, 1, 1),
            ("scvtf d1, x1", 0x9e62_0021, 0x126, 1, 1),
            ("fdiv s0, s0, s4", 0x1e24_1800, 0x161, 2, 1),
            ("fdiv d0, d0, d1", 0x1e61_1800, 7, 2, 1),
            ("fadd s0, s0, s4", 0x1e24_2800, 0x162, 2, 1),
            ("fadd d0, d0, d1", 0x1e61_2800, 0x123, 2, 1),
            ("fsub s0, s0, s5", 0x1e25_3800, 0x163, 2, 1),
            ("fsub d0, d0, d2", 0x1e62_3800, 0x124, 2, 1),
            ("fmax s0, s0, s2", 0x1e22_4800, 0x164, 2, 1),
            ("fmax d0, d0, d1", 0x1e61_4800, 0x174, 2, 1),
            ("fmin s0, s0, s2", 0x1e22_5800, 0x165, 2, 1),
            ("fmin d0, d0, d1", 0x1e61_5800, 0x175, 2, 1),
            ("fmaxnm s0, s0, s2", 0x1e22_6800, 0x166, 2, 1),
            ("fmaxnm d0, d0, d1", 0x1e61_6800, 0x176, 2, 1),
            ("fminnm s0, s0, s5", 0x1e25_7800, 0x167, 2, 1),
            ("fminnm d0, d0, d3", 0x1e63_7800, 0x177, 2, 1),
            ("fnmul s0, s0, s2", 0x1e22_8800, 0x168, 2, 1),
            ("fnmul d0, d0, d1", 0x1e61_8800, 0x178, 2, 1),
            ("fmadd s0, s0, s4, s2", 0x1f04_0800, 0x180, 3, 1),
            ("fmsub s0, s0, s5, s2", 0x1f05_8800, 0x181, 3, 1),
            ("fnmadd s0, s0, s4, s2", 0x1f24_0800, 0x182, 3, 1),
            ("fnmsub s0, s0, s4, s2", 0x1f24_8800, 0x183, 3, 1),
            ("fmadd d0, d0, d1, d3", 0x1f41_0c00, 0x184, 3, 1),
            ("fmsub d0, d0, d1, d3", 0x1f41_8c00, 0x185, 3, 1),
            ("fcvtas w0, s0", 0x1e24_0000, 0x188, 1, 1),
            ("fcvtau w0, s0", 0x1e25_0000, 0x189, 1, 1),
            ("fcvtas x0, s0", 0x9e24_0000, 0x18a, 1, 1),
            ("fcvtas w0, d0", 0x1e64_0000, 0x18c, 1, 1),
            ("fcvtas x0, d0", 0x9e64_0000, 0x18e, 1, 1),
            ("fcvtzs w0, s0", 0x1e38_0000, 0x193, 1, 1),
            ("fcvtzu x0, s0", 0x9e39_0000, 0x19f, 1, 1),
            ("fcvtms x0, d0", 0x9e70_0000, 0x14a, 1, 1),
            ("fcvtzs x0, d0", 0x9e78_0000, 0x14b, 1, 1),
            ("frintn s0, s0", 0x1e24_4000, 0x1a0, 1, 1),
            ("frintz s0, s0", 0x1e25_c000, 0x1a3, 1, 1),
            ("frinti s0, s0", 0x1e27_c000, 0x1a7, 1, 1),
            ("frintn d0, d0", 0x1e64_4000, 0x150, 1, 1),
            ("frinti d0, d0", 0x1e67_c000, 0x157, 1, 1),
            ("fcmp s0, s2", 0x1e22_2000, 0x1a8, 2, 4),
            ("fcmpe s0, #0.0", 0x1e20_2018, 0x1ab, 1, 4),
            ("fcmp d0, #0.0", 0x1e60_2008, 0x15a, 1, 4),
            ("fcmpe d0, d1", 0x1e61_2010, 0x159, 2, 4),
            ("fccmp s0, s4, #0, ne", 0x1e24_1400, 0x2020, 6, 4),
            ("fccmpe d0, d1, #4, ge", 0x1e61_a414, 0x2354, 6, 4),
            ("scvtf s6, w0, #4", 0x1e02_f006, 0x183c, 1, 1),
            ("fcvtzs w0, s0, #4", 0x1e18_f000, 0x193c, 1, 1),
            ("scvtf d2, x0, #2", 0x9e42_f802, 0xcbe, 1, 1),
            ("fcvtzs x0, d0, #2", 0x9e58_f800, 0xdbe, 1, 1),
            ("fabd s0, s1, s0", 0x7ea0_d420, 0x1ac, 2, 1),
            ("fabd d0, d1, d0", 0x7ee0_d420, 0x1ad, 2, 1),
            ("scvtf s1, s1 (simd scalar)", 0x5e21_d821, 0x1b0, 1, 1),
            ("scvtf d1, d1 (simd scalar)", 0x5e61_d821, 0x1b1, 1, 1),
            ("ucvtf s0, s0 (simd scalar)", 0x7e21_d800, 0x1b2, 1, 1),
            ("ucvtf d1, d1 (simd scalar)", 0x7e61_d821, 0x1b3, 1, 1),
            ("fcvtzs s0, s0 (simd scalar)", 0x5ea1_b800, 0x1b4, 1, 1),
            ("fcvtzs d0, d0 (simd scalar)", 0x5ee1_b800, 0x1b5, 1, 1),
            ("fcvtzu s0, s0 (simd scalar)", 0x7ea1_b800, 0x1b6, 1, 1),
            ("fcvtzu d0, d0 (simd scalar)", 0x7ee1_b800, 0x1b7, 1, 1),
        ];

        for &(label, word, expected_id, exp_in, exp_out) in cases {
            let insn = super::super::arm64_decode::decode(word)
                .unwrap_or_else(|| panic!("decode failed for {label} ({word:#010x})"));
            let (id, in_locs, out_locs) = arm64_raw_classify(&insn)
                .unwrap_or_else(|| panic!("classify failed for {label} ({word:#010x})"));
            assert_eq!(id, expected_id, "raw id mismatch for {label}");
            assert_eq!(in_locs.len(), exp_in, "in_locs.len mismatch for {label}");
            assert_eq!(out_locs.len(), exp_out, "out_locs.len mismatch for {label}");
            let (_eff, timing, ret_tys) = arm64_raw_table(id)
                .unwrap_or_else(|| panic!("raw table missing for {label} (id={id:#x})"));
            assert_eq!(timing, RawTiming::VarTime, "timing mismatch for {label}");
            assert_eq!(ret_tys.len(), exp_out, "ret_tys.len mismatch for {label}");
        }
    }

    #[test]
    fn synth_scalar_fp_pipeline_f32_f64_fccmp_fcsel_and_l2() {
        let atom = SynthAtom {
            id: AtomId::new("scalar_fp.o", 0),
            bytes: words_to_bytes(&[
                0x1e2e_1000, // +0x00: fmov s0, #1.0
                0x1e60_1001, // +0x04: fmov d1, #2.0
                0x1e27_03e2, // +0x08: fmov s2, wzr
                0x9e67_03e3, // +0x0c: fmov d3, xzr
                0x1e22_0004, // +0x10: scvtf s4, w0
                0x9e22_0025, // +0x14: scvtf s5, x1
                0x1e02_f006, // +0x18: scvtf s6, w0, #4
                0x1e24_2800, // +0x1c: fadd s0, s0, s4
                0x1e25_3800, // +0x20: fsub s0, s0, s5
                0x1e26_0800, // +0x24: fmul s0, s0, s6
                0x1e24_1800, // +0x28: fdiv s0, s0, s4
                0x1e22_6800, // +0x2c: fmaxnm s0, s0, s2
                0x1e25_7800, // +0x30: fminnm s0, s0, s5
                0x1f04_0800, // +0x34: fmadd s0, s0, s4, s2
                0x1f05_8800, // +0x38: fmsub s0, s0, s5, s2
                0x1e20_c000, // +0x3c: fabs s0, s0
                0x7ea4_d400, // +0x40: fabd s0, s0, s4
                0x5ea1_b800, // +0x44: fcvtzs s0, s0 (simd scalar)
                0x5e21_d800, // +0x48: scvtf s0, s0 (simd scalar)
                0x1e21_c000, // +0x4c: fsqrt s0, s0
                0x1e24_4000, // +0x50: frintn s0, s0
                0x1e25_c000, // +0x54: frintz s0, s0
                0x1e22_2000, // +0x58: fcmp s0, s2
                0x1e24_1400, // +0x5c: fccmp s0, s4, #0, ne
                0x1e22_bc00, // +0x60: fcsel s0, s0, s2, lt
                0x1e22_c000, // +0x64: fcvt d0, s0
                0x1e61_6800, // +0x68: fmaxnm d0, d0, d1
                0x1e63_7800, // +0x6c: fminnm d0, d0, d3
                0x1f41_0c00, // +0x70: fmadd d0, d0, d1, d3
                0x1f41_8c00, // +0x74: fmsub d0, d0, d1, d3
                0x1e60_c000, // +0x78: fabs d0, d0
                0x7ee1_d400, // +0x7c: fabd d0, d0, d1
                0x7ee1_b800, // +0x80: fcvtzu d0, d0 (simd scalar)
                0x7e61_d800, // +0x84: ucvtf d0, d0 (simd scalar)
                0x1e60_2008, // +0x88: fcmp d0, #0.0
                0x1e61_a414, // +0x8c: fccmpe d0, d1, #4, ge
                0x1e61_cc00, // +0x90: fcsel d0, d0, d1, gt
                0x1e62_4000, // +0x94: fcvt s0, d0
                0x5400_006b, // +0x98: b.lt +12 (-> +0xa4)
                0x9e24_0000, // +0x9c: fcvtas x0, s0
                0xd65f_03c0, // +0xa0: ret
                0x1e38_0000, // +0xa4: fcvtzs w0, s0
                0xd65f_03c0, // +0xa8: ret
            ]),
            relocs: vec![],
        };
        let cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0), Arm64Loc::X(1)], vec![Arm64Loc::X(0)]);
        let cc_table = vec![(0u32, cc)];
        let cfg = Arm64AtomSynthConfig {
            fn_cc: 0,
            ..Default::default()
        };
        let (hints, l1_fn) = synth_arm64_atom(&atom, &cc_table, &cfg).unwrap();
        assert_eq!(hints.blocks.len(), 3);
        assert_eq!(l1_fn.blocks.len(), 3);
        // Verify key raw islands appear in entry block (fmov #imm, fmov wzr/xzr, f32/f64 ops,
        // fcmp, fccmp, fcvt s<->d) and exit blocks (fcvtas, fcvtzs).
        let entry_raw_ids: Vec<RawId> = l1_fn.blocks[0]
            .ops
            .iter()
            .filter_map(|o| match o {
                Op::IsaRaw(id, _) => Some(*id),
                _ => None,
            })
            .collect();
        for expected in [
            0xe70, 0xf00, 0x127, 0x12e, 0x12f, 0x183c, 0x162, 0x163, 0x120, 0x161, 0x166, 0x167,
            0x180, 0x181, 0x129, 0x1ac, 0x1b4, 0x1b0, 0x12b, 0x1a0, 0x1a3, 0x1a8, 0x2020, 0x12c,
            0x176, 0x177, 0x184, 0x185, 0x12a, 0x1ad, 0x1b7, 0x1b3, 0x15a, 0x2354, 0x12d,
        ] {
            assert!(
                entry_raw_ids.contains(&expected),
                "missing expected RawId {expected:#x} in entry block: {entry_raw_ids:#x?}"
            );
        }
        assert!(matches!(l1_fn.blocks[1].ops.as_slice(), [Op::IsaRaw(0x18a, _)]));
        assert!(matches!(l1_fn.blocks[2].ops.as_slice(), [Op::IsaRaw(0x193, _)]));
        // Also verify L2 raising succeeds cleanly on the multi-output fcmp/fccmp pipeline.
        let (_hints2, _l1_2, l2_fn) =
            synth_arm64_atom_l2(&atom, &cc_table, &cfg, &L2Hints::default()).unwrap();
        assert_eq!(l2_fn.blocks.len(), 3);
    }

    #[test]
    fn synth_sp_local_scalar_fp_str_ldr_stp_ldp() {
        let atom = SynthAtom {
            id: AtomId::new("sp_scalar_fp.o", 0),
            bytes: words_to_bytes(&[
                0xd101_03ff, // sub sp, sp, #0x40
                0xbd00_2be0, // str s0, [sp, #0x28]
                0xbd40_2be0, // ldr s0, [sp, #0x28]
                0x3d00_83e0, // str b0, [sp, #0x20]
                0x3d40_83e1, // ldr b1, [sp, #0x20]
                0x7d00_47e0, // str h0, [sp, #0x22]
                0x7d40_47e1, // ldr h1, [sp, #0x22]
                0xfd00_1be0, // str d0, [sp, #0x30]
                0xfd40_1be1, // ldr d1, [sp, #0x30]
                0x3d80_03e0, // str q0, [sp, #0x00]
                0x3dc0_03e1, // ldr q1, [sp, #0x00]
                0x2d02_07e0, // stp s0, s1, [sp, #0x10]
                0x2d42_07e0, // ldp s0, s1, [sp, #0x10]
                0x6d01_07e0, // stp d0, d1, [sp, #0x10]
                0x6d41_07e0, // ldp d0, d1, [sp, #0x10]
                0x9101_03ff, // add sp, sp, #0x40
                0xd65f_03c0, // ret
            ]),
            relocs: vec![],
        };
        let cc = CallConvSpec::aapcs64(vec![Arm64Loc::V(0), Arm64Loc::V(1)], vec![Arm64Loc::V(0)]);
        let cc_table = vec![(0u32, cc)];
        let cfg = Arm64AtomSynthConfig {
            fn_cc: 0,
            frame_size: 64,
            max_callee_stack: 0,
            chunks: vec![FrameChunk::LocalAlloca { slot: 0, size: 64 }],
            ..Default::default()
        };
        let (hints, l1_fn, l2_fn) =
            synth_arm64_atom_l2(&atom, &cc_table, &cfg, &L2Hints::default()).unwrap();
        assert_eq!(hints.blocks.len(), 1);
        assert_eq!(l1_fn.blocks.len(), 1);
        assert_eq!(l2_fn.blocks.len(), 1);
        let ops = &l1_fn.blocks[0].ops;
        assert_eq!(ops[0], Op::Pure(CorePureOp::AllocaAddr(0, 40), vec![]));
        assert_eq!(ops[1], Op::IsaRaw(0x106, vec![2]));
        assert_eq!(ops[2], Op::Store(MemW::W32, 1, 0));
        assert_eq!(ops[3], Op::Pure(CorePureOp::AllocaAddr(0, 40), vec![]));
        assert_eq!(ops[4], Op::Load(MemW::W32, 0));
        assert_eq!(ops[5], Op::IsaRaw(0x102, vec![0]));
    }
}
