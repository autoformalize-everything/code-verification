// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Placement-generic CPS / exception-handling / landing-pad AArch64 `CodeAtom` → ProofLib V4
//! L1/L2 certificate synthesizer.
//!
//! Bit-for-bit Rust port of `ProofLib/Arm64/V4/Arm64AtomCpsSynth.lean`:
//! - Automatic frame-state capture (`spOff`, `saved`, `retState`, `freeSlots`) at noreturn CPS
//!   `.call26` sites (`CpsNoreturnDesc`) and dual-exit invoke `.call26` sites (`CpsInvokeDesc`).
//! - 32-bit `BFXIL` lowering (`synth_arm64_bfxil_insn`), fused relaxable `ADRP+ADD` symbol
//!   relocations (`synth_cps_adrp_add`), arbitrary entry offsets (`entry_off`, `entry_arg_locs`,
//!   `entry_saved`), and canonical `SVC #0` encoding enforcement.
//! - Two-pass synthesis with exact backward liveness pruning (overriding final-op push count to
//!   `3` on invoke blocks for `[isUnwind, x0, x1]`).

use super::arm64_decode::{
    BitfieldOp, Instr, Reg, RegWidth, RelocKind, decode, is_standalone_reloc_offset,
    relaxable_adrp_add_at, reloc_site_at, word32_le,
};
use super::arm64_synth::{
    FrameState, LocMap, SynthAtom, allocas_of_chunks, arm64_cbz_ops, arm64_cond_ops,
    arm64_gpr_loc, arm64_tbz_ops, branch_target_off, canon_locs, check_gpr_write_update,
    frame_chunks_init_slots, frame_chunks_local_base_off, insert_nat_sorted, lookup_cc,
    perm_slots, preserved_all_in_reg, prune_entry_locs_by_liveness, sort_dedup_nat, synth_call26,
    synth_no_reloc_step,
};
use super::ir::{
    Arm64AtomBlockHint, Arm64AtomCalleeDesc, Arm64Loc, BlockId, CallConvId, CallConvSpec,
    CorePureOp, CpsAdrpSymDesc, CpsAtomHints, CpsInvokeDesc, CpsNoreturnDesc, FrameChunk, L2Hints,
    LeakModel, Op, SavedLocState, SpillSlotDesc, SymId, TargetRef, Term, V4Block, V4Fn, VarId, W,
};
use super::l2_raise::raise_fn;

/// Canonical AArch64 `SVC #0` encoding checked by `cpsSvcWordOk`.
const SVC0_INSTR_WORD: u32 = 0xd400_0001;

// ============================================================================
// 1. Configuration Types (`ProofLib/Arm64/V4/Arm64AtomCpsSynth.lean`)
// ============================================================================

/// Lightweight user specification for a noreturn CPS `.call26` terminator (`Term::TailCall`)
/// at `off`. Frame state (`sp_off`, `saved`, `ret_state`, `free_slots`) is captured automatically.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CpsNoreturnSpec {
    pub off: usize,
    pub sym: SymId,
    pub target: TargetRef,
    pub addend: i64,
    pub cc_id: CallConvId,
    pub arg_locs: Vec<Arm64Loc>,
}

/// Lightweight user specification for a dual-exit invoke `.call26` terminator
/// (`Op::Call` + `Term::CondBr(2, lp_blk, lp_args, norm_blk, norm_args)`) at `off` returning
/// normally to `off + 4` or unwinding to `lp_off`. Frame state is captured automatically.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CpsInvokeSpec {
    pub off: usize,
    pub lp_off: usize,
    pub sym: SymId,
    pub target: TargetRef,
    pub addend: i64,
    pub cc_id: CallConvId,
    pub arg_locs: Vec<Arm64Loc>,
}

/// Configuration for synthesizing placement-generic CPS / landing-pad V4 L1/L2 certificates
/// from a `SynthAtom`, mirroring all 14 fields of `ProofLib.Arm64.V4.CpsAtomSynthConfig`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CpsAtomSynthConfig {
    pub fn_cc: CallConvId,
    pub entry_off: usize,
    pub entry_arg_locs: Option<Vec<Arm64Loc>>,
    pub entry_saved: Option<Vec<(Arm64Loc, SavedLocState)>>,
    pub frame_size: usize,
    pub max_callee_stack: usize,
    pub chunks: Vec<FrameChunk>,
    pub spills: Vec<SpillSlotDesc>,
    pub callees: Vec<Arm64AtomCalleeDesc>,
    pub adrp_syms: Vec<CpsAdrpSymDesc>,
    pub cps_calls: Vec<CpsNoreturnSpec>,
    pub invokes: Vec<CpsInvokeSpec>,
    pub dead_offsets: Vec<usize>,
    pub extra_block_starts: Vec<usize>,
}

// ============================================================================
// 2. Predicates & CPS Instruction / Call-Site Lowering
// ============================================================================

/// True iff every `.spilled` entry in `pm` is in `x19..x29` and every `.inReg` entry is in
/// `x19..x29` or `v8..v15`, matching `cpsSavedMapWellFormed`.
fn cps_saved_map_well_formed(pm: &[(Arm64Loc, SavedLocState)]) -> bool {
    pm.iter().all(|&(l, st)| match st {
        SavedLocState::Spilled { .. } => matches!(l, Arm64Loc::X(19..=29)),
        SavedLocState::InReg => matches!(l, Arm64Loc::X(19..=29) | Arm64Loc::V(8..=15)),
    })
}

/// True iff `v8..v15` are all tracked `.inReg` in `saved`, matching `arm64V8To15InReg`.
fn arm64_v8_to_15_in_reg(saved: &[(Arm64Loc, SavedLocState)]) -> bool {
    (8..=15u8).all(|n| {
        let vl = Arm64Loc::V(n);
        saved
            .iter()
            .any(|&(l, st)| l == vl && st == SavedLocState::InReg)
    })
}

/// Check that any decoded `.system false 0#16` instruction matches `SVC0_INSTR_WORD`.
#[inline]
const fn cps_svc_word_ok(w: u32, insn: &Instr) -> bool {
    match *insn {
        Instr::System {
            is_brk: false,
            imm16: 0,
        } => w == SVC0_INSTR_WORD,
        _ => true,
    }
}

/// Exact CPS terminator predicate matching `Arm64AtomCpsSynth.isTermInsn`.
#[inline]
const fn is_cps_term_insn(insn: &Instr) -> bool {
    matches!(
        insn,
        Instr::B { .. }
            | Instr::BCond { .. }
            | Instr::Cbz { .. }
            | Instr::Tbz { .. }
            | Instr::Ret { .. }
    )
}

/// Synthesize 3 pure ops (`insertBits`, `trunc`, `zext`) for 32-bit
/// `BFXIL Wd, Wn, #0, #(imms+1)` (`Instr::Bitfield { w: W32, op: Bfm, rd, rn, immr: 0, imms }`
/// with `imms < 32`), matching `ProofLib.Arm64.V4.synthArm64BfxilInsn`.
pub(crate) fn synth_arm64_bfxil_insn(
    cc: &CallConvSpec,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    match *insn {
        Instr::Bitfield {
            w: RegWidth::W32,
            op: BitfieldOp::Bfm,
            rd,
            rn,
            immr: 0,
            imms,
        } if imms < 32 => {
            let rd_loc = arm64_gpr_loc(rd)?;
            let rn_loc = arm64_gpr_loc(rn)?;
            let rd_var = fs.loc_map.get(rd_loc)?;
            let rn_var = fs.loc_map.get(rn_loc)?;
            let ops = vec![
                Op::Pure(
                    CorePureOp::InsertBits(W::W64, 0, imms + 1),
                    vec![rd_var, rn_var],
                ),
                Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![0]),
                Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
            ];
            let lm_next = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(3), 0)?;
            let mut next = fs.clone();
            next.loc_map = lm_next;
            Some((ops, next))
        }
        _ => None,
    }
}

/// Synthesize one non-relocated instruction step matching `synthCpsNoRelocStep`:
/// delegates to `synth_no_reloc_step` (with empty `d64_spills`, matching
/// `synthArm64AtomNoRelocStep`) and falls back to `synth_arm64_bfxil_insn`.
fn synth_cps_no_reloc_step(
    cc: &CallConvSpec,
    local_base_off: Option<i64>,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    if let Some((ops, mut next)) = synth_no_reloc_step(cc, local_base_off, insn, fs) {
        next.d64_spills.clear();
        return Some((ops, next));
    }
    synth_arm64_bfxil_insn(cc, insn, fs)
}

/// Synthesize a fused relaxable `ADRP+ADD` symbol relocation pair at `(atom, cur_off)` against
/// `adrp_syms`, matching `synthCpsAdrpAdd`.
fn synth_cps_adrp_add(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    adrp_syms: &[CpsAdrpSymDesc],
    cur_off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let (rd_bits, r1) = relaxable_adrp_add_at(&atom.bytes, &atom.relocs, cur_off)?;
    let d = adrp_syms
        .iter()
        .find(|d| d.off == cur_off && d.target == r1.target && d.addend == r1.addend)?;
    let rd = Reg::from_zr_bits((rd_bits & 0x1f) as u8);
    let lm_next = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(1), 0)?;
    let mut next = fs.clone();
    next.loc_map = lm_next;
    Some((
        vec![Op::Pure(CorePureOp::SymAddr(d.sym, d.addend), Vec::new())],
        next,
    ))
}

/// Synthesize argument variables and full `CpsNoreturnDesc` for a noreturn CPS `.call26` site,
/// matching `synthCpsNoreturnCall26`.
fn synth_cps_noreturn_call26(
    atom: &SynthAtom,
    spec: &CpsNoreturnSpec,
    cur_off: usize,
    fs: &FrameState,
) -> Result<(Vec<VarId>, CpsNoreturnDesc), String> {
    let r = reloc_site_at(&atom.relocs, cur_off).ok_or_else(|| {
        format!("synthCpsNoreturnCall26: missing relocation at offset {cur_off}")
    })?;
    let w0 = word32_le(&atom.bytes, cur_off).unwrap_or(0);
    if !(spec.off == cur_off && spec.target == r.target && spec.addend == r.addend) {
        return Err(format!(
            "synthCpsNoreturnCall26: relocation mismatch at offset {cur_off}"
        ));
    }
    if !(r.kind == RelocKind::Call26
        && r.offset == cur_off
        && is_standalone_reloc_offset(&atom.bytes, &atom.relocs, cur_off)
        && (w0 & 0xfc00_0000) == 0x9400_0000)
    {
        return Err(format!(
            "synthCpsNoreturnCall26: expected standalone .call26 BL at offset {cur_off}"
        ));
    }
    if fs.sp_off % 16 != 0 {
        return Err(format!(
            "synthCpsNoreturnCall26: unaligned spOffset ({}) at offset {cur_off}",
            fs.sp_off
        ));
    }
    if !cps_saved_map_well_formed(&fs.saved) {
        return Err(format!(
            "synthCpsNoreturnCall26: savedMap not well-formed at offset {cur_off}"
        ));
    }
    if spec
        .arg_locs
        .iter()
        .any(|&l| l == Arm64Loc::X(30) || l == Arm64Loc::X(16))
    {
        return Err(format!(
            "synthCpsNoreturnCall26: argLocs cannot contain x30 or x16 at offset {cur_off}"
        ));
    }
    let arg_vars = fs
        .loc_map
        .lookup_locs_vars(&spec.arg_locs)
        .ok_or_else(|| {
            format!("synthCpsNoreturnCall26: undefined argument location at offset {cur_off}")
        })?;
    let desc = CpsNoreturnDesc {
        off: spec.off,
        sym: spec.sym,
        target: spec.target.clone(),
        addend: spec.addend,
        cc_id: spec.cc_id,
        arg_locs: spec.arg_locs.clone(),
        sp_off: fs.sp_off,
        saved: fs.saved.clone(),
        ret_state: fs.ret_state,
        free_slots: fs.free_slots.clone(),
    };
    Ok((arg_vars, desc))
}

/// Synthesize the `Op::Call`, landing-pad `LocMap`, normal-return `LocMap`, and full
/// `CpsInvokeDesc` for a dual-exit invoke `.call26` site, matching `synthCpsInvokeCall26`.
fn synth_cps_invoke_call26(
    atom: &SynthAtom,
    inv: &CpsInvokeSpec,
    cur_off: usize,
    fs: &FrameState,
) -> Result<(Op, LocMap, LocMap, CpsInvokeDesc), String> {
    let r = reloc_site_at(&atom.relocs, cur_off)
        .ok_or_else(|| format!("synthCpsInvokeCall26: missing relocation at offset {cur_off}"))?;
    let w0 = word32_le(&atom.bytes, cur_off).unwrap_or(0);
    if !(inv.off == cur_off && inv.target == r.target && inv.addend == r.addend) {
        return Err(format!(
            "synthCpsInvokeCall26: relocation mismatch at offset {cur_off}"
        ));
    }
    if !(r.kind == RelocKind::Call26
        && r.offset == cur_off
        && is_standalone_reloc_offset(&atom.bytes, &atom.relocs, cur_off)
        && (w0 & 0xfc00_0000) == 0x9400_0000)
    {
        return Err(format!(
            "synthCpsInvokeCall26: expected standalone .call26 BL at offset {cur_off}"
        ));
    }
    if fs.sp_off % 16 != 0 {
        return Err(format!(
            "synthCpsInvokeCall26: unaligned spOffset ({}) at offset {cur_off}",
            fs.sp_off
        ));
    }
    if !matches!(fs.ret_state, SavedLocState::Spilled { .. }) {
        return Err(format!(
            "synthCpsInvokeCall26: x30 must be spilled across invoke at offset {cur_off}"
        ));
    }
    if !cps_saved_map_well_formed(&fs.saved) {
        return Err(format!(
            "synthCpsInvokeCall26: savedMap not well-formed at offset {cur_off}"
        ));
    }
    if !arm64_v8_to_15_in_reg(&fs.saved) {
        return Err(format!(
            "synthCpsInvokeCall26: v8..v15 must remain in-register across invoke at offset {cur_off}"
        ));
    }
    if inv
        .arg_locs
        .iter()
        .any(|&l| l == Arm64Loc::X(30) || l == Arm64Loc::X(16))
    {
        return Err(format!(
            "synthCpsInvokeCall26: argLocs cannot contain x30 or x16 at offset {cur_off}"
        ));
    }
    let arg_vars = fs.loc_map.lookup_locs_vars(&inv.arg_locs).ok_or_else(|| {
        format!("synthCpsInvokeCall26: undefined argument location at offset {cur_off}")
    })?;
    let surv = LocMap(
        fs.loc_map
            .0
            .iter()
            .copied()
            .filter(|&(l, _)| l == Arm64Loc::Sp || matches!(l, Arm64Loc::X(19..=29)))
            .collect(),
    )
    .shift(3);
    // `Op::Call` pushes 3 values `[isUnwind, x0, x1]`: var 0 = x1, var 1 = x0, var 2 = isUnwind.
    let norm_lm = surv.set(Arm64Loc::X(0), 1);
    let lp_lm = norm_lm.set(Arm64Loc::X(1), 0);
    let desc = CpsInvokeDesc {
        off: inv.off,
        lp_off: inv.lp_off,
        sym: inv.sym,
        target: inv.target.clone(),
        addend: inv.addend,
        cc_id: inv.cc_id,
        arg_locs: inv.arg_locs.clone(),
        sp_off: fs.sp_off,
        saved: fs.saved.clone(),
        ret_state: fs.ret_state,
        free_slots: fs.free_slots.clone(),
    };
    Ok((Op::Call(inv.sym, inv.cc_id, arg_vars), lp_lm, norm_lm, desc))
}

// ============================================================================
// 3. Automatic CFG Discovery & Two-Pass Exact-Liveness Synthesis
// ============================================================================

fn discover_cps_block_starts(
    atom: &SynthAtom,
    cfg: &CpsAtomSynthConfig,
) -> Result<Vec<usize>, String> {
    let mut visited: Vec<usize> = Vec::new();
    let mut starts: Vec<usize> = Vec::new();
    starts.push(cfg.entry_off);
    starts.extend_from_slice(&cfg.extra_block_starts);
    starts.extend_from_slice(&cfg.dead_offsets);
    for inv in &cfg.invokes {
        starts.push(inv.off + 4);
        starts.push(inv.lp_off);
    }

    // LIFO stack (back of `Vec` = head of Lean list).
    let mut work: Vec<usize> = vec![cfg.entry_off];
    let max_steps = atom.bytes.len() + 64;
    for _ in 0..max_steps {
        let Some(off) = work.pop() else {
            break;
        };
        if cfg.dead_offsets.contains(&off) {
            insert_nat_sorted(off, &mut starts);
        } else if visited.contains(&off) {
            continue;
        } else {
            if off % 4 != 0 || off + 4 > atom.bytes.len() {
                return Err(format!(
                    "discoverCpsBlockStarts: out-of-bounds offset 0x{off:x}"
                ));
            }
            visited.push(off);
            if cfg.cps_calls.iter().any(|c| c.off == off) {
                continue;
            }
            if let Some(inv) = cfg.invokes.iter().find(|inv| inv.off == off) {
                let fall = off + 4;
                insert_nat_sorted(fall, &mut starts);
                insert_nat_sorted(inv.lp_off, &mut starts);
                // Lean: `work := inv.lpOff :: fall :: work`
                work.push(fall);
                work.push(inv.lp_off);
            } else if relaxable_adrp_add_at(&atom.bytes, &atom.relocs, off).is_some() {
                work.push(off + 8);
            } else if reloc_site_at(&atom.relocs, off).is_some() {
                work.push(off + 4);
            } else {
                let w = word32_le(&atom.bytes, off).unwrap_or(0);
                let insn = decode(w).ok_or_else(|| {
                    format!("discoverCpsBlockStarts: undecodable word at offset {off}")
                })?;
                match insn {
                    Instr::B { offset } => {
                        let tgt = branch_target_off(off, offset);
                        insert_nat_sorted(tgt, &mut starts);
                        work.push(tgt);
                    }
                    Instr::BCond { offset, .. }
                    | Instr::Cbz { offset, .. }
                    | Instr::Tbz { offset, .. } => {
                        let tgt = branch_target_off(off, offset);
                        let fall = off + 4;
                        insert_nat_sorted(fall, &mut starts);
                        insert_nat_sorted(tgt, &mut starts);
                        // Lean: `work := tgt :: fall :: work`
                        work.push(fall);
                        work.push(tgt);
                    }
                    Instr::Ret { .. } => {}
                    _ => work.push(off + 4),
                }
            }
        }
    }
    Ok(sort_dedup_nat(&starts))
}

#[derive(Debug, Clone, Copy)]
struct CpsRawBlock {
    off: usize,
    insns_len: usize,
    dead: bool,
}

fn build_cps_raw_blocks(
    atom: &SynthAtom,
    cfg: &CpsAtomSynthConfig,
    starts: &[usize],
) -> Result<Vec<CpsRawBlock>, String> {
    let mut out = Vec::with_capacity(starts.len());
    let max_len = atom.bytes.len() / 4 + 1;
    for &off in starts {
        if cfg.dead_offsets.contains(&off) {
            out.push(CpsRawBlock {
                off,
                insns_len: 0,
                dead: true,
            });
            continue;
        }
        let mut cur = off;
        let mut count = 0usize;
        for _ in 0..max_len {
            if cur % 4 != 0 || cur + 4 > atom.bytes.len() {
                return Err(format!(
                    "buildCpsRawBlocks: out-of-bounds offset {cur} in block starting at {off}"
                ));
            }
            count += 1;
            if cfg.cps_calls.iter().any(|c| c.off == cur)
                || cfg.invokes.iter().any(|inv| inv.off == cur)
            {
                break;
            } else if relaxable_adrp_add_at(&atom.bytes, &atom.relocs, cur).is_some() {
                count += 1;
                let next = cur + 8;
                if starts.contains(&next) {
                    break;
                }
                cur = next;
            } else if reloc_site_at(&atom.relocs, cur).is_some() {
                let next = cur + 4;
                if starts.contains(&next) {
                    break;
                }
                cur = next;
            } else {
                let w = word32_le(&atom.bytes, cur).unwrap_or(0);
                let insn = decode(w).ok_or_else(|| {
                    format!("buildCpsRawBlocks: undecodable word at offset {cur}")
                })?;
                if is_cps_term_insn(&insn) {
                    break;
                }
                let next = cur + 4;
                if starts.contains(&next) {
                    break;
                }
                cur = next;
            }
        }
        out.push(CpsRawBlock {
            off,
            insns_len: count,
            dead: false,
        });
    }
    Ok(out)
}

#[derive(Debug, Clone)]
struct CpsEntryState {
    locs: Vec<Arm64Loc>,
    sp_off: i64,
    saved: Vec<(Arm64Loc, SavedLocState)>,
    ret_state: SavedLocState,
    free_slots: Vec<i64>,
}

fn find_cps_block_idx(raws: &[CpsRawBlock], off: usize) -> Option<BlockId> {
    raws.iter().position(|rb| rb.off == off)
}

type CpsEdge = (BlockId, LocMap, FrameState);

struct CpsSimBlockResult {
    ops: Vec<Op>,
    end_loc_map: LocMap,
    edge1: Option<CpsEdge>,
    edge2: Option<CpsEdge>,
    cond_var: Option<VarId>,
    is_ret: bool,
    cps_call: Option<(SymId, CallConvId, Vec<VarId>, CpsNoreturnDesc)>,
    invoke_desc: Option<CpsInvokeDesc>,
}

fn sim_cps_block_full(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &CpsAtomSynthConfig,
    raws: &[CpsRawBlock],
    rb: CpsRawBlock,
    st0: FrameState,
) -> Result<CpsSimBlockResult, String> {
    let local_base_off = Some(frame_chunks_local_base_off(cfg.frame_size, &cfg.chunks));
    let mut st = st0;
    let mut ops: Vec<Op> = Vec::new();
    let mut cur_off = rb.off;
    let mut rem = rb.insns_len;

    for _ in 0..rb.insns_len {
        if rem == 0 {
            break;
        }
        let is_last = rem == 1;

        if let Some(spec) = cfg.cps_calls.iter().find(|c| c.off == cur_off) {
            if !is_last {
                return Err(format!(
                    "simCpsBlockFull: non-terminal CPS call at offset {cur_off}"
                ));
            }
            let (arg_vars, desc) = synth_cps_noreturn_call26(atom, spec, cur_off, &st)?;
            return Ok(CpsSimBlockResult {
                ops,
                end_loc_map: st.loc_map,
                edge1: None,
                edge2: None,
                cond_var: None,
                is_ret: false,
                cps_call: Some((spec.sym, spec.cc_id, arg_vars, desc)),
                invoke_desc: None,
            });
        }

        if let Some(inv) = cfg.invokes.iter().find(|inv| inv.off == cur_off) {
            if !is_last {
                return Err(format!(
                    "simCpsBlockFull: non-terminal invoke call at offset {cur_off}"
                ));
            }
            let (call_op, lp_lm, norm_lm, desc) = synth_cps_invoke_call26(atom, inv, cur_off, &st)?;
            let lp_blk = find_cps_block_idx(raws, inv.lp_off).ok_or_else(|| {
                format!(
                    "simCpsBlockFull: missing invoke target block at offset {cur_off} (lp={}, norm={})",
                    inv.lp_off,
                    cur_off + 4
                )
            })?;
            let norm_blk = find_cps_block_idx(raws, cur_off + 4).ok_or_else(|| {
                format!(
                    "simCpsBlockFull: missing invoke target block at offset {cur_off} (lp={}, norm={})",
                    inv.lp_off,
                    cur_off + 4
                )
            })?;
            ops.push(call_op);
            return Ok(CpsSimBlockResult {
                ops,
                end_loc_map: norm_lm.clone(),
                edge1: Some((lp_blk, lp_lm, st.clone())),
                edge2: Some((norm_blk, norm_lm, st)),
                cond_var: Some(2),
                is_ret: false,
                cps_call: None,
                invoke_desc: Some(desc),
            });
        }

        if relaxable_adrp_add_at(&atom.bytes, &atom.relocs, cur_off).is_some() {
            if rem < 2 {
                return Err(format!(
                    "simCpsBlockFull: truncated ADRP+ADD pair at offset {cur_off}"
                ));
            }
            let (a_ops, st_next) = synth_cps_adrp_add(atom, cc, &cfg.adrp_syms, cur_off, &st)
                .ok_or_else(|| {
                    format!(
                        "simCpsBlockFull: ADRP+ADD failed at offset {cur_off} (check cfg.adrp_syms)"
                    )
                })?;
            ops.extend(a_ops);
            st = st_next;
            cur_off += 8;
            rem -= 2;
            if rem == 0 {
                let fall_blk = find_cps_block_idx(raws, cur_off).ok_or_else(|| {
                    format!("simCpsBlockFull: missing fallthrough block at offset {cur_off}")
                })?;
                let lm = st.loc_map.clone();
                return Ok(CpsSimBlockResult {
                    ops,
                    end_loc_map: lm.clone(),
                    edge1: Some((fall_blk, lm, st)),
                    edge2: None,
                    cond_var: None,
                    is_ret: false,
                    cps_call: None,
                    invoke_desc: None,
                });
            }
            continue;
        }

        if reloc_site_at(&atom.relocs, cur_off).is_some() {
            if !is_standalone_reloc_offset(&atom.bytes, &atom.relocs, cur_off) {
                return Err(format!(
                    "simCpsBlockFull: unexpected relaxable relocation pair at offset {cur_off}"
                ));
            }
            let (c_ops, st_next) = synth_call26(
                atom,
                cc_table,
                cc,
                cfg.frame_size,
                cfg.max_callee_stack,
                &cfg.callees,
                cur_off,
                &st,
            )
            .ok_or_else(|| format!("simCpsBlockFull: normal call26 failed at offset {cur_off}"))?;
            ops.extend(c_ops);
            st = st_next;
            cur_off += 4;
            rem -= 1;
            if rem == 0 {
                let fall_blk = find_cps_block_idx(raws, cur_off).ok_or_else(|| {
                    format!("simCpsBlockFull: missing fallthrough block at offset {cur_off}")
                })?;
                let lm = st.loc_map.clone();
                return Ok(CpsSimBlockResult {
                    ops,
                    end_loc_map: lm.clone(),
                    edge1: Some((fall_blk, lm, st)),
                    edge2: None,
                    cond_var: None,
                    is_ret: false,
                    cps_call: None,
                    invoke_desc: None,
                });
            }
            continue;
        }

        let w = word32_le(&atom.bytes, cur_off).unwrap_or(0);
        let insn = decode(w)
            .ok_or_else(|| format!("simCpsBlockFull: undecodable word at offset {cur_off}"))?;
        if !cps_svc_word_ok(w, &insn) {
            return Err(format!(
                "simCpsBlockFull: non-canonical SVC encoding at offset {cur_off}"
            ));
        }

        if is_last && is_cps_term_insn(&insn) {
            match insn {
                Instr::B { offset } => {
                    let tgt_off = branch_target_off(cur_off, offset);
                    let tgt_blk = find_cps_block_idx(raws, tgt_off).ok_or_else(|| {
                        format!("simCpsBlockFull: missing B target at offset {tgt_off}")
                    })?;
                    let lm = st.loc_map.clone();
                    return Ok(CpsSimBlockResult {
                        ops,
                        end_loc_map: lm.clone(),
                        edge1: Some((tgt_blk, lm, st)),
                        edge2: None,
                        cond_var: None,
                        is_ret: false,
                        cps_call: None,
                        invoke_desc: None,
                    });
                }
                Instr::BCond { cond, offset } => {
                    let (c_ops, cond_var) = arm64_cond_ops(cond, &st.loc_map).ok_or_else(|| {
                        format!("simCpsBlockFull: bCond flags missing at offset {cur_off}")
                    })?;
                    let shifted = st.loc_map.shift(c_ops.len());
                    let tgt_off = branch_target_off(cur_off, offset);
                    let fall_off = cur_off + 4;
                    let t_blk = find_cps_block_idx(raws, tgt_off).ok_or_else(|| {
                        format!("simCpsBlockFull: missing bCond target at offset {cur_off}")
                    })?;
                    let e_blk = find_cps_block_idx(raws, fall_off).ok_or_else(|| {
                        format!("simCpsBlockFull: missing bCond target at offset {cur_off}")
                    })?;
                    ops.extend(c_ops);
                    return Ok(CpsSimBlockResult {
                        ops,
                        end_loc_map: shifted.clone(),
                        edge1: Some((t_blk, shifted.clone(), st.clone())),
                        edge2: Some((e_blk, shifted, st)),
                        cond_var: Some(cond_var),
                        is_ret: false,
                        cps_call: None,
                        invoke_desc: None,
                    });
                }
                Instr::Cbz {
                    w,
                    is_non_zero,
                    rt,
                    offset,
                } => {
                    let (c_ops, cond_var) =
                        arm64_cbz_ops(w, is_non_zero, rt, &st.loc_map).ok_or_else(|| {
                            format!("simCpsBlockFull: cbz reg missing at offset {cur_off}")
                        })?;
                    let shifted = st.loc_map.shift(c_ops.len());
                    let tgt_off = branch_target_off(cur_off, offset);
                    let fall_off = cur_off + 4;
                    let t_blk = find_cps_block_idx(raws, tgt_off).ok_or_else(|| {
                        format!("simCpsBlockFull: missing cbz target at offset {cur_off}")
                    })?;
                    let e_blk = find_cps_block_idx(raws, fall_off).ok_or_else(|| {
                        format!("simCpsBlockFull: missing cbz target at offset {cur_off}")
                    })?;
                    ops.extend(c_ops);
                    return Ok(CpsSimBlockResult {
                        ops,
                        end_loc_map: shifted.clone(),
                        edge1: Some((t_blk, shifted.clone(), st.clone())),
                        edge2: Some((e_blk, shifted, st)),
                        cond_var: Some(cond_var),
                        is_ret: false,
                        cps_call: None,
                        invoke_desc: None,
                    });
                }
                Instr::Tbz {
                    is_non_zero,
                    rt,
                    bit,
                    offset,
                    ..
                } => {
                    let (c_ops, cond_var) =
                        arm64_tbz_ops(is_non_zero, rt, bit, &st.loc_map).ok_or_else(|| {
                            format!("simCpsBlockFull: tbz reg missing at offset {cur_off}")
                        })?;
                    let shifted = st.loc_map.shift(c_ops.len());
                    let tgt_off = branch_target_off(cur_off, offset);
                    let fall_off = cur_off + 4;
                    let t_blk = find_cps_block_idx(raws, tgt_off).ok_or_else(|| {
                        format!("simCpsBlockFull: missing tbz target at offset {cur_off}")
                    })?;
                    let e_blk = find_cps_block_idx(raws, fall_off).ok_or_else(|| {
                        format!("simCpsBlockFull: missing tbz target at offset {cur_off}")
                    })?;
                    ops.extend(c_ops);
                    return Ok(CpsSimBlockResult {
                        ops,
                        end_loc_map: shifted.clone(),
                        edge1: Some((t_blk, shifted.clone(), st.clone())),
                        edge2: Some((e_blk, shifted, st)),
                        cond_var: Some(cond_var),
                        is_ret: false,
                        cps_call: None,
                        invoke_desc: None,
                    });
                }
                Instr::Ret { .. } => {
                    return Ok(CpsSimBlockResult {
                        ops,
                        end_loc_map: st.loc_map,
                        edge1: None,
                        edge2: None,
                        cond_var: None,
                        is_ret: true,
                        cps_call: None,
                        invoke_desc: None,
                    });
                }
                _ => {
                    return Err(format!(
                        "simCpsBlockFull: unexpected terminator at offset {cur_off}"
                    ));
                }
            }
        }

        let (i_ops, st_next) = synth_cps_no_reloc_step(cc, local_base_off, &insn, &st)
            .ok_or_else(|| {
                format!(
                    "simCpsBlockFull: unsupported instruction at offset {cur_off}: {insn:?}"
                )
            })?;
        ops.extend(i_ops);
        st = st_next;
        cur_off += 4;
        rem -= 1;
        if rem == 0 {
            let fall_blk = find_cps_block_idx(raws, cur_off).ok_or_else(|| {
                format!("simCpsBlockFull: missing fallthrough block at offset {cur_off}")
            })?;
            let lm = st.loc_map.clone();
            return Ok(CpsSimBlockResult {
                ops,
                end_loc_map: lm.clone(),
                edge1: Some((fall_blk, lm, st)),
                edge2: None,
                cond_var: None,
                is_ret: false,
                cps_call: None,
                invoke_desc: None,
            });
        }
    }

    Err(format!(
        "simCpsBlockFull: empty live block at offset {}",
        rb.off
    ))
}

#[allow(clippy::too_many_arguments)]
fn emit_cps_fn_from_entries(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &CpsAtomSynthConfig,
    entry_id: BlockId,
    entry_arg_locs: &[Arm64Loc],
    entry_saved: &[(Arm64Loc, SavedLocState)],
    raws: &[CpsRawBlock],
    entries: &[CpsEntryState],
) -> Result<(CpsAtomHints, V4Fn, Vec<bool>), String> {
    let n = raws.len();
    let mut hint_blocks = Vec::with_capacity(n);
    let mut v4_blocks = Vec::with_capacity(n);
    let mut cps_calls = Vec::new();
    let mut invokes = Vec::new();
    let mut invoke_blocks = vec![false; n];

    for i in 0..n {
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
                d64_spills: Vec::new(),
            });
            v4_blocks.push(V4Block {
                params: Vec::new(),
                ops: Vec::new(),
                term: Term::Unreachable,
            });
            continue;
        }

        let entry_locs = LocMap::of_params(&es.locs);
        let st0 = FrameState {
            loc_map: entry_locs.clone(),
            sp_off: es.sp_off,
            saved: es.saved.clone(),
            ret_state: es.ret_state,
            spills: cfg.spills.clone(),
            free_slots: es.free_slots.clone(),
            d64_spills: Vec::new(),
        };
        let res = sim_cps_block_full(atom, cc_table, cc, cfg, raws, rb, st0)?;
        if let Some((_, _, _, ref desc)) = res.cps_call {
            cps_calls.push(desc.clone());
        }
        if let Some(ref desc) = res.invoke_desc {
            invokes.push(desc.clone());
            invoke_blocks[i] = true;
        }

        let term = if res.is_ret {
            let ret_vars = res
                .end_loc_map
                .lookup_locs_vars(&cc.ret_locs)
                .ok_or_else(|| {
                    format!(
                        "emitCpsFn: missing return register at block {i} (offset {})",
                        rb.off
                    )
                })?;
            Term::Ret(ret_vars)
        } else if let Some((sym, cc_id, arg_vars, _)) = res.cps_call {
            Term::TailCall(sym, cc_id, arg_vars)
        } else {
            match (res.cond_var, res.edge1, res.edge2) {
                (Some(cond_var), Some((t_blk, t_lm, _)), Some((e_blk, e_lm, _))) => {
                    let t_args = t_lm
                        .lookup_locs_vars(&entries[t_blk].locs)
                        .ok_or_else(|| {
                            format!(
                                "emitCpsFn: missing condBr target arg at block {i} (offset {})",
                                rb.off
                            )
                        })?;
                    let e_args = e_lm
                        .lookup_locs_vars(&entries[e_blk].locs)
                        .ok_or_else(|| {
                            format!(
                                "emitCpsFn: missing condBr target arg at block {i} (offset {})",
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
                                "emitCpsFn: missing br target arg at block {i} (offset {})",
                                rb.off
                            )
                        })?;
                    Term::Br(tgt_blk, args)
                }
                _ => {
                    return Err(format!(
                        "emitCpsFn: malformed edges at block {i} (offset {})",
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
            undef_locs: Vec::new(),
            d64_spills: Vec::new(),
        });
        v4_blocks.push(V4Block {
            params: es.locs.iter().map(|l| l.ty()).collect(),
            ops: res.ops,
            term,
        });
    }

    let hints = CpsAtomHints {
        entry_off: cfg.entry_off,
        entry_arg_locs: entry_arg_locs.to_vec(),
        entry_sp_off: 0,
        entry_saved: entry_saved.to_vec(),
        entry_ret_state: SavedLocState::InReg,
        frame_size: cfg.frame_size,
        max_callee_stack: cfg.max_callee_stack,
        chunks: cfg.chunks.clone(),
        spills: cfg.spills.clone(),
        callees: cfg.callees.clone(),
        adrp_syms: cfg.adrp_syms.clone(),
        cps_calls,
        invokes,
        blocks: hint_blocks,
    };
    let v4_fn = V4Fn {
        cc: cfg.fn_cc,
        entry: entry_id,
        allocas: allocas_of_chunks(&cfg.chunks, 8),
        blocks: v4_blocks,
    };
    Ok((hints, v4_fn, invoke_blocks))
}

// ============================================================================
// 4. Public Entry Points
// ============================================================================

/// Synthesize `(CpsAtomHints, l1Fn)` for `atom` under `cc_table` and `cfg`, matching
/// `ProofLib.Arm64.V4.synthCpsAtom`.
pub fn synth_cps_atom(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cfg: &CpsAtomSynthConfig,
) -> Result<(CpsAtomHints, V4Fn), String> {
    let cc = lookup_cc(cc_table, cfg.fn_cc)
        .ok_or_else(|| format!("synthCpsAtom: unknown call convention {}", cfg.fn_cc))?;
    if cfg.dead_offsets.contains(&cfg.entry_off) {
        return Err(format!(
            "synthCpsAtom: entryOff ({}) cannot appear in deadOffsets",
            cfg.entry_off
        ));
    }
    let entry_arg_locs: Vec<Arm64Loc> = cfg
        .entry_arg_locs
        .clone()
        .unwrap_or_else(|| cc.arg_locs.clone());
    let entry_saved: Vec<(Arm64Loc, SavedLocState)> = cfg
        .entry_saved
        .clone()
        .unwrap_or_else(|| preserved_all_in_reg(cc));

    let starts = discover_cps_block_starts(atom, cfg)?;
    let raws = build_cps_raw_blocks(atom, cfg, &starts)?;
    let entry_id = find_cps_block_idx(&raws, cfg.entry_off).ok_or_else(|| {
        format!(
            "synthCpsAtom: missing entry block at offset {}",
            cfg.entry_off
        )
    })?;

    let n = raws.len();
    let init_free_slots = frame_chunks_init_slots(-(cfg.frame_size as i64), &cfg.chunks);
    let mut entries_opt: Vec<Option<CpsEntryState>> = vec![None; n];
    entries_opt[entry_id] = Some(CpsEntryState {
        locs: entry_arg_locs.clone(),
        sp_off: 0,
        saved: entry_saved.clone(),
        ret_state: SavedLocState::InReg,
        free_slots: init_free_slots.clone(),
    });

    // Forward fixpoint (LIFO stack matching Lean `b :: rest`).
    let mut work: Vec<BlockId> = vec![entry_id];
    let max_iters = n * 64 + 64;
    for _ in 0..max_iters {
        let Some(b) = work.pop() else {
            break;
        };
        let rb = raws[b];
        if rb.dead {
            continue;
        }
        let Some(es) = entries_opt[b].clone() else {
            continue;
        };
        let st0 = FrameState {
            loc_map: LocMap::of_params(&es.locs),
            sp_off: es.sp_off,
            saved: es.saved,
            ret_state: es.ret_state,
            spills: cfg.spills.clone(),
            free_slots: es.free_slots,
            d64_spills: Vec::new(),
        };
        let res = sim_cps_block_full(atom, cc_table, cc, cfg, &raws, rb, st0)?;
        for edge in [res.edge1, res.edge2].into_iter().flatten() {
            let (tgt, lm, st_end) = edge;
            let tgt_rb = raws[tgt];
            let out_locs = if tgt_rb.dead {
                Vec::new()
            } else {
                let raw_keys: Vec<Arm64Loc> = lm.0.iter().map(|&(l, _)| l).collect();
                canon_locs(&raw_keys)
            };
            match &mut entries_opt[tgt] {
                None => {
                    entries_opt[tgt] = Some(CpsEntryState {
                        locs: out_locs,
                        sp_off: st_end.sp_off,
                        saved: st_end.saved,
                        ret_state: st_end.ret_state,
                        free_slots: st_end.free_slots,
                    });
                    if !tgt_rb.dead {
                        work.push(tgt);
                    }
                }
                Some(cur_es) => {
                    if cur_es.sp_off != st_end.sp_off
                        || cur_es.saved != st_end.saved
                        || cur_es.ret_state != st_end.ret_state
                        || !perm_slots(&cur_es.free_slots, &st_end.free_slots)
                    {
                        return Err(format!(
                            "synthCpsAtom: mismatched stack/saved state at block {tgt} (offset {})",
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
                            work.push(tgt);
                        }
                    }
                }
            }
        }
    }

    let mut full_entries = Vec::with_capacity(n);
    for i in 0..n {
        match entries_opt[i].take() {
            Some(es) => full_entries.push(es),
            None => {
                if raws[i].dead {
                    full_entries.push(CpsEntryState {
                        locs: Vec::new(),
                        sp_off: 0,
                        saved: entry_saved.clone(),
                        ret_state: SavedLocState::InReg,
                        free_slots: init_free_slots.clone(),
                    });
                } else {
                    return Err(format!(
                        "synthCpsAtom: unreachable live block {i} at offset {}",
                        raws[i].off
                    ));
                }
            }
        }
    }

    // Pass 1: emit with maximal defined locations.
    let (_hints1, fn1_full, inv_blks1) = emit_cps_fn_from_entries(
        atom,
        cc_table,
        cc,
        cfg,
        entry_id,
        &entry_arg_locs,
        &entry_saved,
        &raws,
        &full_entries,
    )?;

    // Pass 2: prune non-entry block parameters via exact backward liveness.
    let dead_flags: Vec<bool> = raws.iter().map(|rb| rb.dead).collect();
    let entry_locs_vec: Vec<Vec<Arm64Loc>> = full_entries.iter().map(|e| e.locs.clone()).collect();
    let invoke_overrides: Vec<Option<usize>> = inv_blks1
        .iter()
        .map(|&is_inv| if is_inv { Some(3) } else { None })
        .collect();
    let pruned_locs = prune_entry_locs_by_liveness(
        cc_table,
        entry_id,
        &entry_arg_locs,
        &dead_flags,
        &entry_locs_vec,
        &fn1_full,
        Some(&invoke_overrides),
    );
    let mut pruned_entries = full_entries;
    for (es, locs) in pruned_entries.iter_mut().zip(pruned_locs) {
        es.locs = locs;
    }

    let (hints, fn1, _inv_blks2) = emit_cps_fn_from_entries(
        atom,
        cc_table,
        cc,
        cfg,
        entry_id,
        &entry_arg_locs,
        &entry_saved,
        &raws,
        &pruned_entries,
    )?;
    Ok((hints, fn1))
}

/// Synthesize `(CpsAtomHints, l1Fn, l2Fn)` for `atom`, raising `l1Fn` through canonical L2
/// passes under `l2_hints`, matching `ProofLib.Arm64.V4.synthCpsAtomL2`.
pub fn synth_cps_atom_l2(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cfg: &CpsAtomSynthConfig,
    l2_hints: &L2Hints,
) -> Result<(CpsAtomHints, V4Fn, V4Fn), String> {
    let (hints, l1_fn) = synth_cps_atom(atom, cc_table, cfg)?;
    let l2_fn = raise_fn(LeakModel::Erased, &l1_fn, l2_hints);
    Ok((hints, l1_fn, l2_fn))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4_synth::arm64_decode::RelocSite;
    use crate::v4_synth::ir::{AtomId, MemW, Ty};

    fn words_to_bytes(words: &[u32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(words.len() * 4);
        for &w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    fn mk_atom(words: &[u32], relocs: Vec<RelocSite>) -> SynthAtom {
        SynthAtom {
            id: AtomId::new("test_cps.o", 0),
            bytes: words_to_bytes(words),
            relocs,
        }
    }

    #[test]
    fn cps_bfxil_32bit_helper_and_end_to_end() {
        // BFXIL w0, w1, #0, #8 => sf=0, opc=01, 100110, N=0, immr=0, imms=7, rn=1, rd=0
        let bfxil_w0_w1_8: u32 =
            (0b01 << 29) | (0b100110 << 23) | (0 << 16) | (7 << 10) | (1 << 5) | 0;
        let ret_w: u32 = 0xd65f_03c0;
        let cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0), Arm64Loc::X(1)], vec![Arm64Loc::X(0)]);

        // Direct test of `synth_arm64_bfxil_insn` (exact 3-op fallback matching Lean).
        let insn = decode(bfxil_w0_w1_8).expect("decode bfxil");
        let fs0 = FrameState {
            loc_map: LocMap::of_params(&[Arm64Loc::X(0), Arm64Loc::X(1)]),
            sp_off: 0,
            saved: preserved_all_in_reg(&cc),
            ret_state: SavedLocState::InReg,
            spills: vec![],
            free_slots: vec![],
            d64_spills: vec![],
        };
        let (bfx_ops, fs1) = synth_arm64_bfxil_insn(&cc, &insn, &fs0).expect("bfxil helper");
        assert_eq!(
            bfx_ops,
            vec![
                Op::Pure(CorePureOp::InsertBits(W::W64, 0, 8), vec![1, 0]),
                Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![0]),
                Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
            ]
        );
        assert_eq!(fs1.loc_map.get(Arm64Loc::X(0)), Some(0));

        // End-to-end through `synth_cps_atom` (delegates to `synth_no_reloc_step` first,
        // matching Lean `synthCpsNoRelocStep` -> `synthArm64AtomNoRelocStep` -> `aluBfmOps`).
        let atom = mk_atom(&[bfxil_w0_w1_8, ret_w], vec![]);
        let cc_table = vec![(0u32, cc)];
        let cfg = CpsAtomSynthConfig {
            fn_cc: 0,
            ..Default::default()
        };
        let (hints, fn1) = synth_cps_atom(&atom, &cc_table, &cfg).expect("bfxil cps synth");
        assert_eq!(hints.blocks.len(), 1);
        assert_eq!(fn1.blocks.len(), 1);
        assert_eq!(
            fn1.blocks[0].ops,
            vec![
                Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![1]),
                Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![1]),
                Op::Pure(CorePureOp::InsertBits(W::W32, 0, 8), vec![1, 0]),
                Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
            ]
        );
        assert_eq!(fn1.blocks[0].term, Term::Ret(vec![0]));
    }

    #[test]
    fn cps_entry_off_adrp_sym_and_noreturn_call() {
        // Off 0: dead cold pad (NOP)
        // Off 4 (entry): ADRP x0, sym + ADD x0, x0, :lo12:sym (8 bytes -> off 4..12)
        // Off 12: BL __throw_helper (noreturn CPS call)
        let nop: u32 = 0xd503_201f;
        let adrp_x0: u32 = 0x9000_0000;
        let add_x0_x0_0: u32 = 0x9100_0000;
        let bl_0: u32 = 0x9400_0000;

        let sym_target = TargetRef::Sym {
            name: "g_msg".to_string(),
            weak: false,
        };
        let throw_target = TargetRef::Sym {
            name: "__throw_helper".to_string(),
            weak: false,
        };
        let atom = mk_atom(
            &[nop, adrp_x0, add_x0_x0_0, bl_0],
            vec![
                RelocSite {
                    offset: 4,
                    kind: RelocKind::AdrpHi21,
                    target: sym_target.clone(),
                    addend: 16,
                },
                RelocSite {
                    offset: 8,
                    kind: RelocKind::AddLo12,
                    target: sym_target.clone(),
                    addend: 16,
                },
                RelocSite {
                    offset: 12,
                    kind: RelocKind::Call26,
                    target: throw_target.clone(),
                    addend: 0,
                },
            ],
        );

        let fn_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(1)], vec![Arm64Loc::X(0)]);
        let throw_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0), Arm64Loc::X(1)], vec![]);
        let cc_table = vec![(0u32, fn_cc), (1u32, throw_cc)];

        let cfg = CpsAtomSynthConfig {
            fn_cc: 0,
            entry_off: 4,
            entry_arg_locs: Some(vec![Arm64Loc::X(1)]),
            entry_saved: Some(vec![(Arm64Loc::X(19), SavedLocState::InReg)]),
            adrp_syms: vec![CpsAdrpSymDesc {
                off: 4,
                sym: 7,
                target: sym_target,
                addend: 16,
            }],
            cps_calls: vec![CpsNoreturnSpec {
                off: 12,
                sym: 9,
                target: throw_target,
                addend: 0,
                cc_id: 1,
                arg_locs: vec![Arm64Loc::X(0), Arm64Loc::X(1)],
            }],
            dead_offsets: vec![0],
            ..Default::default()
        };

        let (hints, fn1, fn2) =
            synth_cps_atom_l2(&atom, &cc_table, &cfg, &L2Hints::default()).expect("cps noreturn");
        assert_eq!(hints.entry_off, 4);
        assert_eq!(fn1.entry, 1);
        assert_eq!(hints.blocks.len(), 2);
        // Unreached dead block at off 0 inherits default entry_saved.
        assert!(hints.blocks[0].dead);
        assert_eq!(
            hints.blocks[0].saved,
            vec![(Arm64Loc::X(19), SavedLocState::InReg)]
        );
        // Live block at off 4 emits symAddr + tailCall.
        assert_eq!(hints.blocks[1].off, 4);
        assert_eq!(hints.blocks[1].insns_len, 3);
        assert_eq!(
            fn1.blocks[1].ops,
            vec![Op::Pure(CorePureOp::SymAddr(7, 16), vec![])]
        );
        // After symAddr pushes x0 at var 0, entry x1 shifts to var 1.
        assert_eq!(fn1.blocks[1].term, Term::TailCall(9, 1, vec![0, 1]));
        assert_eq!(hints.cps_calls.len(), 1);
        assert_eq!(hints.cps_calls[0].sp_off, 0);
        assert_eq!(
            hints.cps_calls[0].saved,
            vec![(Arm64Loc::X(19), SavedLocState::InReg)]
        );
        assert_eq!(fn2.entry, 1);
    }

    #[test]
    fn cps_invoke_three_push_liveness_and_allocas_align_8() {
        // Frame: 32 bytes = [LocalAlloca(0, 16), Saved (x29 @ -16), Saved (x30 @ -8)].
        // Off 0:  STP x29, x30, [sp, #-32]!  (0xa9be_7bfd)
        //         Wait: STP pre-index stores x29 at [sp-32], x30 at [sp-24].
        //         Let's use chunks = [Saved, Saved, LocalAlloca(0, 16)] so free slots are -32, -24!
        // Off 4:  MOV x19, x0                (0xaa00_03f3) -> wait: x19 is callee-saved, so
        //         just keep x0 as arg and check x29 or pass an extra arg through!
        //         Actually: let's save x19 too, or better yet, keep frame = 32:
        //         chunks = [Saved (-32), Saved (-24), LocalAlloca(0, 16) (-16..0)]
        //         Off 0: STP x29, x30, [sp, #-32]! -> spills x29 @ -32, x30 @ -24, sp_off = -32.
        //         Off 4: MOV x29, x1               -> x29 is now spilled, so we can clobber x29!
        //                (0xaa01_03fd: ORR x29, xzr, x1)
        //         Off 8: BL may_throw (invoke: norm=12, lp=20)
        //                Notice invoke_cc has ret_locs = [x0] (1 ret loc in ccTable),
        //                but CPS invoke ALWAYS pushes 3 values [isUnwind, x0, x1]!
        //                Surviving x29 is at var 3+... and must remain live in normal & lp blocks!
        // Off 12 (normal): ADD x0, x0, x29   (0x8b1d_0000)
        // Off 16: LDP x29, x30, [sp], #32    (0xa8c2_7bfd)
        // Off 20: RET                        (0xd65f_03c0)
        // Off 24 (lp):     ADD x0, x1, x29   (0x8b1d_0020)
        // Off 28: LDP x29, x30, [sp], #32    (0xa8c2_7bfd)
        // Off 32: RET                        (0xd65f_03c0)
        let stp_x29_x30_pre32: u32 = 0xa9be_7bfd;
        let mov_x29_x1: u32 = 0xaa01_03fd;
        let bl_0: u32 = 0x9400_0000;
        let add_x0_x0_x29: u32 = 0x8b1d_0000;
        let ldp_x29_x30_post32: u32 = 0xa8c2_7bfd;
        let ret_w: u32 = 0xd65f_03c0;
        let add_x0_x1_x29: u32 = 0x8b1d_0020;

        let inv_target = TargetRef::Sym {
            name: "may_throw".to_string(),
            weak: false,
        };
        let atom = mk_atom(
            &[
                stp_x29_x30_pre32,
                mov_x29_x1,
                bl_0,
                add_x0_x0_x29,
                ldp_x29_x30_post32,
                ret_w,
                add_x0_x1_x29,
                ldp_x29_x30_post32,
                ret_w,
            ],
            vec![RelocSite {
                offset: 8,
                kind: RelocKind::Call26,
                target: inv_target.clone(),
                addend: 0,
            }],
        );

        let fn_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0), Arm64Loc::X(1)], vec![Arm64Loc::X(0)]);
        // Deliberately give invoke callee CC only 1 ret_loc in cc_table to verify the 3-push override!
        let inv_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let cc_table = vec![(0u32, fn_cc), (1u32, inv_cc)];

        let cfg = CpsAtomSynthConfig {
            fn_cc: 0,
            frame_size: 32,
            chunks: vec![
                FrameChunk::Saved,
                FrameChunk::Saved,
                FrameChunk::LocalAlloca { slot: 0, size: 16 },
            ],
            invokes: vec![CpsInvokeSpec {
                off: 8,
                lp_off: 24,
                sym: 3,
                target: inv_target,
                addend: 0,
                cc_id: 1,
                arg_locs: vec![Arm64Loc::X(0)],
            }],
            ..Default::default()
        };

        let (hints, fn1, fn2) =
            synth_cps_atom_l2(&atom, &cc_table, &cfg, &L2Hints::default()).expect("cps invoke");
        assert_eq!(fn1.allocas.len(), 1);
        assert_eq!(fn1.allocas[0].size, 16);
        assert_eq!(fn1.allocas[0].align, 8);
        assert_eq!(hints.blocks.len(), 3);
        assert_eq!(hints.invokes.len(), 1);
        assert_eq!(hints.invokes[0].sp_off, -32);
        assert_eq!(
            hints.invokes[0].ret_state,
            SavedLocState::Spilled {
                off_from_entry_sp: -24,
                w: MemW::W64
            }
        );

        // Entry block (blk 0): `MOV x29, x1` (`ORR x29, xzr, x1` -> Const 0 + Or) then `Op::Call`
        // + CondBr(2, lp=2, lp_args, norm=1, norm_args).
        assert_eq!(
            fn1.blocks[0].ops,
            vec![
                Op::Pure(CorePureOp::Const(W::W64, 0), vec![]),
                Op::Pure(CorePureOp::Bin(super::super::ir::BinOp::Or, W::W64), vec![0, 1]),
                Op::Call(3, 1, vec![3]),
            ]
        );
        match &fn1.blocks[0].term {
            Term::CondBr(cond, lp_blk, lp_args, norm_blk, norm_args) => {
                assert_eq!(*cond, 2);
                assert_eq!(*lp_blk, 2);
                assert_eq!(*norm_blk, 1);
                // Normal block needs x0 (var 1) and x29 (var 0 shifted by 3 -> var 3).
                assert_eq!(norm_args, &vec![1, 3]);
                // Landing pad needs x1 (var 0) and x29 (var 3).
                assert_eq!(lp_args, &vec![0, 3]);
            }
            other => panic!("expected CondBr for invoke, got {other:?}"),
        }
        // Check pruned block params: norm (blk 1) has [x0, x29], lp (blk 2) has [x1, x29].
        assert_eq!(fn1.blocks[1].params, vec![Ty::Int(W::W64), Ty::Int(W::W64)]);
        assert_eq!(fn1.blocks[2].params, vec![Ty::Int(W::W64), Ty::Int(W::W64)]);
        assert_eq!(hints.blocks[1].entry_locs, vec![(Arm64Loc::X(29), 0), (Arm64Loc::X(0), 1)]);
        assert_eq!(hints.blocks[2].entry_locs, vec![(Arm64Loc::X(29), 0), (Arm64Loc::X(1), 1)]);
        assert_eq!(fn2.blocks.len(), 3);
    }
}
