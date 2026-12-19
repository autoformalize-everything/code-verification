// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Forward symbolic dataflow fixpoint, backward unified-`Loc` liveness analysis, and
//! `FnBlockInHint` synthesis (`compute_fn_hints`).

use super::abs_state::{AbsState, AbsVal};
use super::mach_cfg::build_succs;
use super::simd::{
    FmovGprVecKind, SimdInsDupKind, classify_fmov_gpr_vec, classify_simd_ins_dup,
    eval_simd_movi_imm, simd_imm_shift_is_rmw, simd_ld_st1_single_info, simd_ld_st_single_info,
    simd_three_diff_is_rmw,
    simd_three_same_is_rmw, simd_two_reg_misc_is_rmw, valid_simd_mod_imm_rmw,
};
use super::{
    CalleeReg, FnBlockInHint, FnHints, FnMachBlock, FnMachCfg, FnMachInst, FrameLayout,
    FrameRegion, Loc, RelocExpect, SymVal,
};
use crate::atoms::TargetRef;
use crate::cfg::IrTy;
use crate::decode::{Instr, MemWidth, Reg, SimdMemSize};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Compute CFG-wide `(bfs_dist, bfs_visit_order)` from `start_bid`, independent of physical registers.
fn compute_block_bfs_ranks(succs: &[Vec<usize>], start_bid: usize) -> Vec<Option<(usize, usize)>> {
    let n = succs.len();
    let mut ranks: Vec<Option<(usize, usize)>> = vec![None; n];
    let mut queue = VecDeque::new();
    ranks[start_bid] = Some((0, 0));
    queue.push_back((start_bid, 0usize));
    let mut next_visit = 1usize;
    while let Some((u, dist)) = queue.pop_front() {
        for &s in &succs[u] {
            if ranks[s].is_none() {
                ranks[s] = Some((dist + 1, next_visit));
                next_visit += 1;
                queue.push_back((s, dist + 1));
            }
        }
    }
    ranks
}

/// Canonical CFG-order first-use key for a live-in SSA `loc` entering `start_bid`.
/// Completely independent of physical register numbers whenever two live values have distinct
/// earliest use positions along def-free paths from `start_bid`.
fn canonical_ssa_loc_key(
    start_bid: usize,
    loc: Loc,
    succs: &[Vec<usize>],
    bfs_ranks: &[Option<(usize, usize)>],
    first_use: &[BTreeMap<Loc, (usize, usize)>],
    blk_def: &[BTreeSet<Loc>],
    live_in: &[BTreeSet<Loc>],
) -> (u8, usize, usize, usize, usize, Loc) {
    let n = succs.len();
    let mut best: Option<(usize, usize, usize, usize)> = None;
    let mut visited = vec![false; n];
    let mut stack = vec![start_bid];
    visited[start_bid] = true;

    while let Some(u) = stack.pop() {
        if let Some(&(inst_idx, slot_idx)) = first_use[u].get(&loc) {
            if let Some((dist, visit)) = bfs_ranks[u] {
                let cand = (dist, visit, inst_idx, slot_idx);
                best = Some(match best {
                    Some(cur) => cur.min(cand),
                    None => cand,
                });
            }
        }
        if !blk_def[u].contains(&loc) {
            for &s in &succs[u] {
                if !visited[s] && live_in[s].contains(&loc) {
                    visited[s] = true;
                    stack.push(s);
                }
            }
        }
    }

    match best {
        Some((dist, visit, inst_idx, slot_idx)) => (0, dist, visit, inst_idx, slot_idx, loc),
        None => (1, usize::MAX, usize::MAX, usize::MAX, usize::MAX, loc),
    }
}

/// Promote conditionally-undefined private slots (and any non-callee-spill `stp`/`ldp` pair
/// partners) to escaped `Alloca` regions so path-sensitive stack locals use `LowIR` memory ops
/// instead of requiring unconditionally-initialized private slots at CFG joins.
fn promote_maybe_def_slots(
    cfg: &FnMachCfg,
    layout: &FrameLayout,
    abs_in: &[Option<AbsState>],
    maybe_def_slots: &BTreeSet<usize>,
) -> Option<FrameLayout> {
    if maybe_def_slots.is_empty() {
        return None;
    }
    let num_slots = layout.num_slots();
    let mut callee_slots = vec![false; num_slots];
    let mut pair_edges: Vec<(usize, usize)> = Vec::new();
    for (bid, blk) in cfg.blocks.iter().enumerate() {
        let Some(mut st) = abs_in[bid].clone() else {
            continue;
        };
        for (s, av) in st.slots.iter().enumerate() {
            if matches!(
                av,
                AbsVal::Sym(SymVal::SavedCallee(_) | SymVal::SavedD(_))
            ) {
                callee_slots[s] = true;
            }
        }
        for mi in &blk.insts {
            if matches!(mi.reloc, RelocExpect::None) {
                match mi.inst {
                    Instr::Stp {
                        w: crate::decode::RegWidth::W64,
                        addr: crate::decode::AddrMode::Offset(rn, imm),
                        ..
                    }
                    | Instr::Ldp {
                        w: crate::decode::RegWidth::W64,
                        signed: false,
                        addr: crate::decode::AddrMode::Offset(rn, imm),
                        ..
                    } => {
                        if let Some((s1, s2)) = st.resolve_direct_slot_pair(layout, rn, imm) {
                            pair_edges.push((s1, s2));
                        }
                    }
                    Instr::Stp {
                        w: crate::decode::RegWidth::W64,
                        addr: crate::decode::AddrMode::PreIndex(Reg::Sp, imm),
                        ..
                    } => {
                        let mut st_tmp = st.clone();
                        st_tmp.sp_off += imm as i64;
                        if let Some((s1, s2)) = st_tmp.resolve_direct_slot_pair(layout, Reg::Sp, 0)
                        {
                            pair_edges.push((s1, s2));
                        }
                    }
                    Instr::Ldp {
                        w: crate::decode::RegWidth::W64,
                        signed: false,
                        addr: crate::decode::AddrMode::PostIndex(Reg::Sp, _),
                        ..
                    } => {
                        if let Some((s1, s2)) = st.resolve_direct_slot_pair(layout, Reg::Sp, 0) {
                            pair_edges.push((s1, s2));
                        }
                    }
                    _ => {}
                }
            }
            if st.step_inst(layout, mi).is_err() {
                break;
            }
            for (s, av) in st.slots.iter().enumerate() {
                if matches!(
                    av,
                    AbsVal::Sym(SymVal::SavedCallee(_) | SymVal::SavedD(_))
                ) {
                    callee_slots[s] = true;
                }
            }
        }
    }

    let mut promote = maybe_def_slots.clone();
    loop {
        let before = promote.len();
        for &(s1, s2) in &pair_edges {
            if promote.contains(&s1) {
                promote.insert(s2);
            }
            if promote.contains(&s2) {
                promote.insert(s1);
            }
        }
        if promote.len() == before {
            break;
        }
    }
    if promote.iter().any(|&s| s >= num_slots || callee_slots[s]) {
        return None;
    }

    // Rewrite promoted `Slot` regions into `Alloca` regions, coalesce adjacent `Alloca`s so
    // promoted 16-byte pairs remain inside one `Alloca`, and renumber IDs sequentially.
    let mut raw: Vec<FrameRegion> = Vec::with_capacity(layout.regions.len());
    for reg in &layout.regions {
        match reg {
            &FrameRegion::Slot { id, off, width } if promote.contains(&id) => {
                if let Some(FrameRegion::Alloca {
                    off: prev_off,
                    sz: prev_sz,
                    ..
                }) = raw.last_mut()
                {
                    if *prev_off + *prev_sz == off {
                        *prev_sz += width;
                        continue;
                    }
                }
                raw.push(FrameRegion::Alloca {
                    id: 0,
                    off,
                    sz: width,
                });
            }
            &FrameRegion::Alloca { off, sz, .. } => {
                if let Some(FrameRegion::Alloca {
                    off: prev_off,
                    sz: prev_sz,
                    ..
                }) = raw.last_mut()
                {
                    if *prev_off + *prev_sz == off {
                        *prev_sz += sz;
                        continue;
                    }
                }
                raw.push(FrameRegion::Alloca { id: 0, off, sz });
            }
            other => raw.push(other.clone()),
        }
    }
    let mut next_alloca = 0usize;
    let mut next_slot = 0usize;
    for reg in &mut raw {
        match reg {
            FrameRegion::Alloca { id, .. } => {
                *id = next_alloca;
                next_alloca += 1;
            }
            FrameRegion::Slot { id, .. } => {
                *id = next_slot;
                next_slot += 1;
            }
            FrameRegion::Pad { .. } => {}
        }
    }
    Some(FrameLayout {
        frame_size: layout.frame_size,
        max_callee_stack: layout.max_callee_stack,
        regions: raw,
        stack_args_bytes: layout.stack_args_bytes,
    })
}

fn is_call_reloc(reloc: &RelocExpect) -> bool {
    matches!(
        reloc,
        RelocExpect::Call26 { .. }
            | RelocExpect::Call26Sret { .. }
            | RelocExpect::Blr { .. }
            | RelocExpect::SelfCall { .. }
    )
}

fn apply_preserve_d_masks(cfg: &mut FnMachCfg, masks: &[(usize, usize, u8)]) {
    for blk in &mut cfg.blocks {
        for mi in &mut blk.insts {
            match &mut mi.reloc {
                RelocExpect::Call26 {
                    preserve_d_mask, ..
                }
                | RelocExpect::Call26Sret {
                    preserve_d_mask, ..
                }
                | RelocExpect::Blr {
                    preserve_d_mask, ..
                }
                | RelocExpect::SelfCall {
                    preserve_d_mask, ..
                } => *preserve_d_mask = 0,
                _ => {}
            }
        }
    }
    for &(bid, inst_idx, mask) in masks {
        match &mut cfg.blocks[bid].insts[inst_idx].reloc {
            RelocExpect::Call26 {
                preserve_d_mask, ..
            }
            | RelocExpect::Call26Sret {
                preserve_d_mask, ..
            }
            | RelocExpect::Blr {
                preserve_d_mask, ..
            }
            | RelocExpect::SelfCall {
                preserve_d_mask, ..
            } => *preserve_d_mask = mask,
            _ => {}
        }
    }
}

fn simd_mem_size_mask(sz: SimdMemSize) -> u16 {
    match sz {
        SimdMemSize::B8 => 0x0001,
        SimdMemSize::H16 => 0x0003,
        SimdMemSize::S32 => 0x000f,
        SimdMemSize::D64 => 0x00ff,
        SimdMemSize::Q128 => 0xffff,
    }
}

fn mem_width_bytes(w: MemWidth) -> usize {
    match w {
        MemWidth::B8 => 1,
        MemWidth::H16 => 2,
        MemWidth::W32 => 4,
        MemWidth::X64 => 8,
    }
}

fn lane_byte_mask(esize_bytes: usize, lane_idx: usize) -> u16 {
    let shift = lane_idx.saturating_mul(esize_bytes);
    if shift >= 16 || esize_bytes == 0 {
        return 0;
    }
    let width = esize_bytes.min(16 - shift);
    (((1u32 << width) - 1) << shift) as u16
}

fn simd_ins_dup_lanes(imm5: u8, imm4: u8) -> Option<(usize, usize, usize)> {
    if (imm5 & 1) != 0 {
        Some((1, (imm5 >> 1) as usize, imm4 as usize))
    } else if (imm5 & 2) != 0 {
        Some((2, (imm5 >> 2) as usize, (imm4 >> 1) as usize))
    } else if (imm5 & 4) != 0 {
        Some((4, (imm5 >> 3) as usize, (imm4 >> 2) as usize))
    } else if (imm5 & 8) != 0 {
        Some((8, (imm5 >> 4) as usize, (imm4 >> 3) as usize))
    } else {
        None
    }
}

/// Per-instruction 16-byte SIMD register read/write summary.
///
/// `writes` lists `(vreg, written_byte_mask)` (bytes overwritten unconditionally), `reads` lists
/// `(vreg, read_byte_mask)` (bytes whose prior values are genuinely observed), and `partial_rmw`
/// lists `Some(vreg)` when `FnLift` performs a `readVreg(vreg)` solely to preserve untouched lanes
/// during a partial-lane write (`ins`, `ld1` single, `fmov v.d[1]`, high-half narrowing).
pub(crate) struct SimdVregEffects {
    pub(crate) reads: Vec<(u8, u16)>,
    pub(crate) writes: Vec<(u8, u16)>,
    pub(crate) partial_rmw: Vec<u8>,
    pub(crate) is_call: bool,
}

pub(crate) fn simd_vreg_effects(mi: &FnMachInst) -> SimdVregEffects {
    let mut eff = SimdVregEffects {
        reads: Vec::new(),
        writes: Vec::new(),
        partial_rmw: Vec::new(),
        is_call: false,
    };
    if is_call_reloc(&mi.reloc) {
        eff.is_call = true;
        let (varg_count, vret_count) = match mi.reloc {
            RelocExpect::Call26 {
                varg_count,
                vret_count,
                ..
            }
            | RelocExpect::Call26Sret {
                varg_count,
                vret_count,
                ..
            }
            | RelocExpect::SelfCall {
                varg_count,
                vret_count,
                ..
            }
            | RelocExpect::Blr {
                varg_count,
                vret_count,
                ..
            } => (varg_count, vret_count),
            _ => (0, 0),
        };
        for v in 0..varg_count.min(8) {
            eff.reads.push((v as u8, 0xffff));
        }
        for v in 0..vret_count.min(8) {
            eff.writes.push((v as u8, 0xffff));
        }
        return eff;
    }
    if let RelocExpect::Jump26 { varg_count, .. }
    | RelocExpect::Jump26Sret { varg_count, .. }
    | RelocExpect::SelfTailCall { varg_count, .. }
    | RelocExpect::TailBr { varg_count, .. } = mi.reloc
    {
        for v in 0..varg_count.min(8) {
            eff.reads.push((v as u8, 0xffff));
        }
        return eff;
    }
    match mi.inst {
        Instr::LdrSimd { vt, .. } => {
            eff.writes.push((vt, 0xffff));
        }
        Instr::StrSimd { sz, vt, .. } => {
            eff.reads.push((vt, simd_mem_size_mask(sz)));
        }
        Instr::LdpSimd { vt1, vt2, .. } => {
            eff.writes.push((vt1, 0xffff));
            eff.writes.push((vt2, 0xffff));
        }
        Instr::StpSimd { sz, vt1, vt2, .. } => {
            let m = simd_mem_size_mask(sz);
            eff.reads.push((vt1, m));
            eff.reads.push((vt2, m));
        }
        Instr::FmovGprVec {
            sf,
            ftype,
            rmode,
            opcode,
            rn,
            rd,
        } => match classify_fmov_gpr_vec(sf, ftype, rmode, opcode) {
            Some(FmovGprVecKind::ToGpr64FromD) => eff.reads.push((rn, 0x00ff)),
            Some(FmovGprVecKind::ToGpr32FromS) => eff.reads.push((rn, 0x000f)),
            Some(FmovGprVecKind::ToGpr64FromHiD) => eff.reads.push((rn, 0xff00)),
            Some(FmovGprVecKind::ToDFromGpr64 | FmovGprVecKind::ToSFromGpr32) => {
                eff.writes.push((rd, 0xffff));
            }
            Some(FmovGprVecKind::ToHiDFromGpr64) => {
                eff.writes.push((rd, 0xff00));
                eff.partial_rmw.push(rd);
            }
            Some(FmovGprVecKind::IntToFp { .. }) => {
                // Scalar writes clear the rest of the architectural V register.
                eff.writes.push((rd, 0xffff));
            }
            None => {}
        },
        Instr::GprFixedToFp { rd, .. } => eff.writes.push((rd, 0xffff)),
        Instr::FmulElemScalar { is64, index, rm, rn, rd } => {
            let (mask, bytes) = if is64 { (0xff, 8) } else { (0xf, 4) };
            eff.reads.push((rn, mask));
            eff.reads.push((rm, mask << (bytes * index)));
            eff.writes.push((rd, 0xffff));
        }
        Instr::FpDataProc1 { ftype, rn, rd, .. } => {
            eff.reads.push((rn, if ftype == 1 { 0x00ff } else { 0x000f }));
            eff.writes.push((rd, 0xffff));
        }
        Instr::FpDataProc2 { ftype, rm, rn, rd, .. } => {
            let m = if ftype == 1 { 0x00ff } else { 0x000f };
            eff.reads.push((rn, m));
            eff.reads.push((rm, m));
            eff.writes.push((rd, 0xffff));
        }
        Instr::SimdIntToFpScalar { is64, rn, rd, .. } => {
            let m = if is64 { 0x00ff } else { 0x000f };
            eff.reads.push((rn, m));
            eff.writes.push((rd, 0xffff));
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
            if immh == 0 {
                if eval_simd_movi_imm(q, op, immh, immb, opcode, rn).is_some() {
                    eff.writes.push((rd, 0xffff));
                } else if valid_simd_mod_imm_rmw(opcode) {
                    eff.reads.push((rd, if q { 0xffff } else { 0x00ff }));
                    eff.writes.push((rd, 0xffff));
                }
            } else {
                eff.reads.push((rn, 0xffff));
                if q && matches!(opcode, 0b10000 | 0b10001 | 0b10010 | 0b10011) {
                    // Narrowing high-half (`shrn2`/`rshrn2`/`sqshrn2`/`sqshrun2`): writes [64..128).
                    eff.writes.push((rd, 0xff00));
                    eff.partial_rmw.push(rd);
                } else if simd_imm_shift_is_rmw(q, op, opcode) {
                    eff.reads.push((rd, if q { 0xffff } else { 0x00ff }));
                    eff.writes.push((rd, 0xffff));
                } else {
                    eff.writes.push((rd, 0xffff));
                }
            }
        }
        Instr::SimdInsDup {
            q,
            op,
            imm5,
            imm4,
            rn,
            rd,
        } => match classify_simd_ins_dup(q, op, imm5, imm4) {
            Some(SimdInsDupKind::DupGpr) => {
                eff.writes.push((rd, 0xffff));
            }
            Some(SimdInsDupKind::DupElem) => {
                let m = simd_ins_dup_lanes(imm5, imm4)
                    .map(|(esize, dst_lane, _)| lane_byte_mask(esize, dst_lane))
                    .unwrap_or(0xffff);
                eff.reads.push((rn, m));
                eff.writes.push((rd, 0xffff));
            }
            Some(SimdInsDupKind::InsGpr) => {
                let m = simd_ins_dup_lanes(imm5, imm4)
                    .map(|(esize, dst_lane, _)| lane_byte_mask(esize, dst_lane))
                    .unwrap_or(0);
                eff.writes.push((rd, m));
                eff.partial_rmw.push(rd);
            }
            Some(SimdInsDupKind::InsElem) => {
                let (src_m, dst_m) = simd_ins_dup_lanes(imm5, imm4)
                    .map(|(esize, dst_lane, src_lane)| {
                        (
                            lane_byte_mask(esize, src_lane),
                            lane_byte_mask(esize, dst_lane),
                        )
                    })
                    .unwrap_or((0xffff, 0));
                eff.reads.push((rn, src_m));
                eff.writes.push((rd, dst_m));
                eff.partial_rmw.push(rd);
            }
            Some(SimdInsDupKind::MoveToGpr { .. }) => {
                let m = simd_ins_dup_lanes(imm5, imm4)
                    .map(|(esize, dst_lane, _)| lane_byte_mask(esize, dst_lane))
                    .unwrap_or(0xffff);
                eff.reads.push((rn, m));
            }
            None => {}
        },
        Instr::SimdThreeSame {
            q,
            u,
            size,
            rm,
            opcode,
            rn,
            rd,
        } => {
            let m = if q { 0xffff } else { 0x00ff };
            eff.reads.push((rn, m));
            eff.reads.push((rm, m));
            if simd_three_same_is_rmw(u, size, opcode) {
                eff.reads.push((rd, m));
            }
            eff.writes.push((rd, 0xffff));
        }
        Instr::SimdTwoRegMisc {
            q,
            size,
            opcode,
            rn,
            rd,
            ..
        } => {
            eff.reads.push((rn, 0xffff));
            if q && (opcode == 0b10010 || opcode == 0b10100) && size != 0b11 {
                // High-half narrowing (`xtn2`, `sqxtn2`, `uqxtn2`, `sqxtun2`): writes [64..128).
                eff.writes.push((rd, 0xff00));
                eff.partial_rmw.push(rd);
            } else {
                if simd_two_reg_misc_is_rmw(q, size, opcode) {
                    eff.reads.push((rd, if q { 0xffff } else { 0x00ff }));
                }
                eff.writes.push((rd, 0xffff));
            }
        }
        Instr::SimdAcrossLanes { rn, rd, .. }
        | Instr::SimdDupScalar { rn, rd, .. }
        | Instr::SimdAddpScalar { rn, rd }
        | Instr::SimdShlScalar { rn, rd, .. } => {
            eff.reads.push((rn, 0xffff));
            eff.writes.push((rd, 0xffff));
        }
        Instr::SimdPermute { rm, rn, rd, .. }
        | Instr::SimdExt { rm, rn, rd, .. }
        | Instr::SimdPmull { rm, rn, rd, .. } => {
            eff.reads.push((rn, 0xffff));
            eff.reads.push((rm, 0xffff));
            eff.writes.push((rd, 0xffff));
        }
        Instr::SimdTbl {
            q,
            rm,
            len,
            is_tbx,
            rn,
            rd,
            ..
        } => {
            for k in 0..=(len as u8) {
                eff.reads.push(((rn + k) & 31, 0xffff));
            }
            eff.reads.push((rm, 0xffff));
            if is_tbx {
                eff.reads.push((rd, if q { 0xffff } else { 0x00ff }));
            }
            eff.writes.push((rd, 0xffff));
        }
        Instr::SimdThreeDiff {
            q,
            rm,
            opcode,
            rn,
            rd,
            ..
        } => {
            eff.reads.push((rn, 0xffff));
            eff.reads.push((rm, 0xffff));
            if q && (opcode == 4 || opcode == 6) {
                // High-half narrowing (`addhn2`, `raddhn2`, `subhn2`, `rsubhn2`): writes [64..128).
                eff.writes.push((rd, 0xff00));
                eff.partial_rmw.push(rd);
            } else {
                if simd_three_diff_is_rmw(q, opcode) {
                    eff.reads.push((rd, 0xffff));
                }
                eff.writes.push((rd, 0xffff));
            }
        }
        Instr::St1SinglePost {
            q,
            opcode,
            s_bit,
            size,
            vt,
            ..
        } => {
            let m = simd_ld_st1_single_info(q, opcode, s_bit, size)
                .map(|(mw, lane)| lane_byte_mask(mem_width_bytes(mw), lane))
                .unwrap_or(0xffff);
            eff.reads.push((vt, m));
        }
        Instr::SimdLdSt1Single {
            is_load,
            q,
            opcode,
            s_bit,
            size,
            vt,
            ..
        } => {
            let m = simd_ld_st1_single_info(q, opcode, s_bit, size)
                .map(|(mw, lane)| lane_byte_mask(mem_width_bytes(mw), lane))
                .unwrap_or(if is_load { 0 } else { 0xffff });
            if is_load {
                eff.writes.push((vt, m));
                eff.partial_rmw.push(vt);
            } else {
                eff.reads.push((vt, m));
            }
        }
        Instr::SimdLdStSingle {
            is_load,
            q,
            selem,
            scale,
            s_bit,
            size,
            vt,
            ..
        } => {
            let m = simd_ld_st_single_info(q, scale, s_bit, size)
                .map(|(mw, lane)| lane_byte_mask(mem_width_bytes(mw), lane))
                .unwrap_or(if is_load { 0 } else { 0xffff });
            for k in 0..selem {
                let vr = (vt + k as u8) & 31;
                if is_load {
                    eff.writes.push((vr, m));
                    eff.partial_rmw.push(vr);
                } else {
                    eff.reads.push((vr, m));
                }
            }
        }
        Instr::SimdLdSt1Multi {
            is_load, nregs, vt, ..
        } => {
            for k in 0..nregs {
                let vr = (vt + k as u8) & 31;
                if is_load {
                    eff.writes.push((vr, 0xffff));
                } else {
                    eff.reads.push((vr, 0xffff));
                }
            }
        }
        Instr::SimdLdStMulti {
            is_load, selem, vt, ..
        } => {
            for k in 0..selem {
                let vr = (vt + k as u8) & 31;
                if is_load {
                    eff.writes.push((vr, 0xffff));
                } else {
                    eff.reads.push((vr, 0xffff));
                }
            }
        }
        Instr::SimdLd1r { vt, .. } => {
            eff.writes.push((vt, 0xffff));
        }
        Instr::SimdLd4r { vt, .. } => {
            for k in 0..4u8 {
                eff.writes.push(((vt + k) & 31, 0xffff));
            }
        }
        _ => {}
    }
    eff
}

pub(crate) struct SimdCallPrep {
    pub(crate) possible_vargs: usize,
    pub(crate) guaranteed_vargs: usize,
    conditional: u8,
    available: u8,
}

fn external_call_id(reloc: &RelocExpect) -> Option<usize> {
    match reloc {
        RelocExpect::Call26 { sym_id, target: TargetRef::Sym { .. }, .. }
        | RelocExpect::Call26Sret { sym_id, target: TargetRef::Sym { .. }, .. }
        | RelocExpect::Jump26 { sym_id, target: TargetRef::Sym { .. }, .. }
        | RelocExpect::Jump26Sret { sym_id, target: TargetRef::Sym { .. }, .. } => Some(*sym_id),
        _ => None,
    }
}

/// Keep validity masks from different paths distinct, so a prepared prefix cannot
/// be formed from registers written on mutually exclusive paths. For paths with
/// the same validity mask, union the registers written and not subsequently read.
pub(crate) fn compute_simd_call_prep(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    entry_mask: u8,
) -> BTreeMap<usize, SimdCallPrep> {
    // A conditional scalar result can supply a variadic FP operand. Vector
    // scratch writes alone only count within the prefix valid on every path.
    #[derive(Clone, Copy, Default, PartialEq)]
    struct UnusedWrites {
        any: u8,
        scalar: u8,
    }
    type Paths = BTreeMap<u8, UnusedWrites>;

    fn merge(paths: &mut Paths, valid: u8, dead: UnusedWrites) -> bool {
        use std::collections::btree_map::Entry;
        match paths.entry(valid) {
            Entry::Vacant(e) => {
                e.insert(dead);
                true
            }
            Entry::Occupied(mut e) => {
                let merged = UnusedWrites {
                    any: e.get().any | dead.any,
                    scalar: e.get().scalar | dead.scalar,
                };
                let changed = merged != *e.get();
                e.insert(merged);
                changed
            }
        }
    }

    fn step(paths: &mut Paths, inst: &Instr, eff: &SimdVregEffects) {
        let mask = |effects: &[(u8, u16)], full_only: bool| {
            effects
                .iter()
                .filter(|&&(v, bytes)| v < 8 && (!full_only || bytes == 0xffff))
                .fold(0u8, |acc, &(v, _)| acc | (1 << v))
        };
        let full = mask(&eff.writes, true);
        if eff.is_call {
            // Call results have no width information and may be scalar.
            *paths = Paths::from([(full, UnusedWrites { any: full, scalar: full })]);
        } else {
            let read = mask(&eff.reads, false);
            let written = mask(&eff.writes, false);
            if read != 0 || written != 0 {
                let scalar = match inst {
                    Instr::LdrSimd { sz: SimdMemSize::S32 | SimdMemSize::D64, .. }
                    | Instr::LdpSimd { sz: SimdMemSize::S32 | SimdMemSize::D64, .. }
                    | Instr::FmovGprVec { .. }
                    | Instr::GprFixedToFp { .. }
                    | Instr::SimdIntToFpScalar { .. }
                    | Instr::FpDataProc1 { .. }
                    | Instr::FpDataProc2 { .. }
                    | Instr::FmulElemScalar { .. }
                    | Instr::SimdAcrossLanes { .. }
                    | Instr::SimdDupScalar { .. }
                    | Instr::SimdAddpScalar { .. }
                    | Instr::SimdShlScalar { .. } => full,
                    _ => 0,
                };
                for (valid, dead) in std::mem::take(paths) {
                    let unused = UnusedWrites {
                        any: (dead.any & !read) | written,
                        scalar: (dead.scalar & !(read | written)) | scalar,
                    };
                    merge(paths, valid | full, unused);
                }
            }
        }
    }

    fn summarize(paths: &Paths) -> SimdCallPrep {
        // Find the last prepared register in the consecutive valid prefix from V0.
        let prefix = |valid: u8, dead: u8| {
            let prefix_mask = ((1u16 << valid.trailing_ones()) - 1) as u8;
            (u8::BITS - (prefix_mask & dead).leading_zeros()) as usize
        };
        let mut must = u8::MAX;
        let mut may = 0;
        let mut dead_any = 0;
        let mut scalar_vargs = 0;
        for (&valid, dead) in paths {
            must &= valid;
            may |= valid;
            dead_any |= dead.any;
            scalar_vargs = scalar_vargs.max(prefix(valid, dead.scalar));
        }
        let guaranteed_vargs = prefix(must, dead_any);
        SimdCallPrep {
            possible_vargs: guaranteed_vargs.max(scalar_vargs),
            guaranteed_vargs,
            conditional: may & !must,
            available: may,
        }
    }

    let mut incoming = vec![Paths::new(); cfg.blocks.len()];
    incoming[cfg.entry].insert(entry_mask, UnusedWrites::default());
    let mut calls = BTreeMap::new();
    loop {
        let mut changed = false;
        for (bid, block) in cfg.blocks.iter().enumerate() {
            if block.is_unreachable || incoming[bid].is_empty() {
                continue;
            }
            let mut paths = incoming[bid].clone();
            let mut off = block.start_off;
            for mi in block.insts.iter().chain(&block.term) {
                let eff = simd_vreg_effects(mi);
                if eff.is_call || matches!(
                    mi.reloc,
                    RelocExpect::Jump26 { .. }
                        | RelocExpect::Jump26Sret { .. }
                        | RelocExpect::SelfTailCall { .. }
                        | RelocExpect::TailBr { .. }
                ) {
                    calls.insert(off, summarize(&paths));
                }
                step(&mut paths, &mi.inst, &eff);
                off += mi.byte_len();
            }
            for &succ in &succs[bid] {
                for (&valid, &dead) in &paths {
                    changed |= merge(&mut incoming[succ], valid, dead);
                }
            }
        }
        if !changed {
            return calls;
        }
    }
}

/// Backward 16-byte lane-exact liveness over `v0..v31`.
///
/// Returns `live_in_vbytes[bid][v]`, the bitmask of bytes `[0..16)` of `v` whose value on entry to
/// block `bid` is genuinely read along some path before being overwritten. Partial-lane writes
/// (`ins`, `ld1` single, `fmov v.d[1]`, high-half narrowing) kill only their written lanes and do
/// not spuriously mark untouched lanes as read.
fn compute_live_in_vbytes(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    ret_vregs: &[u8],
    required_calls: Option<&BTreeSet<TargetRef>>,
) -> Vec<[u16; 32]> {
    let call_prep = compute_simd_call_prep(cfg, succs, 0);
    let mut target_vargs = BTreeMap::new();
    for block in &cfg.blocks {
        let mut off = block.start_off;
        for mi in block.insts.iter().chain(&block.term) {
            if let Some(id) = external_call_id(&mi.reloc) {
                if let Some(prep) = call_prep.get(&off) {
                    let count = target_vargs.entry(id).or_insert(0);
                    *count = (*count).max(prep.possible_vargs);
                }
            }
            off += mi.byte_len();
        }
    }
    let n = cfg.blocks.len();
    let mut live_in: Vec<[u16; 32]> = vec![[0u16; 32]; n];
    loop {
        let mut changed = false;
        for bid in (0..n).rev() {
            let block = &cfg.blocks[bid];
            if block.is_unreachable {
                continue;
            }
            let mut cur = [0u16; 32];
            if matches!(block.term.as_ref().map(|t| t.inst), Some(Instr::Ret(_))) {
                for &v in ret_vregs {
                    if let Some(bytes) = cur.get_mut(v as usize) {
                        *bytes = 0xffff;
                    }
                }
            }
            for &s in &succs[bid] {
                for v in 0..32 {
                    cur[v] |= live_in[s][v];
                }
            }
            let mut off = block.term_off() + block.term.as_ref().map_or(0, FnMachInst::byte_len);
            for mi in block.insts.iter().chain(&block.term).rev() {
                off -= mi.byte_len();
                let eff = simd_vreg_effects(mi);
                let optional = match &mi.reloc {
                    RelocExpect::Call26 { sym_id, .. }
                    | RelocExpect::Call26Sret { sym_id, .. }
                    | RelocExpect::Jump26 { sym_id, .. }
                    | RelocExpect::Jump26Sret { sym_id, .. }
                        if !required_calls
                            .is_some_and(|targets| targets.contains(&cfg.sym_sigs[*sym_id].target)) =>
                    {
                        call_prep.get(&off).map_or(0, |prep| {
                            let count = target_vargs.get(sym_id).copied().unwrap_or(0);
                            // An external target's shared signature can include arguments that
                            // are prepared only at other sites. Such a read alone cannot establish
                            // that the caller forwards an entry register to this site.
                            let other_site = ((1u16 << count) - 1) as u8 & !prep.available;
                            prep.conditional | other_site
                        })
                    }
                    _ => 0,
                };
                if eff.is_call {
                    for (v, bytes) in cur.iter_mut().enumerate() {
                        *bytes = if (8..16).contains(&v) { *bytes & 0x00ff } else { 0 };
                    }
                } else {
                    for &(v, wm) in &eff.writes {
                        cur[v as usize] &= !wm;
                    }
                }
                for &(v, rm) in &eff.reads {
                    // Block argument synthesis carries locally prepared values on their
                    // incoming edges and can supply undef for an absent optional argument.
                    if v >= 8 || optional & (1 << v) == 0 {
                        cur[v as usize] |= rm;
                    }
                }
            }
            if cur != live_in[bid] {
                live_in[bid] = cur;
                changed = true;
            }
        }
        if !changed {
            return live_in;
        }
    }
}

fn simd_entry_live(cfg: &FnMachCfg, live: &[u16; 32]) -> [bool; 8] {
    let mut regs = std::array::from_fn(|v| live[v] != 0);
    // An entry instruction that preserves lanes cannot be split to synthesize
    // its undefined input on a preceding edge.
    if let Some(first) = cfg.blocks[cfg.entry].insts.first() {
        for v in simd_vreg_effects(first).partial_rmw {
            if v < 8 {
                regs[v as usize] = true;
            }
        }
    }
    regs
}

pub(crate) fn infer_simd_entry_live(
    cfg: &FnMachCfg,
    succs: &[Vec<usize>],
    ret_vregs: &[u8],
    required_calls: Option<&BTreeSet<TargetRef>>,
) -> [bool; 8] {
    let live_in = compute_live_in_vbytes(cfg, succs, ret_vregs, required_calls);
    simd_entry_live(cfg, &live_in[cfg.entry])
}

/// Split blocks immediately before partial-lane SIMD writes (`ins`, `ld1` single, `fmov v.d[1]`,
/// high-half narrowing) that target an undefined `vreg` either:
/// 1. in the entry block (at `inst_idx > 0`) when the target `vreg` has no genuinely live-in entry
///    bytes (preventing spurious `.vreg` entry arguments), or
/// 2. in any block after a call (`bl`/`blr`) clobbered that `vreg` (allowing `liftReadLocList` on
///    the synthetic fallthrough edge to materialize `undef_v128`).
pub(super) fn split_undef_vreg_rmw_blocks(cfg: &mut FnMachCfg) {
    let Ok(succs) = build_succs(cfg) else {
        return;
    };
    let live_in_vbytes = compute_live_in_vbytes(cfg, &succs, &[], None);
    let entry_live_vregs: [bool; 32] = std::array::from_fn(|v| {
        v < 8 && cfg.entry < live_in_vbytes.len() && live_in_vbytes[cfg.entry][v] != 0
    });

    let mut new_blocks: Vec<FnMachBlock> = Vec::with_capacity(cfg.blocks.len());
    let mut new_entry = cfg.entry;

    for (orig_bid, blk) in cfg.blocks.iter().enumerate() {
        if orig_bid == cfg.entry {
            new_entry = new_blocks.len();
        }
        if blk.is_unreachable || blk.insts.len() <= 1 {
            new_blocks.push(blk.clone());
            continue;
        }

        let mut split_points: Vec<usize> = Vec::new();
        let mut is_entry_segment = orig_bid == cfg.entry;
        let mut defined_in_seg = [false; 32];
        let mut clobbered_in_seg = [false; 32];

        for (i, mi) in blk.insts.iter().enumerate() {
            let eff = simd_vreg_effects(mi);
            if eff.is_call {
                for v in 0..32 {
                    // Only `v0..v7` and `v16..v31` (plus uninitialized `v8..v15`) are guaranteed
                    // clobbered; `d8..d15` live across calls are preserved via `preserve_d_mask`.
                    if !(8..16).contains(&v) || !defined_in_seg[v] {
                        defined_in_seg[v] = false;
                        clobbered_in_seg[v] = true;
                    }
                }
                for &(v, _) in &eff.writes {
                    defined_in_seg[v as usize] = true;
                    clobbered_in_seg[v as usize] = false;
                }
                continue;
            }
            let need_split = i > 0
                && eff.partial_rmw.iter().any(|&vr| {
                    let v = vr as usize;
                    !defined_in_seg[v]
                        && (clobbered_in_seg[v] || (is_entry_segment && !entry_live_vregs[v]))
                });
            if need_split {
                split_points.push(i);
                is_entry_segment = false;
                defined_in_seg = [false; 32];
                clobbered_in_seg = [false; 32];
            }
            for &(v, _) in &eff.writes {
                defined_in_seg[v as usize] = true;
                clobbered_in_seg[v as usize] = false;
            }
        }

        if split_points.is_empty() {
            new_blocks.push(blk.clone());
        } else {
            let mut cur_start = 0usize;
            let mut cur_off = blk.start_off;
            for sp in split_points {
                let seg_insts = blk.insts[cur_start..sp].to_vec();
                let seg_bytes: usize = seg_insts.iter().map(FnMachInst::byte_len).sum();
                new_blocks.push(FnMachBlock {
                    start_off: cur_off,
                    insts: seg_insts,
                    term: None,
                    is_unreachable: false,
                });
                cur_off += seg_bytes;
                cur_start = sp;
            }
            new_blocks.push(FnMachBlock {
                start_off: cur_off,
                insts: blk.insts[cur_start..].to_vec(),
                term: blk.term.clone(),
                is_unreachable: false,
            });
        }
    }

    cfg.blocks = new_blocks;
    cfg.entry = new_entry;
}

/// Ordering strategy for non-entry block SSA parameter locations (`FnBlockInHint::ssa_locs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SsaLocOrder {
    /// Legacy BFS first-use / definition-distance heuristic (V1/V2 default).
    #[default]
    FirstUse,
    /// Canonical register/location order (`Gpr(0..30) < Vreg(0..31) < Slot(0..) < StackArg(0..)`).
    /// Entry block always retains exact ABI order (`[x8?], x0..x7, v0..v7, stackArgs`).
    CanonicalReg,
}

/// Compute `FnHints` via forward symbolic dataflow + backward unified-`Loc` liveness.
/// Automatically promotes conditionally-undefined non-callee-spill private slots to escaped
/// `Alloca` regions and re-runs liveness until convergence.
pub fn compute_fn_hints(
    cfg: &FnMachCfg,
    layout: FrameLayout,
    entry_args: &[u8],
    ret_regs: &[u8],
) -> Result<FnHints> {
    compute_fn_hints_with_order(cfg, layout, entry_args, ret_regs, SsaLocOrder::FirstUse)
}

/// Compute `FnHints` with an explicit non-entry block SSA location ordering strategy.
pub fn compute_fn_hints_with_order(
    cfg: &FnMachCfg,
    layout: FrameLayout,
    entry_args: &[u8],
    ret_regs: &[u8],
    ssa_loc_order: SsaLocOrder,
) -> Result<FnHints> {
    compute_fn_hints_with_vregs_and_order(
        cfg,
        layout,
        entry_args,
        &[],
        ret_regs,
        &[],
        ssa_loc_order,
    )
}

/// Compute `FnHints` with explicit FP/SIMD entry argument (`v0..v7`) and return (`v0..v7`) lists.
pub fn compute_fn_hints_with_vregs(
    cfg: &FnMachCfg,
    layout: FrameLayout,
    entry_args: &[u8],
    entry_vargs: &[u8],
    ret_regs: &[u8],
    ret_vregs: &[u8],
) -> Result<FnHints> {
    compute_fn_hints_with_vregs_and_order(
        cfg,
        layout,
        entry_args,
        entry_vargs,
        ret_regs,
        ret_vregs,
        SsaLocOrder::FirstUse,
    )
}

/// Compute `FnHints` with explicit FP/SIMD entry/return lists and SSA location ordering.
pub fn compute_fn_hints_with_vregs_and_order(
    cfg: &FnMachCfg,
    mut layout: FrameLayout,
    entry_args: &[u8],
    entry_vargs: &[u8],
    ret_regs: &[u8],
    ret_vregs: &[u8],
    ssa_loc_order: SsaLocOrder,
) -> Result<FnHints> {
    let max_rounds = layout.num_slots().min(16) + 1;
    for _ in 0..max_rounds {
        match compute_fn_hints_once(
            cfg,
            &layout,
            entry_args,
            entry_vargs,
            ret_regs,
            ret_vregs,
            ssa_loc_order,
        )? {
            HintsRound::Done(hints, _) => return Ok(hints),
            HintsRound::Promote(new_layout) => layout = new_layout,
        }
    }
    bail!("exceeded conditionally-undefined slot promotion rounds")
}

/// Compute `FnHints` and populate per-call `preserve_d_mask` bitmasks on `cfg` for
/// callee-saved SIMD registers (`d8..d15`) that remain live across calls.
pub fn compute_fn_hints_with_masks(
    cfg: &mut FnMachCfg,
    layout: FrameLayout,
    entry_args: &[u8],
    ret_regs: &[u8],
) -> Result<FnHints> {
    compute_fn_hints_with_masks_and_vregs(cfg, layout, entry_args, &[], ret_regs, &[])
}

/// Compute `FnHints` with explicit FP/SIMD entry/return registers and populate `preserve_d_mask`.
pub fn compute_fn_hints_with_masks_and_vregs(
    cfg: &mut FnMachCfg,
    layout: FrameLayout,
    entry_args: &[u8],
    entry_vargs: &[u8],
    ret_regs: &[u8],
    ret_vregs: &[u8],
) -> Result<FnHints> {
    compute_fn_hints_with_masks_vregs_and_order(
        cfg,
        layout,
        entry_args,
        entry_vargs,
        ret_regs,
        ret_vregs,
        SsaLocOrder::FirstUse,
    )
}

/// Compute `FnHints` with explicit FP/SIMD registers, `preserve_d_mask` population, and SSA location ordering.
pub fn compute_fn_hints_with_masks_vregs_and_order(
    cfg: &mut FnMachCfg,
    mut layout: FrameLayout,
    entry_args: &[u8],
    entry_vargs: &[u8],
    ret_regs: &[u8],
    ret_vregs: &[u8],
    ssa_loc_order: SsaLocOrder,
) -> Result<FnHints> {
    let max_rounds = layout.num_slots().min(16) + 1;
    for _ in 0..max_rounds {
        match compute_fn_hints_once(
            cfg,
            &layout,
            entry_args,
            entry_vargs,
            ret_regs,
            ret_vregs,
            ssa_loc_order,
        )? {
            HintsRound::Done(hints, call_masks) => {
                apply_preserve_d_masks(cfg, &call_masks);
                return Ok(hints);
            }
            HintsRound::Promote(new_layout) => layout = new_layout,
        }
    }
    bail!("exceeded conditionally-undefined slot promotion rounds")
}

enum HintsRound {
    Done(FnHints, Vec<(usize, usize, u8)>),
    Promote(FrameLayout),
}

fn compute_fn_hints_once(
    cfg: &FnMachCfg,
    layout: &FrameLayout,
    entry_args: &[u8],
    entry_vargs: &[u8],
    ret_regs: &[u8],
    ret_vregs: &[u8],
    ssa_loc_order: SsaLocOrder,
) -> Result<HintsRound> {
    let n = cfg.blocks.len();
    let succs = build_succs(cfg)?;
    let num_slots = layout.num_slots();
    let live_in_vbytes = compute_live_in_vbytes(cfg, &succs, ret_vregs, None);
    let entry_live_vregs = simd_entry_live(cfg, &live_in_vbytes[cfg.entry]);

    // Entry abstract state: x19..x30 = SavedCallee, entry_args = Ssa.
    let mut entry_st = AbsState {
        sp_off: 0,
        gpr: std::array::from_fn(|_| AbsVal::Undef),
        vreg: std::array::from_fn(|_| AbsVal::Undef),
        d_saved: 0xff,
        slots: vec![AbsVal::Undef; num_slots],
        slot_tys: vec![None; num_slots],
        flags_def: false,
    };
    for c in CalleeReg::ALL {
        entry_st.gpr[c.to_idx() as usize] = AbsVal::Sym(SymVal::SavedCallee(c));
    }
    for &arg in entry_args {
        if arg > 8 {
            bail!("entry arg x{} must be in x0..x8", arg);
        }
        entry_st.gpr[arg as usize] = AbsVal::Ssa;
    }
    for &varg in entry_vargs {
        if varg >= 8 {
            bail!("entry FP/SIMD arg v{} must be in v0..v7", varg);
        }
        entry_st.vreg[varg as usize] = AbsVal::Ssa;
    }
    // Only mark AAPCS64 FP/SIMD argument registers `v0..v7` as defined at function entry when
    // lane-exact backward liveness confirms at least one byte is genuinely read before overwrite
    // (or when byte offset 0 itself executes an unsplittable partial-lane RMW).
    for v in 0..8usize {
        if entry_live_vregs[v] {
            entry_st.vreg[v] = AbsVal::Ssa;
        }
    }

    let mut abs_in: Vec<Option<AbsState>> = vec![None; n];
    abs_in[cfg.entry] = Some(entry_st);

    // 1. Forward symbolic dataflow fixpoint.
    loop {
        let mut changed = false;
        for bid in 0..n {
            let Some(mut st) = abs_in[bid].clone() else {
                continue;
            };
            for mi in &cfg.blocks[bid].insts {
                st.step_inst(&layout, mi)?;
            }
            for &s in &succs[bid] {
                match &mut abs_in[s] {
                    None => {
                        abs_in[s] = Some(st.clone());
                        changed = true;
                    }
                    Some(prev) => {
                        if prev.join_with(&st)? {
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 2. Per-block use/def summaries over unified Loc (GPRs + private slots) + flags,
    // plus earliest upward-exposed `(inst_idx, slot_idx)` use position per block.
    let mut blk_use: Vec<BTreeSet<Loc>> = vec![BTreeSet::new(); n];
    let mut blk_def: Vec<BTreeSet<Loc>> = vec![BTreeSet::new(); n];
    let mut first_use: Vec<BTreeMap<Loc, (usize, usize)>> = vec![BTreeMap::new(); n];
    let mut blk_use_fl = vec![false; n];
    let mut blk_def_fl = vec![false; n];
    let mut required_gpr_uses = vec![0u8; n];
    let mut gpr_defs = vec![0u8; n];
    let mut is_ret = vec![false; n];
    let mut is_tail_call = vec![false; n];

    for bid in 0..n {
        let Some(mut st) = abs_in[bid].clone() else {
            continue;
        };
        let block = &cfg.blocks[bid];
        let term_inst_idx = block.insts.len();
        if let Some(term) = &block.term {
            is_ret[bid] = matches!(term.inst, Instr::Ret(_));
            is_tail_call[bid] = matches!(
                term.reloc,
                RelocExpect::TailBr { .. }
                    | RelocExpect::Jump26 { .. }
                    | RelocExpect::Jump26Sret { .. }
                    | RelocExpect::SelfTailCall { .. }
            );
        }
        for (inst_idx, mi) in block.insts.iter().chain(&block.term).enumerate() {
            let (u, d, uf, df) = st.step_inst(&layout, mi)?;
            let sparse_args = external_call_id(&mi.reloc).is_some();
            for (slot_idx, loc) in u.into_iter().enumerate() {
                if !blk_def[bid].contains(&loc) {
                    blk_use[bid].insert(loc);
                    first_use[bid].entry(loc).or_insert((inst_idx, slot_idx));
                    if let Loc::Gpr(g) = loc {
                        if g < 8 && !sparse_args {
                            required_gpr_uses[bid] |= 1 << g;
                        }
                    }
                }
            }
            if uf && !blk_def_fl[bid] {
                blk_use_fl[bid] = true;
            }
            for loc in d {
                blk_def[bid].insert(loc);
                if let Loc::Gpr(g) = loc {
                    if g < 8 {
                        gpr_defs[bid] |= 1 << g;
                    }
                }
            }
            if df {
                blk_def_fl[bid] = true;
            }
        }
        if is_ret[bid] {
            let ret_inst_idx = term_inst_idx + 1;
            for (slot_idx, &r) in ret_regs.iter().enumerate() {
                let loc = Loc::Gpr(r);
                if !blk_def[bid].contains(&loc) {
                    first_use[bid].entry(loc).or_insert((ret_inst_idx, slot_idx));
                }
            }
            let base_slot = ret_regs.len();
            for (vi, &v) in ret_vregs.iter().enumerate() {
                let loc = Loc::Vreg(v);
                if !blk_def[bid].contains(&loc) {
                    first_use[bid]
                        .entry(loc)
                        .or_insert((ret_inst_idx, base_slot + vi));
                }
            }
        }
    }

    // 3. Backward liveness fixpoint.
    let mut live_in: Vec<BTreeSet<Loc>> = vec![BTreeSet::new(); n];
    let mut live_in_fl = vec![false; n];
    // A sparse external operand can be defined on just some paths. Its block liveness
    // preserves those values through joins, but it cannot establish a new entry parameter.
    let mut required_gpr_in = vec![0u8; n];

    loop {
        let mut changed = false;
        for bid in (0..n).rev() {
            let mut out: BTreeSet<Loc> = BTreeSet::new();
            let mut out_fl = false;
            let mut required_gpr_out = 0u8;
            if is_ret[bid] {
                for &r in ret_regs {
                    out.insert(Loc::Gpr(r));
                    if r < 8 {
                        required_gpr_out |= 1 << r;
                    }
                }
                for &v in ret_vregs {
                    out.insert(Loc::Vreg(v));
                }
                // `checkAllCalleeRestored` requires x19..x30 live at every `ret`.
                for c in CalleeReg::ALL {
                    out.insert(Loc::Gpr(c.to_idx()));
                }
            } else if is_tail_call[bid] {
                // `checkAllCalleeRestored` requires x19..x30 live at every tail call.
                for c in CalleeReg::ALL {
                    out.insert(Loc::Gpr(c.to_idx()));
                }
            }
            for &s in &succs[bid] {
                out.extend(&live_in[s]);
                out_fl |= live_in_fl[s];
                required_gpr_out |= required_gpr_in[s];
            }
            let mut new_in = blk_use[bid].clone();
            for loc in out {
                if !blk_def[bid].contains(&loc) {
                    new_in.insert(loc);
                }
            }
            let new_in_fl = blk_use_fl[bid] || (out_fl && !blk_def_fl[bid]);
            if new_in != live_in[bid] || new_in_fl != live_in_fl[bid] {
                live_in[bid] = new_in;
                live_in_fl[bid] = new_in_fl;
                changed = true;
            }
            let required = required_gpr_uses[bid] | (required_gpr_out & !gpr_defs[bid]);
            if required != required_gpr_in[bid] {
                required_gpr_in[bid] = required;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    if live_in_fl[cfg.entry] {
        bail!("entry block requires live-in CPU flags");
    }

    // 4. Build FnBlockInHint per block.
    let mut maybe_def_slots: BTreeSet<usize> = BTreeSet::new();
    let mut block_ins = Vec::with_capacity(n);
    for bid in 0..n {
        if bid == cfg.entry {
            let sym_locs: Vec<(Loc, SymVal)> = CalleeReg::ALL
                .iter()
                .map(|&c| (Loc::Gpr(c.to_idx()), SymVal::SavedCallee(c)))
                .collect();
            let mut ordered_args: Vec<u8> = Vec::new();
            for &r in entry_args {
                if !ordered_args.contains(&r) {
                    ordered_args.push(r);
                }
            }
            for g in 0..8 {
                if required_gpr_in[bid] & (1 << g) != 0 && !ordered_args.contains(&g) {
                    ordered_args.push(g);
                }
            }
            if let Some(pos) = ordered_args.iter().position(|&r| r == 8) {
                if pos != 0 {
                    ordered_args.remove(pos);
                    ordered_args.insert(0, 8);
                }
            }
            let mut ssa_locs: Vec<(Loc, IrTy)> = ordered_args
                .into_iter()
                .map(|g| (Loc::Gpr(g), IrTy::I64))
                .collect();
            let mut ordered_vargs: Vec<u8> = Vec::new();
            for &v in entry_vargs {
                if !ordered_vargs.contains(&v) {
                    ordered_vargs.push(v);
                }
            }
            for v in 0..8u8 {
                if live_in[bid].contains(&Loc::Vreg(v))
                    && entry_live_vregs[v as usize]
                    && !ordered_vargs.contains(&v)
                {
                    ordered_vargs.push(v);
                }
            }
            for v in ordered_vargs {
                ssa_locs.push((Loc::Vreg(v), IrTy::V128));
            }
            for s in 0..layout.num_stack_args() {
                if live_in[bid].contains(&Loc::StackArg(s)) {
                    ssa_locs.push((Loc::StackArg(s), IrTy::I64));
                }
            }
            block_ins.push(FnBlockInHint {
                sp_off: 0,
                sym_locs,
                ssa_locs,
                has_flags: false,
                d_saved: 0xff,
            });
        } else {
            let Some(st) = &abs_in[bid] else {
                bail!("unreachable block {} (+{:#x})", bid, cfg.blocks[bid].start_off);
            };
            let mut sym_locs = Vec::new();
            let mut ssa_locs = Vec::new();
            for &loc in &live_in[bid] {
                let av = match loc {
                    Loc::Gpr(g) => &st.gpr[g as usize],
                    Loc::Vreg(v) => &st.vreg[v as usize],
                    Loc::Slot(s) => &st.slots[s],
                    Loc::StackArg(_) => &AbsVal::Ssa,
                };
                match av {
                    AbsVal::Sym(sv) => sym_locs.push((loc, sv.clone())),
                    AbsVal::Ssa => {
                        let ty = match loc {
                            Loc::Vreg(_) => IrTy::V128,
                            Loc::Gpr(_) | Loc::StackArg(_) => IrTy::I64,
                            Loc::Slot(s) => st.slot_tys[s].unwrap_or(IrTy::I64),
                        };
                        ssa_locs.push((loc, ty));
                    }
                    AbsVal::MaybeDef => match loc {
                        Loc::Gpr(_) | Loc::StackArg(_) => ssa_locs.push((loc, IrTy::I64)),
                        Loc::Vreg(_) => ssa_locs.push((loc, IrTy::V128)),
                        Loc::Slot(s) => {
                            maybe_def_slots.insert(s);
                        }
                    },
                    AbsVal::Undef => {
                        // Never defined on any incoming path to this block. If this block itself
                        // directly reads an undefined Vreg (e.g. a partial-lane `ins` / `ld1`
                        // initializing a vector register), declare it as a block parameter so
                        // incoming edges materialize `undef_v128` via `liftReadLocList`; otherwise
                        // omit from block params.
                        if matches!(loc, Loc::Vreg(_)) && blk_use[bid].contains(&loc) {
                            ssa_locs.push((loc, IrTy::V128));
                        }
                    }
                }
            }
            match ssa_loc_order {
                SsaLocOrder::FirstUse => {
                    let bfs_ranks = compute_block_bfs_ranks(&succs, bid);
                    ssa_locs.sort_by_key(|&(loc, _)| {
                        canonical_ssa_loc_key(
                            bid, loc, &succs, &bfs_ranks, &first_use, &blk_def, &live_in,
                        )
                    });
                }
                SsaLocOrder::CanonicalReg => {
                    ssa_locs.sort_by_key(|&(loc, _)| loc);
                }
            }
            block_ins.push(FnBlockInHint {
                sp_off: st.sp_off,
                sym_locs,
                ssa_locs,
                has_flags: live_in_fl[bid],
                d_saved: st.d_saved,
            });
        }
    }

    if !maybe_def_slots.is_empty() {
        if let Some(promoted) = promote_maybe_def_slots(cfg, layout, &abs_in, &maybe_def_slots) {
            return Ok(HintsRound::Promote(promoted));
        }
        let first_slot = *maybe_def_slots.iter().next().unwrap();
        bail!(
            "live-in Slot({}) is conditionally undefined across predecessors and cannot be promoted",
            first_slot
        );
    }

    // 5. Intra-block backward pass to compute per-call `preserve_d_mask` for `d8..d15`.
    let mut call_masks: Vec<(usize, usize, u8)> = Vec::new();
    for bid in 0..n {
        if cfg.blocks[bid].is_unreachable
            || !cfg.blocks[bid]
                .insts
                .iter()
                .any(|mi| is_call_reloc(&mi.reloc))
        {
            continue;
        }
        let Some(mut st) = abs_in[bid].clone() else {
            continue;
        };
        let inst_len = cfg.blocks[bid].insts.len();
        let mut inst_uses: Vec<Vec<Loc>> = Vec::with_capacity(inst_len);
        let mut inst_defs: Vec<BTreeSet<Loc>> = Vec::with_capacity(inst_len);
        let mut def_d_before: Vec<u8> = Vec::with_capacity(inst_len);
        for mi in &cfg.blocks[bid].insts {
            let mut d_mask = 0u8;
            for bit_idx in 0..8u8 {
                if st.vreg[(8 + bit_idx) as usize] != AbsVal::Undef {
                    d_mask |= 1u8 << bit_idx;
                }
            }
            def_d_before.push(d_mask);
            let (u, d, _, _) = st.step_inst(layout, mi)?;
            inst_uses.push(u);
            inst_defs.push(d);
        }
        let term_ud = if let Some(t) = &cfg.blocks[bid].term {
            let (u, d, _, _) = st.step_inst(layout, t)?;
            Some((u, d))
        } else {
            None
        };

        let mut live: BTreeSet<Loc> = BTreeSet::new();
        if is_ret[bid] {
            for &r in ret_regs {
                live.insert(Loc::Gpr(r));
            }
            for &v in ret_vregs {
                live.insert(Loc::Vreg(v));
            }
            for c in CalleeReg::ALL {
                live.insert(Loc::Gpr(c.to_idx()));
            }
        } else if is_tail_call[bid] {
            for c in CalleeReg::ALL {
                live.insert(Loc::Gpr(c.to_idx()));
            }
        }
        for &s in &succs[bid] {
            live.extend(&live_in[s]);
        }
        if let Some((u, d)) = term_ud {
            for loc in d {
                live.remove(&loc);
            }
            for loc in u {
                live.insert(loc);
            }
        }
        for inst_idx in (0..inst_len).rev() {
            if is_call_reloc(&cfg.blocks[bid].insts[inst_idx].reloc) {
                let mut mask = 0u8;
                for bit_idx in 0..8u8 {
                    if live.contains(&Loc::Vreg(8 + bit_idx))
                        && ((def_d_before[inst_idx] >> bit_idx) & 1) != 0
                    {
                        mask |= 1u8 << bit_idx;
                    }
                }
                call_masks.push((bid, inst_idx, mask));
            }
            for loc in &inst_defs[inst_idx] {
                live.remove(loc);
            }
            for &loc in &inst_uses[inst_idx] {
                live.insert(loc);
            }
        }
    }

    Ok(HintsRound::Done(
        FnHints {
            layout: layout.clone(),
            block_ins,
            ret_regs: ret_regs.iter().map(|&r| (Reg::Gpr(r), IrTy::I64)).collect(),
            ret_vregs: ret_vregs.to_vec(),
        },
        call_masks,
    ))
}

#[cfg(test)]
mod tests {
    #[test]
    fn scalar_fixed_point_and_indexed_multiply() {
        use crate::{decode, fn_lift, lift};
        use crate::lift::{Op::Pure, PureOp};

        let check = |word: u32, gprs: &[u8], vregs: &[u8], expected: Vec<lift::Op>| {
            let mut mach = fn_lift::build_fn_mach_cfg(
                &[word, 0xd65f_03c0].map(u32::to_le_bytes).concat(),
                &[], &[], &fn_lift::IndirectSigs::default(),
            ).unwrap();
            let layout = fn_lift::infer_frame_layout(&mach, 0, &[]).unwrap();
            let hints = fn_lift::compute_fn_hints_with_masks_and_vregs(
                &mut mach, layout, gprs, vregs, &[], &[0],
            ).unwrap();
            let ir = fn_lift::lift_fn(&mach, &hints).unwrap();
            assert_eq!(ir.blocks[0].ops, expected, "word {word:#010x}");
            fn_lift::simd_vreg_effects(&mach.blocks[0].insts[0])
        };

        for unsigned in [false, true] {
            for src64 in [false, true] {
                let width = if src64 { 64 } else { 32 };
                for fbits in [1, 8, width] {
                    for dst64 in [false, true] {
                        let word = 0x1e02_0000 | ((src64 as u32) << 31) | ((dst64 as u32) << 22)
                            | ((unsigned as u32) << 16) | (u32::from(64 - fbits) << 10);
                        let mut ops = Vec::new();
                        if !src64 {
                            ops.push(Pure(PureOp::Trunc64to32, vec![0]));
                        }
                        ops.push(Pure(PureOp::IntToFp {
                            src_vec: false, src64, dst64, unsigned, fbits,
                        }, vec![0]));
                        check(word, &[0], &[], ops);
                    }
                    let word = 0x5f00_e400 | ((unsigned as u32) << 29)
                        | (u32::from(2 * width - fbits) << 16);
                    check(word, &[], &[0], vec![Pure(PureOp::IntToFp {
                        src_vec: true, src64, dst64: src64, unsigned, fbits,
                    }, vec![0])]);
                }
            }
        }
        // fmul s0, s0, v1.s[i] / fmul d0, d0, v1.d[i]
        for (word, is64, index, mask) in [
            (0x5f81_9000, false, 0, 0x000f),
            (0x5fa1_9000, false, 1, 0x00f0),
            (0x5f81_9800, false, 2, 0x0f00),
            (0x5fa1_9800, false, 3, 0xf000),
            (0x5fc1_9000, true, 0, 0x00ff),
            (0x5fc1_9800, true, 1, 0xff00),
        ] {
            let effects = check(word, &[], &[0, 1], vec![
                Pure(PureOp::FmulElem { is64, index }, vec![1, 0]),
            ]);
            assert_eq!(effects.reads, [(0, if is64 { 0xff } else { 0xf }), (1, mask)]);
            assert_eq!(effects.writes, [(0, 0xffff)]);
        }
        // W scale out of range, SIMD half precision, and reserved D index bit.
        for word in [0x1e02_7c00, 0x5f18_e400, 0x5fe1_9000] {
            assert!(decode::decode_leaf_word(word, 0).is_err());
        }
    }
}
