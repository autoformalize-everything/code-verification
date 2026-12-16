// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Concrete-ELF placement AArch64 `CodeAtom` → ProofLib V4 L1/L2 certificate synthesizer.
//!
//! Supports relocated concrete-address instruction decoding (`concrete_insn_at` +
//! `relaxable_adrp_add_at` over `LinkPlacement`), direct/indirect calls and tail calls,
//! mid-function entry states (`ConcreteInitEntry`), and declarative custom blocks
//! (`InvokeCall26`, `StopAtOff`, `AndSpNeg16`).

use super::arm64_decode::{
    Instr, LinkPlacement, Reg, concrete_insn_at, relaxable_adrp_add_at,
};
use super::arm64_synth::{
    FrameState, LocMap, SynthAtom, allocas_of_chunks, arm64_cbz_ops, arm64_cond_ops,
    arm64_gpr_loc, arm64_tbz_ops, check_gpr_write_update, frame_chunks_init_slots,
    insert_nat_sorted, lookup_cc, preserved_all_in_reg, synth_no_reloc_step,
};
use super::ir::{
    Arm64AtomBlockHint, Arm64Loc, BlockId, CallConvId, CallConvSpec, CmpPred, ConcreteAtomHints,
    ConcreteCustomKind, CorePureOp, FrameChunk, L2Hints, LeakModel, Op, SavedLocState,
    SpillSlotDesc, SymId, Term, V4Block, V4Fn, VarId, W,
};
use super::l2_raise::{op_used_vars, raise_fn, term_used_vars};

// ============================================================================
// 1. Configuration Types
// ============================================================================

/// Direct or indirect call/tail-call site descriptor keyed by byte offset inside the atom.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConcreteCallSite {
    pub off: usize,
    pub sym: SymId,
    pub cc_id: CallConvId,
}

/// Declarative specification of a custom block discharged outside the standard instruction
/// checker (`InvokeCall26`, `StopAtOff`, `AndSpNeg16`).
pub type ConcreteCustomSpec = ConcreteCustomKind;

/// Optional non-standard entry state for mid-function suffix sub-atoms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConcreteInitEntry {
    pub entry_off: usize,
    pub entry_locs: Vec<Arm64Loc>,
    pub sp_off: i64,
    pub saved: Vec<(Arm64Loc, SavedLocState)>,
    pub ret_state: SavedLocState,
    pub free_slots: Vec<i64>,
}

/// Configuration for synthesizing a concrete-ELF `SynthAtom` to V4 L1/L2.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ConcreteSynthConfig {
    pub fn_cc: CallConvId,
    pub frame_size: usize,
    pub chunks: Vec<FrameChunk>,
    pub spills: Vec<SpillSlotDesc>,
    pub callees: Vec<ConcreteCallSite>,
    pub ind_callees: Vec<ConcreteCallSite>,
    pub tail_callees: Vec<ConcreteCallSite>,
    pub tail_ind_callees: Vec<ConcreteCallSite>,
    pub dead_offsets: Vec<usize>,
    pub extra_block_starts: Vec<usize>,
    pub custom_blocks: Vec<ConcreteCustomSpec>,
    pub init_entry: Option<ConcreteInitEntry>,
}

// ============================================================================
// 2. Helpers
// ============================================================================

/// Local-alloca base offset in concrete mode: matches ONLY when `.localAlloca 0 _` is the
/// first chunk in `chunks`.
#[inline]
fn concrete_local_base_off(frame_size: usize, chunks: &[FrameChunk]) -> Option<i64> {
    match chunks.first() {
        Some(FrameChunk::LocalAlloca { slot: 0, .. }) => Some(-(frame_size as i64)),
        _ => None,
    }
}

/// Signed branch-offset target checked against `[0, atom_len)` and 4-byte alignment.
fn offset_target(cur_off: usize, rel: u64, atom_len: usize) -> Option<usize> {
    let t = (cur_off as i128) + (rel as i64 as i128);
    if t >= 0 && (t as usize) < atom_len && (t as usize) % 4 == 0 {
        Some(t as usize)
    } else {
        None
    }
}

fn find_custom(cfg: &ConcreteSynthConfig, off: usize) -> Option<&ConcreteCustomSpec> {
    cfg.custom_blocks.iter().find(|c| c.off() == off)
}

fn find_call_site(sites: &[ConcreteCallSite], off: usize) -> Option<&ConcreteCallSite> {
    sites.iter().find(|c| c.off == off)
}

fn lookup_block_id(starts: &[usize], off: usize) -> Option<BlockId> {
    starts.iter().position(|&o| o == off)
}

/// True iff `l` survives across a call under `callee_cc` (`sp` or a non-`x30` callee-saved
/// location of `callee_cc`), matching `arm64CallSurvivingLoc`.
fn arm64_call_surviving_loc(callee_cc: &CallConvSpec, l: Arm64Loc) -> bool {
    l == Arm64Loc::Sp || (l != Arm64Loc::X(30) && callee_cc.preserved_locs.contains(&l))
}

/// Post-call `LocMap` matching `arm64CallNextLocMap`.
fn arm64_call_next_loc_map(lm: &LocMap, callee_cc: &CallConvSpec) -> LocMap {
    let kept = LocMap(
        lm.0.iter()
            .copied()
            .filter(|&(l, _)| arm64_call_surviving_loc(callee_cc, l))
            .collect(),
    );
    kept.push_locs(&callee_cc.ret_locs)
}

fn filter_loc_map_by_preserved(preserved: &[Arm64Loc], shift_amt: usize, lm: &LocMap) -> LocMap {
    LocMap(
        lm.0.iter()
            .copied()
            .filter(|&(l, _)| l == Arm64Loc::Sp || preserved.contains(&l))
            .map(|(l, v)| (l, v + shift_amt))
            .collect(),
    )
}

// ============================================================================
// 3. CFG Block Discovery
// ============================================================================

fn discover_blocks(
    atom: &SynthAtom,
    pl: &LinkPlacement,
    cfg: &ConcreteSynthConfig,
    entry_off: usize,
) -> Result<Vec<usize>, String> {
    let atom_len = atom.bytes.len();
    let mut starts: Vec<usize> = Vec::new();
    insert_nat_sorted(entry_off, &mut starts);
    for &o in &cfg.extra_block_starts {
        insert_nat_sorted(o, &mut starts);
    }
    for &o in &cfg.dead_offsets {
        insert_nat_sorted(o, &mut starts);
    }
    for c in &cfg.custom_blocks {
        insert_nat_sorted(c.off(), &mut starts);
        match *c {
            ConcreteCustomKind::InvokeCall26 {
                norm_off, lp_off, ..
            } => {
                insert_nat_sorted(norm_off, &mut starts);
                insert_nat_sorted(lp_off, &mut starts);
            }
            ConcreteCustomKind::StopAtOff { .. } => {}
            ConcreteCustomKind::AndSpNeg16 { next_off, .. } => {
                insert_nat_sorted(next_off, &mut starts);
            }
        }
    }

    // LIFO stack (back of `Vec` = head of Lean list).
    let mut work: Vec<usize> = vec![entry_off];
    let mut visited: Vec<usize> = Vec::new();
    let mut fuel = atom_len + 64;

    while fuel > 0 {
        let Some(start_off) = work.pop() else {
            break;
        };
        fuel -= 1;
        if visited.contains(&start_off) {
            continue;
        }
        visited.push(start_off);
        if cfg.dead_offsets.contains(&start_off) {
            continue;
        }
        match find_custom(cfg, start_off) {
            Some(ConcreteCustomKind::InvokeCall26 {
                norm_off, lp_off, ..
            }) => {
                // Lean: `work := normOff :: lpOff :: work`
                work.push(*lp_off);
                work.push(*norm_off);
                continue;
            }
            Some(ConcreteCustomKind::StopAtOff { .. }) => continue,
            Some(ConcreteCustomKind::AndSpNeg16 { next_off, .. }) => {
                work.push(*next_off);
                continue;
            }
            None => {}
        }

        let mut cur = start_off;
        let mut inner_fuel = atom_len + 16;
        while inner_fuel > 0 {
            inner_fuel -= 1;
            if cur != start_off && starts.contains(&cur) {
                work.push(cur);
                break;
            }
            if relaxable_adrp_add_at(&atom.bytes, &atom.relocs, cur).is_some() {
                cur += 8;
                continue;
            }
            let insn = concrete_insn_at(&atom.id, &atom.bytes, &atom.relocs, pl, cur)
                .ok_or_else(|| {
                    format!("discoverBlocks: failed to decode concrete insn at +{cur}")
                })?;
            match insn {
                Instr::B { offset } => {
                    if find_call_site(&cfg.tail_callees, cur).is_some() {
                        break;
                    }
                    let tgt = offset_target(cur, offset, atom_len).ok_or_else(|| {
                        format!("discoverBlocks: B target out of range at +{cur}")
                    })?;
                    insert_nat_sorted(tgt, &mut starts);
                    work.push(tgt);
                    break;
                }
                Instr::Br { .. } => {
                    if find_call_site(&cfg.tail_ind_callees, cur).is_some() {
                        break;
                    }
                    return Err(format!("discoverBlocks: unexpected BR at +{cur}"));
                }
                Instr::BCond { offset, .. }
                | Instr::Cbz { offset, .. }
                | Instr::Tbz { offset, .. } => {
                    let tgt = offset_target(cur, offset, atom_len).ok_or_else(|| {
                        format!("discoverBlocks: condBr target out of range at +{cur}")
                    })?;
                    let fall = cur + 4;
                    insert_nat_sorted(tgt, &mut starts);
                    insert_nat_sorted(fall, &mut starts);
                    // Lean: `work := tgt :: fall :: work`
                    work.push(fall);
                    work.push(tgt);
                    break;
                }
                Instr::Ret { .. }
                | Instr::Udf { .. }
                | Instr::System { is_brk: true, .. }
                | Instr::System {
                    is_brk: false,
                    imm16: 0,
                } => break,
                _ => cur += 4,
            }
        }
    }

    Ok(starts)
}

// ============================================================================
// 4. Single-Step & Single-Block Simulation
// ============================================================================

#[derive(Debug, Clone)]
struct SynthBlockOut {
    off: usize,
    dead: bool,
    is_custom: bool,
    insns_len: usize,
    entry_locs: Vec<Arm64Loc>,
    sp_off: i64,
    saved: Vec<(Arm64Loc, SavedLocState)>,
    ret_state: SavedLocState,
    free_slots: Vec<i64>,
    ops: Vec<Op>,
    term: Term,
    succs: Vec<(usize, FrameState)>,
}

#[allow(clippy::too_many_arguments)]
fn synth_single_step(
    atom: &SynthAtom,
    pl: &LinkPlacement,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &ConcreteSynthConfig,
    local_base_off: Option<i64>,
    cur_off: usize,
    fs: &FrameState,
) -> Result<(Vec<Op>, FrameState, usize), String> {
    // 0. Relaxable ADRP+ADD pair (2 instructions = 8 bytes)
    if let Some((rd_bits, r1)) = relaxable_adrp_add_at(&atom.bytes, &atom.relocs, cur_off) {
        let rd = Reg::from_zr_bits((rd_bits & 0x1f) as u8);
        let target = pl.resolve_target(&r1.target, r1.addend);
        let lm_next = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(1), 0).ok_or_else(
            || format!("synthSingleStep: cannot clobber dst of ADRP+ADD at +{cur_off}"),
        )?;
        let mut next = fs.clone();
        next.loc_map = lm_next;
        return Ok((
            vec![Op::Pure(CorePureOp::Const(W::W64, target), Vec::new())],
            next,
            8,
        ));
    }

    let pc = pl.atom_addr(&atom.id).wrapping_add(cur_off as u64);
    let insn = concrete_insn_at(&atom.id, &atom.bytes, &atom.relocs, pl, cur_off)
        .ok_or_else(|| format!("synthSingleStep: decode failed at +{cur_off}"))?;

    match insn {
        Instr::Adr { page, rd, offset } => {
            let base = if page {
                pc & 0xffff_ffff_ffff_f000
            } else {
                pc
            };
            let target = base.wrapping_add(offset);
            let lm_next = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(1), 0).ok_or_else(
                || format!("synthSingleStep: cannot clobber dst of ADR/ADRP at +{cur_off}"),
            )?;
            let mut next = fs.clone();
            next.loc_map = lm_next;
            Ok((
                vec![Op::Pure(CorePureOp::Const(W::W64, target), Vec::new())],
                next,
                4,
            ))
        }
        Instr::Bl { .. } => {
            let cs = find_call_site(&cfg.callees, cur_off).ok_or_else(|| {
                format!("synthSingleStep: missing callee descriptor for BL at +{cur_off}")
            })?;
            let callee_cc = lookup_cc(cc_table, cs.cc_id).ok_or_else(|| {
                format!("synthSingleStep: unknown ccId {} at +{cur_off}", cs.cc_id)
            })?;
            let arg_vars = fs
                .loc_map
                .lookup_locs_vars(&callee_cc.arg_locs)
                .ok_or_else(|| {
                    format!("synthSingleStep: missing arg locs for BL at +{cur_off}")
                })?;
            let mut next = fs.clone();
            next.loc_map = arm64_call_next_loc_map(&fs.loc_map, callee_cc);
            Ok((vec![Op::Call(cs.sym, cs.cc_id, arg_vars)], next, 4))
        }
        Instr::Blr { rn } => {
            let cs = find_call_site(&cfg.ind_callees, cur_off).ok_or_else(|| {
                format!("synthSingleStep: missing indCallee descriptor for BLR at +{cur_off}")
            })?;
            let callee_cc = lookup_cc(cc_table, cs.cc_id).ok_or_else(|| {
                format!("synthSingleStep: invalid ccId/reg for BLR at +{cur_off}")
            })?;
            let fn_loc = arm64_gpr_loc(rn).ok_or_else(|| {
                format!("synthSingleStep: invalid ccId/reg for BLR at +{cur_off}")
            })?;
            let fn_var = fs.loc_map.get(fn_loc).ok_or_else(|| {
                format!("synthSingleStep: missing fnPtr/arg locs for BLR at +{cur_off}")
            })?;
            let arg_vars = fs
                .loc_map
                .lookup_locs_vars(&callee_cc.arg_locs)
                .ok_or_else(|| {
                    format!("synthSingleStep: missing fnPtr/arg locs for BLR at +{cur_off}")
                })?;
            let mut next = fs.clone();
            next.loc_map = arm64_call_next_loc_map(&fs.loc_map, callee_cc);
            Ok((vec![Op::CallInd(fn_var, cs.cc_id, arg_vars)], next, 4))
        }
        _ => {
            let (ops, mut next) = synth_no_reloc_step(cc, local_base_off, &insn, fs)
                .ok_or_else(|| {
                    format!("synthSingleStep: unsupported insn at +{cur_off}: {insn:?}")
                })?;
            next.d64_spills.clear();
            Ok((ops, next, 4))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn synth_raw_block(
    atom: &SynthAtom,
    pl: &LinkPlacement,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &ConcreteSynthConfig,
    starts: &[usize],
    local_base_off: Option<i64>,
    start_off: usize,
    entry_locs: &[Arm64Loc],
    sp_off: i64,
    saved: &[(Arm64Loc, SavedLocState)],
    ret_state: SavedLocState,
    free_slots: &[i64],
) -> Result<SynthBlockOut, String> {
    if cfg.dead_offsets.contains(&start_off) {
        return Ok(SynthBlockOut {
            off: start_off,
            dead: true,
            is_custom: false,
            insns_len: 0,
            entry_locs: entry_locs.to_vec(),
            sp_off,
            saved: saved.to_vec(),
            ret_state,
            free_slots: free_slots.to_vec(),
            ops: Vec::new(),
            term: Term::Unreachable,
            succs: Vec::new(),
        });
    }

    let st0 = FrameState {
        loc_map: LocMap::of_params(entry_locs),
        sp_off,
        saved: saved.to_vec(),
        ret_state,
        spills: cfg.spills.clone(),
        free_slots: free_slots.to_vec(),
        d64_spills: Vec::new(),
    };

    if let Some(custom) = find_custom(cfg, start_off) {
        match custom {
            ConcreteCustomKind::StopAtOff { ret_locs, .. } => {
                let ret_vars = st0.loc_map.lookup_locs_vars(ret_locs).ok_or_else(|| {
                    format!("synthRawBlock: missing retLocs at stopAtOff +{start_off}")
                })?;
                return Ok(SynthBlockOut {
                    off: start_off,
                    dead: false,
                    is_custom: true,
                    insns_len: 0,
                    entry_locs: entry_locs.to_vec(),
                    sp_off,
                    saved: saved.to_vec(),
                    ret_state,
                    free_slots: free_slots.to_vec(),
                    ops: Vec::new(),
                    term: Term::Ret(ret_vars),
                    succs: Vec::new(),
                });
            }
            ConcreteCustomKind::AndSpNeg16 { next_off, .. } => {
                let next_blk = lookup_block_id(starts, *next_off).ok_or_else(|| {
                    format!("synthRawBlock: unknown nextOff +{next_off} for andSpNeg16")
                })?;
                return Ok(SynthBlockOut {
                    off: start_off,
                    dead: false,
                    is_custom: true,
                    insns_len: 1,
                    entry_locs: entry_locs.to_vec(),
                    sp_off,
                    saved: saved.to_vec(),
                    ret_state,
                    free_slots: free_slots.to_vec(),
                    ops: Vec::new(),
                    term: Term::Br(next_blk, Vec::new()),
                    succs: vec![(*next_off, st0)],
                });
            }
            ConcreteCustomKind::InvokeCall26 {
                sym,
                cc_id,
                arg_locs,
                preserved_locs,
                norm_off,
                lp_off,
                ..
            } => {
                let arg_vars = st0.loc_map.lookup_locs_vars(arg_locs).ok_or_else(|| {
                    format!("synthRawBlock: missing argLocs/targets at invokeCall26 +{start_off}")
                })?;
                let norm_blk = lookup_block_id(starts, *norm_off).ok_or_else(|| {
                    format!("synthRawBlock: missing argLocs/targets at invokeCall26 +{start_off}")
                })?;
                let lp_blk = lookup_block_id(starts, *lp_off).ok_or_else(|| {
                    format!("synthRawBlock: missing argLocs/targets at invokeCall26 +{start_off}")
                })?;
                let ops = vec![
                    Op::Call(*sym, *cc_id, arg_vars),
                    Op::Pure(CorePureOp::Const(W::W64, 0), Vec::new()),
                    Op::Pure(CorePureOp::Cmp(CmpPred::Ne, W::W64), vec![3, 0]),
                ];
                // After `call` (3 values: flag, x0, x1) + `const 0` + `cmp` (total shift = 5):
                // var 0 = cond (flag != 0), var 2 = x1, var 3 = x0.
                let base_lm = filter_loc_map_by_preserved(preserved_locs, 5, &st0.loc_map);
                let norm_lm = base_lm.set(Arm64Loc::X(0), 3);
                let lp_lm = norm_lm.set(Arm64Loc::X(1), 2);
                let mut st_norm = st0.clone();
                st_norm.loc_map = norm_lm;
                let mut st_lp = st0;
                st_lp.loc_map = lp_lm;
                return Ok(SynthBlockOut {
                    off: start_off,
                    dead: false,
                    is_custom: true,
                    insns_len: 1,
                    entry_locs: entry_locs.to_vec(),
                    sp_off,
                    saved: saved.to_vec(),
                    ret_state,
                    free_slots: free_slots.to_vec(),
                    ops,
                    term: Term::CondBr(0, lp_blk, Vec::new(), norm_blk, Vec::new()),
                    succs: vec![(*lp_off, st_lp), (*norm_off, st_norm)],
                });
            }
        }
    }

    let atom_len = atom.bytes.len();
    let mut cur = start_off;
    let mut st = st0;
    let mut acc_ops: Vec<Op> = Vec::new();
    let mut n_insns = 0usize;
    let mut fuel = atom_len + 16;

    while fuel > 0 {
        fuel -= 1;
        if cur != start_off && starts.contains(&cur) {
            let tgt_blk = lookup_block_id(starts, cur).ok_or_else(|| {
                format!("synthRawBlock: fallthrough target +{cur} not in starts")
            })?;
            return Ok(SynthBlockOut {
                off: start_off,
                dead: false,
                is_custom: false,
                insns_len: n_insns,
                entry_locs: entry_locs.to_vec(),
                sp_off,
                saved: saved.to_vec(),
                ret_state,
                free_slots: free_slots.to_vec(),
                ops: acc_ops,
                term: Term::Br(tgt_blk, Vec::new()),
                succs: vec![(cur, st)],
            });
        }

        if relaxable_adrp_add_at(&atom.bytes, &atom.relocs, cur).is_some() {
            let (ops1, st1, step_bytes) =
                synth_single_step(atom, pl, cc_table, cc, cfg, local_base_off, cur, &st)?;
            acc_ops.extend(ops1);
            st = st1;
            cur += step_bytes;
            n_insns += step_bytes / 4;
            continue;
        }

        let insn = concrete_insn_at(&atom.id, &atom.bytes, &atom.relocs, pl, cur)
            .ok_or_else(|| format!("synthRawBlock: decode failed at +{cur}"))?;

        match insn {
            Instr::B { offset } => {
                if let Some(cs) = find_call_site(&cfg.tail_callees, cur) {
                    let callee_cc = lookup_cc(cc_table, cs.cc_id).ok_or_else(|| {
                        format!("synthRawBlock: unknown tail ccId {} at +{cur}", cs.cc_id)
                    })?;
                    let arg_vars = st
                        .loc_map
                        .lookup_locs_vars(&callee_cc.arg_locs)
                        .ok_or_else(|| {
                            format!("synthRawBlock: missing tail arg locs at +{cur}")
                        })?;
                    return Ok(SynthBlockOut {
                        off: start_off,
                        dead: false,
                        is_custom: false,
                        insns_len: n_insns + 1,
                        entry_locs: entry_locs.to_vec(),
                        sp_off,
                        saved: saved.to_vec(),
                        ret_state,
                        free_slots: free_slots.to_vec(),
                        ops: acc_ops,
                        term: Term::TailCall(cs.sym, cs.cc_id, arg_vars),
                        succs: Vec::new(),
                    });
                }
                let tgt_off = offset_target(cur, offset, atom_len)
                    .ok_or_else(|| format!("synthRawBlock: B target out of range at +{cur}"))?;
                let tgt_blk = lookup_block_id(starts, tgt_off)
                    .ok_or_else(|| format!("synthRawBlock: unknown B target +{tgt_off}"))?;
                return Ok(SynthBlockOut {
                    off: start_off,
                    dead: false,
                    is_custom: false,
                    insns_len: n_insns + 1,
                    entry_locs: entry_locs.to_vec(),
                    sp_off,
                    saved: saved.to_vec(),
                    ret_state,
                    free_slots: free_slots.to_vec(),
                    ops: acc_ops,
                    term: Term::Br(tgt_blk, Vec::new()),
                    succs: vec![(tgt_off, st)],
                });
            }
            Instr::Br { rn } => {
                let cs = find_call_site(&cfg.tail_ind_callees, cur)
                    .ok_or_else(|| format!("synthRawBlock: unexpected BR at +{cur}"))?;
                let callee_cc = lookup_cc(cc_table, cs.cc_id).ok_or_else(|| {
                    format!("synthRawBlock: invalid tailInd ccId/reg at +{cur}")
                })?;
                let fn_loc = arm64_gpr_loc(rn).ok_or_else(|| {
                    format!("synthRawBlock: invalid tailInd ccId/reg at +{cur}")
                })?;
                let fn_var = st
                    .loc_map
                    .get(fn_loc)
                    .ok_or_else(|| format!("synthRawBlock: missing tailInd locs at +{cur}"))?;
                let arg_vars = st
                    .loc_map
                    .lookup_locs_vars(&callee_cc.arg_locs)
                    .ok_or_else(|| format!("synthRawBlock: missing tailInd locs at +{cur}"))?;
                return Ok(SynthBlockOut {
                    off: start_off,
                    dead: false,
                    is_custom: false,
                    insns_len: n_insns + 1,
                    entry_locs: entry_locs.to_vec(),
                    sp_off,
                    saved: saved.to_vec(),
                    ret_state,
                    free_slots: free_slots.to_vec(),
                    ops: acc_ops,
                    term: Term::TailCallInd(fn_var, cs.cc_id, arg_vars),
                    succs: Vec::new(),
                });
            }
            Instr::BCond { cond, offset } => {
                let (c_ops, cond_var) = arm64_cond_ops(cond, &st.loc_map)
                    .ok_or_else(|| format!("synthRawBlock: bCond synth failed at +{cur}"))?;
                let tgt_off = offset_target(cur, offset, atom_len)
                    .ok_or_else(|| format!("synthRawBlock: bCond synth failed at +{cur}"))?;
                let fall_off = cur + 4;
                let tgt_blk = lookup_block_id(starts, tgt_off)
                    .ok_or_else(|| format!("synthRawBlock: unknown bCond targets at +{cur}"))?;
                let fall_blk = lookup_block_id(starts, fall_off)
                    .ok_or_else(|| format!("synthRawBlock: unknown bCond targets at +{cur}"))?;
                let mut st_shift = st;
                st_shift.loc_map = st_shift.loc_map.shift(c_ops.len());
                acc_ops.extend(c_ops);
                return Ok(SynthBlockOut {
                    off: start_off,
                    dead: false,
                    is_custom: false,
                    insns_len: n_insns + 1,
                    entry_locs: entry_locs.to_vec(),
                    sp_off,
                    saved: saved.to_vec(),
                    ret_state,
                    free_slots: free_slots.to_vec(),
                    ops: acc_ops,
                    term: Term::CondBr(cond_var, tgt_blk, Vec::new(), fall_blk, Vec::new()),
                    succs: vec![(tgt_off, st_shift.clone()), (fall_off, st_shift)],
                });
            }
            Instr::Cbz {
                w,
                is_non_zero,
                rt,
                offset,
            } => {
                let (c_ops, cond_var) = arm64_cbz_ops(w, is_non_zero, rt, &st.loc_map)
                    .ok_or_else(|| format!("synthRawBlock: cbz synth failed at +{cur}"))?;
                let tgt_off = offset_target(cur, offset, atom_len)
                    .ok_or_else(|| format!("synthRawBlock: cbz synth failed at +{cur}"))?;
                let fall_off = cur + 4;
                let tgt_blk = lookup_block_id(starts, tgt_off)
                    .ok_or_else(|| format!("synthRawBlock: unknown cbz targets at +{cur}"))?;
                let fall_blk = lookup_block_id(starts, fall_off)
                    .ok_or_else(|| format!("synthRawBlock: unknown cbz targets at +{cur}"))?;
                let mut st_shift = st;
                st_shift.loc_map = st_shift.loc_map.shift(c_ops.len());
                acc_ops.extend(c_ops);
                return Ok(SynthBlockOut {
                    off: start_off,
                    dead: false,
                    is_custom: false,
                    insns_len: n_insns + 1,
                    entry_locs: entry_locs.to_vec(),
                    sp_off,
                    saved: saved.to_vec(),
                    ret_state,
                    free_slots: free_slots.to_vec(),
                    ops: acc_ops,
                    term: Term::CondBr(cond_var, tgt_blk, Vec::new(), fall_blk, Vec::new()),
                    succs: vec![(tgt_off, st_shift.clone()), (fall_off, st_shift)],
                });
            }
            Instr::Tbz {
                is_non_zero,
                rt,
                bit,
                offset,
                ..
            } => {
                let (c_ops, cond_var) = arm64_tbz_ops(is_non_zero, rt, bit, &st.loc_map)
                    .ok_or_else(|| format!("synthRawBlock: tbz synth failed at +{cur}"))?;
                let tgt_off = offset_target(cur, offset, atom_len)
                    .ok_or_else(|| format!("synthRawBlock: tbz synth failed at +{cur}"))?;
                let fall_off = cur + 4;
                let tgt_blk = lookup_block_id(starts, tgt_off)
                    .ok_or_else(|| format!("synthRawBlock: unknown tbz targets at +{cur}"))?;
                let fall_blk = lookup_block_id(starts, fall_off)
                    .ok_or_else(|| format!("synthRawBlock: unknown tbz targets at +{cur}"))?;
                let mut st_shift = st;
                st_shift.loc_map = st_shift.loc_map.shift(c_ops.len());
                acc_ops.extend(c_ops);
                return Ok(SynthBlockOut {
                    off: start_off,
                    dead: false,
                    is_custom: false,
                    insns_len: n_insns + 1,
                    entry_locs: entry_locs.to_vec(),
                    sp_off,
                    saved: saved.to_vec(),
                    ret_state,
                    free_slots: free_slots.to_vec(),
                    ops: acc_ops,
                    term: Term::CondBr(cond_var, tgt_blk, Vec::new(), fall_blk, Vec::new()),
                    succs: vec![(tgt_off, st_shift.clone()), (fall_off, st_shift)],
                });
            }
            Instr::Ret { .. } => {
                let ret_vars = st
                    .loc_map
                    .lookup_locs_vars(&cc.ret_locs)
                    .ok_or_else(|| format!("synthRawBlock: missing retLocs at RET +{cur}"))?;
                return Ok(SynthBlockOut {
                    off: start_off,
                    dead: false,
                    is_custom: false,
                    insns_len: n_insns + 1,
                    entry_locs: entry_locs.to_vec(),
                    sp_off,
                    saved: saved.to_vec(),
                    ret_state,
                    free_slots: free_slots.to_vec(),
                    ops: acc_ops,
                    term: Term::Ret(ret_vars),
                    succs: Vec::new(),
                });
            }
            Instr::Udf { .. } | Instr::System { is_brk: true, .. } => {
                return Ok(SynthBlockOut {
                    off: start_off,
                    dead: false,
                    is_custom: false,
                    insns_len: n_insns + 1,
                    entry_locs: entry_locs.to_vec(),
                    sp_off,
                    saved: saved.to_vec(),
                    ret_state,
                    free_slots: free_slots.to_vec(),
                    ops: acc_ops,
                    term: Term::Unreachable,
                    succs: Vec::new(),
                });
            }
            _ => {
                let (ops1, st1, step_bytes) =
                    synth_single_step(atom, pl, cc_table, cc, cfg, local_base_off, cur, &st)?;
                acc_ops.extend(ops1);
                st = st1;
                cur += step_bytes;
                n_insns += step_bytes / 4;
            }
        }
    }

    Err(format!("synthRawBlock: fuel exhausted at +{start_off}"))
}

// ============================================================================
// 5. Forward Fixpoint, Backward Liveness, & Top-Level Entry Points
// ============================================================================

#[derive(Debug, Clone, Default)]
struct BlockEntryInfo {
    reached: bool,
    locs: Vec<Arm64Loc>,
    sp_off: i64,
    saved: Vec<(Arm64Loc, SavedLocState)>,
    ret_state: SavedLocState,
    free_slots: Vec<i64>,
}

/// Push count per `Op` in concrete liveness analysis (`Op::IsaRaw` uses `arm64_raw_table` arity).
fn concrete_op_push_count(cc_table: &[(u32, CallConvSpec)], op: &Op) -> usize {
    match op {
        Op::Pure(..)
        | Op::Undef(_)
        | Op::Load(..)
        | Op::LoadAtm(..)
        | Op::RmwAtm(..)
        | Op::CasAtm(..)
        | Op::StoreExcl(..)
        | Op::Syscall(..) => 1,
        Op::IsaRaw(r, _) => super::arm64_synth::arm64_raw_table(*r)
            .map_or(0, |(_, _, tys)| tys.len()),
        Op::Store(..) | Op::StoreAtm(..) | Op::Assert(_) => 0,
        Op::Call(_, cc_id, _) | Op::CallInd(_, cc_id, _) => lookup_cc(cc_table, *cc_id)
            .map(|c| c.ret_locs.len())
            .unwrap_or(0),
    }
}

/// Compute the mask of live entry parameter indices (`0..n_params`) for one block.
fn block_live_param_indices(
    cc_table: &[(u32, CallConvSpec)],
    n_params: usize,
    ops: &[Op],
    term: &Term,
    succ_live: &[Vec<usize>],
) -> Vec<usize> {
    let mut raw_entry_vars: Vec<VarId> = Vec::new();
    let mut depth = 0usize;
    for op in ops {
        for v in op_used_vars(op) {
            if v >= depth {
                raw_entry_vars.push(v - depth);
            }
        }
        depth += concrete_op_push_count(cc_table, op);
    }

    let term_direct: Vec<VarId> = match term {
        Term::Br(b, args) => {
            let live_b = succ_live.get(*b).map(|v| v.as_slice()).unwrap_or(&[]);
            args.iter()
                .enumerate()
                .filter_map(|(i, &v)| if live_b.contains(&i) { Some(v) } else { None })
                .collect()
        }
        Term::CondBr(c, b1, a1, b2, a2) => {
            let live1 = succ_live.get(*b1).map(|v| v.as_slice()).unwrap_or(&[]);
            let live2 = succ_live.get(*b2).map(|v| v.as_slice()).unwrap_or(&[]);
            let mut out = vec![*c];
            for (i, &v) in a1.iter().enumerate() {
                if live1.contains(&i) {
                    out.push(v);
                }
            }
            for (i, &v) in a2.iter().enumerate() {
                if live2.contains(&i) {
                    out.push(v);
                }
            }
            out
        }
        _ => term_used_vars(term),
    };
    for v in term_direct {
        if v >= depth {
            raw_entry_vars.push(v - depth);
        }
    }

    // `args.reverse` places param `i` at De Bruijn index `n_params - 1 - i`.
    (0..n_params)
        .filter(|&i| raw_entry_vars.contains(&(n_params - 1 - i)))
        .collect()
}

/// Synthesize `(ConcreteAtomHints, l1Fn)` for a concrete-ELF `SynthAtom` under `pl`, `cc_table`,
/// and `cfg`.
pub fn synth_concrete_atom(
    atom: &SynthAtom,
    pl: &LinkPlacement,
    cc_table: &[(u32, CallConvSpec)],
    cfg: &ConcreteSynthConfig,
) -> Result<(ConcreteAtomHints, V4Fn), String> {
    let cc = lookup_cc(cc_table, cfg.fn_cc)
        .ok_or_else(|| format!("synthConcreteAtom: unknown fnCc {}", cfg.fn_cc))?;
    let init_free_slots = frame_chunks_init_slots(-(cfg.frame_size as i64), &cfg.chunks);
    let local_base_off = concrete_local_base_off(cfg.frame_size, &cfg.chunks);
    let (entry_off, entry_locs0, entry_sp_off0, entry_saved0, entry_ret0, entry_fs0) =
        match &cfg.init_entry {
            Some(ie) => (
                ie.entry_off,
                ie.entry_locs.clone(),
                ie.sp_off,
                ie.saved.clone(),
                ie.ret_state,
                ie.free_slots.clone(),
            ),
            None => (
                0,
                cc.arg_locs.clone(),
                0,
                preserved_all_in_reg(cc),
                SavedLocState::InReg,
                init_free_slots.clone(),
            ),
        };

    let starts = discover_blocks(atom, pl, cfg, entry_off)?;
    let entry_blk_id = lookup_block_id(&starts, entry_off)
        .ok_or_else(|| format!("synthConcreteAtom: entryOff +{entry_off} not in starts"))?;
    let n_blks = starts.len();

    let mut info = vec![BlockEntryInfo::default(); n_blks];
    info[entry_blk_id] = BlockEntryInfo {
        reached: true,
        locs: entry_locs0,
        sp_off: entry_sp_off0,
        saved: entry_saved0,
        ret_state: entry_ret0,
        free_slots: entry_fs0,
    };

    // Forward fixpoint: intersect defined locations and propagate frame states.
    let mut changed = true;
    let mut iter = 0usize;
    while changed && iter < n_blks * 8 + 16 {
        changed = false;
        iter += 1;
        for i in 0..n_blks {
            if !info[i].reached {
                continue;
            }
            let off = starts[i];
            let bi = info[i].clone();
            let raw = synth_raw_block(
                atom,
                pl,
                cc_table,
                cc,
                cfg,
                &starts,
                local_base_off,
                off,
                &bi.locs,
                bi.sp_off,
                &bi.saved,
                bi.ret_state,
                &bi.free_slots,
            )?;
            for (succ_off, succ_st) in raw.succs {
                let succ_id = lookup_block_id(&starts, succ_off)
                    .ok_or_else(|| format!("synthConcreteAtom: missing succOff +{succ_off}"))?;
                let avail_locs = succ_st.loc_map.defined_locs_sorted();
                let prev = &mut info[succ_id];
                if !prev.reached {
                    *prev = BlockEntryInfo {
                        reached: true,
                        locs: avail_locs,
                        sp_off: succ_st.sp_off,
                        saved: succ_st.saved,
                        ret_state: succ_st.ret_state,
                        free_slots: succ_st.free_slots,
                    };
                    changed = true;
                } else {
                    let next_locs = if succ_id == entry_blk_id {
                        prev.locs.clone()
                    } else {
                        prev.locs
                            .iter()
                            .copied()
                            .filter(|l| avail_locs.contains(l))
                            .collect()
                    };
                    if next_locs != prev.locs {
                        prev.locs = next_locs;
                        changed = true;
                    }
                }
            }
        }
    }

    let synthesize_all = |entry_locs_arr: &[Vec<Arm64Loc>]| -> Result<Vec<SynthBlockOut>, String> {
        let mut outs = Vec::with_capacity(n_blks);
        for i in 0..n_blks {
            let bi = &info[i];
            let off = starts[i];
            let raw = if bi.reached {
                synth_raw_block(
                    atom,
                    pl,
                    cc_table,
                    cc,
                    cfg,
                    &starts,
                    local_base_off,
                    off,
                    &entry_locs_arr[i],
                    bi.sp_off,
                    &bi.saved,
                    bi.ret_state,
                    &bi.free_slots,
                )?
            } else {
                SynthBlockOut {
                    off,
                    dead: true,
                    is_custom: false,
                    insns_len: 0,
                    entry_locs: Vec::new(),
                    sp_off: 0,
                    saved: Vec::new(),
                    ret_state: SavedLocState::InReg,
                    free_slots: init_free_slots.clone(),
                    ops: Vec::new(),
                    term: Term::Unreachable,
                    succs: Vec::new(),
                }
            };
            outs.push(raw);
        }

        // Fill branch arguments from successor `entry_locs_arr`.
        for b in &mut outs {
            let wired_term = match (&b.term, b.succs.as_slice()) {
                (Term::Br(tgt, _), [(succ_off, succ_st)]) => {
                    let tgt_id = lookup_block_id(&starts, *succ_off)
                        .ok_or_else(|| format!("synthConcreteAtom: wire br +{succ_off}"))?;
                    let vs = succ_st
                        .loc_map
                        .lookup_locs_vars(&entry_locs_arr[tgt_id])
                        .ok_or_else(|| {
                            format!(
                                "synthConcreteAtom: missing br args at +{} -> +{succ_off}",
                                b.off
                            )
                        })?;
                    Term::Br(*tgt, vs)
                }
                (Term::CondBr(c, b1, _, b2, _), [(off1, st1), (off2, st2)]) => {
                    let id1 = lookup_block_id(&starts, *off1)
                        .ok_or_else(|| format!("wire condBr1 +{off1}"))?;
                    let id2 = lookup_block_id(&starts, *off2)
                        .ok_or_else(|| format!("wire condBr2 +{off2}"))?;
                    let v1 = st1
                        .loc_map
                        .lookup_locs_vars(&entry_locs_arr[id1])
                        .ok_or_else(|| {
                            format!("synthConcreteAtom: missing condBr args at +{}", b.off)
                        })?;
                    let v2 = st2
                        .loc_map
                        .lookup_locs_vars(&entry_locs_arr[id2])
                        .ok_or_else(|| {
                            format!("synthConcreteAtom: missing condBr args at +{}", b.off)
                        })?;
                    Term::CondBr(*c, *b1, v1, *b2, v2)
                }
                _ => b.term.clone(),
            };
            b.term = wired_term;
        }
        Ok(outs)
    };

    // Pass 1: maximal defined entry locations.
    let max_locs_arr: Vec<Vec<Arm64Loc>> = info.iter().map(|bi| bi.locs.clone()).collect();
    let max_outs = synthesize_all(&max_locs_arr)?;

    // Backward liveness fixpoint over parameter indices.
    let mut live_idx: Vec<Vec<usize>> = vec![Vec::new(); n_blks];
    live_idx[entry_blk_id] = (0..max_locs_arr[entry_blk_id].len()).collect();
    let mut l_changed = true;
    let mut l_iter = 0usize;
    while l_changed && l_iter < n_blks * 8 + 16 {
        l_changed = false;
        l_iter += 1;
        for i in 0..n_blks {
            if i == entry_blk_id {
                continue;
            }
            let b = &max_outs[i];
            let new_live =
                block_live_param_indices(cc_table, b.entry_locs.len(), &b.ops, &b.term, &live_idx);
            if new_live != live_idx[i] {
                live_idx[i] = new_live;
                l_changed = true;
            }
        }
    }

    let pruned_locs_arr: Vec<Vec<Arm64Loc>> = (0..n_blks)
        .map(|i| {
            if i == entry_blk_id {
                max_locs_arr[i].clone()
            } else {
                let keep = &live_idx[i];
                max_locs_arr[i]
                    .iter()
                    .enumerate()
                    .filter_map(|(idx, &loc)| if keep.contains(&idx) { Some(loc) } else { None })
                    .collect()
            }
        })
        .collect();

    // Pass 2: re-synthesize with pruned entry locations.
    let final_outs = synthesize_all(&pruned_locs_arr)?;

    let mut block_hints = Vec::with_capacity(n_blks);
    let mut custom_ids = Vec::new();
    let mut v4_blocks = Vec::with_capacity(n_blks);
    for (i, b) in final_outs.into_iter().enumerate() {
        if b.is_custom {
            custom_ids.push(i);
        }
        let params = b.entry_locs.iter().map(|l| l.ty()).collect();
        let entry_locs = LocMap::of_params(&b.entry_locs).into_entries();
        block_hints.push(Arm64AtomBlockHint {
            off: b.off,
            insns_len: b.insns_len,
            entry_locs,
            sp_off: b.sp_off,
            saved: b.saved,
            ret_state: b.ret_state,
            free_slots: b.free_slots,
            dead: b.dead,
            stop: false,
            undef_locs: Vec::new(),
            d64_spills: Vec::new(),
        });
        v4_blocks.push(V4Block {
            params,
            ops: b.ops,
            term: b.term,
        });
    }

    let hints = ConcreteAtomHints {
        entry_off,
        entry_sp_off: entry_sp_off0,
        frame_size: cfg.frame_size,
        chunks: cfg.chunks.clone(),
        spills: cfg.spills.clone(),
        custom_blocks: custom_ids,
        blocks: block_hints,
    };
    let l1_fn = V4Fn {
        cc: cfg.fn_cc,
        entry: entry_blk_id,
        allocas: allocas_of_chunks(&cfg.chunks, 1),
        blocks: v4_blocks,
    };
    Ok((hints, l1_fn))
}

/// Synthesize `(ConcreteAtomHints, l1Fn, l2Fn)` for a concrete-ELF `SynthAtom`, raising `l1Fn`
/// through canonical L2 passes under `l2_hints`.
pub fn synth_concrete_atom_l2(
    atom: &SynthAtom,
    pl: &LinkPlacement,
    cc_table: &[(u32, CallConvSpec)],
    cfg: &ConcreteSynthConfig,
    l2_hints: &L2Hints,
) -> Result<(ConcreteAtomHints, V4Fn, V4Fn), String> {
    let (hints, l1_fn) = synth_concrete_atom(atom, pl, cc_table, cfg)?;
    let l2_fn = raise_fn(LeakModel::Erased, &l1_fn, l2_hints);
    Ok((hints, l1_fn, l2_fn))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4_synth::arm64_decode::{RelocKind, RelocSite};
    use crate::v4_synth::ir::{AtomId, TargetRef, Ty};

    fn words_to_bytes(words: &[u32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(words.len() * 4);
        for &w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    fn test_placement() -> LinkPlacement {
        let src = r#"
@[expose] def _demo_pl_atomAddrBytes (idx : Nat) (unitBytes : List UInt8) : BitVec 64 :=
  bif Nat.beq idx 0 then 0x0000000000401000#64 else 0#64

@[expose] def _demo_pl_symAddrBytes (nameBytes : List UInt8) : BitVec 64 :=
  bif _demo_pl_eqBytes nameBytes [102, 111, 111] then 0x0000000000402000#64
  else bif _demo_pl_eqBytes nameBytes [98, 97, 114] then 0x0000000000403040#64
  else 0#64

@[expose] def _demo_pl_undefWeakBytes (nameBytes : List UInt8) : Bool := false

@[expose] def demoPl : AtomSep.ObjLink.LinkPlacement where
  atomAddr id := _demo_pl_atomAddrBytes id.idx id.unit.toUTF8.toList
  symAddr name := _demo_pl_symAddrBytes name.toUTF8.toList
  undefWeak name := _demo_pl_undefWeakBytes name.toUTF8.toList
  gotSlot _ := 0#64
  veneerAt _ _ := none
"#;
        LinkPlacement::parse_from_lean(src).expect("parse test LinkPlacement")
    }

    #[test]
    fn concrete_placement_adrp_add_bl_tail_call_and_allocas_align_1() {
        let pl = test_placement();
        let atom_id = AtomId::new("demo.o", 0);
        // Off 0:  ADRP x1, bar + ADD x1, x1, :lo12:bar (bar = 0x403040, addend 8 -> 0x403048)
        // Off 8:  BL foo (reloc Call26 -> foo = 0x402000)
        // Off 12: B foo  (tail callee at off 12)
        // Off 16: dead block (unreached)
        let adrp_x1: u32 = 0x9000_0001;
        let add_x1_x1_0: u32 = 0x9100_0021;
        let bl_0: u32 = 0x9400_0000;
        let b_0: u32 = 0x1400_0000;
        let nop: u32 = 0xd503_201f;

        let bar_ref = TargetRef::Sym {
            name: "bar".to_string(),
            weak: false,
        };
        let foo_ref = TargetRef::Sym {
            name: "foo".to_string(),
            weak: false,
        };
        let atom = SynthAtom {
            id: atom_id,
            bytes: words_to_bytes(&[adrp_x1, add_x1_x1_0, bl_0, b_0, nop]),
            relocs: vec![
                RelocSite {
                    offset: 0,
                    kind: RelocKind::AdrpHi21,
                    target: bar_ref.clone(),
                    addend: 8,
                },
                RelocSite {
                    offset: 4,
                    kind: RelocKind::AddLo12,
                    target: bar_ref,
                    addend: 8,
                },
                RelocSite {
                    offset: 8,
                    kind: RelocKind::Call26,
                    target: foo_ref.clone(),
                    addend: 0,
                },
                RelocSite {
                    offset: 12,
                    kind: RelocKind::Jump26,
                    target: foo_ref,
                    addend: 0,
                },
            ],
        };

        let main_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let call_cc = CallConvSpec::aapcs64(
            vec![Arm64Loc::X(0), Arm64Loc::X(1)],
            vec![Arm64Loc::X(0)],
        );
        let tail_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let cc_table = vec![(0u32, main_cc), (1u32, call_cc), (2u32, tail_cc)];

        let cfg = ConcreteSynthConfig {
            fn_cc: 0,
            frame_size: 16,
            chunks: vec![FrameChunk::LocalAlloca { slot: 0, size: 16 }],
            callees: vec![ConcreteCallSite {
                off: 8,
                sym: 1,
                cc_id: 1,
            }],
            tail_callees: vec![ConcreteCallSite {
                off: 12,
                sym: 2,
                cc_id: 2,
            }],
            dead_offsets: vec![16],
            ..Default::default()
        };

        let (hints, l1, l2) =
            synth_concrete_atom_l2(&atom, &pl, &cc_table, &cfg, &L2Hints::canonical_erased())
                .expect("concrete synth");
        assert_eq!(l1.allocas.len(), 1);
        assert_eq!(l1.allocas[0].size, 16);
        assert_eq!(l1.allocas[0].align, 1);
        assert_eq!(hints.blocks.len(), 2);
        // Unreached dead block at off 16 must have empty `saved`.
        assert!(hints.blocks[1].dead);
        assert!(hints.blocks[1].saved.is_empty());
        // Live block emits const 0x403048, call 1, tailCall 2.
        assert_eq!(
            l1.blocks[0].ops,
            vec![
                Op::Pure(CorePureOp::Const(W::W64, 0x403048), vec![]),
                Op::Call(1, 1, vec![1, 0]),
            ]
        );
        assert_eq!(l1.blocks[0].term, Term::TailCall(2, 2, vec![0]));
        assert_eq!(l2.blocks.len(), 2);
    }

    #[test]
    fn concrete_custom_invoke_and_sp_neg16_and_stop_at_off() {
        let pl = test_placement();
        let atom_id = AtomId::new("demo.o", 0);
        // Off 0:  custom AndSpNeg16 -> next_off 4 (placeholder NOP word)
        // Off 4:  custom InvokeCall26 -> norm_off 8, lp_off 12 (placeholder BL word)
        // Off 8:  custom StopAtOff ret_locs=[x0]
        // Off 12: ADD x0, x0, x1 (0x8b01_0000)
        // Off 16: RET            (0xd65f_03c0)
        let nop: u32 = 0xd503_201f;
        let bl_0: u32 = 0x9400_0000;
        let add_x0_x0_x1: u32 = 0x8b01_0000;
        let ret_w: u32 = 0xd65f_03c0;

        let atom = SynthAtom {
            id: atom_id,
            bytes: words_to_bytes(&[nop, bl_0, nop, add_x0_x0_x1, ret_w]),
            relocs: vec![],
        };

        let fn_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        // 3 return locs [flag=x2, x0, x1] matching custom InvokeCall26 convention.
        let invoke_cc = CallConvSpec::aapcs64(
            vec![Arm64Loc::X(0)],
            vec![Arm64Loc::X(2), Arm64Loc::X(0), Arm64Loc::X(1)],
        );
        let cc_table = vec![(0u32, fn_cc), (1u32, invoke_cc)];

        let cfg = ConcreteSynthConfig {
            fn_cc: 0,
            frame_size: 0,
            chunks: vec![],
            custom_blocks: vec![
                ConcreteCustomSpec::AndSpNeg16 { off: 0, next_off: 4 },
                ConcreteCustomSpec::InvokeCall26 {
                    off: 4,
                    sym: 5,
                    cc_id: 1,
                    arg_locs: vec![Arm64Loc::X(0)],
                    preserved_locs: vec![],
                    norm_off: 8,
                    lp_off: 12,
                },
                ConcreteCustomSpec::StopAtOff {
                    off: 8,
                    ret_locs: vec![Arm64Loc::X(0)],
                },
            ],
            ..Default::default()
        };

        let (hints, l1, l2) =
            synth_concrete_atom_l2(&atom, &pl, &cc_table, &cfg, &L2Hints::canonical_erased())
                .expect("custom blocks");
        assert_eq!(hints.custom_blocks, vec![0, 1, 2]);
        assert_eq!(hints.blocks.len(), 4);
        // Block 0: AndSpNeg16 -> Br(1, [0])
        assert_eq!(l1.blocks[0].term, Term::Br(1, vec![0]));
        // Block 1: InvokeCall26 -> 3 ops + CondBr(0, lp=3, [3, 2], norm=2, [3])
        assert_eq!(
            l1.blocks[1].ops,
            vec![
                Op::Call(5, 1, vec![0]),
                Op::Pure(CorePureOp::Const(W::W64, 0), vec![]),
                Op::Pure(CorePureOp::Cmp(CmpPred::Ne, W::W64), vec![3, 0]),
            ]
        );
        assert_eq!(
            l1.blocks[1].term,
            Term::CondBr(0, 3, vec![3, 2], 2, vec![3])
        );
        // Block 2: StopAtOff -> 0 insns, Ret([0])
        assert_eq!(hints.blocks[2].insns_len, 0);
        assert_eq!(l1.blocks[2].term, Term::Ret(vec![0]));
        // Block 3: lp adds x0 + x1 and returns
        assert_eq!(l1.blocks[3].params, vec![Ty::Int(W::W64), Ty::Int(W::W64)]);
        assert_eq!(l1.blocks[3].term, Term::Ret(vec![0]));
        assert_eq!(l2.blocks.len(), 4);
    }

    #[test]
    fn concrete_init_entry_and_tail_ind_callee() {
        let pl = test_placement();
        let atom_id = AtomId::new("demo.o", 0);
        // Off 0: dead prefix (NOP)
        // Off 4 (init_entry): BR x1 (0xd61f_0020) -> tail_ind_callees
        let nop: u32 = 0xd503_201f;
        let br_x1: u32 = 0xd61f_0020;

        let atom = SynthAtom {
            id: atom_id,
            bytes: words_to_bytes(&[nop, br_x1]),
            relocs: vec![],
        };

        let fn_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let ind_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let cc_table = vec![(0u32, fn_cc), (1u32, ind_cc)];

        let cfg = ConcreteSynthConfig {
            fn_cc: 0,
            frame_size: 16,
            chunks: vec![FrameChunk::Saved, FrameChunk::Saved],
            tail_ind_callees: vec![ConcreteCallSite {
                off: 4,
                sym: 0,
                cc_id: 1,
            }],
            dead_offsets: vec![0],
            init_entry: Some(ConcreteInitEntry {
                entry_off: 4,
                entry_locs: vec![Arm64Loc::X(0), Arm64Loc::X(1)],
                sp_off: -16,
                saved: vec![(Arm64Loc::X(19), SavedLocState::InReg)],
                ret_state: SavedLocState::InReg,
                free_slots: vec![-16, -8],
            }),
            ..Default::default()
        };

        let (hints, l1) = synth_concrete_atom(&atom, &pl, &cc_table, &cfg).expect("init_entry");
        assert_eq!(hints.entry_off, 4);
        assert_eq!(hints.entry_sp_off, -16);
        assert_eq!(l1.entry, 1);
        assert_eq!(hints.blocks[0].dead, true);
        assert!(hints.blocks[0].saved.is_empty());
        // At off 4: entry_locs = [x0, x1] => x1 is var 0, x0 is var 1.
        assert_eq!(l1.blocks[1].term, Term::TailCallInd(0, 1, vec![1]));
    }

    #[test]
    fn concrete_reached_dead_preserves_saved_and_adr_blr_udf() {
        let pl = test_placement();
        let atom_id = AtomId::new("demo.o", 0);
        // Off 0:  CBZ x0, +16 (off 16: reached dead block!) (0xb400_0080)
        // Off 4:  ADR x1, +0  (pc = 0x401004 -> const 0x401004) (0x1000_0001)
        // Off 8:  BLR x1      (indirect call via ind_callees) (0xd63f_0020)
        // Off 12: UDF #1      (term = Unreachable) (0x0000_0001)
        // Off 16: NOP         (reached dead block!) (0xd503_201f)
        // Off 20: NOP         (unreached dead block!) (0xd503_201f)
        let cbz_x0_16: u32 = 0xb400_0080;
        let adr_x1_0: u32 = 0x1000_0001;
        let blr_x1: u32 = 0xd63f_0020;
        let udf_1: u32 = 0x0000_0001;
        let nop: u32 = 0xd503_201f;

        let atom = SynthAtom {
            id: atom_id,
            bytes: words_to_bytes(&[cbz_x0_16, adr_x1_0, blr_x1, udf_1, nop, nop]),
            relocs: vec![],
        };

        let fn_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let ind_cc = CallConvSpec::aapcs64(vec![Arm64Loc::X(0)], vec![Arm64Loc::X(0)]);
        let cc_table = vec![(0u32, fn_cc.clone()), (1u32, ind_cc)];

        let cfg = ConcreteSynthConfig {
            fn_cc: 0,
            frame_size: 0,
            chunks: vec![],
            ind_callees: vec![ConcreteCallSite {
                off: 8,
                sym: 0,
                cc_id: 1,
            }],
            dead_offsets: vec![16, 20],
            ..Default::default()
        };

        let (hints, l1) = synth_concrete_atom(&atom, &pl, &cc_table, &cfg).expect("adr+blr+udf");
        assert_eq!(hints.blocks.len(), 4);
        // Block 1 (off 4): ADR -> Const 0x401004, BLR -> CallInd, UDF -> Unreachable
        assert_eq!(
            l1.blocks[1].ops,
            vec![
                Op::Pure(CorePureOp::Const(W::W64, 0x401004), vec![]),
                Op::CallInd(0, 1, vec![1]),
            ]
        );
        assert_eq!(l1.blocks[1].term, Term::Unreachable);
        // Block 2 (off 16): reached dead block keeps non-empty `saved` from entry!
        assert!(hints.blocks[2].dead);
        assert_eq!(hints.blocks[2].saved, preserved_all_in_reg(&fn_cc));
        // Block 3 (off 20): unreached dead block has empty `saved`!
        assert!(hints.blocks[3].dead);
        assert!(hints.blocks[3].saved.is_empty());
        // Head-only local_base_off check:
        assert_eq!(
            concrete_local_base_off(32, &[FrameChunk::Saved, FrameChunk::LocalAlloca { slot: 0, size: 24 }]),
            None
        );
        assert_eq!(
            concrete_local_base_off(32, &[FrameChunk::LocalAlloca { slot: 0, size: 24 }, FrameChunk::Saved]),
            Some(-32)
        );
    }
}
