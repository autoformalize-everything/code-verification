// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Offline ProofLib V4 certificate synthesizer for the extended placement-generic syscall/GOT
//! bridge (`MuslAtomHints` / `checkMuslAtom`).
//!
//! Extends `arm64_synth` with:
//! - Returning and exiting `SVC #0` modeled as `Op.call` via `MuslSvcCallDesc`,
//! - Standalone `.adrpHi21`, `.addLo12`, `.ldst{8,16,32,64}Lo12`, and adjacent/interleaved GOT
//!   loads (`.adrGotPage` + `.ld64GotLo12Nc`) via `MuslGotRefDesc`,
//! - Indirect calls (`BLR` -> `Op.callInd`) and indirect tail calls (`BR` -> `Term.tailCallInd`)
//!   via `MuslIndCallDesc`,
//! - 32-bit `STXR`/`STLXR`, `MRS Xt, DCZID_EL0`, `DC ZVA, Xt`, and fused 4-instruction 32-bit
//!   LL/SC atomic-OR retry loops (`ldaxr`/`orr`/`stlxr`/`cbnz -12` -> `Op.rmwAtm .or .w32`).

use super::arm64_decode::{
    AddrMode, Instr, LogicalOp, MemWidth, Reg, RegWidth, RelocKind, ShiftType, decode,
    decode_lo12_mem_word, is_standalone_reloc_offset, relaxable_adrp_add_at, relaxable_got_pair_at,
    reloc_site_at, word32_le,
};
use super::arm64_synth::{
    Arm64AtomSynthConfig, FrameState, LocMap, SynthAtom, allocas_of_chunks,
    arm64_atom_call_next_loc_map, arm64_cbz_ops, arm64_cond_ops, arm64_gpr_loc,
    arm64_raw_table, arm64_saved_ok_across_call_d64, arm64_tbz_ops, base_sp_ops,
    branch_target_off, call_conv_to_call_sig_ok, can_clobber_loc, canon_locs,
    check_gpr_write_update, frame_chunks_init_slots, frame_chunks_local_base_off,
    has_local_alloca_chunk, insert_loc_sorted, insert_nat_sorted, lo12_reloc_scale, lookup_cc,
    lookup_reg_ops, nat_align_assert_ops, perm_slots, preserved_all_in_reg, ret_addr_disjoint,
    sort_dedup_nat, synth_adrp_add, synth_call26, synth_no_reloc_step, synth_tail_jump26,
};
use super::ir::{
    Arm64AtomBlockHint, Arm64AtomCalleeDesc, Arm64DataRefDesc, Arm64Loc, AtomOrd, BinOp,
    BlockId, CallConvId, CallConvSpec, CmpPred, CorePureOp, FrameChunk, L2Hints, LeakModel, MemW,
    MuslAtomHints, MuslGotRefDesc, MuslIndCallDesc, MuslSvcCallDesc, Op, RmwOp, SavedLocState,
    SpillSlotDesc, SymId, Term, Ty, V4Block, V4Fn, VarId, W,
};
use super::l2_raise::raise_fn;

/// Configuration for synthesizing `MuslAtomHints` and `V4Fn` L1/L2 certificates from a `SynthAtom`.
#[derive(Debug, Clone, Default)]
pub struct MuslAtomSynthConfig {
    pub fn_cc: CallConvId,
    pub frame_size: usize,
    pub max_callee_stack: usize,
    pub chunks: Vec<FrameChunk>,
    pub spills: Vec<SpillSlotDesc>,
    pub callees: Vec<Arm64AtomCalleeDesc>,
    pub data_refs: Vec<Arm64DataRefDesc>,
    pub got_refs: Vec<MuslGotRefDesc>,
    pub ind_calls: Vec<MuslIndCallDesc>,
    pub svc_calls: Vec<MuslSvcCallDesc>,
    pub dead_offsets: Vec<usize>,
    pub extra_block_starts: Vec<usize>,
}

impl MuslAtomSynthConfig {
    fn to_arm64_config(&self) -> Arm64AtomSynthConfig {
        Arm64AtomSynthConfig {
            fn_cc: self.fn_cc,
            frame_size: self.frame_size,
            max_callee_stack: self.max_callee_stack,
            chunks: self.chunks.clone(),
            spills: self.spills.clone(),
            callees: self.callees.clone(),
            data_refs: self.data_refs.clone(),
            dead_offsets: self.dead_offsets.clone(),
            extra_block_starts: self.extra_block_starts.clone(),
            ..Arm64AtomSynthConfig::default()
        }
    }
}

fn arm64_v8_to_15_in_reg(saved: &[(Arm64Loc, SavedLocState)]) -> bool {
    (8..=15u8).all(|n| {
        saved
            .iter()
            .find(|(l, _)| *l == Arm64Loc::V(n))
            .is_some_and(|(_, st)| *st == SavedLocState::InReg)
    })
}

fn musl_dc_zva_ops(mut b_ops: Vec<Op>, rt_var: VarId) -> Vec<Op> {
    b_ops.extend([
        Op::Pure(CorePureOp::Const(W::W64, !63u64), vec![]),
        Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![rt_var + 1, 0]),
        Op::Pure(CorePureOp::Const128(0), vec![]),
        Op::Store(MemW::W128, 1, 0),
        Op::Pure(CorePureOp::Const(W::W64, 16), vec![]),
        Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![2, 0]),
        Op::Store(MemW::W128, 0, 2),
        Op::Pure(CorePureOp::Const(W::W64, 32), vec![]),
        Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![4, 0]),
        Op::Store(MemW::W128, 0, 4),
        Op::Pure(CorePureOp::Const(W::W64, 48), vec![]),
        Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![6, 0]),
        Op::Store(MemW::W128, 0, 6),
    ]);
    b_ops
}

fn musl_stxr32_ops(
    mut b_ops: Vec<Op>,
    sp_ops: Vec<Op>,
    al_ops: Vec<Op>,
    v_ops: Vec<Op>,
    ord: AtomOrd,
    ea_var: VarId,
    v_var: VarId,
) -> Vec<Op> {
    b_ops.extend(sp_ops);
    b_ops.extend(al_ops);
    b_ops.extend(v_ops);
    b_ops.extend([
        Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![v_var]),
        Op::StoreExcl(MemW::W32, ord, ea_var + 1, 0),
        Op::Pure(CorePureOp::Const(W::W64, 0), vec![]),
        Op::Pure(CorePureOp::Const(W::W64, 1), vec![]),
        Op::Pure(CorePureOp::Select(Ty::Int(W::W64)), vec![2, 1, 0]),
    ]);
    b_ops
}

const fn musl_llsc_or32_ord(acq: bool, rel: bool) -> AtomOrd {
    match (acq, rel) {
        (true, true) => AtomOrd::AcqRel,
        (true, false) => AtomOrd::Acquire,
        (false, true) => AtomOrd::Release,
        (false, false) => AtomOrd::Relaxed,
    }
}

fn musl_llsc_or32_ops(rn_var: VarId, rm_var: VarId, ord: AtomOrd) -> Vec<Op> {
    let (mut ops, _) = nat_align_assert_ops(rn_var, MemWidth::W32);
    ops.push(Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![rm_var + 4]));
    ops.push(Op::RmwAtm(RmwOp::Or, MemW::W32, ord, rn_var + 5, 0));
    ops
}

fn match_musl_llsc_or32_loop_at(
    atom: &SynthAtom,
    off: usize,
) -> Option<(bool, bool, Reg, Reg, Reg, Reg)> {
    if off % 4 != 0 || off + 16 > atom.bytes.len() {
        return None;
    }
    if reloc_site_at(&atom.relocs, off).is_some()
        || reloc_site_at(&atom.relocs, off + 4).is_some()
        || reloc_site_at(&atom.relocs, off + 8).is_some()
        || reloc_site_at(&atom.relocs, off + 12).is_some()
    {
        return None;
    }
    let i0 = decode(word32_le(&atom.bytes, off)?)?;
    let i1 = decode(word32_le(&atom.bytes, off + 4)?)?;
    let i2 = decode(word32_le(&atom.bytes, off + 8)?)?;
    let i3 = decode(word32_le(&atom.bytes, off + 12)?)?;
    match (i0, i1, i2, i3) {
        (
            Instr::Ldxr {
                sz: MemWidth::W32,
                acq,
                rn,
                rt: rd,
            },
            Instr::LogicalShift {
                w: RegWidth::W32,
                op: LogicalOp::Orr,
                rd: rd1,
                rn: op1,
                rm: op2,
                shift: ShiftType::Lsl,
                amount: 0,
            },
            Instr::Stxr {
                sz: MemWidth::W32,
                rel,
                rs,
                rn: rn2,
                rt: rd2,
            },
            Instr::Cbz {
                w: RegWidth::W32,
                is_non_zero: true,
                rt: rs2,
                offset: off_cbz,
            },
        ) => {
            if rd1 != rd || rn2 != rn || rd2 != rd || rs2 != rs || off_cbz != (-12i64 as u64) {
                return None;
            }
            let rm = if op2 == rd {
                op1
            } else if op1 == rd {
                op2
            } else {
                return None;
            };
            arm64_gpr_loc(rn)?;
            arm64_gpr_loc(rm)?;
            arm64_gpr_loc(rd)?;
            arm64_gpr_loc(rs)?;
            if rd != rn && rs != rn && rd != rm && rs != rm && rs != rd {
                Some((acq, rel, rn, rm, rd, rs))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn musl_lo12_mem_op(scale: usize, w0: u32) -> Option<(bool, MemWidth, Reg, Reg)> {
    match decode_lo12_mem_word(scale, w0, 0)? {
        Instr::Ldr {
            w,
            sz,
            signed: false,
            rt,
            addr: AddrMode::Offset(rn, _),
        } => {
            let expected_w = match sz {
                MemWidth::X64 => RegWidth::W64,
                _ => RegWidth::W32,
            };
            if w == expected_w && matches!(rn, Reg::Gpr(_)) {
                Some((true, sz, rt, rn))
            } else {
                None
            }
        }
        Instr::Str {
            sz,
            rt,
            addr: AddrMode::Offset(rn, _),
        } => {
            if matches!(rn, Reg::Gpr(_)) {
                Some((false, sz, rt, rn))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn musl_lo12_addr_ops(sym: SymId, sym_addend: i64, rn_var: VarId) -> Vec<Op> {
    vec![
        Op::Pure(CorePureOp::SymAddr(sym, sym_addend), vec![]),
        Op::Pure(CorePureOp::Const(W::W64, 0xfff), vec![]),
        Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
        Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![rn_var + 3, 0]),
    ]
}

fn musl_lo12_store_tail_ops(
    sz: MemWidth,
    mut v_ops: Vec<Op>,
    kv: usize,
    v_var: VarId,
) -> (Vec<Op>, usize) {
    match sz {
        MemWidth::X64 => {
            v_ops.push(Op::Store(MemW::W64, kv, v_var));
            (v_ops, kv)
        }
        MemWidth::W32 => {
            v_ops.push(Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![v_var]));
            v_ops.push(Op::Store(MemW::W32, kv + 1, 0));
            (v_ops, kv + 1)
        }
        MemWidth::H16 => {
            v_ops.push(Op::Pure(CorePureOp::Trunc(W::W64, W::W16), vec![v_var]));
            v_ops.push(Op::Store(MemW::W16, kv + 1, 0));
            (v_ops, kv + 1)
        }
        MemWidth::B8 => {
            v_ops.push(Op::Pure(CorePureOp::Trunc(W::W64, W::W8), vec![v_var]));
            v_ops.push(Op::Store(MemW::W8, kv + 1, 0));
            (v_ops, kv + 1)
        }
    }
}

fn musl_lo12_load_tail_ops(sz: MemWidth) -> (Vec<Op>, usize) {
    match sz {
        MemWidth::X64 => (vec![Op::Load(MemW::W64, 0)], 1),
        MemWidth::W32 => (
            vec![
                Op::Load(MemW::W32, 0),
                Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
            ],
            2,
        ),
        MemWidth::H16 => (
            vec![
                Op::Load(MemW::W16, 0),
                Op::Pure(CorePureOp::Zext(W::W16, W::W64), vec![0]),
            ],
            2,
        ),
        MemWidth::B8 => (
            vec![
                Op::Load(MemW::W8, 0),
                Op::Pure(CorePureOp::Zext(W::W8, W::W64), vec![0]),
            ],
            2,
        ),
    }
}

fn synth_musl_mrs_dczid(
    cc: &CallConvSpec,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let Instr::SysReg {
        is_read: true,
        sysreg,
        rt,
    } = *insn
    else {
        return None;
    };
    if sysreg != 0x5807 {
        return None;
    }
    match rt {
        Reg::Xzr => Some((vec![], fs.clone())),
        Reg::Gpr(_) => {
            let lm1 = check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(1), 0)?;
            let mut next = fs.clone();
            next.loc_map = lm1;
            Some((vec![Op::Pure(CorePureOp::Const(W::W64, 4), vec![])], next))
        }
        Reg::Sp => None,
    }
}

fn synth_musl_dc_zva(insn: &Instr, fs: &FrameState) -> Option<(Vec<Op>, FrameState)> {
    let Instr::DcZva { rt } = *insn else {
        return None;
    };
    let (b_ops, kb, rt_var) = lookup_reg_ops(&fs.loc_map, rt)?;
    let mut next = fs.clone();
    next.loc_map = fs.loc_map.shift(kb + 9);
    Some((musl_dc_zva_ops(b_ops, rt_var), next))
}

fn synth_musl_stxr32(
    cc: &CallConvSpec,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let Instr::Stxr {
        sz: MemWidth::W32,
        rel,
        rs,
        rn,
        rt,
    } = *insn
    else {
        return None;
    };
    let (b_ops, kb, b_var) = lookup_reg_ops(&fs.loc_map, rn)?;
    let (sp_ops, k_sp, sp_var) = base_sp_ops(rn, b_var);
    let (al_ops, _) = nat_align_assert_ops(sp_var, MemWidth::W32);
    let b_var2 = sp_var + 4;
    let shifted = fs.loc_map.shift(kb + k_sp + 4);
    let (v_ops, kv, v_var) = lookup_reg_ops(&shifted, rt)?;
    let ord = if rel {
        AtomOrd::Release
    } else {
        AtomOrd::Relaxed
    };
    let ops = musl_stxr32_ops(b_ops, sp_ops, al_ops, v_ops, ord, b_var2 + kv, v_var);
    let total_shift = kb + k_sp + 4 + kv + 5;
    let lm1 = check_gpr_write_update(cc, fs, rs, fs.loc_map.shift(total_shift), 0)?;
    let mut next = fs.clone();
    next.loc_map = lm1;
    Some((ops, next))
}

fn synth_musl_llsc_or32_loop(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let (acq, rel, rn, rm, rd, rs) = match_musl_llsc_or32_loop_at(atom, off)?;
    let rn_loc = arm64_gpr_loc(rn)?;
    let rm_loc = arm64_gpr_loc(rm)?;
    let rd_loc = arm64_gpr_loc(rd)?;
    let rs_loc = arm64_gpr_loc(rs)?;
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, rd_loc)
        || !can_clobber_loc(cc, &fs.saved, fs.ret_state, rs_loc)
    {
        return None;
    }
    let rn_var = fs.loc_map.get(rn_loc)?;
    let rm_var = fs.loc_map.get(rm_loc)?;
    let ops = musl_llsc_or32_ops(rn_var, rm_var, musl_llsc_or32_ord(acq, rel));
    let lm1 = fs.loc_map.shift(6).kill(rd_loc).kill(rs_loc);
    let mut next = fs.clone();
    next.loc_map = lm1;
    Some((ops, next))
}

fn synth_musl_got_pair(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let (rd_bits, r1) = relaxable_got_pair_at(&atom.bytes, &atom.relocs, off)?;
    let g = cfg.got_refs.iter().find(|g| g.target == r1.target)?;
    let rd = Reg::from_zr_bits((rd_bits & 0x1f) as u8);
    let lm1 = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(1), 0)?;
    let mut next = fs.clone();
    next.loc_map = lm1;
    Some((vec![Op::Pure(CorePureOp::SymAddr(g.sym, 0), vec![])], next))
}

fn synth_musl_single_adrp(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    let w0 = word32_le(&atom.bytes, off)?;
    if r.kind != RelocKind::AdrpHi21
        || !is_standalone_reloc_offset(&atom.bytes, &atom.relocs, off)
        || (w0 & 0x9f00_0000) != 0x9000_0000
    {
        return None;
    }
    let d = cfg
        .data_refs
        .iter()
        .find(|d| d.target == r.target && d.addend == r.addend)?;
    let rd = Reg::from_zr_bits((w0 & 0x1f) as u8);
    let lm1 = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(3), 0)?;
    let mut next = fs.clone();
    next.loc_map = lm1;
    Some((
        vec![
            Op::Pure(CorePureOp::SymAddr(d.sym, d.sym_addend), vec![]),
            Op::Pure(CorePureOp::Const(W::W64, !0xfffu64), vec![]),
            Op::Pure(CorePureOp::Bin(BinOp::And, W::W64), vec![1, 0]),
        ],
        next,
    ))
}

fn synth_musl_single_adrp_got(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    let w0 = word32_le(&atom.bytes, off)?;
    if r.kind != RelocKind::AdrGotPage
        || !is_standalone_reloc_offset(&atom.bytes, &atom.relocs, off)
        || (w0 & 0x9f00_0000) != 0x9000_0000
    {
        return None;
    }
    let g = cfg.got_refs.iter().find(|g| g.target == r.target)?;
    let rd = Reg::from_zr_bits((w0 & 0x1f) as u8);
    let lm1 = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(1), 0)?;
    let mut next = fs.clone();
    next.loc_map = lm1;
    Some((
        vec![Op::Pure(CorePureOp::SymAddr(g.got_page_sym, 0), vec![])],
        next,
    ))
}

fn synth_musl_single_add_lo12(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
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
    let d = cfg
        .data_refs
        .iter()
        .find(|d| d.target == r.target && d.addend == r.addend)?;
    let rd = Reg::from_sp_bits((w0 & 0x1f) as u8);
    let rn = Reg::from_sp_bits(((w0 >> 5) & 0x1f) as u8);
    let rn_loc = arm64_gpr_loc(rn)?;
    let rn_var = fs.loc_map.get(rn_loc)?;
    let lm1 = check_gpr_write_update(cc, fs, rd, fs.loc_map.shift(4), 0)?;
    let mut next = fs.clone();
    next.loc_map = lm1;
    Some((musl_lo12_addr_ops(d.sym, d.sym_addend, rn_var), next))
}

fn synth_musl_single_got_ldr(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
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
    let g = cfg.got_refs.iter().find(|g| g.target == r.target)?;
    let rn = Reg::from_sp_bits(((w0 >> 5) & 0x1f) as u8);
    let rt = Reg::from_zr_bits((w0 & 0x1f) as u8);
    let rn_loc = arm64_gpr_loc(rn)?;
    let rn_var = fs.loc_map.get(rn_loc)?;
    let lm1 = check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(3), 0)?;
    let mut next = fs.clone();
    next.loc_map = lm1;
    Some((
        vec![
            Op::Pure(CorePureOp::SymAddr(g.got_page_sym, 0), vec![]),
            Op::Pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![rn_var + 1, 0]),
            Op::Assert(0),
            Op::Pure(CorePureOp::SymAddr(g.sym, 0), vec![]),
        ],
        next,
    ))
}

fn synth_musl_single_ldst_lo12(
    atom: &SynthAtom,
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    off: usize,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let r = reloc_site_at(&atom.relocs, off)?;
    let scale = lo12_reloc_scale(r.kind)?;
    let w0 = word32_le(&atom.bytes, off)?;
    let (is_load, sz, rt, rn) = musl_lo12_mem_op(scale, w0)?;
    let d = cfg
        .data_refs
        .iter()
        .find(|d| d.target == r.target && d.addend == r.addend)?;
    let rn_loc = arm64_gpr_loc(rn)?;
    let rn_var = fs.loc_map.get(rn_loc)?;
    let mut addr_ops = musl_lo12_addr_ops(d.sym, d.sym_addend, rn_var);
    if is_load {
        let (tail_ops, k_tail) = musl_lo12_load_tail_ops(sz);
        let lm1 = check_gpr_write_update(cc, fs, rt, fs.loc_map.shift(4 + k_tail), 0)?;
        addr_ops.extend(tail_ops);
        let mut next = fs.clone();
        next.loc_map = lm1;
        Some((addr_ops, next))
    } else {
        let shifted = fs.loc_map.shift(4);
        let (v_ops, kv, v_var) = lookup_reg_ops(&shifted, rt)?;
        let (tail_ops, k_tail) = musl_lo12_store_tail_ops(sz, v_ops, kv, v_var);
        addr_ops.extend(tail_ops);
        let mut next = fs.clone();
        next.loc_map = fs.loc_map.shift(4 + k_tail);
        Some((addr_ops, next))
    }
}

fn synth_musl_svc_call(
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    off: usize,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    if *insn != (Instr::System { is_brk: false, imm16: 0 }) {
        return None;
    }
    let desc = cfg.svc_calls.iter().find(|sv| sv.off == off && !sv.exiting)?;
    let arg_vars = fs.loc_map.lookup_locs_vars(&desc.arg_locs)?;
    if !can_clobber_loc(cc, &fs.saved, fs.ret_state, Arm64Loc::X(0)) {
        return None;
    }
    let lm1 = fs.loc_map.shift(1).set(Arm64Loc::X(0), 0);
    let mut next = fs.clone();
    next.loc_map = lm1;
    Some((vec![Op::Call(desc.sym, desc.cc_id, arg_vars)], next))
}

fn synth_musl_svc_exiting(
    cfg: &MuslAtomSynthConfig,
    off: usize,
    insn: &Instr,
    fs: &FrameState,
) -> Option<Vec<Op>> {
    if *insn != (Instr::System { is_brk: false, imm16: 0 }) {
        return None;
    }
    let desc = cfg.svc_calls.iter().find(|sv| sv.off == off && sv.exiting)?;
    let arg_vars = fs.loc_map.lookup_locs_vars(&desc.arg_locs)?;
    Some(vec![Op::Call(desc.sym, desc.cc_id, arg_vars)])
}

fn synth_musl_blr(
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    off: usize,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    let Instr::Blr { rn } = *insn else {
        return None;
    };
    let rn_loc = arm64_gpr_loc(rn)?;
    let rn_var = fs.loc_map.get(rn_loc)?;
    let desc = cfg.ind_calls.iter().find(|c| c.off == off)?;
    let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
    let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
    if !callee_cc.caller_return_slot
        && callee_cc.stack_align == 16
        && fs.sp_off == -(cfg.frame_size as i64)
        && desc.stack_need <= cfg.max_callee_stack
        && call_conv_to_call_sig_ok(callee_cc)
        && !callee_cc.arg_locs.contains(&Arm64Loc::X(30))
        && ret_addr_disjoint(cc, fs.ret_state, &[Arm64Loc::X(30)])
        && arm64_saved_ok_across_call_d64(&fs.saved)
        && arm64_v8_to_15_in_reg(&fs.saved)
    {
        let mut next = fs.clone();
        next.loc_map = arm64_atom_call_next_loc_map(&fs.loc_map, callee_cc);
        Some((vec![Op::CallInd(rn_var, desc.cc_id, arg_vars)], next))
    } else {
        None
    }
}

fn synth_musl_tail_br(
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    off: usize,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(VarId, CallConvId, Vec<VarId>)> {
    let Instr::Br { rn } = *insn else {
        return None;
    };
    let rn_loc = arm64_gpr_loc(rn)?;
    let rn_var = fs.loc_map.get(rn_loc)?;
    let desc = cfg.ind_calls.iter().find(|c| c.off == off)?;
    let callee_cc = lookup_cc(cc_table, desc.cc_id)?;
    let arg_vars = fs.loc_map.lookup_locs_vars(&callee_cc.arg_locs)?;
    if !has_local_alloca_chunk(&cfg.chunks)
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
        Some((rn_var, desc.cc_id, arg_vars))
    } else {
        None
    }
}

fn synth_musl_no_reloc_step(
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    off: usize,
    insn: &Instr,
    fs: &FrameState,
) -> Option<(Vec<Op>, FrameState)> {
    if let Some(res) = synth_musl_svc_call(cc, cfg, off, insn, fs) {
        return Some(res);
    }
    if let Some(res) = synth_musl_blr(cc_table, cc, cfg, off, insn, fs) {
        return Some(res);
    }
    if let Some(res) = synth_musl_mrs_dczid(cc, insn, fs) {
        return Some(res);
    }
    if let Some(res) = synth_musl_dc_zva(insn, fs) {
        return Some(res);
    }
    if let Some(res) = synth_musl_stxr32(cc, insn, fs) {
        return Some(res);
    }
    let local_base = Some(frame_chunks_local_base_off(cfg.frame_size, &cfg.chunks));
    synth_no_reloc_step(cc, local_base, insn, fs)
}

fn is_exiting_svc_at(cfg: &MuslAtomSynthConfig, off: usize, insn: &Instr) -> bool {
    *insn == (Instr::System { is_brk: false, imm16: 0 })
        && cfg.svc_calls.iter().any(|sv| sv.off == off && sv.exiting)
}

fn is_musl_term_insn(cfg: &MuslAtomSynthConfig, off: usize, insn: &Instr) -> bool {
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
    ) || is_exiting_svc_at(cfg, off, insn)
}

fn discover_block_starts(atom: &SynthAtom, cfg: &MuslAtomSynthConfig) -> Result<Vec<usize>, String> {
    let mut visited: Vec<usize> = Vec::new();
    let mut starts: Vec<usize> = Vec::with_capacity(1 + cfg.extra_block_starts.len());
    starts.push(0);
    starts.extend_from_slice(&cfg.extra_block_starts);
    let mut work: Vec<usize> = vec![0];
    let max_steps = atom.bytes.len() + 64;
    for _ in 0..max_steps {
        if work.is_empty() {
            break;
        }
        let off = work.remove(0);
        if cfg.dead_offsets.contains(&off) {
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
                    && relaxable_adrp_add_at(&atom.bytes, &atom.relocs, off).is_some()
                    && !cfg.extra_block_starts.contains(&(off + 4))
                {
                    work.insert(0, off + 8);
                } else if r.kind == RelocKind::AdrGotPage
                    && relaxable_got_pair_at(&atom.bytes, &atom.relocs, off).is_some()
                    && !cfg.extra_block_starts.contains(&(off + 4))
                {
                    work.insert(0, off + 8);
                } else {
                    work.insert(0, off + 4);
                }
            } else if match_musl_llsc_or32_loop_at(atom, off).is_some()
                && !cfg.extra_block_starts.contains(&(off + 4))
                && !cfg.extra_block_starts.contains(&(off + 8))
                && !cfg.extra_block_starts.contains(&(off + 12))
            {
                work.insert(0, off + 16);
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
                    Instr::Ret { .. }
                    | Instr::Br { .. }
                    | Instr::System { is_brk: true, .. }
                    | Instr::Udf { .. } => {}
                    Instr::System {
                        is_brk: false,
                        imm16: 0,
                    } => {
                        if !is_exiting_svc_at(cfg, off, &insn) {
                            work.insert(0, off + 4);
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

#[derive(Debug, Clone)]
struct RawBlock {
    off: usize,
    insns_len: usize,
    dead: bool,
}

fn build_raw_blocks(
    atom: &SynthAtom,
    cfg: &MuslAtomSynthConfig,
    starts: &[usize],
) -> Result<Vec<RawBlock>, String> {
    let mut out = Vec::with_capacity(starts.len());
    let max_len = atom.bytes.len() / 4 + 1;
    for &off in starts {
        if cfg.dead_offsets.contains(&off) {
            out.push(RawBlock {
                off,
                insns_len: 0,
                dead: true,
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
                        && relaxable_adrp_add_at(&atom.bytes, &atom.relocs, cur).is_some()
                        && !starts.contains(&(cur + 4))
                    {
                        count += 1;
                        let next = cur + 8;
                        if starts.contains(&next) {
                            break;
                        }
                        cur = next;
                    } else if r.kind == RelocKind::AdrGotPage
                        && relaxable_got_pair_at(&atom.bytes, &atom.relocs, cur).is_some()
                        && !starts.contains(&(cur + 4))
                    {
                        count += 1;
                        let next = cur + 8;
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
                } else if match_musl_llsc_or32_loop_at(atom, cur).is_some()
                    && !starts.contains(&(cur + 4))
                    && !starts.contains(&(cur + 8))
                    && !starts.contains(&(cur + 12))
                {
                    count += 3;
                    let next = cur + 16;
                    if starts.contains(&next) {
                        break;
                    }
                    cur = next;
                } else {
                    let w = word32_le(&atom.bytes, cur).ok_or_else(|| {
                        format!("buildRawBlocks: out-of-bounds word at offset {cur}")
                    })?;
                    let insn = decode(w)
                        .ok_or_else(|| format!("buildRawBlocks: undecodable word at offset {cur}"))?;
                    if is_musl_term_insn(cfg, cur, &insn) {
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
            });
        }
    }
    Ok(out)
}

#[derive(Debug, Clone)]
struct EntryState {
    locs: Vec<Arm64Loc>,
    sp_off: i64,
    saved: Vec<(Arm64Loc, SavedLocState)>,
    ret_state: SavedLocState,
    free_slots: Vec<i64>,
}

fn find_block_idx(raws: &[RawBlock], off: usize) -> Option<BlockId> {
    raws.iter().position(|rb| rb.off == off)
}

fn musl_op_pushes(cc_table: &[(u32, CallConvSpec)], cfg: &MuslAtomSynthConfig, op: &Op) -> usize {
    match op {
        Op::Pure(_, _)
        | Op::Undef(_)
        | Op::Load(_, _)
        | Op::LoadAtm(_, _, _)
        | Op::RmwAtm(_, _, _, _, _)
        | Op::CasAtm(_, _, _, _, _, _)
        | Op::StoreExcl(_, _, _, _)
        | Op::Syscall(_, _) => 1,
        Op::Assert(_) | Op::Store(_, _, _) | Op::StoreAtm(_, _, _, _) => 0,
        Op::Call(sym, cc_id, _) => {
            if cfg
                .svc_calls
                .iter()
                .any(|sv| sv.sym == *sym && sv.cc_id == *cc_id && !sv.exiting)
            {
                1
            } else {
                lookup_cc(cc_table, *cc_id).map_or(0, |c| c.ret_locs.len())
            }
        }
        Op::CallInd(_, cc_id, _) => lookup_cc(cc_table, *cc_id).map_or(0, |c| c.ret_locs.len()),
        Op::IsaRaw(r, _) => arm64_raw_table(*r).map_or(0, |(_, _, tys)| tys.len()),
    }
}

fn op_used_vars(op: &Op) -> Vec<VarId> {
    match op {
        Op::Pure(_, args) | Op::Call(_, _, args) | Op::IsaRaw(_, args) => args.clone(),
        Op::Undef(_) => vec![],
        Op::Assert(c) => vec![*c],
        Op::Load(_, a) | Op::LoadAtm(_, _, a) => vec![*a],
        Op::Store(_, a, v)
        | Op::StoreAtm(_, _, a, v)
        | Op::RmwAtm(_, _, _, a, v)
        | Op::StoreExcl(_, _, a, v) => vec![*a, *v],
        Op::CasAtm(_, _, _, a, e, d) => vec![*a, *e, *d],
        Op::CallInd(t, _, args) => {
            let mut v = Vec::with_capacity(1 + args.len());
            v.push(*t);
            v.extend_from_slice(args);
            v
        }
        Op::Syscall(nr, args) => {
            let mut v = Vec::with_capacity(1 + args.len());
            v.push(*nr);
            v.extend_from_slice(args);
            v
        }
    }
}

fn init_var_to_loc(locs: &[Arm64Loc], idx: usize) -> Option<Arm64Loc> {
    if idx < locs.len() {
        Some(locs[locs.len() - 1 - idx])
    } else {
        None
    }
}

type Edge = (BlockId, LocMap, FrameState);

struct SimBlockResult {
    ops: Vec<Op>,
    end_fs: FrameState,
    edge1: Option<Edge>,
    edge2: Option<Edge>,
    cond_var: Option<VarId>,
    is_ret: bool,
    is_unreachable: bool,
    tail_call: Option<(SymId, CallConvId, Vec<VarId>)>,
    tail_call_ind: Option<(VarId, CallConvId, Vec<VarId>)>,
}

fn fallthrough_result(
    raws: &[RawBlock],
    cur_off: usize,
    ops: Vec<Op>,
    fs: FrameState,
) -> Result<SimBlockResult, String> {
    let fall_blk = find_block_idx(raws, cur_off)
        .ok_or_else(|| format!("simBlock: missing fallthrough block at offset {cur_off}"))?;
    let end_lm = fs.loc_map.clone();
    let end_fs = fs.clone();
    Ok(SimBlockResult {
        ops,
        end_fs,
        edge1: Some((fall_blk, end_lm, fs)),
        edge2: None,
        cond_var: None,
        is_ret: false,
        is_unreachable: false,
        tail_call: None,
        tail_call_ind: None,
    })
}

fn sim_block_full(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    raws: &[RawBlock],
    rb: &RawBlock,
    fs0: FrameState,
) -> Result<SimBlockResult, String> {
    let arm_cfg = cfg.to_arm64_config();
    let mut fs = fs0;
    let mut ops: Vec<Op> = Vec::new();
    let mut cur_off = rb.off;
    let mut rem = rb.insns_len;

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
                let tc = synth_tail_jump26(atom, cc_table, cc, &arm_cfg, cur_off, &fs)
                    .ok_or_else(|| format!("simBlock: jump26 tail call failed at offset {cur_off}"))?;
                return Ok(SimBlockResult {
                    ops,
                    end_fs: fs,
                    edge1: None,
                    edge2: None,
                    cond_var: None,
                    is_ret: false,
                    is_unreachable: false,
                    tail_call: Some(tc),
                    tail_call_ind: None,
                });
            } else if r.kind == RelocKind::AdrpHi21 {
                let pair_res = if rem >= 2 {
                    synth_adrp_add(atom, cc, &arm_cfg, cur_off, &fs)
                } else {
                    None
                };
                if let Some((a_ops, fs1)) = pair_res {
                    ops.extend(a_ops);
                    fs = fs1;
                    cur_off += 8;
                    rem -= 2;
                    if rem == 0 {
                        return fallthrough_result(raws, cur_off, ops, fs);
                    }
                } else {
                    let (a_ops, fs1) = synth_musl_single_adrp(atom, cc, cfg, cur_off, &fs)
                        .ok_or_else(|| {
                            format!("simBlock: standalone adrpHi21 failed at offset {cur_off}")
                        })?;
                    ops.extend(a_ops);
                    fs = fs1;
                    cur_off += 4;
                    rem -= 1;
                    if rem == 0 {
                        return fallthrough_result(raws, cur_off, ops, fs);
                    }
                }
            } else if r.kind == RelocKind::AdrGotPage {
                let pair_res = if rem >= 2 {
                    synth_musl_got_pair(atom, cc, cfg, cur_off, &fs)
                } else {
                    None
                };
                if let Some((g_ops, fs1)) = pair_res {
                    ops.extend(g_ops);
                    fs = fs1;
                    cur_off += 8;
                    rem -= 2;
                    if rem == 0 {
                        return fallthrough_result(raws, cur_off, ops, fs);
                    }
                } else {
                    let (g_ops, fs1) = synth_musl_single_adrp_got(atom, cc, cfg, cur_off, &fs)
                        .ok_or_else(|| {
                            format!("simBlock: standalone adrGotPage failed at offset {cur_off}")
                        })?;
                    ops.extend(g_ops);
                    fs = fs1;
                    cur_off += 4;
                    rem -= 1;
                    if rem == 0 {
                        return fallthrough_result(raws, cur_off, ops, fs);
                    }
                }
            } else if r.kind == RelocKind::AddLo12 {
                let (a_ops, fs1) = synth_musl_single_add_lo12(atom, cc, cfg, cur_off, &fs)
                    .ok_or_else(|| {
                        format!("simBlock: standalone addLo12 failed at offset {cur_off}")
                    })?;
                ops.extend(a_ops);
                fs = fs1;
                cur_off += 4;
                rem -= 1;
                if rem == 0 {
                    return fallthrough_result(raws, cur_off, ops, fs);
                }
            } else if r.kind == RelocKind::Ld64GotLo12Nc {
                let (g_ops, fs1) = synth_musl_single_got_ldr(atom, cc, cfg, cur_off, &fs)
                    .ok_or_else(|| {
                        format!("simBlock: standalone ld64GotLo12Nc failed at offset {cur_off}")
                    })?;
                ops.extend(g_ops);
                fs = fs1;
                cur_off += 4;
                rem -= 1;
                if rem == 0 {
                    return fallthrough_result(raws, cur_off, ops, fs);
                }
            } else if lo12_reloc_scale(r.kind).is_some() {
                let (m_ops, fs1) = synth_musl_single_ldst_lo12(atom, cc, cfg, cur_off, &fs)
                    .ok_or_else(|| {
                        format!("simBlock: standalone ldstLo12 failed at offset {cur_off}")
                    })?;
                ops.extend(m_ops);
                fs = fs1;
                cur_off += 4;
                rem -= 1;
                if rem == 0 {
                    return fallthrough_result(raws, cur_off, ops, fs);
                }
            } else {
                let (c_ops, fs1) = synth_call26(
                    atom,
                    cc_table,
                    cc,
                    cfg.frame_size,
                    cfg.max_callee_stack,
                    &cfg.callees,
                    cur_off,
                    &fs,
                )
                .ok_or_else(|| format!("simBlock: call26 failed at offset {cur_off}"))?;
                ops.extend(c_ops);
                fs = fs1;
                cur_off += 4;
                rem -= 1;
                if rem == 0 {
                    return fallthrough_result(raws, cur_off, ops, fs);
                }
            }
        } else {
            let llsc_res = if rem >= 4 {
                synth_musl_llsc_or32_loop(atom, cc, cur_off, &fs)
            } else {
                None
            };
            if let Some((l_ops, fs1)) = llsc_res {
                ops.extend(l_ops);
                fs = fs1;
                cur_off += 16;
                rem -= 4;
                if rem == 0 {
                    return fallthrough_result(raws, cur_off, ops, fs);
                }
                continue;
            }
            let w = word32_le(&atom.bytes, cur_off)
                .ok_or_else(|| format!("simBlock: out-of-bounds word at offset {cur_off}"))?;
            let insn =
                decode(w).ok_or_else(|| format!("simBlock: undecodable word at offset {cur_off}"))?;
            if is_last && is_musl_term_insn(cfg, cur_off, &insn) {
                match insn {
                    Instr::System {
                        is_brk: false,
                        imm16: 0,
                    } => {
                        let s_ops = synth_musl_svc_exiting(cfg, cur_off, &insn, &fs)
                            .ok_or_else(|| {
                                format!("simBlock: exiting SVC #0 failed at offset {cur_off}")
                            })?;
                        ops.extend(s_ops);
                        return Ok(SimBlockResult {
                            ops,
                            end_fs: fs,
                            edge1: None,
                            edge2: None,
                            cond_var: None,
                            is_ret: false,
                            is_unreachable: true,
                            tail_call: None,
                            tail_call_ind: None,
                        });
                    }
                    Instr::System { is_brk: true, .. } | Instr::Udf { .. } => {
                        return Ok(SimBlockResult {
                            ops,
                            end_fs: fs,
                            edge1: None,
                            edge2: None,
                            cond_var: None,
                            is_ret: false,
                            is_unreachable: true,
                            tail_call: None,
                            tail_call_ind: None,
                        });
                    }
                    Instr::Br { .. } => {
                        let tc_ind = synth_musl_tail_br(cc_table, cc, cfg, cur_off, &insn, &fs)
                            .ok_or_else(|| {
                                format!("simBlock: indirect BR tail call failed at offset {cur_off}")
                            })?;
                        return Ok(SimBlockResult {
                            ops,
                            end_fs: fs,
                            edge1: None,
                            edge2: None,
                            cond_var: None,
                            is_ret: false,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: Some(tc_ind),
                        });
                    }
                    Instr::B { offset } => {
                        let tgt_off = branch_target_off(cur_off, offset);
                        let tgt_blk = find_block_idx(raws, tgt_off).ok_or_else(|| {
                            format!("simBlock: missing B target at offset {tgt_off}")
                        })?;
                        let end_lm = fs.loc_map.clone();
                        let end_fs = fs.clone();
                        return Ok(SimBlockResult {
                            ops,
                            end_fs,
                            edge1: Some((tgt_blk, end_lm, fs)),
                            edge2: None,
                            cond_var: None,
                            is_ret: false,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: None,
                        });
                    }
                    Instr::BCond { cond, offset } => {
                        let (c_ops, cond_var) = arm64_cond_ops(cond, &fs.loc_map)
                            .ok_or_else(|| format!("simBlock: bCond flags missing at offset {cur_off}"))?;
                        let shifted = fs.loc_map.shift(c_ops.len());
                        let tgt_off = branch_target_off(cur_off, offset);
                        let fall_off = cur_off + 4;
                        let t_blk = find_block_idx(raws, tgt_off).ok_or_else(|| {
                            format!("simBlock: missing bCond taken target at offset {tgt_off}")
                        })?;
                        let e_blk = find_block_idx(raws, fall_off).ok_or_else(|| {
                            format!("simBlock: missing bCond fall target at offset {fall_off}")
                        })?;
                        ops.extend(c_ops);
                        let end_fs = fs.clone();
                        return Ok(SimBlockResult {
                            ops,
                            end_fs,
                            edge1: Some((t_blk, shifted.clone(), fs.clone())),
                            edge2: Some((e_blk, shifted, fs)),
                            cond_var: Some(cond_var),
                            is_ret: false,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: None,
                        });
                    }
                    Instr::Cbz {
                        w,
                        is_non_zero,
                        rt,
                        offset,
                    } => {
                        let (c_ops, cond_var) = arm64_cbz_ops(w, is_non_zero, rt, &fs.loc_map)
                            .ok_or_else(|| format!("simBlock: cbz reg missing at offset {cur_off}"))?;
                        let shifted = fs.loc_map.shift(c_ops.len());
                        let tgt_off = branch_target_off(cur_off, offset);
                        let fall_off = cur_off + 4;
                        let t_blk = find_block_idx(raws, tgt_off).ok_or_else(|| {
                            format!("simBlock: missing cbz taken target at offset {tgt_off}")
                        })?;
                        let e_blk = find_block_idx(raws, fall_off).ok_or_else(|| {
                            format!("simBlock: missing cbz fall target at offset {fall_off}")
                        })?;
                        ops.extend(c_ops);
                        let end_fs = fs.clone();
                        return Ok(SimBlockResult {
                            ops,
                            end_fs,
                            edge1: Some((t_blk, shifted.clone(), fs.clone())),
                            edge2: Some((e_blk, shifted, fs)),
                            cond_var: Some(cond_var),
                            is_ret: false,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: None,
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
                            .ok_or_else(|| format!("simBlock: tbz reg missing at offset {cur_off}"))?;
                        let shifted = fs.loc_map.shift(c_ops.len());
                        let tgt_off = branch_target_off(cur_off, offset);
                        let fall_off = cur_off + 4;
                        let t_blk = find_block_idx(raws, tgt_off).ok_or_else(|| {
                            format!("simBlock: missing tbz taken target at offset {tgt_off}")
                        })?;
                        let e_blk = find_block_idx(raws, fall_off).ok_or_else(|| {
                            format!("simBlock: missing tbz fall target at offset {fall_off}")
                        })?;
                        ops.extend(c_ops);
                        let end_fs = fs.clone();
                        return Ok(SimBlockResult {
                            ops,
                            end_fs,
                            edge1: Some((t_blk, shifted.clone(), fs.clone())),
                            edge2: Some((e_blk, shifted, fs)),
                            cond_var: Some(cond_var),
                            is_ret: false,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: None,
                        });
                    }
                    Instr::Ret { .. } => {
                        return Ok(SimBlockResult {
                            ops,
                            end_fs: fs,
                            edge1: None,
                            edge2: None,
                            cond_var: None,
                            is_ret: true,
                            is_unreachable: false,
                            tail_call: None,
                            tail_call_ind: None,
                        });
                    }
                    _ => {
                        return Err(format!(
                            "simBlock: unexpected terminator at offset {cur_off}: {insn:?}"
                        ));
                    }
                }
            } else {
                let (i_ops, fs1) = synth_musl_no_reloc_step(cc_table, cc, cfg, cur_off, &insn, &fs)
                    .ok_or_else(|| {
                        format!(
                            "simBlock: unsupported instruction at offset {cur_off}: {insn:?}"
                        )
                    })?;
                ops.extend(i_ops);
                fs = fs1;
                cur_off += 4;
                rem -= 1;
                if rem == 0 {
                    return fallthrough_result(raws, cur_off, ops, fs);
                }
            }
        }
    }
    Err(format!("simBlock: empty live block at offset {}", rb.off))
}

fn emit_fn_from_entries(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    raws: &[RawBlock],
    entries: &[EntryState],
) -> Result<(MuslAtomHints, V4Fn), String> {
    let mut hint_blocks = Vec::with_capacity(raws.len());
    let mut v4_blocks = Vec::with_capacity(raws.len());

    for (i, rb) in raws.iter().enumerate() {
        let es = &entries[i];
        if rb.dead {
            hint_blocks.push(Arm64AtomBlockHint {
                off: rb.off,
                insns_len: 0,
                entry_locs: vec![],
                sp_off: es.sp_off,
                saved: es.saved.clone(),
                ret_state: es.ret_state,
                free_slots: es.free_slots.clone(),
                dead: true,
                stop: false,
                undef_locs: vec![],
                d64_spills: vec![],
            });
            v4_blocks.push(V4Block {
                params: vec![],
                ops: vec![],
                term: Term::Unreachable,
            });
        } else {
            let entry_locs = LocMap::of_params(&es.locs);
            let fs0 = FrameState {
                loc_map: entry_locs.clone(),
                sp_off: es.sp_off,
                saved: es.saved.clone(),
                ret_state: es.ret_state,
                free_slots: es.free_slots.clone(),
                spills: cfg.spills.clone(),
                d64_spills: vec![],
            };
            let res = sim_block_full(atom, cc_table, cc, cfg, raws, rb, fs0)?;
            let term = if res.is_ret {
                let ret_vars = res
                    .end_fs
                    .loc_map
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
            } else if let Some((tgt_var, cc_id, arg_vars)) = res.tail_call_ind {
                Term::TailCallInd(tgt_var, cc_id, arg_vars)
            } else {
                match (res.cond_var, res.edge1, res.edge2) {
                    (Some(cond_var), Some((t_blk, t_lm, _)), Some((e_blk, e_lm, _))) => {
                        let t_args = t_lm
                            .lookup_locs_vars(&entries[t_blk].locs)
                            .ok_or_else(|| {
                                format!(
                                    "emitFn: missing condBr taken arg at block {i} (offset {})",
                                    rb.off
                                )
                            })?;
                        let e_args = e_lm
                            .lookup_locs_vars(&entries[e_blk].locs)
                            .ok_or_else(|| {
                                format!(
                                    "emitFn: missing condBr fall arg at block {i} (offset {})",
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
                entry_locs: entry_locs.0,
                sp_off: es.sp_off,
                saved: es.saved.clone(),
                ret_state: es.ret_state,
                free_slots: es.free_slots.clone(),
                dead: false,
                stop: false,
                undef_locs: vec![],
                d64_spills: vec![],
            });
            v4_blocks.push(V4Block {
                params: es.locs.iter().map(|l| l.ty()).collect(),
                ops: res.ops,
                term,
            });
        }
    }

    let hints = MuslAtomHints {
        frame_size: cfg.frame_size,
        max_callee_stack: cfg.max_callee_stack,
        chunks: cfg.chunks.clone(),
        spills: cfg.spills.clone(),
        callees: cfg.callees.clone(),
        blocks: hint_blocks,
        data_refs: cfg.data_refs.clone(),
        got_refs: cfg.got_refs.clone(),
        ind_calls: cfg.ind_calls.clone(),
        svc_calls: cfg.svc_calls.clone(),
    };
    let fn_ir = V4Fn {
        cc: cfg.fn_cc,
        entry: 0,
        allocas: allocas_of_chunks(&cfg.chunks, 8),
        blocks: v4_blocks,
    };
    Ok((hints, fn_ir))
}

fn prune_entry_locs_by_liveness(
    cc_table: &[(u32, CallConvSpec)],
    cc: &CallConvSpec,
    cfg: &MuslAtomSynthConfig,
    raws: &[RawBlock],
    entries: &[EntryState],
    fn_ir: &V4Fn,
) -> Vec<EntryState> {
    let n = raws.len();
    let mut live: Vec<Vec<Arm64Loc>> = vec![vec![]; n];
    let mut dep_edges: Vec<Vec<(BlockId, Arm64Loc, Arm64Loc)>> = vec![vec![]; n];

    for i in 0..n {
        let rb = &raws[i];
        let es = &entries[i];
        let blk = &fn_ir.blocks[i];
        if i == 0 {
            live[0] = cc.arg_locs.clone();
        } else if rb.dead {
            live[i] = vec![];
        } else {
            let mut used: Vec<Arm64Loc> = Vec::new();
            let mut depth = 0usize;
            for op in &blk.ops {
                for v in op_used_vars(op) {
                    if v >= depth {
                        if let Some(loc) = init_var_to_loc(&es.locs, v - depth) {
                            insert_loc_sorted(loc, &mut used);
                        }
                    }
                }
                depth += musl_op_pushes(cc_table, cfg, op);
            }
            let add_direct = |u: &mut Vec<Arm64Loc>, v: VarId| {
                if v >= depth {
                    if let Some(loc) = init_var_to_loc(&es.locs, v - depth) {
                        insert_loc_sorted(loc, u);
                    }
                }
            };
            let mut edges: Vec<(BlockId, Arm64Loc, Arm64Loc)> = Vec::new();
            let mut add_branch_args = |tgt: BlockId, args: &[VarId]| {
                for (&v, &tgt_loc) in args.iter().zip(entries[tgt].locs.iter()) {
                    if v >= depth {
                        if let Some(src_loc) = init_var_to_loc(&es.locs, v - depth) {
                            edges.push((tgt, tgt_loc, src_loc));
                        }
                    }
                }
            };
            match &blk.term {
                Term::Ret(ret_vars) | Term::TailCall(_, _, ret_vars) => {
                    for &v in ret_vars {
                        add_direct(&mut used, v);
                    }
                }
                Term::TailCallInd(tgt_var, _, arg_vars) => {
                    add_direct(&mut used, *tgt_var);
                    for &v in arg_vars {
                        add_direct(&mut used, v);
                    }
                }
                Term::Br(tgt, args) => add_branch_args(*tgt, args),
                Term::CondBr(cond_var, t_blk, t_args, e_blk, e_args) => {
                    add_direct(&mut used, *cond_var);
                    add_branch_args(*t_blk, t_args);
                    add_branch_args(*e_blk, e_args);
                }
                _ => {}
            }
            live[i] = used;
            dep_edges[i] = edges;
        }
    }

    for _ in 0..(n * 40 + 16) {
        let mut changed = false;
        for i in 1..n {
            if raws[i].dead {
                continue;
            }
            let mut cur = live[i].clone();
            let mut row_changed = false;
            for &(tgt, tgt_loc, src_loc) in &dep_edges[i] {
                if live[tgt].contains(&tgt_loc) && !cur.contains(&src_loc) {
                    insert_loc_sorted(src_loc, &mut cur);
                    row_changed = true;
                    changed = true;
                }
            }
            if row_changed {
                live[i] = cur;
            }
        }
        if !changed {
            break;
        }
    }

    entries
        .iter()
        .enumerate()
        .map(|(i, es)| {
            let mut e = es.clone();
            e.locs = live[i].clone();
            e
        })
        .collect()
}

/// Synthesize `(MuslAtomHints, l1Fn)` for `atom` under `cc_table` and `cfg`.
pub fn synth_musl_atom(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cfg: &MuslAtomSynthConfig,
) -> Result<(MuslAtomHints, V4Fn), String> {
    let cc = lookup_cc(cc_table, cfg.fn_cc)
        .ok_or_else(|| format!("synthMuslAtom: unknown call convention {}", cfg.fn_cc))?;
    let starts = discover_block_starts(atom, cfg)?;
    let raws = build_raw_blocks(atom, cfg, &starts)?;
    let n = raws.len();
    let init_free_slots = frame_chunks_init_slots(-(cfg.frame_size as i64), &cfg.chunks);
    let init_saved = preserved_all_in_reg(cc);
    let mut entries: Vec<Option<EntryState>> = vec![None; n];
    entries[0] = Some(EntryState {
        locs: cc.arg_locs.clone(),
        sp_off: 0,
        saved: init_saved,
        ret_state: SavedLocState::InReg,
        free_slots: init_free_slots,
    });

    let mut work: Vec<BlockId> = vec![0];
    let max_iters = n * 64 + 64;
    for _ in 0..max_iters {
        if work.is_empty() {
            break;
        }
        let b = work.remove(0);
        let rb = &raws[b];
        if rb.dead {
            continue;
        }
        let Some(es) = entries[b].clone() else {
            continue;
        };
        let fs0 = FrameState {
            loc_map: LocMap::of_params(&es.locs),
            sp_off: es.sp_off,
            saved: es.saved.clone(),
            ret_state: es.ret_state,
            free_slots: es.free_slots.clone(),
            spills: cfg.spills.clone(),
            d64_spills: vec![],
        };
        let res = sim_block_full(atom, cc_table, cc, cfg, &raws, rb, fs0)?;
        for edge in [res.edge1, res.edge2].into_iter().flatten() {
            let (tgt, lm, fs_end) = edge;
            let tgt_rb = &raws[tgt];
            let out_locs = if tgt_rb.dead {
                vec![]
            } else {
                let raw_locs: Vec<Arm64Loc> = lm.0.iter().map(|(l, _)| *l).collect();
                canon_locs(&raw_locs)
            };
            match &mut entries[tgt] {
                None => {
                    entries[tgt] = Some(EntryState {
                        locs: out_locs,
                        sp_off: fs_end.sp_off,
                        saved: fs_end.saved,
                        ret_state: fs_end.ret_state,
                        free_slots: fs_end.free_slots,
                    });
                    if !tgt_rb.dead {
                        work.insert(0, tgt);
                    }
                }
                Some(cur_es) => {
                    if cur_es.sp_off != fs_end.sp_off
                        || cur_es.saved != fs_end.saved
                        || cur_es.ret_state != fs_end.ret_state
                        || !perm_slots(&cur_es.free_slots, &fs_end.free_slots)
                    {
                        return Err(format!(
                            "synthMuslAtom: mismatched stack/saved state at block {tgt} (offset {})",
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
                            work.insert(0, tgt);
                        }
                    }
                }
            }
        }
    }

    let mut full_entries = Vec::with_capacity(n);
    for (i, ent) in entries.into_iter().enumerate() {
        match ent {
            Some(es) => full_entries.push(es),
            None => {
                return Err(format!(
                    "synthMuslAtom: unreachable block {i} at offset {}",
                    raws[i].off
                ));
            }
        }
    }
    let (_h1, fn1_full) = emit_fn_from_entries(atom, cc_table, cc, cfg, &raws, &full_entries)?;
    let pruned = prune_entry_locs_by_liveness(cc_table, cc, cfg, &raws, &full_entries, &fn1_full);
    emit_fn_from_entries(atom, cc_table, cc, cfg, &raws, &pruned)
}

/// Synthesize `(hints, l1Fn, l2Fn)` under `.erased` raising.
pub fn synth_musl_atom_l2(
    atom: &SynthAtom,
    cc_table: &[(u32, CallConvSpec)],
    cfg: &MuslAtomSynthConfig,
    l2_hints: &L2Hints,
) -> Result<(MuslAtomHints, V4Fn, V4Fn), String> {
    let (hints, l1) = synth_musl_atom(atom, cc_table, cfg)?;
    let l2 = raise_fn(LeakModel::Erased, &l1, l2_hints);
    Ok((hints, l1, l2))
}
