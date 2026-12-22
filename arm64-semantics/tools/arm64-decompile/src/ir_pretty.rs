// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Universal human-readable `LowIR` pretty-printer and natural-loop parameter partitioner.
//!
//! Formats any lifted `IrFn` — including direct/indirect calls, escaped stack allocas, SIMD,
//! atomics, jump tables, and unreachable cold blocks — into a compact summary and named-register
//! pseudocode view for `--inspect --ir`.

use crate::atoms::TargetRef;
use crate::decode::{AtomicOp, CondCode, MemWidth, Reg};
use crate::dwarf::{DwarfFnSig, StackBase};
use crate::dwarf_hints::DwarfHints;
use crate::fn_lift::{FnHints, FnMachCfg, FrameRegion, Loc, RelocExpect};
use crate::high_emit::{NaturalLoopNode, detect_natural_loop_forest};
use crate::lift::{BasicBlock, Cond, IrFn, Op, PureOp, Term};
use crate::nat_loops::{
    CountedGuardKind, CountedLoopInfo, CountedLoopKind, LoopBound, detect_counted_loop,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

/// Exact number of SSA values pushed onto the block environment by `op`.
pub fn op_def_count(op: &Op) -> usize {
    match op {
        Op::Store { .. }
        | Op::StoreD { .. }
        | Op::StoreQ { .. }
        | Op::StorePair64 { .. }
        | Op::StorePairQ { .. }
        | Op::StoreVecN { .. }
        | Op::StoreAtomic { .. } => 0,
        Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => 2,
        Op::LoadVecN { n, .. } => *n,
        Op::Call {
            ret_count,
            vret_count,
            ..
        }
        | Op::CallIndirect {
            ret_count,
            vret_count,
            ..
        } => *ret_count + *vret_count,
        Op::Pure(_, _)
        | Op::Undef64
        | Op::Load { .. }
        | Op::LoadD { .. }
        | Op::LoadQ { .. }
        | Op::LoadAtomic { .. }
        | Op::AtomicRmw { .. }
        | Op::Cas { .. }
        | Op::Stxr { .. } => 1,
    }
}

/// Derive clean, unique Lean-identifier field names for every parameter of `ir.blocks[bid]`.
///
/// Maps `Loc::Gpr(g)` -> `x<g>`, `Loc::Vreg(v)` -> `v<v>`, `Loc::Slot(s)` -> `slot<s>`,
/// `Loc::StackArg(s)` -> `sarg<s>`, and trailing `has_flags` -> `flags`.
pub fn block_param_field_names(hints: &FnHints, ir: &IrFn, bid: usize) -> Vec<String> {
    let n_params = ir.blocks.get(bid).map(|b| b.params.len()).unwrap_or(0);
    let mut raw: Vec<String> = Vec::with_capacity(n_params);
    if let Some(bin) = hints.block_ins.get(bid) {
        for &(loc, _) in &bin.ssa_locs {
            let name = match loc {
                Loc::Gpr(g) => format!("x{}", g),
                Loc::Vreg(v) => format!("v{}", v),
                Loc::Slot(s) => format!("slot{}", s),
                Loc::StackArg(s) => format!("sarg{}", s),
            };
            raw.push(name);
        }
        if bin.has_flags && raw.len() < n_params {
            raw.push("flags".to_string());
        }
    }
    while raw.len() < n_params {
        raw.push(format!("p{}", raw.len()));
    }
    raw.truncate(n_params);

    let mut used: BTreeSet<String> = BTreeSet::new();
    let mut out: Vec<String> = Vec::with_capacity(n_params);
    for base in raw {
        if used.insert(base.clone()) {
            out.push(base);
        } else {
            let mut k = 1usize;
            loop {
                let cand = format!("{}_{}", base, k);
                if used.insert(cand.clone()) {
                    out.push(cand);
                    break;
                }
                k += 1;
            }
        }
    }
    out
}

/// Partition of a natural loop header's parameters into back-edge invariants and loop-carried state.
#[derive(Debug, Clone)]
pub struct LoopParamPartition {
    pub header: usize,
    pub latches: Vec<usize>,
    pub body: BTreeSet<usize>,
    pub exits: Vec<usize>,
    pub depth: usize,
    /// Header parameter indices passed unchanged along every back-edge to `header`.
    pub inv_indices: Vec<usize>,
    /// Header parameter indices that may vary across iterations.
    pub state_indices: Vec<usize>,
    /// Optional counted-loop metadata from `nat_loops::detect_counted_loop`.
    pub counted: Option<CountedLoopInfo>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CopyVal {
    HeaderParam(usize),
    Other,
}

fn join_copy(slot: &mut Option<CopyVal>, incoming: CopyVal) -> bool {
    match slot {
        None => {
            *slot = Some(incoming);
            true
        }
        Some(existing) => {
            if *existing == incoming || *existing == CopyVal::Other {
                false
            } else {
                *existing = CopyVal::Other;
                true
            }
        }
    }
}

fn lookup_copy(env: &[CopyVal], db: usize) -> CopyVal {
    if db < env.len() {
        env[env.len() - 1 - db]
    } else {
        CopyVal::Other
    }
}

/// Compute exact-copy back-edge invariant vs. state header parameter indices for one natural loop.
pub(crate) fn partition_loop_node(ir: &IrFn, node: &NaturalLoopNode) -> LoopParamPartition {
    let header = node.header;
    let n_params = ir.blocks.get(header).map(|b| b.params.len()).unwrap_or(0);

    let mut param_lattice: BTreeMap<usize, Vec<Option<CopyVal>>> = BTreeMap::new();
    for &bi in &node.body {
        let k = ir.blocks.get(bi).map(|b| b.params.len()).unwrap_or(0);
        if bi == header {
            param_lattice.insert(bi, (0..k).map(|p| Some(CopyVal::HeaderParam(p))).collect());
        } else {
            param_lattice.insert(bi, vec![None; k]);
        }
    }

    let mut block_envs: BTreeMap<usize, Vec<CopyVal>> = BTreeMap::new();
    let mut worklist: VecDeque<usize> = VecDeque::new();
    let mut in_queue: BTreeSet<usize> = BTreeSet::new();
    worklist.push_back(header);
    in_queue.insert(header);

    while let Some(bi) = worklist.pop_front() {
        in_queue.remove(&bi);
        let Some(blk) = ir.blocks.get(bi) else {
            continue;
        };
        let mut env: Vec<CopyVal> = param_lattice[&bi]
            .iter()
            .map(|opt| opt.unwrap_or(CopyVal::Other))
            .collect();
        for op in &blk.ops {
            let defs = op_def_count(op);
            for _ in 0..defs {
                env.push(CopyVal::Other);
            }
        }

        let mut push_edge = |tgt: usize, args: &[usize]| {
            if tgt == header || !node.body.contains(&tgt) {
                return;
            }
            let Some(tgt_slots) = param_lattice.get_mut(&tgt) else {
                return;
            };
            if args.len() != tgt_slots.len() {
                return;
            }
            let mut changed = false;
            for (k, &db) in args.iter().enumerate() {
                let v = lookup_copy(&env, db);
                if join_copy(&mut tgt_slots[k], v) {
                    changed = true;
                }
            }
            if changed && in_queue.insert(tgt) {
                worklist.push_back(tgt);
            }
        };

        match &blk.term {
            Term::Jump { target, args } => push_edge(*target, args),
            Term::CondBr {
                t_bid,
                t_args,
                f_bid,
                f_args,
                ..
            } => {
                push_edge(*t_bid, t_args);
                push_edge(*f_bid, f_args);
            }
            Term::Switch { cases, .. } => {
                for (_, tgt, args) in cases {
                    push_edge(*tgt, args);
                }
            }
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => {}
        }

        block_envs.insert(bi, env);
    }

    // Collect every back-edge to `header` from within `node.body`, and every exit target.
    let mut back_edges: Vec<(usize, &[usize])> = Vec::new();
    let mut exit_set: BTreeSet<usize> = BTreeSet::new();
    for &bi in &node.body {
        let Some(blk) = ir.blocks.get(bi) else {
            continue;
        };
        let mut inspect_edge = |tgt: usize, args: &'static [usize]| {
            let _ = (tgt, args);
        };
        let _ = &mut inspect_edge;
        match &blk.term {
            Term::Jump { target, args } => {
                if *target == header {
                    back_edges.push((bi, args.as_slice()));
                } else if !node.body.contains(target) {
                    exit_set.insert(*target);
                }
            }
            Term::CondBr {
                t_bid,
                t_args,
                f_bid,
                f_args,
                ..
            } => {
                if *t_bid == header {
                    back_edges.push((bi, t_args.as_slice()));
                } else if !node.body.contains(t_bid) {
                    exit_set.insert(*t_bid);
                }
                if *f_bid == header {
                    back_edges.push((bi, f_args.as_slice()));
                } else if !node.body.contains(f_bid) {
                    exit_set.insert(*f_bid);
                }
            }
            Term::Switch { cases, .. } => {
                for (_, tgt, args) in cases {
                    if *tgt == header {
                        back_edges.push((bi, args.as_slice()));
                    } else if !node.body.contains(tgt) {
                        exit_set.insert(*tgt);
                    }
                }
            }
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. }
            | Term::Unreachable => {}
        }
    }

    let mut inv_indices = Vec::new();
    let mut state_indices = Vec::new();
    for pi in 0..n_params {
        let is_inv = !back_edges.is_empty()
            && back_edges.iter().all(|&(latch_bi, args)| {
                args.get(pi).copied().is_some_and(|db| {
                    block_envs
                        .get(&latch_bi)
                        .is_some_and(|env| lookup_copy(env, db) == CopyVal::HeaderParam(pi))
                })
            });
        if is_inv {
            inv_indices.push(pi);
        } else {
            state_indices.push(pi);
        }
    }

    let body_vec: Vec<usize> = node.body.iter().copied().collect();
    let counted = detect_counted_loop(ir, header, &body_vec, false)
        .or_else(|| detect_counted_loop(ir, header, &body_vec, true));

    LoopParamPartition {
        header,
        latches: node.latches.clone(),
        body: node.body.clone(),
        exits: exit_set.into_iter().collect(),
        depth: node.depth,
        inv_indices,
        state_indices,
        counted,
    }
}

/// Detect all natural loops in `ir`, partition their header parameters, and sort by header ID.
pub fn analyze_natural_loops(ir: &IrFn) -> Vec<LoopParamPartition> {
    let (_dom, forest) = detect_natural_loop_forest(ir);
    let mut parts: Vec<LoopParamPartition> = forest
        .iter()
        .map(|node| partition_loop_node(ir, node))
        .collect();
    parts.sort_by_key(|p| p.header);
    parts
}

fn short_target_name(target: &TargetRef) -> String {
    match target {
        TargetRef::Sym { name, .. } => name.clone(),
        TargetRef::Atom { id_expr, sec_off } => {
            let short = id_expr
                .rsplit('.')
                .next()
                .unwrap_or(id_expr)
                .strip_suffix("AtomId")
                .unwrap_or(id_expr);
            if *sec_off == 0 {
                short.to_string()
            } else {
                format!("{}+{:#x}", short, sec_off)
            }
        }
    }
}

fn sym_display_name(mach: &FnMachCfg, sym_id: usize) -> String {
    mach.sym_sigs
        .get(sym_id)
        .map(|cs| short_target_name(&cs.target))
        .unwrap_or_else(|| format!("sym{}", sym_id))
}

fn fmt_u64_hex(v: u64) -> String {
    if v < 10 {
        format!("{}", v)
    } else {
        format!("{:#x}", v)
    }
}

fn fmt_u32_hex(v: u32) -> String {
    if v < 10 {
        format!("{}", v)
    } else {
        format!("{:#x}", v)
    }
}

/// Format a small negative two's-complement 64-bit offset (`-4096..-1`, i.e., `>= 0xfffffffffffff000`)
/// as its positive magnitude (`2` for `< 16`, `0x10..=0x1000` for `>= 16`).
fn fmt_small_neg_u64(v: u64) -> Option<String> {
    if v >= 0xffff_ffff_ffff_f000u64 {
        let mag = v.wrapping_neg();
        if mag < 16 {
            Some(format!("{}", mag))
        } else {
            Some(format!("{:#x}", mag))
        }
    } else {
        None
    }
}

/// Format a small negative two's-complement 32-bit offset (`-4096..-1`, i.e., `>= 0xfffff000`)
/// as its positive magnitude (`2` for `< 16`, `0x10..=0x1000` for `>= 16`).
fn fmt_small_neg_u32(v: u32) -> Option<String> {
    if v >= 0xffff_f000u32 {
        let mag = v.wrapping_neg();
        if mag < 16 {
            Some(format!("{}", mag))
        } else {
            Some(format!("{:#x}", mag))
        }
    } else {
        None
    }
}

fn fmt_i64_signed_hex(off: i64) -> String {
    if off == 0 {
        String::new()
    } else if off > 0 {
        format!(" + {}", fmt_u64_hex(off as u64))
    } else {
        format!(" - {}", fmt_u64_hex(off.unsigned_abs()))
    }
}

fn fmt_mem_width_bits(w: MemWidth) -> &'static str {
    match w {
        MemWidth::B8 => "8",
        MemWidth::H16 => "16",
        MemWidth::W32 => "32",
        MemWidth::X64 => "64",
    }
}

fn fmt_cond_code(cc: CondCode) -> &'static str {
    match cc {
        CondCode::EQ => "EQ",
        CondCode::NE => "NE",
        CondCode::CS => "CS",
        CondCode::CC => "CC",
        CondCode::MI => "MI",
        CondCode::PL => "PL",
        CondCode::VS => "VS",
        CondCode::VC => "VC",
        CondCode::HI => "HI",
        CondCode::LS => "LS",
        CondCode::GE => "GE",
        CondCode::LT => "LT",
        CondCode::GT => "GT",
        CondCode::LE => "LE",
        CondCode::AL => "AL",
        CondCode::NV => "NV",
    }
}

fn fmt_atomic_op(op: AtomicOp) -> &'static str {
    match op {
        AtomicOp::ADD => "add",
        AtomicOp::CLR => "clr",
        AtomicOp::EOR => "eor",
        AtomicOp::SET => "set",
        AtomicOp::SMAX => "smax",
        AtomicOp::SMIN => "smin",
        AtomicOp::UMAX => "umax",
        AtomicOp::UMIN => "umin",
        AtomicOp::SWP => "swp",
    }
}

fn entry_param_dwarf_name(
    hints: &FnHints,
    entry_bid: usize,
    param_idx: usize,
    dwarf_hints: Option<&DwarfHints>,
    dwarf_sig: Option<&DwarfFnSig>,
) -> Option<String> {
    if let Some(dh) = dwarf_hints {
        if let Some(name) = dh.param_names.get(param_idx) {
            if !name.is_empty() {
                return Some(name.clone());
            }
        }
    }
    if let Some(sig) = dwarf_sig {
        if let Some(bin) = hints.block_ins.get(entry_bid) {
            if let Some(&(Loc::Gpr(g), _)) = bin.ssa_locs.get(param_idx) {
                if let Some((_, name)) = sig.arg_names.iter().find(|&&(r, _)| r == g) {
                    if !name.is_empty() {
                        return Some(name.clone());
                    }
                }
            }
        }
    }
    None
}

fn alloca_local_names(
    hints: &FnHints,
    dwarf_sig: Option<&DwarfFnSig>,
) -> BTreeMap<usize, String> {
    let mut out = BTreeMap::new();
    let Some(sig) = dwarf_sig else {
        return out;
    };
    let frame_size = hints.layout.frame_size as i64;
    for r in &hints.layout.regions {
        if let FrameRegion::Alloca { id, off, sz } = *r {
            let mut matched: Vec<&str> = Vec::new();
            for local in &sig.stack_locals {
                let rel = match local.base {
                    StackBase::Sp => local.offset,
                    StackBase::Fbreg | StackBase::Fp => frame_size + local.offset,
                };
                if rel >= off as i64 && rel < (off + sz) as i64 && !local.name.is_empty() {
                    if !matched.contains(&local.name.as_str()) {
                        matched.push(local.name.as_str());
                    }
                }
            }
            if !matched.is_empty() {
                out.insert(id, matched.join("/"));
            }
        }
    }
    out
}

#[derive(Debug, Clone)]
enum FlagOrigin {
    Sub { lhs: String, rhs: String },
    Add { lhs: String, rhs: String },
    And { lhs: String, rhs: String },
}

fn fuse_flag_cond(origin: &FlagOrigin, cc: CondCode) -> Option<String> {
    match origin {
        FlagOrigin::Sub { lhs, rhs } => {
            let op = match cc {
                CondCode::EQ => "==",
                CondCode::NE => "!=",
                CondCode::CS => ">=u",
                CondCode::CC => "<u",
                CondCode::HI => ">u",
                CondCode::LS => "<=u",
                CondCode::GE => ">=s",
                CondCode::LT => "<s",
                CondCode::GT => ">s",
                CondCode::LE => "<=s",
                CondCode::MI => return Some(format!("({} - {}) <s 0", lhs, rhs)),
                CondCode::PL => return Some(format!("({} - {}) >=s 0", lhs, rhs)),
                _ => return None,
            };
            Some(format!("{} {} {}", lhs, op, rhs))
        }
        FlagOrigin::Add { lhs, rhs } => match cc {
            CondCode::EQ => Some(format!("({} + {}) == 0", lhs, rhs)),
            CondCode::NE => Some(format!("({} + {}) != 0", lhs, rhs)),
            CondCode::MI => Some(format!("({} + {}) <s 0", lhs, rhs)),
            CondCode::PL => Some(format!("({} + {}) >=s 0", lhs, rhs)),
            _ => None,
        },
        FlagOrigin::And { lhs, rhs } => match cc {
            CondCode::EQ => Some(format!("({} & {}) == 0", lhs, rhs)),
            CondCode::NE => Some(format!("({} & {}) != 0", lhs, rhs)),
            CondCode::MI => Some(format!("({} & {}) <s 0", lhs, rhs)),
            CondCode::PL => Some(format!("({} & {}) >=s 0", lhs, rhs)),
            _ => None,
        },
    }
}

fn can_fuse_pure_flags(op: &PureOp, cc: CondCode) -> bool {
    let dummy = match op {
        PureOp::SubFlags32 | PureOp::SubFlags64 => FlagOrigin::Sub {
            lhs: String::new(),
            rhs: String::new(),
        },
        PureOp::AddFlags32 | PureOp::AddFlags64 => FlagOrigin::Add {
            lhs: String::new(),
            rhs: String::new(),
        },
        PureOp::AndFlags32 | PureOp::AndFlags64 => FlagOrigin::And {
            lhs: String::new(),
            rhs: String::new(),
        },
        _ => return false,
    };
    fuse_flag_cond(&dummy, cc).is_some()
}

fn is_flag_producer_pure(op: &PureOp) -> bool {
    matches!(
        op,
        PureOp::SubFlags32
            | PureOp::SubFlags64
            | PureOp::AddFlags32
            | PureOp::AddFlags64
            | PureOp::AndFlags32
            | PureOp::AndFlags64
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConstVal {
    U32(u32),
    U64(u64),
    U128(u128),
}

impl ConstVal {
    pub(crate) fn as_u32(self) -> Option<u32> {
        match self {
            ConstVal::U32(v) => Some(v),
            ConstVal::U64(v) => Some(v as u32),
            ConstVal::U128(_) => None,
        }
    }

    pub(crate) fn as_u64(self) -> Option<u64> {
        match self {
            ConstVal::U64(v) => Some(v),
            ConstVal::U32(v) => Some(v as u64),
            ConstVal::U128(_) => None,
        }
    }

    fn is_zero(self) -> bool {
        match self {
            ConstVal::U32(v) => v == 0,
            ConstVal::U64(v) => v == 0,
            ConstVal::U128(v) => v == 0,
        }
    }

    fn is_inline_scalar(self) -> bool {
        matches!(self, ConstVal::U32(_) | ConstVal::U64(_))
    }

    fn fmt_literal(self) -> String {
        match self {
            ConstVal::U32(v) => fmt_u32_hex(v),
            ConstVal::U64(v) => fmt_u64_hex(v),
            ConstVal::U128(v) => format!("{:#x}", v),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CastOrigin {
    Zext32to64(usize),
    Sext32to64(usize),
    Zext8to32,
    Zext16to32,
    Zext8to64,
    Zext16to64,
    Fmov64FromD(usize),
    FmovDFrom64(usize),
    Fmov32FromS(usize),
    FmovSFrom32(usize),
}

/// Evaluate a `PureOp` to a ground constant when its operands are known constants
/// (or algebraic absorbing/self-canceling forms such as `x & 0` or `x ^ x`).
fn fold_pure_const(
    p: &PureOp,
    args: &[usize],
    consts: &[Option<ConstVal>],
) -> Option<ConstVal> {
    let c = |i: usize| -> Option<ConstVal> { args.get(i).and_then(|&id| consts.get(id).copied().flatten()) };
    let c64 = |i: usize| -> Option<u64> { c(i).and_then(ConstVal::as_u64) };
    let c32 = |i: usize| -> Option<u32> { c(i).and_then(ConstVal::as_u32) };

    match *p {
        PureOp::Const32(v) => Some(ConstVal::U32(v)),
        PureOp::Const64(v) => Some(ConstVal::U64(v)),
        PureOp::Const128(v) => Some(ConstVal::U128(v)),
        // 64-bit binary ops
        PureOp::Add64 => Some(ConstVal::U64(c64(0)?.wrapping_add(c64(1)?))),
        PureOp::Sub64 => {
            if args.len() == 2 && args[0] == args[1] {
                return Some(ConstVal::U64(0));
            }
            Some(ConstVal::U64(c64(0)?.wrapping_sub(c64(1)?)))
        }
        PureOp::Mul64 => {
            if c64(0) == Some(0) || c64(1) == Some(0) {
                return Some(ConstVal::U64(0));
            }
            Some(ConstVal::U64(c64(0)?.wrapping_mul(c64(1)?)))
        }
        PureOp::And64 => {
            if c64(0) == Some(0) || c64(1) == Some(0) {
                return Some(ConstVal::U64(0));
            }
            Some(ConstVal::U64(c64(0)? & c64(1)?))
        }
        PureOp::Or64 => Some(ConstVal::U64(c64(0)? | c64(1)?)),
        PureOp::Xor64 => {
            if args.len() == 2 && args[0] == args[1] {
                return Some(ConstVal::U64(0));
            }
            Some(ConstVal::U64(c64(0)? ^ c64(1)?))
        }
        PureOp::Bic64 => Some(ConstVal::U64(c64(0)? & !c64(1)?)),
        PureOp::Orn64 => Some(ConstVal::U64(c64(0)? | !c64(1)?)),
        PureOp::Eon64 => Some(ConstVal::U64(c64(0)? ^ !c64(1)?)),
        PureOp::Not64 => Some(ConstVal::U64(!c64(0)?)),
        PureOp::Shl64 => Some(ConstVal::U64(c64(0)?.wrapping_shl((c64(1)? & 63) as u32))),
        PureOp::Lsr64 => Some(ConstVal::U64(c64(0)?.wrapping_shr((c64(1)? & 63) as u32))),
        PureOp::Asr64 => Some(ConstVal::U64(
            ((c64(0)? as i64).wrapping_shr((c64(1)? & 63) as u32)) as u64,
        )),
        PureOp::Ror64 => Some(ConstVal::U64(c64(0)?.rotate_right((c64(1)? & 63) as u32))),
        PureOp::Shl64Imm(n) => Some(ConstVal::U64(c64(0)?.wrapping_shl((n & 63) as u32))),
        PureOp::Lsr64Imm(n) => Some(ConstVal::U64(c64(0)?.wrapping_shr((n & 63) as u32))),
        PureOp::Asr64Imm(n) => Some(ConstVal::U64(
            ((c64(0)? as i64).wrapping_shr((n & 63) as u32)) as u64,
        )),
        // 32-bit binary ops
        PureOp::Add32 => Some(ConstVal::U32(c32(0)?.wrapping_add(c32(1)?))),
        PureOp::Sub32 => {
            if args.len() == 2 && args[0] == args[1] {
                return Some(ConstVal::U32(0));
            }
            Some(ConstVal::U32(c32(0)?.wrapping_sub(c32(1)?)))
        }
        PureOp::Mul32 => {
            if c32(0) == Some(0) || c32(1) == Some(0) {
                return Some(ConstVal::U32(0));
            }
            Some(ConstVal::U32(c32(0)?.wrapping_mul(c32(1)?)))
        }
        PureOp::And32 => {
            if c32(0) == Some(0) || c32(1) == Some(0) {
                return Some(ConstVal::U32(0));
            }
            Some(ConstVal::U32(c32(0)? & c32(1)?))
        }
        PureOp::Or32 => Some(ConstVal::U32(c32(0)? | c32(1)?)),
        PureOp::Xor32 => {
            if args.len() == 2 && args[0] == args[1] {
                return Some(ConstVal::U32(0));
            }
            Some(ConstVal::U32(c32(0)? ^ c32(1)?))
        }
        PureOp::Bic32 => Some(ConstVal::U32(c32(0)? & !c32(1)?)),
        PureOp::Orn32 => Some(ConstVal::U32(c32(0)? | !c32(1)?)),
        PureOp::Eon32 => Some(ConstVal::U32(c32(0)? ^ !c32(1)?)),
        PureOp::Not32 => Some(ConstVal::U32(!c32(0)?)),
        PureOp::Shl32 => Some(ConstVal::U32(c32(0)?.wrapping_shl(c32(1)? & 31))),
        PureOp::Lsr32 => Some(ConstVal::U32(c32(0)?.wrapping_shr(c32(1)? & 31))),
        PureOp::Asr32 => Some(ConstVal::U32(
            ((c32(0)? as i32).wrapping_shr(c32(1)? & 31)) as u32,
        )),
        PureOp::Ror32 => Some(ConstVal::U32(c32(0)?.rotate_right(c32(1)? & 31))),
        PureOp::Shl32Imm(n) => Some(ConstVal::U32(c32(0)?.wrapping_shl((n & 31) as u32))),
        PureOp::Lsr32Imm(n) => Some(ConstVal::U32(c32(0)?.wrapping_shr((n & 31) as u32))),
        PureOp::Asr32Imm(n) => Some(ConstVal::U32(
            ((c32(0)? as i32).wrapping_shr((n & 31) as u32)) as u32,
        )),
        // Casts / extensions / truncations
        PureOp::Zext32to64 => Some(ConstVal::U64(c32(0)? as u64)),
        PureOp::Sext32to64 => Some(ConstVal::U64((c32(0)? as i32 as i64) as u64)),
        PureOp::Trunc64to32 => Some(ConstVal::U32(c64(0)? as u32)),
        PureOp::Zext8to32 => Some(ConstVal::U32(c32(0)? & 0xff)),
        PureOp::Zext16to32 => Some(ConstVal::U32(c32(0)? & 0xffff)),
        PureOp::Sext8to32 => Some(ConstVal::U32((c32(0)? as u8 as i8 as i32) as u32)),
        PureOp::Sext16to32 => Some(ConstVal::U32((c32(0)? as u16 as i16 as i32) as u32)),
        PureOp::Zext8to64 => Some(ConstVal::U64(c64(0)? & 0xff)),
        PureOp::Zext16to64 => Some(ConstVal::U64(c64(0)? & 0xffff)),
        PureOp::Sext8to64 => Some(ConstVal::U64((c64(0)? as u8 as i8 as i64) as u64)),
        PureOp::Sext16to64 => Some(ConstVal::U64((c64(0)? as u16 as i16 as i64) as u64)),
        _ => None,
    }
}

/// Detect identity operations and redundant cast chains that collapse directly to an existing SSA value.
fn simplify_pure_copy(
    p: &PureOp,
    args: &[usize],
    consts: &[Option<ConstVal>],
    casts: &[Option<CastOrigin>],
) -> Option<usize> {
    let c = |i: usize| -> Option<ConstVal> { args.get(i).and_then(|&id| consts.get(id).copied().flatten()) };
    let cast = |i: usize| -> Option<CastOrigin> { args.get(i).and_then(|&id| casts.get(id).copied().flatten()) };

    match *p {
        PureOp::Or64 | PureOp::Or32 => {
            if args.len() != 2 {
                return None;
            }
            if args[0] == args[1] || c(1).is_some_and(ConstVal::is_zero) {
                Some(args[0])
            } else if c(0).is_some_and(ConstVal::is_zero) {
                Some(args[1])
            } else {
                None
            }
        }
        PureOp::Xor64 | PureOp::Xor32 | PureOp::Add64 | PureOp::Add32 => {
            if args.len() != 2 {
                return None;
            }
            if c(1).is_some_and(ConstVal::is_zero) {
                Some(args[0])
            } else if c(0).is_some_and(ConstVal::is_zero) {
                Some(args[1])
            } else {
                None
            }
        }
        PureOp::Sub64 | PureOp::Sub32 => {
            if args.len() == 2 && c(1).is_some_and(ConstVal::is_zero) {
                Some(args[0])
            } else {
                None
            }
        }
        PureOp::And64 => {
            if args.len() != 2 {
                return None;
            }
            if args[0] == args[1] || c(1).and_then(ConstVal::as_u64) == Some(u64::MAX) {
                return Some(args[0]);
            }
            if c(0).and_then(ConstVal::as_u64) == Some(u64::MAX) {
                return Some(args[1]);
            }
            match (cast(0), c(1).and_then(ConstVal::as_u64)) {
                (Some(CastOrigin::Zext8to64), Some(0xff))
                | (Some(CastOrigin::Zext8to64 | CastOrigin::Zext16to64), Some(0xffff))
                | (
                    Some(
                        CastOrigin::Zext8to64 | CastOrigin::Zext16to64 | CastOrigin::Zext32to64(_),
                    ),
                    Some(0xffff_ffff),
                ) => Some(args[0]),
                _ => None,
            }
        }
        PureOp::And32 => {
            if args.len() != 2 {
                return None;
            }
            if args[0] == args[1] || c(1).and_then(ConstVal::as_u32) == Some(u32::MAX) {
                return Some(args[0]);
            }
            if c(0).and_then(ConstVal::as_u32) == Some(u32::MAX) {
                return Some(args[1]);
            }
            match (cast(0), c(1).and_then(ConstVal::as_u32)) {
                (Some(CastOrigin::Zext8to32), Some(0xff))
                | (Some(CastOrigin::Zext8to32 | CastOrigin::Zext16to32), Some(0xffff)) => {
                    Some(args[0])
                }
                _ => None,
            }
        }
        PureOp::Shl64Imm(0)
        | PureOp::Lsr64Imm(0)
        | PureOp::Asr64Imm(0)
        | PureOp::Shl32Imm(0)
        | PureOp::Lsr32Imm(0)
        | PureOp::Asr32Imm(0) => args.first().copied(),
        PureOp::Shl64
        | PureOp::Lsr64
        | PureOp::Asr64
        | PureOp::Ror64
        | PureOp::Shl32
        | PureOp::Lsr32
        | PureOp::Asr32
        | PureOp::Ror32 => {
            if args.len() == 2 && c(1).is_some_and(ConstVal::is_zero) {
                Some(args[0])
            } else {
                None
            }
        }
        PureOp::Trunc64to32 => match cast(0) {
            Some(CastOrigin::Zext32to64(orig) | CastOrigin::Sext32to64(orig)) => Some(orig),
            _ => None,
        },
        PureOp::Zext8to32 => match cast(0) {
            Some(CastOrigin::Zext8to32) => args.first().copied(),
            _ => None,
        },
        PureOp::Zext16to32 => match cast(0) {
            Some(CastOrigin::Zext8to32 | CastOrigin::Zext16to32) => args.first().copied(),
            _ => None,
        },
        PureOp::Zext8to64 => match cast(0) {
            Some(CastOrigin::Zext8to64) => args.first().copied(),
            _ => None,
        },
        PureOp::Zext16to64 => match cast(0) {
            Some(CastOrigin::Zext8to64 | CastOrigin::Zext16to64) => args.first().copied(),
            _ => None,
        },
        PureOp::Fmov64FromD => match cast(0) {
            Some(CastOrigin::FmovDFrom64(orig)) => Some(orig),
            _ => None,
        },
        PureOp::FmovDFrom64 => match cast(0) {
            Some(CastOrigin::Fmov64FromD(orig)) => Some(orig),
            _ => None,
        },
        PureOp::Fmov32FromS => match cast(0) {
            Some(CastOrigin::FmovSFrom32(orig)) => Some(orig),
            _ => None,
        },
        PureOp::FmovSFrom32 => match cast(0) {
            Some(CastOrigin::Fmov32FromS(orig)) => Some(orig),
            _ => None,
        },
        _ => None,
    }
}

#[derive(Debug, Clone)]
struct SsaValInfo {
    expr: String,
    const_val: Option<ConstVal>,
    flag_origin: Option<FlagOrigin>,
    /// True if `expr` is an inline `base + off` / `base - off` address expression.
    is_addr_expr: bool,
}

fn collect_op_uses(op: &Op, env_len: usize, mut f: impl FnMut(usize, bool, Option<CondCode>)) {
    let mut use_db = |db: usize, is_addr: bool, flag_cc: Option<CondCode>| {
        if db < env_len {
            f(env_len - 1 - db, is_addr, flag_cc);
        }
    };
    match op {
        Op::Pure(p, args) => {
            let csel_cc = match *p {
                PureOp::Csel32(cc)
                | PureOp::Csel64(cc)
                | PureOp::Csinc32(cc)
                | PureOp::Csinc64(cc)
                | PureOp::Csinv32(cc)
                | PureOp::Csinv64(cc)
                | PureOp::Csneg32(cc)
                | PureOp::Csneg64(cc) => Some(cc),
                _ => None,
            };
            for (idx, &db) in args.iter().enumerate() {
                let cc = if idx == 2 { csel_cc } else { None };
                use_db(db, false, cc);
            }
        }
        Op::Undef64 => {}
        Op::Load { addr, .. }
        | Op::LoadD { addr }
        | Op::LoadQ { addr }
        | Op::LoadPair64 { addr }
        | Op::LoadPairQ { addr }
        | Op::LoadVecN { addr, .. }
        | Op::LoadAtomic { addr, .. } => {
            use_db(*addr, true, None);
        }
        Op::Store { addr, val, .. }
        | Op::StoreD { addr, val }
        | Op::StoreQ { addr, val }
        | Op::StoreAtomic { addr, val, .. }
        | Op::AtomicRmw { addr, val, .. }
        | Op::Stxr { addr, val, .. } => {
            use_db(*addr, true, None);
            use_db(*val, false, None);
        }
        Op::StorePair64 { addr, val1, val2 } | Op::StorePairQ { addr, val1, val2 } => {
            use_db(*addr, true, None);
            use_db(*val1, false, None);
            use_db(*val2, false, None);
        }
        Op::StoreVecN { addr, vals, .. } => {
            use_db(*addr, true, None);
            for &v in vals {
                use_db(v, false, None);
            }
        }
        Op::Cas {
            addr, cmp, new_val, ..
        } => {
            use_db(*addr, true, None);
            use_db(*cmp, false, None);
            use_db(*new_val, false, None);
        }
        Op::Call { args, .. } => {
            for &a in args {
                use_db(a, false, None);
            }
        }
        Op::CallIndirect { target, args, .. } => {
            use_db(*target, false, None);
            for &a in args {
                use_db(a, false, None);
            }
        }
    }
}

fn collect_term_uses(term: &Term, env_len: usize, mut f: impl FnMut(usize, bool, Option<CondCode>)) {
    let mut use_db = |db: usize, flag_cc: Option<CondCode>| {
        if db < env_len {
            f(env_len - 1 - db, false, flag_cc);
        }
    };
    match term {
        Term::Jump { args, .. } => {
            for &a in args {
                use_db(a, None);
            }
        }
        Term::CondBr {
            cond,
            t_args,
            f_args,
            ..
        } => {
            match *cond {
                Cond::Flags(cc, db) => use_db(db, Some(cc)),
                Cond::EqZero32(db)
                | Cond::NeZero32(db)
                | Cond::EqZero64(db)
                | Cond::NeZero64(db)
                | Cond::BitZero64(db, _)
                | Cond::BitOne64(db, _) => use_db(db, None),
            }
            for &a in t_args {
                use_db(a, None);
            }
            for &a in f_args {
                use_db(a, None);
            }
        }
        Term::Ret(vals) => {
            for &v in vals {
                use_db(v, None);
            }
        }
        Term::TailCall { args, .. } | Term::CallNoRet { args, .. } => {
            for &a in args {
                use_db(a, None);
            }
        }
        Term::TailCallIndirect { target, args, .. } => {
            use_db(*target, None);
            for &a in args {
                use_db(a, None);
            }
        }
        Term::Switch { scrut, cases } => {
            use_db(*scrut, None);
            for (_, _, args) in cases {
                for &a in args {
                    use_db(a, None);
                }
            }
        }
        Term::Unreachable => {}
    }
}

fn fold_alloca_sub_str(lhs: &str, sub_c: u64) -> Option<String> {
    // Fold `&allocaN + 0x20 - 8` -> `&allocaN + 0x18` (or `&allocaN` when net offset is 0).
    if !lhs.starts_with('&') {
        return None;
    }
    let (base, off_str) = lhs.rsplit_once(" + ")?;
    let off = if let Some(hex) = off_str.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).ok()?
    } else {
        off_str.parse::<u64>().ok()?
    };
    if sub_c <= off {
        let net = off - sub_c;
        if net == 0 {
            Some(base.to_string())
        } else {
            Some(format!("{} + {}", base, fmt_u64_hex(net)))
        }
    } else {
        None
    }
}

/// Detect unconditional Granlund-Montgomery constant division `(x * M) / 2^S = x / D` for all `x < 2^w`.
fn detect_magic_div(w: u32, m: u64, shift: u32) -> Option<u64> {
    if m == 0 || shift > 127 || w > 64 {
        return None;
    }
    let pow_s: u128 = 1u128 << shift;
    let m128 = m as u128;
    let d128 = (pow_s + m128 - 1) / m128;
    if d128 <= 1 || d128 >= (1u128 << w) {
        return None;
    }
    let md = m128.checked_mul(d128)?;
    if md < pow_s {
        return None;
    }
    let max_x: u128 = (1u128 << w) - 1;
    let err = max_x.checked_mul(md - pow_s)?;
    if err < pow_s {
        Some(d128 as u64)
    } else {
        None
    }
}

fn format_pure_op_rhs(
    op: &PureOp,
    args: &[usize],
    env: &[SsaValInfo],
    mach: &FnMachCfg,
    alloca_names: &BTreeMap<usize, String>,
) -> String {
    let g_info = |i: usize| -> Option<&SsaValInfo> {
        args.get(i)
            .copied()
            .and_then(|db| env.len().checked_sub(1 + db).and_then(|idx| env.get(idx)))
    };
    let g = |i: usize| -> String {
        g_info(i)
            .map(|v| v.expr.clone())
            .unwrap_or_else(|| "?".to_string())
    };
    let g_flag = |i: usize, cc: CondCode| -> String {
        if let Some(info) = g_info(i) {
            if let Some(ref origin) = info.flag_origin {
                if let Some(fused) = fuse_flag_cond(origin, cc) {
                    return fused;
                }
            }
            return format!("cond({}, {})", fmt_cond_code(cc), info.expr);
        }
        format!("cond({}, ?)", fmt_cond_code(cc))
    };

    match *op {
        PureOp::Const32(c) => fmt_u32_hex(c),
        PureOp::Const64(c) => fmt_u64_hex(c),
        PureOp::Const128(c) => format!("{:#x}", c),
        PureOp::EntrySp64(_, off) => format!("entry_sp {off:+}"),
        PureOp::AllocaAddr(id, off) => {
            let base = alloca_names
                .get(&id)
                .map(|n| format!("&{}/*alloca{}*/", n, id))
                .unwrap_or_else(|| format!("&alloca{}", id));
            format!("{}{}", base, fmt_i64_signed_hex(off))
        }
        PureOp::SymAddr(sym_id, off) => {
            format!("&{}{}", sym_display_name(mach, sym_id), fmt_i64_signed_hex(off))
        }
        PureOp::Add32 => {
            if let Some(neg) = g_info(1)
                .and_then(|v| v.const_val)
                .and_then(ConstVal::as_u32)
                .and_then(fmt_small_neg_u32)
            {
                format!("sub32({}, {})", g(0), neg)
            } else if let Some(neg) = g_info(0)
                .and_then(|v| v.const_val)
                .and_then(ConstVal::as_u32)
                .and_then(fmt_small_neg_u32)
            {
                format!("sub32({}, {})", g(1), neg)
            } else {
                format!("add32({}, {})", g(0), g(1))
            }
        }
        PureOp::Add64 => {
            if let Some(raw) = g_info(1).and_then(|v| v.const_val).and_then(ConstVal::as_u64) {
                if let Some(neg) = fmt_small_neg_u64(raw) {
                    if let Some(folded) = fold_alloca_sub_str(&g(0), 0u64.wrapping_sub(raw)) {
                        return folded;
                    }
                    return format!("{} - {}", g(0), neg);
                }
            }
            if let Some(raw) = g_info(0).and_then(|v| v.const_val).and_then(ConstVal::as_u64) {
                if let Some(neg) = fmt_small_neg_u64(raw) {
                    if let Some(folded) = fold_alloca_sub_str(&g(1), 0u64.wrapping_sub(raw)) {
                        return folded;
                    }
                    return format!("{} - {}", g(1), neg);
                }
            }
            format!("{} + {}", g(0), g(1))
        }
        PureOp::Sub32 => {
            if let Some(neg) = g_info(1)
                .and_then(|v| v.const_val)
                .and_then(ConstVal::as_u32)
                .and_then(fmt_small_neg_u32)
            {
                format!("add32({}, {})", g(0), neg)
            } else {
                format!("sub32({}, {})", g(0), g(1))
            }
        }
        PureOp::Sub64 => {
            if let Some(c) = g_info(1).and_then(|v| v.const_val).and_then(ConstVal::as_u64) {
                if let Some(folded) = fold_alloca_sub_str(&g(0), c) {
                    return folded;
                }
            }
            if let Some(neg) = g_info(1)
                .and_then(|v| v.const_val)
                .and_then(ConstVal::as_u64)
                .and_then(fmt_small_neg_u64)
            {
                format!("{} + {}", g(0), neg)
            } else {
                format!("{} - {}", g(0), g(1))
            }
        }
        PureOp::Adc32 => format!("adc32({}, {}, {})", g(0), g(1), g(2)),
        PureOp::Adc64 => format!("adc64({}, {}, {})", g(0), g(1), g(2)),
        PureOp::Sbc32 => format!("sbc32({}, {}, {})", g(0), g(1), g(2)),
        PureOp::Sbc64 => format!("sbc64({}, {}, {})", g(0), g(1), g(2)),
        PureOp::Mul32 => format!("mul32({}, {})", g(0), g(1)),
        PureOp::Mul64 => format!("{} * {}", g(0), g(1)),
        PureOp::Madd32 => format!("madd32({}, {}, {})", g(0), g(1), g(2)),
        PureOp::Madd64 => format!("{} + {} * {}", g(2), g(0), g(1)),
        PureOp::Msub32 => format!("msub32({}, {}, {})", g(0), g(1), g(2)),
        PureOp::Msub64 => format!("{} - {} * {}", g(2), g(0), g(1)),
        PureOp::Umaddl => format!("umaddl({}, {}, {})", g(0), g(1), g(2)),
        PureOp::Umsubl => format!("umsubl({}, {}, {})", g(0), g(1), g(2)),
        PureOp::Smaddl => format!("smaddl({}, {}, {})", g(0), g(1), g(2)),
        PureOp::Smsubl => format!("smsubl({}, {}, {})", g(0), g(1), g(2)),
        PureOp::Umulh => format!("umulh({}, {})", g(0), g(1)),
        PureOp::Smulh => format!("smulh({}, {})", g(0), g(1)),
        PureOp::Udiv32 => format!("udiv32({}, {})", g(0), g(1)),
        PureOp::Udiv64 => format!("udiv64({}, {})", g(0), g(1)),
        PureOp::Sdiv32 => format!("sdiv32({}, {})", g(0), g(1)),
        PureOp::Sdiv64 => format!("sdiv64({}, {})", g(0), g(1)),
        PureOp::AddFlags32 => format!("cmn32({}, {})", g(0), g(1)),
        PureOp::AddFlags64 => format!("cmn({}, {})", g(0), g(1)),
        PureOp::SubFlags32 => format!("cmp32({}, {})", g(0), g(1)),
        PureOp::SubFlags64 => format!("cmp({}, {})", g(0), g(1)),
        PureOp::AdcFlags32 => format!("adcs32({}, {}, {})", g(0), g(1), g(2)),
        PureOp::AdcFlags64 => format!("adcs64({}, {}, {})", g(0), g(1), g(2)),
        PureOp::SbcFlags32 => format!("sbcs32({}, {}, {})", g(0), g(1), g(2)),
        PureOp::SbcFlags64 => format!("sbcs64({}, {}, {})", g(0), g(1), g(2)),
        PureOp::And32 => format!("and32({}, {})", g(0), g(1)),
        PureOp::And64 => format!("{} & {}", g(0), g(1)),
        PureOp::Or32 => format!("or32({}, {})", g(0), g(1)),
        PureOp::Or64 => format!("{} | {}", g(0), g(1)),
        PureOp::Xor32 => format!("xor32({}, {})", g(0), g(1)),
        PureOp::Xor64 => format!("{} ^ {}", g(0), g(1)),
        PureOp::Bic32 => format!("bic32({}, {})", g(0), g(1)),
        PureOp::Bic64 => format!("{} & ~{}", g(0), g(1)),
        PureOp::Orn32 => format!("orn32({}, {})", g(0), g(1)),
        PureOp::Orn64 => format!("{} | ~{}", g(0), g(1)),
        PureOp::Eon32 => format!("eon32({}, {})", g(0), g(1)),
        PureOp::Eon64 => format!("{} ^ ~{}", g(0), g(1)),
        PureOp::Not32 => format!("~32({})", g(0)),
        PureOp::Not64 => format!("~{}", g(0)),
        PureOp::AndFlags32 => format!("tst32({}, {})", g(0), g(1)),
        PureOp::AndFlags64 => format!("tst({}, {})", g(0), g(1)),
        PureOp::Shl32 => format!("shl32({}, {})", g(0), g(1)),
        PureOp::Shl64 => format!("{} << {}", g(0), g(1)),
        PureOp::Lsr32 => format!("lsr32({}, {})", g(0), g(1)),
        PureOp::Lsr64 => format!("{} >>u {}", g(0), g(1)),
        PureOp::Asr32 => format!("asr32({}, {})", g(0), g(1)),
        PureOp::Asr64 => format!("{} >>s {}", g(0), g(1)),
        PureOp::Ror32 => format!("ror32({}, {})", g(0), g(1)),
        PureOp::Ror64 => format!("ror64({}, {})", g(0), g(1)),
        PureOp::Shl32Imm(n) => format!("shl32({}, {})", g(0), n),
        PureOp::Shl64Imm(n) => format!("{} << {}", g(0), n),
        PureOp::Lsr32Imm(n) => format!("lsr32({}, {})", g(0), n),
        PureOp::Lsr64Imm(n) => format!("{} >>u {}", g(0), n),
        PureOp::Asr32Imm(n) => format!("asr32({}, {})", g(0), n),
        PureOp::Asr64Imm(n) => format!("{} >>s {}", g(0), n),
        PureOp::Ubfm32(r, s) => format!("ubfm32({}, {}, {})", g(0), r, s),
        PureOp::Ubfm64(r, s) => format!("ubfm64({}, {}, {})", g(0), r, s),
        PureOp::Sbfm32(r, s) => format!("sbfm32({}, {}, {})", g(0), r, s),
        PureOp::Sbfm64(r, s) => format!("sbfm64({}, {}, {})", g(0), r, s),
        PureOp::Bfm32(r, s) => format!("bfm32({}, {}, {}, {})", g(0), g(1), r, s),
        PureOp::Bfm64(r, s) => format!("bfm64({}, {}, {}, {})", g(0), g(1), r, s),
        PureOp::Extr32(lsb) => format!("extr32({}, {}, {})", g(0), g(1), lsb),
        PureOp::Extr64(lsb) => format!("extr64({}, {}, {})", g(0), g(1), lsb),
        PureOp::Rbit32 => format!("rbit32({})", g(0)),
        PureOp::Rbit64 => format!("rbit64({})", g(0)),
        PureOp::Rev32 => format!("rev32({})", g(0)),
        PureOp::Rev64 => format!("rev64({})", g(0)),
        PureOp::Rev16_32 => format!("rev16_32({})", g(0)),
        PureOp::Rev16_64 => format!("rev16_64({})", g(0)),
        PureOp::Rev32_64 => format!("rev32_64({})", g(0)),
        PureOp::Clz32 => format!("clz32({})", g(0)),
        PureOp::Clz64 => format!("clz64({})", g(0)),
        PureOp::Cls32 => format!("cls32({})", g(0)),
        PureOp::Cls64 => format!("cls64({})", g(0)),
        PureOp::Zext32to64 => format!("zext64({})", g(0)),
        PureOp::Sext32to64 => format!("sext64({})", g(0)),
        PureOp::Trunc64to32 => format!("trunc32({})", g(0)),
        PureOp::Zext8to32 => format!("zext8_32({})", g(0)),
        PureOp::Zext16to32 => format!("zext16_32({})", g(0)),
        PureOp::Sext8to32 => format!("sext8_32({})", g(0)),
        PureOp::Sext16to32 => format!("sext16_32({})", g(0)),
        PureOp::Zext8to64 => format!("zext8_64({})", g(0)),
        PureOp::Zext16to64 => format!("zext16_64({})", g(0)),
        PureOp::Sext8to64 => format!("sext8_64({})", g(0)),
        PureOp::Sext16to64 => format!("sext16_64({})", g(0)),
        PureOp::Csel32(cc) | PureOp::Csel64(cc) => {
            format!("({} ? {} : {})", g_flag(2, cc), g(0), g(1))
        }
        PureOp::Csinc32(cc) | PureOp::Csinc64(cc) => {
            format!("({} ? {} : {} + 1)", g_flag(2, cc), g(0), g(1))
        }
        PureOp::Csinv32(cc) | PureOp::Csinv64(cc) => {
            format!("({} ? {} : ~{})", g_flag(2, cc), g(0), g(1))
        }
        PureOp::Csneg32(cc) | PureOp::Csneg64(cc) => {
            format!("({} ? {} : -{})", g_flag(2, cc), g(0), g(1))
        }
        PureOp::Ccmp32(cc, nzcv) => {
            format!("ccmp32({}, {}, {}, nzcv={:#x}, {})", g(0), g(1), fmt_cond_code(cc), nzcv, g(2))
        }
        PureOp::Ccmp64(cc, nzcv) => {
            format!("ccmp64({}, {}, {}, nzcv={:#x}, {})", g(0), g(1), fmt_cond_code(cc), nzcv, g(2))
        }
        PureOp::Ccmn32(cc, nzcv) => {
            format!("ccmn32({}, {}, {}, nzcv={:#x}, {})", g(0), g(1), fmt_cond_code(cc), nzcv, g(2))
        }
        PureOp::Ccmn64(cc, nzcv) => {
            format!("ccmn64({}, {}, {}, nzcv={:#x}, {})", g(0), g(1), fmt_cond_code(cc), nzcv, g(2))
        }
        PureOp::Dup8b => format!("dup.8b({})", g(0)),
        PureOp::Cmeq8b => format!("cmeq.8b({}, {})", g(0), g(1)),
        PureOp::CmltZero8b => format!("cmlt0.8b({})", g(0)),
        PureOp::Umaxv8b => format!("umaxv.8b({})", g(0)),
        PureOp::Fmov64FromD => format!("fmov_x_d({})", g(0)),
        PureOp::Fmov32FromS => format!("fmov_w_s({})", g(0)),
        PureOp::FmovDFrom64 => format!("fmov_d_x({})", g(0)),
        PureOp::FmovSFrom32 => format!("fmov_s_w({})", g(0)),
        PureOp::Fmov64FromHiD => format!("fmov_x_hi_d({})", g(0)),
        PureOp::FmovHiDFrom64 => format!("fmov_hi_d_x({}, {})", g(0), g(1)),
        PureOp::IntToFp { src_vec, src64, dst64, unsigned, fbits } => format!(
            "{}_to_f{}({}i{},fbits={fbits}; {})",
            if unsigned { "u" } else { "i" },
            if dst64 { 64 } else { 32 },
            if src_vec { "v." } else { "" },
            if src64 { 64 } else { 32 },
            g(0)
        ),
        PureOp::FmulElem { is64, index } => format!(
            "fmul.{}({}, {}[{index}])", if is64 { "d" } else { "s" }, g(0), g(1)
        ),
        PureOp::FpDataProc1 { ftype, opcode } => {
            format!("fp1(t={},op={}; {})", ftype, opcode, g(0))
        }
        PureOp::FpDataProc2 { ftype, opcode } => {
            format!("fp2(t={},op={}; {}, {})", ftype, opcode, g(0), g(1))
        }
        PureOp::SimdThreeSame { q, u, size, opc } => {
            format!("simd3(q={},u={},sz={},opc={:#x}; {}, {})", u8::from(q), u8::from(u), size, opc, g(0), g(1))
        }
        PureOp::SimdTwoRegMisc { q, u, size, opc } => {
            format!("simd2(q={},u={},sz={},opc={:#x}; {})", u8::from(q), u8::from(u), size, opc, g(0))
        }
        PureOp::SimdImmShift { q, op, immh, immb, opc } => {
            format!("simd_sh(q={},op={},immh={:#x},immb={:#x},opc={:#x}; {})", u8::from(q), u8::from(op), immh, immb, opc, g(0))
        }
        PureOp::SimdModImmRmw { q, op, immb, opc, rn } => {
            let arg_list: Vec<String> = (0..args.len()).map(&g).collect();
            format!("simd_imm(q={},op={},immb={:#x},opc={:#x},rn={}; {})", u8::from(q), u8::from(op), immb, opc, rn, arg_list.join(", "))
        }
        PureOp::SimdInsDup { q, op, imm5, imm4 } => {
            let arg_list: Vec<String> = (0..args.len()).map(&g).collect();
            format!("simd_insdup(q={},op={},imm5={:#x},imm4={:#x}; {})", u8::from(q), u8::from(op), imm5, imm4, arg_list.join(", "))
        }
        PureOp::SimdAcrossLanes { q, u, size, opc } => {
            format!("simd_across(q={},u={},sz={},opc={:#x}; {})", u8::from(q), u8::from(u), size, opc, g(0))
        }
        PureOp::SimdPermute { q, size, opc } => {
            format!("simd_perm(q={},sz={},opc={:#x}; {}, {})", u8::from(q), size, opc, g(0), g(1))
        }
        PureOp::SimdExt { q, imm4 } => {
            format!("simd_ext(q={},idx={}; {}, {})", u8::from(q), imm4, g(0), g(1))
        }
        PureOp::SimdTbl { q, len, is_tbx } => {
            let arg_list: Vec<String> = (0..args.len()).map(&g).collect();
            format!(
                "simd_{}(q={},len={}; {})",
                if is_tbx { "tbx" } else { "tbl" },
                u8::from(q),
                len,
                arg_list.join(", ")
            )
        }
        PureOp::SimdThreeDiff { q, u, size, opc } => {
            format!("simd3diff(q={},u={},sz={},opc={:#x}; {}, {})", u8::from(q), u8::from(u), size, opc, g(0), g(1))
        }
        PureOp::SimdDupScalar { imm5 } => format!("simd_dup_scalar(imm5={:#x}; {})", imm5, g(0)),
        PureOp::SimdAddpScalar => format!("simd_addp_scalar({})", g(0)),
        PureOp::SimdShlScalar { shift } => format!("simd_shl_scalar(sh={}; {})", shift, g(0)),
        PureOp::SimdPmull { q, is64 } => {
            format!("pmull(q={},w={}; {}, {})", u8::from(q), if is64 { 64 } else { 8 }, g(0), g(1))
        }
        PureOp::SimdReplicate { q, w } => {
            format!("simd_rep(q={},w={}; {})", u8::from(q), fmt_mem_width_bits(w), g(0))
        }
        PureOp::SimdSetLane { esize, idx } => {
            format!("simd_set_lane(e={},idx={}; {}, {})", esize, idx, g(0), g(1))
        }
        PureOp::SimdGetLane { esize, idx } => {
            format!("simd_get_lane(e={},idx={}; {})", esize, idx, g(0))
        }
        PureOp::SimdDeinterleave { q, size, selem, s_idx } => {
            let arg_list: Vec<String> = (0..args.len()).map(&g).collect();
            format!("simd_deinterleave(q={},sz={},n={},i={}; {})", u8::from(q), size, selem, s_idx, arg_list.join(", "))
        }
        PureOp::SimdInterleave { q, size, selem, k } => {
            let arg_list: Vec<String> = (0..args.len()).map(&g).collect();
            format!("simd_interleave(q={},sz={},n={},k={}; {})", u8::from(q), size, selem, k, arg_list.join(", "))
        }
        PureOp::SimdLd4rLane { q, size, s } => {
            format!("simd_ld4r_lane(q={},sz={},s={}; {})", u8::from(q), size, s, g(0))
        }
        PureOp::SimdPackSingle { w, idx } => {
            format!("simd_pack(w={},idx={}; {}, {})", fmt_mem_width_bits(w), idx, g(0), g(1))
        }
        PureOp::SimdSetLaneFromChunk { w, idx, s } => {
            format!("simd_set_chunk(w={},idx={},s={}; {}, {})", fmt_mem_width_bits(w), idx, s, g(0), g(1))
        }
    }
}

fn format_goto_edge(
    from_bid: usize,
    target_bid: usize,
    args: &[usize],
    env: &[SsaValInfo],
    all_param_names: &[Vec<String>],
    loop_by_header: &BTreeMap<usize, &LoopParamPartition>,
) -> String {
    if args.is_empty() {
        return format!("B{}", target_bid);
    }
    let tgt_names = all_param_names
        .get(target_bid)
        .map(|v| v.as_slice())
        .unwrap_or(&[]);

    // Check if this is a back-edge to a loop header with known invariant parameters.
    let loop_inv_set: Option<BTreeSet<usize>> = loop_by_header
        .get(&target_bid)
        .filter(|lp| lp.body.contains(&from_bid) && !lp.inv_indices.is_empty())
        .map(|lp| lp.inv_indices.iter().copied().collect());

    let mut pairs: Vec<(usize, String, String)> = Vec::with_capacity(args.len());
    for (i, &db) in args.iter().enumerate() {
        let p_name = tgt_names
            .get(i)
            .cloned()
            .unwrap_or_else(|| format!("p{}", i));
        let val_expr = env
            .len()
            .checked_sub(1 + db)
            .and_then(|idx| env.get(idx))
            .map(|v| v.expr.clone())
            .unwrap_or_else(|| format!("%db{}", db));
        pairs.push((i, p_name, val_expr));
    }

    if let Some(inv_set) = loop_inv_set {
        let mut shown = Vec::new();
        let mut elided_inv = 0usize;
        for (i, p_name, val_expr) in &pairs {
            if inv_set.contains(i) {
                elided_inv += 1;
            } else {
                shown.push(format!("{} := {}", p_name, val_expr));
            }
        }
        if elided_inv > 0 {
            shown.push(format!("... +{} inv", elided_inv));
        }
        return format!("B{}({})", target_bid, shown.join(", "));
    }

    // For non-back-edges with many verbatim same-register pass-throughs, collapse unchanged args.
    let same_count = pairs.iter().filter(|(_, p, v)| p == v).count();
    if same_count >= 4 {
        let mut shown = Vec::new();
        for (_, p_name, val_expr) in &pairs {
            if p_name != val_expr {
                shown.push(format!("{} := {}", p_name, val_expr));
            }
        }
        shown.push(format!("... +{} inv", same_count));
        return format!("B{}({})", target_bid, shown.join(", "));
    }

    let shown: Vec<String> = pairs
        .iter()
        .map(|(_, p, v)| format!("{} := {}", p, v))
        .collect();
    format!("B{}({})", target_bid, shown.join(", "))
}

/// Infer compile-time constant block parameters across the CFG (optimistic meet over incoming
/// edges, ignoring self-passthroughs along backedges).
pub(crate) fn infer_cfg_const_params(ir: &IrFn) -> Vec<Vec<Option<ConstVal>>> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Lat {
        Top,
        Val(ConstVal),
        Bot,
    }
    let n = ir.blocks.len();
    let mut state: Vec<Vec<Lat>> = ir
        .blocks
        .iter()
        .map(|b| {
            let init = if b.id == ir.entry { Lat::Bot } else { Lat::Top };
            vec![init; b.params.len()]
        })
        .collect();

    for _ in 0..8 {
        let mut next: Vec<Vec<Lat>> = ir
            .blocks
            .iter()
            .map(|b| {
                let init = if b.id == ir.entry { Lat::Bot } else { Lat::Top };
                vec![init; b.params.len()]
            })
            .collect();
        let mut has_edge: Vec<bool> = vec![false; n];

        for blk in &ir.blocks {
            let bid = blk.id;
            let mut op_def_start: Vec<usize> = Vec::with_capacity(blk.ops.len());
            let mut total_ssa = blk.params.len();
            for op in &blk.ops {
                op_def_start.push(total_ssa);
                total_ssa += op_def_count(op);
            }
            let mut canon_id: Vec<usize> = (0..total_ssa).collect();
            let mut consts: Vec<Option<ConstVal>> = vec![None; total_ssa];
            let mut cast_origins: Vec<Option<CastOrigin>> = vec![None; total_ssa];
            for (pi, &lat) in state[bid].iter().enumerate() {
                if let Lat::Val(cv) = lat {
                    consts[pi] = Some(cv);
                }
            }
            for (oi, op) in blk.ops.iter().enumerate() {
                let id = op_def_start[oi];
                if let Op::Pure(p, args) = op {
                    let resolved: Vec<usize> = args
                        .iter()
                        .map(|&db| {
                            id.checked_sub(1 + db)
                                .map(|raw| canon_id[raw])
                                .unwrap_or(usize::MAX)
                        })
                        .collect();
                    if resolved.iter().all(|&s| s < total_ssa) {
                        if let Some(cv) = fold_pure_const(p, &resolved, &consts) {
                            consts[id] = Some(cv);
                        } else if let Some(src) =
                            simplify_pure_copy(p, &resolved, &consts, &cast_origins)
                        {
                            let csrc = canon_id[src];
                            canon_id[id] = csrc;
                            consts[id] = consts[csrc];
                            cast_origins[id] = cast_origins[csrc];
                        }
                    }
                }
            }
            let mut apply_edge = |tgt: usize, arg_dbs: &[usize]| {
                if tgt >= n || tgt == ir.entry {
                    return;
                }
                has_edge[tgt] = true;
                for (pi, &db) in arg_dbs.iter().enumerate() {
                    if pi >= next[tgt].len() {
                        break;
                    }
                    let src_ssa = total_ssa
                        .checked_sub(1 + db)
                        .map(|raw| canon_id[raw])
                        .unwrap_or(usize::MAX);
                    // Ignore direct self-passthroughs on a loop backedge (`tgt == bid && src_ssa == pi`).
                    if tgt == bid && src_ssa == pi {
                        continue;
                    }
                    let incoming = if src_ssa < total_ssa {
                        if let Some(cv) = consts[src_ssa] {
                            Lat::Val(cv)
                        } else if src_ssa < blk.params.len() && state[bid][src_ssa] == Lat::Top {
                            Lat::Top
                        } else {
                            Lat::Bot
                        }
                    } else {
                        Lat::Bot
                    };
                    next[tgt][pi] = match (next[tgt][pi], incoming) {
                        (Lat::Top, x) | (x, Lat::Top) => x,
                        (Lat::Val(a), Lat::Val(b)) if a == b => Lat::Val(a),
                        _ => Lat::Bot,
                    };
                }
            };
            match &blk.term {
                Term::Jump { target, args } => apply_edge(*target, args),
                Term::CondBr {
                    t_bid,
                    t_args,
                    f_bid,
                    f_args,
                    ..
                } => {
                    apply_edge(*t_bid, t_args);
                    apply_edge(*f_bid, f_args);
                }
                Term::Switch { cases, .. } => {
                    for (_, tgt, args) in cases {
                        apply_edge(*tgt, args);
                    }
                }
                Term::Ret(_)
                | Term::TailCall { .. }
                | Term::TailCallIndirect { .. }
                | Term::CallNoRet { .. }
                | Term::Unreachable => {}
            }
        }
        for bid in 0..n {
            if bid != ir.entry && !has_edge[bid] {
                for slot in &mut next[bid] {
                    *slot = Lat::Bot;
                }
            }
        }
        if next == state {
            break;
        }
        state = next;
    }

    state
        .into_iter()
        .map(|row| {
            row.into_iter()
                .map(|lat| match lat {
                    Lat::Val(cv) => Some(cv),
                    _ => None,
                })
                .collect()
        })
        .collect()
}

fn format_block_pseudocode(
    out: &mut String,
    blk: &BasicBlock,
    start_off: usize,
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    dwarf_hints: Option<&DwarfHints>,
    dwarf_sig: Option<&DwarfFnSig>,
    all_param_names: &[Vec<String>],
    preds: &[Vec<usize>],
    innermost_loop: &BTreeMap<usize, usize>,
    loop_by_header: &BTreeMap<usize, &LoopParamPartition>,
    alloca_names: &BTreeMap<usize, String>,
    cfg_const_params: &[Vec<Option<ConstVal>>],
) {
    let bid = blk.id;
    let pnames = &all_param_names[bid];
    let param_display: Vec<String> = pnames
        .iter()
        .enumerate()
        .map(|(pi, reg_name)| {
            if bid == ir.entry {
                if let Some(dn) = entry_param_dwarf_name(hints, bid, pi, dwarf_hints, dwarf_sig) {
                    if dn != *reg_name {
                        return format!("{}={}", reg_name, dn);
                    }
                }
            }
            if let Some(cv) = cfg_const_params
                .get(bid)
                .and_then(|row| row.get(pi))
                .copied()
                .flatten()
            {
                return format!("{}={}", reg_name, cv.fmt_literal());
            }
            reg_name.clone()
        })
        .collect();

    let mut tags: Vec<String> = Vec::new();
    if bid == ir.entry {
        tags.push("entry".to_string());
    }
    if loop_by_header.contains_key(&bid) {
        tags.push(format!("loop header B{}", bid));
    } else if let Some(&h) = innermost_loop.get(&bid) {
        tags.push(format!("loop B{}", h));
    }
    if let Some(ps) = preds.get(bid) {
        if !ps.is_empty() {
            let ps_str: Vec<String> = ps.iter().map(|p| format!("B{}", p)).collect();
            tags.push(format!("preds: {}", ps_str.join(", ")));
        }
    }

    let tag_suffix = if tags.is_empty() {
        String::new()
    } else {
        format!(" [{}]", tags.join("; "))
    };
    let _ = writeln!(
        out,
        "B{} (+{:#x}) ({}){}:",
        bid,
        start_off,
        param_display.join(", "),
        tag_suffix
    );

    if matches!(blk.term, Term::Unreachable) && blk.ops.is_empty() {
        let _ = writeln!(out, "  unreachable");
        return;
    }

    // Pass 1: compute SSA def ranges, ground constant folding, and identity/cast copy propagation.
    let mut op_def_start: Vec<usize> = Vec::with_capacity(blk.ops.len());
    let mut total_ssa = blk.params.len();
    for op in &blk.ops {
        op_def_start.push(total_ssa);
        total_ssa += op_def_count(op);
    }

    let mut canon_id: Vec<usize> = (0..total_ssa).collect();
    let mut const_vals: Vec<Option<ConstVal>> = vec![None; total_ssa];
    if let Some(row) = cfg_const_params.get(bid) {
        for (pi, &cv) in row.iter().enumerate() {
            if pi < blk.params.len() {
                const_vals[pi] = cv;
            }
        }
    }
    let mut cast_origins: Vec<Option<CastOrigin>> = vec![None; total_ssa];

    for (oi, op) in blk.ops.iter().enumerate() {
        let id = op_def_start[oi];
        if let Op::Pure(p, args) = op {
            let env_len = id;
            let resolved: Vec<usize> = args
                .iter()
                .map(|&db| {
                    env_len
                        .checked_sub(1 + db)
                        .map(|raw| canon_id[raw])
                        .unwrap_or(usize::MAX)
                })
                .collect();
            let valid_args = resolved.iter().all(|&s| s < total_ssa);
            if valid_args {
                if let Some(cv) = fold_pure_const(p, &resolved, &const_vals) {
                    const_vals[id] = Some(cv);
                } else if let Some(src) = simplify_pure_copy(p, &resolved, &const_vals, &cast_origins)
                {
                    let csrc = canon_id[src];
                    canon_id[id] = csrc;
                    const_vals[id] = const_vals[csrc];
                    cast_origins[id] = cast_origins[csrc];
                } else {
                    cast_origins[id] = match *p {
                        PureOp::Zext32to64 if resolved.len() == 1 => {
                            Some(CastOrigin::Zext32to64(resolved[0]))
                        }
                        PureOp::Sext32to64 if resolved.len() == 1 => {
                            Some(CastOrigin::Sext32to64(resolved[0]))
                        }
                        PureOp::Zext8to32 => Some(CastOrigin::Zext8to32),
                        PureOp::Zext16to32 => Some(CastOrigin::Zext16to32),
                        PureOp::Zext8to64 => Some(CastOrigin::Zext8to64),
                        PureOp::Zext16to64 => Some(CastOrigin::Zext16to64),
                        PureOp::Fmov64FromD if resolved.len() == 1 => {
                            Some(CastOrigin::Fmov64FromD(resolved[0]))
                        }
                        PureOp::FmovDFrom64 if resolved.len() == 1 => {
                            Some(CastOrigin::FmovDFrom64(resolved[0]))
                        }
                        PureOp::Fmov32FromS if resolved.len() == 1 => {
                            Some(CastOrigin::Fmov32FromS(resolved[0]))
                        }
                        PureOp::FmovSFrom32 if resolved.len() == 1 => {
                            Some(CastOrigin::FmovSFrom32(resolved[0]))
                        }
                        _ => None,
                    };
                }
            }
        }
    }

    // Pass 2: backward liveness (DCE for dead pure/undef ops) and post-simplification use counts.
    let mut live = vec![false; total_ssa];
    let mut use_count = vec![0usize; total_ssa];
    let mut addr_use_count = vec![0usize; total_ssa];
    let mut flag_use_ccs: Vec<Vec<CondCode>> = vec![Vec::new(); total_ssa];
    let mut non_flag_use = vec![false; total_ssa];

    let record_use = |raw_id: usize,
                      is_addr: bool,
                      flag_cc: Option<CondCode>,
                      live: &mut [bool],
                      use_count: &mut [usize],
                      addr_use_count: &mut [usize],
                      flag_use_ccs: &mut [Vec<CondCode>],
                      non_flag_use: &mut [bool]| {
        let s = canon_id[raw_id];
        use_count[s] += 1;
        if is_addr {
            addr_use_count[s] += 1;
        }
        if let Some(cc) = flag_cc {
            flag_use_ccs[s].push(cc);
        } else {
            non_flag_use[s] = true;
        }
        if !const_vals[s].is_some_and(ConstVal::is_inline_scalar) {
            live[s] = true;
        }
    };

    collect_term_uses(&blk.term, total_ssa, |raw_id, is_addr, flag_cc| {
        record_use(
            raw_id,
            is_addr,
            flag_cc,
            &mut live,
            &mut use_count,
            &mut addr_use_count,
            &mut flag_use_ccs,
            &mut non_flag_use,
        );
    });
    for (oi, op) in blk.ops.iter().enumerate().rev() {
        let id = op_def_start[oi];
        let is_live_op = match op {
            Op::Pure(_, _) | Op::Undef64 => {
                canon_id[id] == id
                    && !const_vals[id].is_some_and(ConstVal::is_inline_scalar)
                    && live[id]
            }
            _ => true,
        };
        if is_live_op {
            let env_len = op_def_start[oi];
            collect_op_uses(op, env_len, |raw_id, is_addr, flag_cc| {
                record_use(
                    raw_id,
                    is_addr,
                    flag_cc,
                    &mut live,
                    &mut use_count,
                    &mut addr_use_count,
                    &mut flag_use_ccs,
                    &mut non_flag_use,
                );
            });
        }
    }

    // Pass 3: build environment and emit concise statements with clean sequential `t0, t1, ...`.
    let mut env: Vec<SsaValInfo> = Vec::with_capacity(total_ssa);
    for (pi, reg_name) in pnames.iter().enumerate() {
        let expr = if bid == ir.entry {
            entry_param_dwarf_name(hints, bid, pi, dwarf_hints, dwarf_sig)
                .unwrap_or_else(|| reg_name.clone())
        } else {
            reg_name.clone()
        };
        env.push(SsaValInfo {
            expr,
            const_val: cfg_const_params
                .get(bid)
                .and_then(|row| row.get(pi))
                .copied()
                .flatten(),
            flag_origin: None,
            is_addr_expr: false,
        });
    }

    let mut next_temp = 0usize;
    // Map SSA id -> (width_bits, numerator_expr, magic_multiplier) for unconditional magic-div hints.
    let mut magic_muls: BTreeMap<usize, (u32, String, u64)> = BTreeMap::new();
    let lookup_expr = |env: &[SsaValInfo], db: usize| -> String {
        env.len()
            .checked_sub(1 + db)
            .and_then(|idx| env.get(idx))
            .map(|v| v.expr.clone())
            .unwrap_or_else(|| format!("%db{}", db))
    };
    fn lookup_info<'a>(env: &'a [SsaValInfo], db: usize) -> Option<&'a SsaValInfo> {
        env.len()
            .checked_sub(1 + db)
            .and_then(|idx| env.get(idx))
    }

    for (oi, op) in blk.ops.iter().enumerate() {
        let id = op_def_start[oi];
        match op {
            Op::Pure(p, args) => {
                // 1. Copy-propagated identity / canceled cast: alias directly to canonical source.
                if canon_id[id] != id {
                    env.push(env[canon_id[id]].clone());
                    continue;
                }

                // 2. Ground scalar constant (including folded MOVZ/MOVK chains): always inline.
                if let Some(cv) = const_vals[id] {
                    if cv.is_inline_scalar() {
                        env.push(SsaValInfo {
                            expr: cv.fmt_literal(),
                            const_val: Some(cv),
                            flag_origin: None,
                            is_addr_expr: false,
                        });
                        continue;
                    }
                }

                // 3. Dead pure op (0 remaining live uses): omit from pretty-printed output.
                if !live[id] {
                    env.push(SsaValInfo {
                        expr: "<dead>".to_string(),
                        const_val: const_vals[id],
                        flag_origin: None,
                        is_addr_expr: false,
                    });
                    continue;
                }

                let const_val = const_vals[id];
                let flag_origin = match *p {
                    PureOp::SubFlags32 | PureOp::SubFlags64 if args.len() == 2 => {
                        Some(FlagOrigin::Sub {
                            lhs: lookup_expr(&env, args[0]),
                            rhs: lookup_expr(&env, args[1]),
                        })
                    }
                    PureOp::AddFlags32 | PureOp::AddFlags64 if args.len() == 2 => {
                        Some(FlagOrigin::Add {
                            lhs: lookup_expr(&env, args[0]),
                            rhs: lookup_expr(&env, args[1]),
                        })
                    }
                    PureOp::AndFlags32 | PureOp::AndFlags64 if args.len() == 2 => {
                        Some(FlagOrigin::And {
                            lhs: lookup_expr(&env, args[0]),
                            rhs: lookup_expr(&env, args[1]),
                        })
                    }
                    _ => None,
                };

                // Check simple literal / single-use inlining candidates.
                let inline_simple_const = matches!(p, PureOp::AllocaAddr(_, 0))
                    || (matches!(
                        p,
                        PureOp::Const128(_) | PureOp::AllocaAddr(_, _) | PureOp::SymAddr(_, _)
                    ) && use_count[id] <= 1);

                // Inline `base + const` / `base - const` when its sole use is a memory address.
                let inline_addr_expr: Option<String> = if use_count[id] == 1
                    && addr_use_count[id] == 1
                    && matches!(p, PureOp::Add64 | PureOp::Sub64)
                    && args.len() == 2
                {
                    let a0 = lookup_info(&env, args[0]);
                    let a1 = lookup_info(&env, args[1]);
                    let fmt_add = |base: &str, c: u64| -> String {
                        if c == 0 {
                            base.to_string()
                        } else if let Some(neg) = fmt_small_neg_u64(c) {
                            format!("{} - {}", base, neg)
                        } else {
                            format!("{} + {}", base, fmt_u64_hex(c))
                        }
                    };
                    match (p, a0, a1) {
                        (PureOp::Add64, Some(lhs), Some(rhs))
                            if rhs.const_val.and_then(ConstVal::as_u64).is_some()
                                && !lhs.is_addr_expr =>
                        {
                            let c = rhs.const_val.and_then(ConstVal::as_u64).unwrap();
                            Some(fmt_add(&lhs.expr, c))
                        }
                        (PureOp::Add64, Some(lhs), Some(rhs))
                            if lhs.const_val.and_then(ConstVal::as_u64).is_some()
                                && !rhs.is_addr_expr =>
                        {
                            let c = lhs.const_val.and_then(ConstVal::as_u64).unwrap();
                            Some(fmt_add(&rhs.expr, c))
                        }
                        (PureOp::Sub64, Some(lhs), Some(rhs))
                            if rhs.const_val.and_then(ConstVal::as_u64).is_some()
                                && !lhs.is_addr_expr =>
                        {
                            let c = rhs.const_val.and_then(ConstVal::as_u64).unwrap();
                            if let Some(neg) = fmt_small_neg_u64(c) {
                                Some(format!("{} + {}", lhs.expr, neg))
                            } else {
                                Some(format!("{} - {}", lhs.expr, fmt_u64_hex(c)))
                            }
                        }
                        _ => None,
                    }
                } else {
                    None
                };

                // Fuse flag producers when every use is a fusable `Cond::Flags` or `Csel*`.
                let fuse_flags = is_flag_producer_pure(p)
                    && !non_flag_use[id]
                    && !flag_use_ccs[id].is_empty()
                    && flag_use_ccs[id]
                        .iter()
                        .all(|&cc| can_fuse_pure_flags(p, cc));

                if inline_simple_const {
                    let rhs = format_pure_op_rhs(p, args, &env, mach, alloca_names);
                    env.push(SsaValInfo {
                        expr: rhs,
                        const_val,
                        flag_origin: None,
                        is_addr_expr: matches!(
                            p,
                            PureOp::AllocaAddr(_, off) | PureOp::SymAddr(_, off) if *off != 0
                        ),
                    });
                } else if let Some(addr_s) = inline_addr_expr {
                    env.push(SsaValInfo {
                        expr: addr_s,
                        const_val: None,
                        flag_origin: None,
                        is_addr_expr: true,
                    });
                } else if fuse_flags {
                    let rhs = format_pure_op_rhs(p, args, &env, mach, alloca_names);
                    env.push(SsaValInfo {
                        expr: rhs,
                        const_val: None,
                        flag_origin,
                        is_addr_expr: false,
                    });
                } else {
                    let rhs = format_pure_op_rhs(p, args, &env, mach, alloca_names);
                    let tname = format!("t{}", next_temp);
                    next_temp += 1;
                    // Track `umulh(x, M)` / `umaddl(x, M, 0)` producers (keyed by `env` slot)
                    // and annotate `>>u s` magic divisions.
                    let mut div_note: Option<String> = None;
                    let cur_env_idx = env.len();
                    match p {
                        PureOp::Umulh if args.len() == 2 => {
                            if let (Some(a0), Some(m)) = (
                                lookup_info(&env, args[0]),
                                lookup_info(&env, args[1])
                                    .and_then(|v| v.const_val)
                                    .and_then(ConstVal::as_u64),
                            ) {
                                magic_muls.insert(cur_env_idx, (64, a0.expr.clone(), m));
                            }
                        }
                        PureOp::Umaddl if args.len() == 3 => {
                            if let (Some(a0), Some(m), Some(0)) = (
                                lookup_info(&env, args[0]),
                                lookup_info(&env, args[1])
                                    .and_then(|v| v.const_val)
                                    .and_then(ConstVal::as_u64),
                                lookup_info(&env, args[2])
                                    .and_then(|v| v.const_val)
                                    .and_then(ConstVal::as_u64),
                            ) {
                                magic_muls.insert(cur_env_idx, (32, a0.expr.clone(), m));
                            }
                        }
                        PureOp::Lsr64Imm(sh) if args.len() == 1 => {
                            if let Some(src_idx) = env.len().checked_sub(1 + args[0]) {
                                if let Some((w, num_expr, m)) = magic_muls.get(&src_idx) {
                                    let total_sh = if *w == 64 { 64 + (*sh as u32) } else { *sh as u32 };
                                    if let Some(d) = detect_magic_div(*w, *m, total_sh) {
                                        div_note = Some(format!("  // = {} / {}", num_expr, d));
                                    }
                                }
                            }
                        }
                        PureOp::Lsr64 if args.len() == 2 => {
                            if let (Some(src_idx), Some(sh)) = (
                                env.len().checked_sub(1 + args[0]),
                                lookup_info(&env, args[1])
                                    .and_then(|v| v.const_val)
                                    .and_then(ConstVal::as_u64),
                            ) {
                                if let Some((w, num_expr, m)) = magic_muls.get(&src_idx) {
                                    let total_sh = if *w == 64 { 64 + sh as u32 } else { sh as u32 };
                                    if let Some(d) = detect_magic_div(*w, *m, total_sh) {
                                        div_note = Some(format!("  // = {} / {}", num_expr, d));
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                    if let Some(note) = div_note {
                        let _ = writeln!(out, "  {} = {}{}", tname, rhs, note);
                    } else {
                        let _ = writeln!(out, "  {} = {}", tname, rhs);
                    }
                    env.push(SsaValInfo {
                        expr: tname,
                        const_val,
                        flag_origin,
                        is_addr_expr: false,
                    });
                }
            }
            Op::Undef64 => {
                if !live[id] {
                    env.push(SsaValInfo {
                        expr: "<dead>".to_string(),
                        const_val: None,
                        flag_origin: None,
                        is_addr_expr: false,
                    });
                    continue;
                }
                let tname = format!("t{}", next_temp);
                next_temp += 1;
                let _ = writeln!(out, "  {} = undef64", tname);
                env.push(SsaValInfo {
                    expr: tname,
                    const_val: None,
                    flag_origin: None,
                    is_addr_expr: false,
                });
            }
            Op::Load {
                width,
                signed,
                out64,
                addr,
            } => {
                let a = lookup_expr(&env, *addr);
                let tname = format!("t{}", next_temp);
                next_temp += 1;
                let kind = if *signed {
                    format!("loads{}{}", fmt_mem_width_bits(*width), if *out64 { "_64" } else { "_32" })
                } else {
                    format!("load{}", fmt_mem_width_bits(*width))
                };
                let _ = writeln!(out, "  {} = {} [{}]", tname, kind, a);
                env.push(SsaValInfo {
                    expr: tname,
                    const_val: None,
                    flag_origin: None,
                    is_addr_expr: false,
                });
            }
            Op::LoadD { addr } => {
                let a = lookup_expr(&env, *addr);
                let tname = format!("t{}", next_temp);
                next_temp += 1;
                let _ = writeln!(out, "  {} = loadD [{}]", tname, a);
                env.push(SsaValInfo {
                    expr: tname,
                    const_val: None,
                    flag_origin: None,
                    is_addr_expr: false,
                });
            }
            Op::LoadQ { addr } => {
                let a = lookup_expr(&env, *addr);
                let tname = format!("t{}", next_temp);
                next_temp += 1;
                let _ = writeln!(out, "  {} = load128 [{}]", tname, a);
                env.push(SsaValInfo {
                    expr: tname,
                    const_val: None,
                    flag_origin: None,
                    is_addr_expr: false,
                });
            }
            Op::LoadPair64 { addr } => {
                let a = lookup_expr(&env, *addr);
                let t0 = format!("t{}", next_temp);
                let t1 = format!("t{}", next_temp + 1);
                next_temp += 2;
                let _ = writeln!(out, "  ({}, {}) = load_pair64 [{}]", t0, t1, a);
                for tn in [t0, t1] {
                    env.push(SsaValInfo {
                        expr: tn,
                        const_val: None,
                        flag_origin: None,
                        is_addr_expr: false,
                    });
                }
            }
            Op::LoadPairQ { addr } => {
                let a = lookup_expr(&env, *addr);
                let t0 = format!("t{}", next_temp);
                let t1 = format!("t{}", next_temp + 1);
                next_temp += 2;
                let _ = writeln!(out, "  ({}, {}) = load_pair128 [{}]", t0, t1, a);
                for tn in [t0, t1] {
                    env.push(SsaValInfo {
                        expr: tn,
                        const_val: None,
                        flag_origin: None,
                        is_addr_expr: false,
                    });
                }
            }
            Op::LoadVecN { q, n, addr } => {
                let a = lookup_expr(&env, *addr);
                let mut names = Vec::with_capacity(*n);
                for _ in 0..*n {
                    names.push(format!("t{}", next_temp));
                    next_temp += 1;
                }
                let lhs = if names.len() == 1 {
                    names[0].clone()
                } else {
                    format!("({})", names.join(", "))
                };
                let _ = writeln!(
                    out,
                    "  {} = load_vec{}_{} [{}]",
                    lhs,
                    n,
                    if *q { 128 } else { 64 },
                    a
                );
                for tn in names {
                    env.push(SsaValInfo {
                        expr: tn,
                        const_val: None,
                        flag_origin: None,
                        is_addr_expr: false,
                    });
                }
            }
            Op::Store { width, addr, val } => {
                let a = lookup_expr(&env, *addr);
                let v = lookup_expr(&env, *val);
                let _ = writeln!(out, "  store{} [{}] = {}", fmt_mem_width_bits(*width), a, v);
            }
            Op::StoreD { addr, val } => {
                let a = lookup_expr(&env, *addr);
                let v = lookup_expr(&env, *val);
                let _ = writeln!(out, "  storeD [{}] = {}", a, v);
            }
            Op::StoreQ { addr, val } => {
                let a = lookup_expr(&env, *addr);
                let v = lookup_expr(&env, *val);
                let _ = writeln!(out, "  store128 [{}] = {}", a, v);
            }
            Op::StorePair64 { addr, val1, val2 } => {
                let a = lookup_expr(&env, *addr);
                let v1 = lookup_expr(&env, *val1);
                let v2 = lookup_expr(&env, *val2);
                let _ = writeln!(out, "  store_pair64 [{}] = ({}, {})", a, v1, v2);
            }
            Op::StorePairQ { addr, val1, val2 } => {
                let a = lookup_expr(&env, *addr);
                let v1 = lookup_expr(&env, *val1);
                let v2 = lookup_expr(&env, *val2);
                let _ = writeln!(out, "  store_pair128 [{}] = ({}, {})", a, v1, v2);
            }
            Op::StoreVecN { q, addr, vals } => {
                let a = lookup_expr(&env, *addr);
                let vs: Vec<String> = vals.iter().map(|&db| lookup_expr(&env, db)).collect();
                let _ = writeln!(
                    out,
                    "  store_vec{}_{} [{}] = ({})",
                    vals.len(),
                    if *q { 128 } else { 64 },
                    a,
                    vs.join(", ")
                );
            }
            Op::LoadAtomic { width, addr, .. } => {
                let a = lookup_expr(&env, *addr);
                let tname = format!("t{}", next_temp);
                next_temp += 1;
                let _ = writeln!(
                    out,
                    "  {} = load_atomic{} [{}]",
                    tname,
                    fmt_mem_width_bits(*width),
                    a
                );
                env.push(SsaValInfo {
                    expr: tname,
                    const_val: None,
                    flag_origin: None,
                    is_addr_expr: false,
                });
            }
            Op::StoreAtomic { width, addr, val } => {
                let a = lookup_expr(&env, *addr);
                let v = lookup_expr(&env, *val);
                let _ = writeln!(
                    out,
                    "  store_atomic{} [{}] = {}",
                    fmt_mem_width_bits(*width),
                    a,
                    v
                );
            }
            Op::AtomicRmw {
                op: aop,
                width,
                addr,
                val,
                ..
            } => {
                let a = lookup_expr(&env, *addr);
                let v = lookup_expr(&env, *val);
                let tname = format!("t{}", next_temp);
                next_temp += 1;
                let _ = writeln!(
                    out,
                    "  {} = atomic_{}{} [{}], {}",
                    tname,
                    fmt_atomic_op(*aop),
                    fmt_mem_width_bits(*width),
                    a,
                    v
                );
                env.push(SsaValInfo {
                    expr: tname,
                    const_val: None,
                    flag_origin: None,
                    is_addr_expr: false,
                });
            }
            Op::Cas {
                width,
                addr,
                cmp,
                new_val,
                ..
            } => {
                let a = lookup_expr(&env, *addr);
                let c = lookup_expr(&env, *cmp);
                let nv = lookup_expr(&env, *new_val);
                let tname = format!("t{}", next_temp);
                next_temp += 1;
                let _ = writeln!(
                    out,
                    "  {} = cas{} [{}], {}, {}",
                    tname,
                    fmt_mem_width_bits(*width),
                    a,
                    c,
                    nv
                );
                env.push(SsaValInfo {
                    expr: tname,
                    const_val: None,
                    flag_origin: None,
                    is_addr_expr: false,
                });
            }
            Op::Stxr { width, addr, val } => {
                let a = lookup_expr(&env, *addr);
                let v = lookup_expr(&env, *val);
                let tname = format!("t{}", next_temp);
                next_temp += 1;
                let _ = writeln!(
                    out,
                    "  {} = stxr{} [{}] = {}",
                    tname,
                    fmt_mem_width_bits(*width),
                    a,
                    v
                );
                env.push(SsaValInfo {
                    expr: tname,
                    const_val: None,
                    flag_origin: None,
                    is_addr_expr: false,
                });
            }
            Op::Call {
                sym,
                args,
                ret_count,
                vret_count,
            } => {
                let cname = sym_display_name(mach, *sym);
                let arg_s: Vec<String> = args.iter().map(|&db| lookup_expr(&env, db)).collect();
                let total_rets = *ret_count + *vret_count;
                if total_rets == 0 {
                    let _ = writeln!(out, "  call {}({})", cname, arg_s.join(", "));
                } else {
                    let mut rnames = Vec::with_capacity(total_rets);
                    for _ in 0..total_rets {
                        rnames.push(format!("t{}", next_temp));
                        next_temp += 1;
                    }
                    let lhs = if rnames.len() == 1 {
                        rnames[0].clone()
                    } else {
                        format!("({})", rnames.join(", "))
                    };
                    let _ = writeln!(out, "  {} = call {}({})", lhs, cname, arg_s.join(", "));
                    for tn in rnames {
                        env.push(SsaValInfo {
                            expr: tn,
                            const_val: None,
                            flag_origin: None,
                            is_addr_expr: false,
                        });
                    }
                }
            }
            Op::CallIndirect {
                target,
                args,
                ret_count,
                vret_count,
                ..
            } => {
                let tgt = lookup_expr(&env, *target);
                let arg_s: Vec<String> = args.iter().map(|&db| lookup_expr(&env, db)).collect();
                let total_rets = *ret_count + *vret_count;
                if total_rets == 0 {
                    let _ = writeln!(out, "  call_indirect {}({})", tgt, arg_s.join(", "));
                } else {
                    let mut rnames = Vec::with_capacity(total_rets);
                    for _ in 0..total_rets {
                        rnames.push(format!("t{}", next_temp));
                        next_temp += 1;
                    }
                    let lhs = if rnames.len() == 1 {
                        rnames[0].clone()
                    } else {
                        format!("({})", rnames.join(", "))
                    };
                    let _ = writeln!(
                        out,
                        "  {} = call_indirect {}({})",
                        lhs,
                        tgt,
                        arg_s.join(", ")
                    );
                    for tn in rnames {
                        env.push(SsaValInfo {
                            expr: tn,
                            const_val: None,
                            flag_origin: None,
                            is_addr_expr: false,
                        });
                    }
                }
            }
        }
    }

    // Terminator.
    match &blk.term {
        Term::Jump { target, args } => {
            let edge = format_goto_edge(
                bid,
                *target,
                args,
                &env,
                all_param_names,
                loop_by_header,
            );
            let _ = writeln!(out, "  goto {}", edge);
        }
        Term::CondBr {
            cond,
            t_bid,
            t_args,
            f_bid,
            f_args,
        } => {
            let cond_s = match *cond {
                Cond::Flags(cc, db) => {
                    if let Some(info) = lookup_info(&env, db) {
                        if let Some(ref origin) = info.flag_origin {
                            if let Some(fused) = fuse_flag_cond(origin, cc) {
                                fused
                            } else {
                                format!("cond({}, {})", fmt_cond_code(cc), info.expr)
                            }
                        } else {
                            format!("cond({}, {})", fmt_cond_code(cc), info.expr)
                        }
                    } else {
                        format!("cond({}, %db{})", fmt_cond_code(cc), db)
                    }
                }
                Cond::EqZero32(db) => format!("{} == 0", lookup_expr(&env, db)),
                Cond::NeZero32(db) => format!("{} != 0", lookup_expr(&env, db)),
                Cond::EqZero64(db) => format!("{} == 0", lookup_expr(&env, db)),
                Cond::NeZero64(db) => format!("{} != 0", lookup_expr(&env, db)),
                Cond::BitZero64(db, bit) => format!("bit({}, {}) == 0", lookup_expr(&env, db), bit),
                Cond::BitOne64(db, bit) => format!("bit({}, {}) != 0", lookup_expr(&env, db), bit),
            };
            let t_edge = format_goto_edge(
                bid,
                *t_bid,
                t_args,
                &env,
                all_param_names,
                loop_by_header,
            );
            let f_edge = format_goto_edge(
                bid,
                *f_bid,
                f_args,
                &env,
                all_param_names,
                loop_by_header,
            );
            if cond_s.len() + t_edge.len() + f_edge.len() <= 84 {
                let _ = writeln!(out, "  if {} then goto {} else goto {}", cond_s, t_edge, f_edge);
            } else {
                let _ = writeln!(out, "  if {} then", cond_s);
                let _ = writeln!(out, "    goto {}", t_edge);
                let _ = writeln!(out, "  else");
                let _ = writeln!(out, "    goto {}", f_edge);
            }
        }
        Term::Ret(vals) => {
            if vals.is_empty() {
                let _ = writeln!(out, "  ret");
            } else if vals.len() == 1 {
                let _ = writeln!(out, "  ret {}", lookup_expr(&env, vals[0]));
            } else {
                let vs: Vec<String> = vals.iter().map(|&db| lookup_expr(&env, db)).collect();
                let _ = writeln!(out, "  ret ({})", vs.join(", "));
            }
        }
        Term::TailCall { sym_id, args } => {
            let cname = sym_display_name(mach, *sym_id);
            let arg_s: Vec<String> = args.iter().map(|&db| lookup_expr(&env, db)).collect();
            let _ = writeln!(out, "  tailcall {}({})", cname, arg_s.join(", "));
        }
        Term::CallNoRet { sym, args } => {
            let cname = sym_display_name(mach, *sym);
            let arg_s: Vec<String> = args.iter().map(|&db| lookup_expr(&env, db)).collect();
            let _ = writeln!(out, "  call_noret {}({})", cname, arg_s.join(", "));
        }
        Term::TailCallIndirect { target, args, .. } => {
            let tgt = lookup_expr(&env, *target);
            let arg_s: Vec<String> = args.iter().map(|&db| lookup_expr(&env, db)).collect();
            let _ = writeln!(out, "  tailcall_indirect {}({})", tgt, arg_s.join(", "));
        }
        Term::Switch { scrut, cases } => {
            let sc = lookup_expr(&env, *scrut);
            let _ = writeln!(out, "  switch {} {{", sc);
            for (val, tgt, args) in cases {
                let edge = format_goto_edge(
                    bid,
                    *tgt,
                    args,
                    &env,
                    all_param_names,
                    loop_by_header,
                );
                let _ = writeln!(out, "    {} => goto {}", val, edge);
            }
            let _ = writeln!(out, "  }}");
        }
        Term::Unreachable => {
            let _ = writeln!(out, "  unreachable");
        }
    }
}

/// Format a universal human-readable CFG/loop/callee summary and named-register pseudocode
/// for any lifted `IrFn`.
pub fn format_ir_summary(
    fn_name: &str,
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    dwarf_hints: Option<&DwarfHints>,
) -> String {
    format_ir_summary_with_dwarf(fn_name, mach, hints, ir, dwarf_hints, None)
}

/// Same as `format_ir_summary`, additionally using DWARF subprogram argument/local metadata
/// (`DwarfFnSig`) when `DwarfHints` does not supply parameter or stack-local names.
pub fn format_ir_summary_with_dwarf(
    fn_name: &str,
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    dwarf_hints: Option<&DwarfHints>,
    dwarf_sig: Option<&DwarfFnSig>,
) -> String {
    format_ir_summary_with_entry(fn_name, mach, hints, ir, dwarf_hints, dwarf_sig, None)
}

/// Same as `format_ir_summary_with_dwarf`, optionally inserting a 1-line `entry: ...` hint
/// right beneath `frame:` / `allocas:` / `callees:` for `--inspect --ir` output.
pub fn format_ir_summary_with_entry(
    fn_name: &str,
    mach: &FnMachCfg,
    hints: &FnHints,
    ir: &IrFn,
    dwarf_hints: Option<&DwarfHints>,
    dwarf_sig: Option<&DwarfFnSig>,
    entry_hint: Option<&str>,
) -> String {
    let mut out = String::new();

    let all_param_names: Vec<Vec<String>> = (0..ir.blocks.len())
        .map(|bid| block_param_field_names(hints, ir, bid))
        .collect();
    let alloca_names = alloca_local_names(hints, dwarf_sig);

    // 1. Signature line with DWARF parameter names + ABI return registers.
    let entry_params: Vec<String> = all_param_names
        .get(ir.entry)
        .map(|pnames| {
            pnames
                .iter()
                .enumerate()
                .map(|(pi, reg_name)| {
                    if let Some(dn) =
                        entry_param_dwarf_name(hints, ir.entry, pi, dwarf_hints, dwarf_sig)
                    {
                        if dn != *reg_name {
                            return format!("{}={}", reg_name, dn);
                        }
                    }
                    reg_name.clone()
                })
                .collect()
        })
        .unwrap_or_default();

    let mut ret_names: Vec<String> = hints
        .ret_regs
        .iter()
        .map(|(r, _)| match r {
            Reg::Gpr(g) => format!("x{}", g),
            Reg::Sp => "sp".to_string(),
            Reg::Xzr => "xzr".to_string(),
        })
        .collect();
    for &v in &hints.ret_vregs {
        ret_names.push(format!("v{}", v));
    }
    let ret_str = match ret_names.len() {
        0 => "()".to_string(),
        1 => ret_names[0].clone(),
        _ => format!("({})", ret_names.join(", ")),
    };
    let _ = writeln!(out, "fn {}({}) -> {}", fn_name, entry_params.join(", "), ret_str);

    // 2. Frame & stack allocas.
    let mut frame_parts = vec![format!("{}B", hints.layout.frame_size)];
    if hints.layout.max_callee_stack > 0 {
        frame_parts.push(format!("max_callee_stack={}B", hints.layout.max_callee_stack));
    }
    if hints.layout.num_stack_args() > 0 {
        frame_parts.push(format!("stack_args={}", hints.layout.num_stack_args()));
    }
    let _ = writeln!(out, "frame: {}", frame_parts.join(", "));

    let mut alloca_descs: Vec<String> = Vec::new();
    for r in &hints.layout.regions {
        if let FrameRegion::Alloca { id, off, sz } = *r {
            if let Some(lname) = alloca_names.get(&id) {
                alloca_descs.push(format!("alloca{}={}B@+{:#x} ({})", id, sz, off, lname));
            } else {
                alloca_descs.push(format!("alloca{}={}B@+{:#x}", id, sz, off));
            }
        }
    }
    if !alloca_descs.is_empty() {
        let _ = writeln!(out, "allocas: {}", alloca_descs.join(", "));
    }

    // 3. Callee table (every SymId used in Call / TailCall / CallNoRet / SymAddr).
    let mut used_syms: BTreeSet<usize> = BTreeSet::new();
    for blk in &ir.blocks {
        for op in &blk.ops {
            match op {
                Op::Call { sym, .. } => {
                    used_syms.insert(*sym);
                }
                Op::Pure(PureOp::SymAddr(sym, _), _) => {
                    used_syms.insert(*sym);
                }
                _ => {}
            }
        }
        match blk.term {
            Term::TailCall { sym_id, .. } => {
                used_syms.insert(sym_id);
            }
            Term::CallNoRet { sym, .. } => {
                used_syms.insert(sym);
            }
            _ => {}
        }
    }
    if !used_syms.is_empty() {
        let _ = writeln!(out, "callees:");
        for &sid in &used_syms {
            if let Some(cs) = mach.sym_sigs.get(sid) {
                let mut arg_desc = Vec::new();
                if cs.uses_sret {
                    arg_desc.push("x8:sret".to_string());
                }
                if cs.arg_count > 0 {
                    arg_desc.push(if cs.arg_count == 1 {
                        "x0".to_string()
                    } else {
                        format!("x0..x{}", cs.arg_count - 1)
                    });
                }
                if cs.varg_count > 0 {
                    arg_desc.push(if cs.varg_count == 1 {
                        "v0".to_string()
                    } else {
                        format!("v0..v{}", cs.varg_count - 1)
                    });
                }
                let mut ret_desc = Vec::new();
                if cs.ret_count > 0 {
                    ret_desc.push(if cs.ret_count == 1 {
                        "x0".to_string()
                    } else {
                        format!("x0..x{}", cs.ret_count - 1)
                    });
                }
                if cs.vret_count > 0 {
                    ret_desc.push(if cs.vret_count == 1 {
                        "v0".to_string()
                    } else {
                        format!("v0..v{}", cs.vret_count - 1)
                    });
                }
                let r_str = if ret_desc.is_empty() {
                    "()".to_string()
                } else {
                    ret_desc.join(", ")
                };
                let _ = writeln!(
                    out,
                    "  sym{}: {}({}) -> {}",
                    sid,
                    short_target_name(&cs.target),
                    arg_desc.join(", "),
                    r_str
                );
            } else {
                let _ = writeln!(out, "  sym{}: <unknown>", sid);
            }
        }
    }

    if let Some(hint) = entry_hint {
        if !hint.is_empty() {
            let _ = writeln!(out, "entry: {}", hint);
        }
    }

    // 4. Natural loop forest.
    let (dom, forest) = detect_natural_loop_forest(ir);
    let mut loops: Vec<LoopParamPartition> = forest
        .iter()
        .map(|node| partition_loop_node(ir, node))
        .collect();
    loops.sort_by_key(|lp| lp.header);

    // Map each block to its innermost enclosing loop header (forest is ordered innermost-first).
    let mut innermost_loop: BTreeMap<usize, usize> = BTreeMap::new();
    for node in &forest {
        for &bi in &node.body {
            innermost_loop.entry(bi).or_insert(node.header);
        }
    }
    let loop_by_header: BTreeMap<usize, &LoopParamPartition> =
        loops.iter().map(|lp| (lp.header, lp)).collect();

    if !loops.is_empty() {
        let _ = writeln!(out, "loops:");
        for lp in &loops {
            let h_names = &all_param_names[lp.header];
            let inv_names: Vec<&str> = lp
                .inv_indices
                .iter()
                .filter_map(|&i| h_names.get(i).map(String::as_str))
                .collect();
            let state_names: Vec<&str> = lp
                .state_indices
                .iter()
                .filter_map(|&i| h_names.get(i).map(String::as_str))
                .collect();
            let latches_s: Vec<String> = lp.latches.iter().map(|b| format!("B{}", b)).collect();
            let exits_s: Vec<String> = lp.exits.iter().map(|b| format!("B{}", b)).collect();
            let _ = writeln!(
                out,
                "  B{} (latches: [{}], exits: [{}]): inv=[{}], state=[{}]",
                lp.header,
                latches_s.join(", "),
                exits_s.join(", "),
                inv_names.join(", "),
                state_names.join(", ")
            );
            if let Some(ref ci) = lp.counted {
                let iv_name = h_names
                    .get(ci.iv_param_idx)
                    .map(String::as_str)
                    .unwrap_or("?");
                let guard_s = match ci.guard {
                    CountedGuardKind::Ult => "<u",
                    CountedGuardKind::Ne => "!=",
                    CountedGuardKind::Ule => "<=u",
                };
                let bound_s = match ci.bound {
                    LoopBound::HeaderParam(pi) => h_names
                        .get(pi)
                        .cloned()
                        .unwrap_or_else(|| format!("p{}", pi)),
                    LoopBound::Const(c) => fmt_u64_hex(c),
                };
                let kind_s = match ci.kind {
                    CountedLoopKind::ZeroBasedUnit => "0..n".to_string(),
                    CountedLoopKind::AffinePtr { stride } => format!("affine(stride={})", stride),
                };
                let _ = writeln!(
                    out,
                    "    counted: iv={} ({} {}, stride={}, {})",
                    iv_name, guard_s, bound_s, ci.stride, kind_s
                );
            }
        }
    }

    // 4b. Non-loop shared join blocks (multi-predecessor blocks with non-trivial bodies).
    let join_blocks: Vec<String> = ir
        .blocks
        .iter()
        .filter(|b| {
            !loop_by_header.contains_key(&b.id)
                && dom.preds.get(b.id).map(|ps| ps.len() >= 2).unwrap_or(false)
                && (b.ops.len() >= 2
                    || matches!(b.term, Term::CondBr { .. } | Term::Switch { .. }))
        })
        .map(|b| {
            let ps: Vec<String> = dom.preds[b.id].iter().map(|p| format!("B{}", p)).collect();
            let args_s = all_param_names[b.id].join(", ");
            format!("B{}({}) [preds: {}]", b.id, args_s, ps.join(", "))
        })
        .collect();
    if !join_blocks.is_empty() {
        let _ = writeln!(out, "joins: {}", join_blocks.join("; "));
    }

    // 5. Jump tables & unreachable/cold blocks.
    let jt_blocks: Vec<String> = mach
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(bi, mb)| match mb.term.as_ref().map(|t| &t.reloc) {
            Some(RelocExpect::JumpTable { cases }) => Some(format!("B{} ({} cases)", bi, cases.len())),
            _ => None,
        })
        .collect();
    if !jt_blocks.is_empty() {
        let _ = writeln!(out, "jump_tables: {}", jt_blocks.join(", "));
    }

    let unreachable_blocks: Vec<String> = ir
        .blocks
        .iter()
        .filter(|b| matches!(b.term, Term::Unreachable))
        .map(|b| format!("B{}", b.id))
        .collect();
    if !unreachable_blocks.is_empty() {
        let _ = writeln!(out, "unreachable: {}", unreachable_blocks.join(", "));
    }

    // 6. Per-block pseudocode (with CFG-constant block-param propagation).
    let cfg_const_params = infer_cfg_const_params(ir);
    let _ = writeln!(out);
    for blk in &ir.blocks {
        let start_off = mach
            .blocks
            .get(blk.id)
            .map(|mb| mb.start_off)
            .unwrap_or(0);
        format_block_pseudocode(
            &mut out,
            blk,
            start_off,
            mach,
            hints,
            ir,
            dwarf_hints,
            dwarf_sig,
            &all_param_names,
            &dom.preds,
            &innermost_loop,
            &loop_by_header,
            &alloca_names,
            &cfg_const_params,
        );
    }

    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cfg::IrTy;
    use crate::fn_lift::{FnBlockInHint, FrameLayout};
    use crate::lift::ParamTy;

    #[test]
    fn loop_param_partition_detects_invariants_and_state() {
        // B0 (entry): x0=ptr, x1=n -> Jump B1(x0, 0, x1)
        // B1 (loop header): params [x0, x1, x2]
        //   cmp x1, x2; if x1 <u x2 then B2(x0, x1, x2) else B3(x0)
        // B2 (body): params [x0, x1, x2]
        //   t0 = x1 + 1; Jump B1(x0, t0, x2)
        // B3 (exit): params [x0] -> Ret(x0)
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Pure(PureOp::Const64(0), vec![])], // id 2 = 0
                    term: Term::Jump {
                        target: 1,
                        args: vec![2, 0, 1], // x0 (id 0 -> db 2), 0 (id 2 -> db 0), x1 (id 1 -> db 1)
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![Op::Pure(PureOp::SubFlags64, vec![1, 0])], // id 3 = cmp(id 1, id 2)
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::CC, 0),
                        t_bid: 2,
                        t_args: vec![3, 2, 1], // id 0, id 1, id 2
                        f_bid: 3,
                        f_args: vec![3], // id 0
                    },
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::Const64(1), vec![]),     // id 3 = 1
                        Op::Pure(PureOp::Add64, vec![2, 0]),      // id 4 = id 1 + 1
                    ],
                    term: Term::Jump {
                        target: 1,
                        args: vec![4, 0, 2], // id 0 (db 4), id 4 (db 0), id 2 (db 2)
                    },
                },
                BasicBlock {
                    id: 3,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };

        let loops = analyze_natural_loops(&ir);
        assert_eq!(loops.len(), 1);
        let lp = &loops[0];
        assert_eq!(lp.header, 1);
        assert_eq!(lp.latches, vec![2]);
        assert_eq!(lp.exits, vec![3]);
        assert_eq!(lp.inv_indices, vec![0, 2]);
        assert_eq!(lp.state_indices, vec![1]);
        assert!(lp.counted.is_some());

        let mach = FnMachCfg {
            blocks: vec![],
            entry: 0,
            entry_off: 0,
            sym_sigs: vec![],
            sret_syms: vec![],
        };
        let hints = FnHints {
            layout: FrameLayout {
                frame_size: 0,
                max_callee_stack: 0,
                regions: vec![],
                stack_args_bytes: 0,
            },
            block_ins: vec![
                FnBlockInHint {
                    sp_off: 0,
                    sym_locs: vec![],
                    ssa_locs: vec![(Loc::Gpr(0), IrTy::I64), (Loc::Gpr(1), IrTy::I64)],
                    has_flags: false,
                    d_saved: 0xff,
                },
                FnBlockInHint {
                    sp_off: 0,
                    sym_locs: vec![],
                    ssa_locs: vec![
                        (Loc::Gpr(0), IrTy::I64),
                        (Loc::Gpr(1), IrTy::I64),
                        (Loc::Gpr(2), IrTy::I64),
                    ],
                    has_flags: false,
                    d_saved: 0xff,
                },
                FnBlockInHint {
                    sp_off: 0,
                    sym_locs: vec![],
                    ssa_locs: vec![
                        (Loc::Gpr(0), IrTy::I64),
                        (Loc::Gpr(1), IrTy::I64),
                        (Loc::Gpr(2), IrTy::I64),
                    ],
                    has_flags: false,
                    d_saved: 0xff,
                },
                FnBlockInHint {
                    sp_off: 0,
                    sym_locs: vec![],
                    ssa_locs: vec![(Loc::Gpr(0), IrTy::I64)],
                    has_flags: false,
                    d_saved: 0xff,
                },
            ],
            ret_regs: vec![(Reg::Gpr(0), IrTy::I64)],
            ret_vregs: vec![],
        };
        let mut dh = DwarfHints::default();
        dh.param_names = vec!["ptr".to_string(), "len".to_string()];

        let text = format_ir_summary("scan", &mach, &hints, &ir, Some(&dh));
        assert!(text.contains("fn scan(x0=ptr, x1=len) -> x0"), "{}", text);
        assert!(text.contains("inv=[x0, x2], state=[x1]"), "{}", text);
        assert!(text.contains("if x1 <u x2 then"), "{}", text);
        assert!(text.contains("... +2 inv"), "{}", text);
    }

    #[test]
    fn ir_pretty_handles_calls_allocas_atomics_switch_and_unreachable() {
        use crate::fn_lift::CallSig;
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![16],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I64, ParamTy::I64],
                    ops: vec![
                        Op::Pure(PureOp::AllocaAddr(0, 0), vec![]), // id 2
                        Op::Pure(PureOp::Const64(8), vec![]),       // id 3
                        Op::Pure(PureOp::Add64, vec![1, 0]),        // id 4 = &alloca0 + 8
                        Op::Store {
                            width: MemWidth::X64,
                            addr: 0,
                            val: 3, // id 1
                        },
                        Op::Call {
                            sym: 0,
                            args: vec![2], // id 2
                            ret_count: 1,
                            vret_count: 0,
                        }, // id 5
                        Op::AtomicRmw {
                            op: AtomicOp::ADD,
                            width: MemWidth::X64,
                            out64: true,
                            addr: 5, // id 0
                            val: 0,  // id 5
                        }, // id 6
                    ],
                    term: Term::Switch {
                        scrut: 0, // id 6
                        cases: vec![(0, 1, vec![0]), (1, 2, vec![])],
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I64],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
                BasicBlock {
                    id: 2,
                    params: vec![],
                    ops: vec![],
                    term: Term::Unreachable,
                },
            ],
        };
        let mach = FnMachCfg {
            blocks: vec![],
            entry: 0,
            entry_off: 0,
            sym_sigs: vec![CallSig {
                sym_id: 0,
                target: TargetRef::Sym {
                    name: "helper_fn".to_string(),
                    weak: false,
                },
                arg_count: 1,
                ret_count: 1,
                varg_count: 0,
                vret_count: 0,
                uses_sret: false,
                sret_override: None,
                variadic_override: None,
            }],
            sret_syms: vec![],
        };
        let hints = FnHints {
            layout: FrameLayout {
                frame_size: 32,
                max_callee_stack: 0,
                regions: vec![FrameRegion::Alloca {
                    id: 0,
                    off: 0,
                    sz: 16,
                }],
                stack_args_bytes: 0,
            },
            block_ins: vec![
                FnBlockInHint {
                    sp_off: 0,
                    sym_locs: vec![],
                    ssa_locs: vec![(Loc::Gpr(0), IrTy::I64), (Loc::Gpr(1), IrTy::I64)],
                    has_flags: false,
                    d_saved: 0xff,
                },
                FnBlockInHint {
                    sp_off: -32,
                    sym_locs: vec![],
                    ssa_locs: vec![(Loc::Gpr(0), IrTy::I64)],
                    has_flags: false,
                    d_saved: 0xff,
                },
                FnBlockInHint {
                    sp_off: -32,
                    sym_locs: vec![],
                    ssa_locs: vec![],
                    has_flags: false,
                    d_saved: 0xff,
                },
            ],
            ret_regs: vec![(Reg::Gpr(0), IrTy::I64)],
            ret_vregs: vec![],
        };
        let text = format_ir_summary("complex_fn", &mach, &hints, &ir, None);
        assert!(text.contains("allocas: alloca0=16B@+0x0"), "{}", text);
        assert!(text.contains("sym0: helper_fn(x0) -> x0"), "{}", text);
        assert!(text.contains("unreachable: B2"), "{}", text);
        assert!(text.contains("store64 [&alloca0 + 8] = x1"), "{}", text);
        assert!(text.contains("call helper_fn(&alloca0)"), "{}", text);
        assert!(text.contains("atomic_add64 [x0]"), "{}", text);
        assert!(text.contains("switch "), "{}", text);
        assert!(text.contains("  unreachable"), "{}", text);
    }

    fn single_block_fixture(
        params: Vec<(Loc, IrTy, ParamTy)>,
        ops: Vec<Op>,
        term: Term,
    ) -> String {
        let param_tys: Vec<ParamTy> = params.iter().map(|&(_, _, ty)| ty).collect();
        let ssa_locs: Vec<(Loc, IrTy)> = params.iter().map(|&(loc, ty, _)| (loc, ty)).collect();
        let ir = IrFn {
            entry: 0,
            params: param_tys.clone(),
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![BasicBlock {
                id: 0,
                params: param_tys,
                ops,
                term,
            }],
        };
        let mach = FnMachCfg {
            blocks: vec![],
            entry: 0,
            entry_off: 0,
            sym_sigs: vec![],
            sret_syms: vec![],
        };
        let hints = FnHints {
            layout: FrameLayout {
                frame_size: 0,
                max_callee_stack: 0,
                regions: vec![],
                stack_args_bytes: 0,
            },
            block_ins: vec![FnBlockInHint {
                sp_off: 0,
                sym_locs: vec![],
                ssa_locs,
                has_flags: false,
                d_saved: 0xff,
            }],
            ret_regs: vec![(Reg::Gpr(0), IrTy::I64)],
            ret_vregs: vec![],
        };
        format_ir_summary("test_fn", &mach, &hints, &ir, None)
    }

    #[test]
    fn ir_pretty_folds_movz_movk_chain_into_single_constant() {
        // 0x517cc1b727220a95 built via MOVZ + 3x MOVK (Const64 + 3x (Const64 mask, And64, Const64 imm, Or64))
        // then multiplied by x0 and returned.
        let ops = vec![
            Op::Pure(PureOp::Const64(0x0000_0000_0000_0a95), vec![]), // id 1 (MOVZ)
            Op::Pure(PureOp::Const64(0xffff_ffff_0000_ffff), vec![]), // id 2 (MOVK #1 mask)
            Op::Pure(PureOp::And64, vec![1, 0]),                      // id 3 = id 1 & id 2
            Op::Pure(PureOp::Const64(0x0000_0000_2722_0000), vec![]), // id 4 (MOVK #1 imm)
            Op::Pure(PureOp::Or64, vec![1, 0]),                       // id 5 = id 3 | id 4
            Op::Pure(PureOp::Const64(0xffff_0000_ffff_ffff), vec![]), // id 6 (MOVK #2 mask)
            Op::Pure(PureOp::And64, vec![1, 0]),                      // id 7 = id 5 & id 6
            Op::Pure(PureOp::Const64(0x0000_c1b7_0000_0000), vec![]), // id 8 (MOVK #2 imm)
            Op::Pure(PureOp::Or64, vec![1, 0]),                       // id 9 = id 7 | id 8
            Op::Pure(PureOp::Const64(0x0000_ffff_ffff_ffff), vec![]), // id 10 (MOVK #3 mask)
            Op::Pure(PureOp::And64, vec![1, 0]),                      // id 11 = id 9 & id 10
            Op::Pure(PureOp::Const64(0x517c_0000_0000_0000), vec![]), // id 12 (MOVK #3 imm)
            Op::Pure(PureOp::Or64, vec![1, 0]),                       // id 13 = id 11 | id 12
            Op::Pure(PureOp::Mul64, vec![13, 0]),                     // id 14 = x0 * 0x517cc1b727220a95
        ];
        let text = single_block_fixture(
            vec![(Loc::Gpr(0), IrTy::I64, ParamTy::I64)],
            ops,
            Term::Ret(vec![0]),
        );
        assert!(text.contains("  t0 = x0 * 0x517cc1b727220a95\n"), "{}", text);
        assert!(text.contains("  ret t0\n"), "{}", text);
        assert!(!text.contains('&'), "MOVK masks should be folded away:\n{}", text);
        assert!(!text.contains('|'), "MOVK ors should be folded away:\n{}", text);
        assert!(!text.contains("t1"), "only t0 should be emitted:\n{}", text);
    }

    #[test]
    fn ir_pretty_elides_identities_and_copy_propagation() {
        // Test 0 | 0, 0 | x0, or32(0, x1), x ^ 0, x + 0, x - 0 -> all elided.
        let ops = vec![
            Op::Pure(PureOp::Const64(0), vec![]),    // id 2 = 0
            Op::Pure(PureOp::Or64, vec![0, 0]),      // id 3 = 0 | 0 -> const 0
            Op::Pure(PureOp::Or64, vec![0, 3]),      // id 4 = 0 | x0 -> x0
            Op::Pure(PureOp::Xor64, vec![0, 1]),     // id 5 = x0 ^ 0 -> x0
            Op::Pure(PureOp::Add64, vec![0, 2]),     // id 6 = x0 + 0 -> x0
            Op::Pure(PureOp::Sub64, vec![0, 3]),     // id 7 = x0 - 0 -> x0
            Op::Pure(PureOp::Const32(0), vec![]),    // id 8 = 0u32
            Op::Pure(PureOp::Or32, vec![0, 7]),      // id 9 = or32(0, x1) -> x1
            Op::Pure(PureOp::Zext32to64, vec![0]),   // id 10 = zext64(x1)
            Op::Pure(PureOp::Add64, vec![3, 0]),     // id 11 = id 7 (x0) + id 10
        ];
        let text = single_block_fixture(
            vec![
                (Loc::Gpr(0), IrTy::I64, ParamTy::I64),
                (Loc::Gpr(1), IrTy::I32, ParamTy::I32),
            ],
            ops,
            Term::Ret(vec![0]),
        );
        assert!(text.contains("  t0 = zext64(x1)\n"), "{}", text);
        assert!(text.contains("  t1 = x0 + t0\n"), "{}", text);
        assert!(text.contains("  ret t1\n"), "{}", text);
        assert!(!text.contains("or32"), "{}", text);
        assert!(!text.contains('|'), "{}", text);
        assert!(!text.contains('^'), "{}", text);
    }

    #[test]
    fn ir_pretty_formats_negative_offsets_cleanly() {
        // Both expression-level `add64(x0, -2)` -> `x0 - 2` and address-inlined `load8 [x0 - 0x20]`.
        let ops = vec![
            Op::Pure(PureOp::Const64(0xffff_ffff_ffff_fffe), vec![]), // id 1 = -2
            Op::Pure(PureOp::Add64, vec![1, 0]),                      // id 2 = x0 - 2 (used twice -> not addr-inlined)
            Op::Pure(PureOp::Const64(0xffff_ffff_ffff_ffe0), vec![]), // id 3 = -0x20
            Op::Pure(PureOp::Add64, vec![1, 0]),                      // id 4 = id 2 - 0x20 (single addr use)
            Op::Load {
                width: MemWidth::B8,
                signed: false,
                out64: true,
                addr: 0, // id 4
            }, // id 5
            Op::Pure(PureOp::Add64, vec![3, 0]),                      // id 6 = id 2 + id 5
        ];
        let text = single_block_fixture(
            vec![(Loc::Gpr(0), IrTy::I64, ParamTy::I64)],
            ops,
            Term::Ret(vec![0]),
        );
        assert!(text.contains("  t0 = x0 - 2\n"), "{}", text);
        assert!(text.contains("  t1 = load8 [t0 - 0x20]\n"), "{}", text);
        assert!(text.contains("  t2 = t0 + t1\n"), "{}", text);
        assert!(!text.contains("0xfffffffffffffffe"), "{}", text);
        assert!(!text.contains("0xffffffffffffffe0"), "{}", text);
    }

    #[test]
    fn ir_pretty_eliminates_dead_sub32_alongside_subflags32_and_collapses_trunc_zext() {
        // B0:
        //   id 2 = Zext32to64(x0)         (dead after trunc32(zext64(x0)) collapses!)
        //   id 3 = Trunc64to32(id 2)      -> x0
        //   id 4 = Sub32(id 3, x1)        (dead CMP arithmetic result)
        //   id 5 = SubFlags32(id 3, x1)   (fused into CondBr)
        //   if id 5 == EQ then B1(x0) else B2(x1)
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I32, ParamTy::I32],
            ret_tys: vec![ParamTy::I32],
            allocas: vec![],
            blocks: vec![
                BasicBlock {
                    id: 0,
                    params: vec![ParamTy::I32, ParamTy::I32],
                    ops: vec![
                        Op::Pure(PureOp::Zext32to64, vec![1]),  // id 2 = zext64(x0)
                        Op::Pure(PureOp::Trunc64to32, vec![0]), // id 3 = trunc32(id 2) -> x0
                        Op::Pure(PureOp::Sub32, vec![0, 2]),    // id 4 = dead sub32(x0, x1)
                        Op::Pure(PureOp::SubFlags32, vec![1, 3]), // id 5 = cmp32(x0, x1)
                    ],
                    term: Term::CondBr {
                        cond: Cond::Flags(CondCode::EQ, 0),
                        t_bid: 1,
                        t_args: vec![2], // id 3 (-> x0)
                        f_bid: 2,
                        f_args: vec![4], // id 1 (x1)
                    },
                },
                BasicBlock {
                    id: 1,
                    params: vec![ParamTy::I32],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
                BasicBlock {
                    id: 2,
                    params: vec![ParamTy::I32],
                    ops: vec![],
                    term: Term::Ret(vec![0]),
                },
            ],
        };
        let mach = FnMachCfg {
            blocks: vec![],
            entry: 0,
            entry_off: 0,
            sym_sigs: vec![],
            sret_syms: vec![],
        };
        let hints = FnHints {
            layout: FrameLayout {
                frame_size: 0,
                max_callee_stack: 0,
                regions: vec![],
                stack_args_bytes: 0,
            },
            block_ins: vec![
                FnBlockInHint {
                    sp_off: 0,
                    sym_locs: vec![],
                    ssa_locs: vec![(Loc::Gpr(0), IrTy::I32), (Loc::Gpr(1), IrTy::I32)],
                    has_flags: false,
                    d_saved: 0xff,
                },
                FnBlockInHint {
                    sp_off: 0,
                    sym_locs: vec![],
                    ssa_locs: vec![(Loc::Gpr(0), IrTy::I32)],
                    has_flags: false,
                    d_saved: 0xff,
                },
                FnBlockInHint {
                    sp_off: 0,
                    sym_locs: vec![],
                    ssa_locs: vec![(Loc::Gpr(0), IrTy::I32)],
                    has_flags: false,
                    d_saved: 0xff,
                },
            ],
            ret_regs: vec![(Reg::Gpr(0), IrTy::I32)],
            ret_vregs: vec![],
        };
        let text = format_ir_summary("cmp_fn", &mach, &hints, &ir, None);
        assert!(text.contains("if x0 == x1 then goto B1(x0 := x0) else goto B2(x0 := x1)"), "{}", text);
        assert!(!text.contains("sub32"), "dead sub32 should be omitted:\n{}", text);
        assert!(!text.contains("zext64"), "dead zext64 should be omitted:\n{}", text);
        assert!(!text.contains("trunc32"), "collapsed trunc32 should be omitted:\n{}", text);
    }

    #[test]
    fn ir_pretty_folds_const_arith_shifts_and_casts() {
        // Exercise ground folding of 64/32-bit arith/shifts + zext64(const32) / trunc32(const64) / zext8_32 / zext16_32.
        let ops = vec![
            Op::Pure(PureOp::Const32(0x1234_5678), vec![]), // id 1
            Op::Pure(PureOp::Zext16to32, vec![0]),          // id 2 = 0x5678
            Op::Pure(PureOp::Zext8to32, vec![0]),           // id 3 = 0x78
            Op::Pure(PureOp::Const32(4), vec![]),           // id 4 = 4
            Op::Pure(PureOp::Shl32, vec![1, 0]),            // id 5 = 0x780
            Op::Pure(PureOp::Const32(2), vec![]),           // id 6 = 2
            Op::Pure(PureOp::Lsr32, vec![1, 0]),            // id 7 = 0x1e0
            Op::Pure(PureOp::Zext32to64, vec![0]),          // id 8 = 0x1e0u64
            Op::Pure(PureOp::Const64(0x1000_0000_0000_0020), vec![]), // id 9
            Op::Pure(PureOp::Add64, vec![1, 0]),            // id 10 = 0x1000_0000_0000_0200
            Op::Pure(PureOp::Trunc64to32, vec![0]),         // id 11 = 0x200u32
            Op::Pure(PureOp::Zext32to64, vec![0]),          // id 12 = 0x200u64
            Op::Pure(PureOp::Add64, vec![12, 0]),           // id 13 = x0 + 0x200
        ];
        let text = single_block_fixture(
            vec![(Loc::Gpr(0), IrTy::I64, ParamTy::I64)],
            ops,
            Term::Ret(vec![0]),
        );
        assert!(text.contains("  t0 = x0 + 0x200\n"), "{}", text);
        assert!(text.contains("  ret t0\n"), "{}", text);
        assert!(!text.contains("t1"), "all ground ops should fold away:\n{}", text);
    }

    #[test]
    fn ir_pretty_detects_magic_div_and_folds_alloca_sub() {
        assert_eq!(detect_magic_div(64, 0xabcc77118461cefd, 90), Some(100_000_000));
        assert_eq!(detect_magic_div(32, 0xd1b71759, 45), Some(10_000));
        assert_eq!(detect_magic_div(32, 0x51eb851f, 37), Some(100));
        assert_eq!(detect_magic_div(32, 0x12345678, 37), None);
        assert_eq!(
            fold_alloca_sub_str("&alloca0 + 0x20", 8),
            Some("&alloca0 + 0x18".to_string())
        );
        assert_eq!(
            fold_alloca_sub_str("&alloca0 + 8", 8),
            Some("&alloca0".to_string())
        );
        assert_eq!(fold_alloca_sub_str("x0 + 0x20", 8), None);
        let ops = vec![
            Op::Pure(PureOp::Const64(0xabcc77118461cefd), vec![]), // id 1
            Op::Pure(PureOp::Umulh, vec![1, 0]),                   // id 2
            Op::Pure(PureOp::Lsr64Imm(26), vec![0]),               // id 3 = x0 / 100000000
        ];
        let text = single_block_fixture(
            vec![(Loc::Gpr(0), IrTy::I64, ParamTy::I64)],
            ops,
            Term::Ret(vec![0]),
        );
        assert!(
            text.contains("// = x0 / 100000000"),
            "expected magic-div annotation in:\n{}",
            text
        );
    }
}
