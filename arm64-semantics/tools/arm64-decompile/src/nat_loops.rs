// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Counted induction-variable loop detection on SSA `IrFn` natural loops.

#![allow(dead_code)]

use crate::decode::CondCode;
use crate::lift::{BasicBlock, Cond, IrFn, Op, ParamTy, PureOp, Term};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Comparison operator used in a counted loop's continuation guard.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CountedGuardKind {
    /// Unsigned strict less-than: `iv <u bound`.
    Ult,
    /// Inequality: `iv != bound`.
    Ne,
    /// Unsigned less-than-or-equal: `iv ≤u bound`.
    Ule,
}

/// Classification of the induction variable's starting value and stride.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CountedLoopKind {
    /// Entry IV is `0#64`, `stride == 1`, and the guard is `Ult` or `Ne` against a bound `n`,
    /// so `0..n.toNat` is unconditionally non-wrapping for every `n : BitVec 64`.
    ZeroBasedUnit,
    /// General base value/pointer plus positive constant `stride > 0`.
    AffinePtr { stride: u64 },
}

/// Loop-invariant upper bound expression compared against the induction variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LoopBound {
    /// Header block parameter index (guaranteed unchanged along every back-edge).
    HeaderParam(usize),
    /// Constant 64-bit upper bound.
    Const(u64),
}

/// An early-exit branch inside a counted loop body (distinct from the main counted exit),
/// corresponding to `VDec.High.LoopStep.done` / `VDec.High.valFind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct EarlyExitInfo {
    /// Block inside the loop that exits early.
    pub from_block: usize,
    /// Target block outside the loop, or `None` for direct `Ret` / `TailCall`.
    pub target_block: Option<usize>,
}

/// Metadata extracted for a detected counted `Nat`-indexed loop.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CountedLoopInfo {
    /// Loop header block ID.
    pub header: usize,
    /// Header block parameter index acting as the induction variable.
    pub iv_param_idx: usize,
    /// Positive constant increment added to the induction variable along every back-edge.
    pub stride: u64,
    /// Continuation guard operator (`Ult`, `Ne`, or `Ule`).
    pub guard: CountedGuardKind,
    /// Loop-invariant upper bound (a header parameter index or a 64-bit constant).
    pub bound: LoopBound,
    /// Whether the loop is unconditionally non-wrapping (`ZeroBasedUnit`) or general
    /// affine pointer/counter (`AffinePtr { stride }`).
    pub kind: CountedLoopKind,
    /// Constant entry value passed to `iv_param_idx` on all external entry edges, if any.
    pub entry_const: Option<u64>,
    /// Block containing the counted exit/continue `CondBr`.
    pub guard_block: usize,
    /// True if the guard `CondBr` continues the loop on the `true` branch.
    pub continue_on_true: bool,
    /// True if the guard lives in the loop body/latch (post-tested) rather than a pre-tested header.
    pub cond_in_body: bool,
    /// True if the guard compares `iv + stride` (typical of post-tested loops) rather than `iv`.
    pub guard_tests_next_iv: bool,
    /// Normal exit target block taken when the counted guard terminates the loop.
    pub normal_exit_block: usize,
    /// Header parameter indices (excluding `iv_param_idx`) passed unchanged along every back-edge.
    pub invariant_params: Vec<usize>,
    /// Header parameter indices (excluding `iv_param_idx`) updated across iterations.
    pub acc_params: Vec<usize>,
    /// Early-exit branches inside the loop body (e.g., search / `valFind` loops).
    pub early_exits: Vec<EarlyExitInfo>,
    /// True if no block in the loop performs memory writes, atomics, or calls.
    pub is_read_only: bool,
    /// True if no block in the loop performs memory accesses or calls.
    pub is_pure: bool,
}

impl CountedLoopInfo {
    /// Returns the header parameter index of the loop bound if it is a header parameter.
    pub fn bound_param_idx(&self) -> Option<usize> {
        match self.bound {
            LoopBound::HeaderParam(pi) => Some(pi),
            LoopBound::Const(_) => None,
        }
    }

    /// Returns the constant loop bound if it is a compile-time constant.
    pub fn bound_const(&self) -> Option<u64> {
        match self.bound {
            LoopBound::Const(c) => Some(c),
            LoopBound::HeaderParam(_) => None,
        }
    }

    /// Returns true if the loop body contains any early-exit branch besides the counted exit.
    pub fn has_early_exit(&self) -> bool {
        !self.early_exits.is_empty()
    }

    /// Returns true if the loop is unconditionally non-wrapping (`0..n.toNat`, stride 1).
    pub fn is_zero_based_unit(&self) -> bool {
        matches!(self.kind, CountedLoopKind::ZeroBasedUnit)
    }
}

// ============================================================================
// Symbolic value propagation within SSA natural loops
// ============================================================================

/// Lightweight symbolic value tracked per SSA slot within a natural loop.
#[derive(Debug, Clone, PartialEq, Eq)]
enum SymVal {
    /// Header parameter `param` plus wrapping 64-bit constant `offset` (`0` = exact parameter).
    HeaderParamAdd { param: usize, offset: u64 },
    /// Constant 64-bit bitvector.
    Const64(u64),
    /// Constant 32-bit bitvector.
    Const32(u32),
    /// Difference `lhs - rhs` (for `Cbz`/`Cbnz` on `Sub64`).
    Sub {
        is_64: bool,
        lhs: Box<SymVal>,
        rhs: Box<SymVal>,
    },
    /// Flags produced by `SubFlags64` / `SubFlags32`.
    SubFlags {
        is_64: bool,
        lhs: Box<SymVal>,
        rhs: Box<SymVal>,
    },
    /// Flags produced by `AddFlags64` / `AddFlags32`.
    AddFlags {
        is_64: bool,
        lhs: Box<SymVal>,
        rhs: Box<SymVal>,
    },
    /// Any non-affine / opaque SSA value.
    Unknown,
}

fn op_def_count(op: &Op) -> usize {
    match op {
        Op::Pure(_, _)
        | Op::Undef64
        | Op::Load { .. }
        | Op::LoadD { .. }
        | Op::LoadQ { .. }
        | Op::LoadAtomic { .. }
        | Op::AtomicRmw { .. }
        | Op::Cas { .. }
        | Op::Stxr { .. } => 1,
        Op::LoadPair64 { .. } | Op::LoadPairQ { .. } => 2,
        Op::LoadVecN { n, .. } => *n,
        Op::Store { .. }
        | Op::StoreD { .. }
        | Op::StoreQ { .. }
        | Op::StorePair64 { .. }
        | Op::StorePairQ { .. }
        | Op::StoreVecN { .. }
        | Op::StoreAtomic { .. } => 0,
        Op::Call { ret_count, .. } | Op::CallIndirect { ret_count, .. } => *ret_count,
    }
}

fn lookup_sym(env: &[SymVal], db: usize) -> SymVal {
    if db < env.len() {
        env[env.len() - 1 - db].clone()
    } else {
        SymVal::Unknown
    }
}

fn eval_pure_sym(op: &PureOp, args: &[usize], env: &[SymVal]) -> SymVal {
    let g = |i: usize| -> SymVal {
        args.get(i)
            .copied()
            .map(|db| lookup_sym(env, db))
            .unwrap_or(SymVal::Unknown)
    };
    match *op {
        PureOp::Const64(c) => SymVal::Const64(c),
        PureOp::Const32(c) => SymVal::Const32(c),
        PureOp::Zext32to64 => match g(0) {
            SymVal::Const32(c) => SymVal::Const64(c as u64),
            _ => SymVal::Unknown,
        },
        PureOp::Sext32to64 => match g(0) {
            SymVal::Const32(c) => SymVal::Const64((c as i32) as i64 as u64),
            _ => SymVal::Unknown,
        },
        PureOp::Add64 => match (g(0), g(1)) {
            (SymVal::HeaderParamAdd { param, offset }, SymVal::Const64(c))
            | (SymVal::Const64(c), SymVal::HeaderParamAdd { param, offset }) => {
                SymVal::HeaderParamAdd {
                    param,
                    offset: offset.wrapping_add(c),
                }
            }
            (SymVal::Const64(a), SymVal::Const64(b)) => SymVal::Const64(a.wrapping_add(b)),
            _ => SymVal::Unknown,
        },
        PureOp::Sub64 => {
            if args.len() == 2 && args[0] == args[1] {
                return SymVal::Const64(0);
            }
            match (g(0), g(1)) {
                (SymVal::HeaderParamAdd { param, offset }, SymVal::Const64(c)) => {
                    SymVal::HeaderParamAdd {
                        param,
                        offset: offset.wrapping_sub(c),
                    }
                }
                (SymVal::Const64(a), SymVal::Const64(b)) => SymVal::Const64(a.wrapping_sub(b)),
                (lhs, rhs)
                    if !matches!(lhs, SymVal::Unknown) && !matches!(rhs, SymVal::Unknown) =>
                {
                    SymVal::Sub {
                        is_64: true,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    }
                }
                _ => SymVal::Unknown,
            }
        }
        PureOp::Xor64 => {
            if args.len() == 2 && args[0] == args[1] {
                return SymVal::Const64(0);
            }
            match (g(0), g(1)) {
                (SymVal::Const64(a), SymVal::Const64(b)) => SymVal::Const64(a ^ b),
                _ => SymVal::Unknown,
            }
        }
        PureOp::Or64 => match (g(0), g(1)) {
            (v, SymVal::Const64(0)) | (SymVal::Const64(0), v) => v,
            (SymVal::Const64(a), SymVal::Const64(b)) => SymVal::Const64(a | b),
            _ => SymVal::Unknown,
        },
        PureOp::Or32 => match (g(0), g(1)) {
            (v, SymVal::Const32(0)) | (SymVal::Const32(0), v) => v,
            (SymVal::Const32(a), SymVal::Const32(b)) => SymVal::Const32(a | b),
            _ => SymVal::Unknown,
        },
        PureOp::SubFlags64 => SymVal::SubFlags {
            is_64: true,
            lhs: Box::new(g(0)),
            rhs: Box::new(g(1)),
        },
        PureOp::SubFlags32 => SymVal::SubFlags {
            is_64: false,
            lhs: Box::new(g(0)),
            rhs: Box::new(g(1)),
        },
        PureOp::AddFlags64 => SymVal::AddFlags {
            is_64: true,
            lhs: Box::new(g(0)),
            rhs: Box::new(g(1)),
        },
        PureOp::AddFlags32 => SymVal::AddFlags {
            is_64: false,
            lhs: Box::new(g(0)),
            rhs: Box::new(g(1)),
        },
        _ => SymVal::Unknown,
    }
}

fn eval_block_sym(blk: &BasicBlock, init_params: Vec<SymVal>) -> Vec<SymVal> {
    let mut env = init_params;
    for op in &blk.ops {
        match op {
            Op::Pure(pure_op, args) => {
                let v = eval_pure_sym(pure_op, args, &env);
                env.push(v);
            }
            _ => {
                for _ in 0..op_def_count(op) {
                    env.push(SymVal::Unknown);
                }
            }
        }
    }
    env
}

fn join_sym(slot: &mut Option<SymVal>, incoming: SymVal) -> bool {
    match slot {
        None => {
            *slot = Some(incoming);
            true
        }
        Some(existing) => {
            if *existing == incoming || *existing == SymVal::Unknown {
                false
            } else {
                *existing = SymVal::Unknown;
                true
            }
        }
    }
}

fn propagate_loop_symvals(
    ir: &IrFn,
    header: usize,
    loop_blocks: &BTreeSet<usize>,
) -> BTreeMap<usize, Vec<SymVal>> {
    let mut param_lattice: BTreeMap<usize, Vec<Option<SymVal>>> = BTreeMap::new();
    for &bi in loop_blocks {
        let n = ir.blocks[bi].params.len();
        if bi == header {
            let init = (0..n)
                .map(|pi| {
                    Some(SymVal::HeaderParamAdd {
                        param: pi,
                        offset: 0,
                    })
                })
                .collect();
            param_lattice.insert(bi, init);
        } else {
            param_lattice.insert(bi, vec![None; n]);
        }
    }

    let mut block_envs: BTreeMap<usize, Vec<SymVal>> = BTreeMap::new();
    let mut worklist: VecDeque<usize> = VecDeque::new();
    let mut in_queue: BTreeSet<usize> = BTreeSet::new();
    worklist.push_back(header);
    in_queue.insert(header);

    while let Some(bi) = worklist.pop_front() {
        in_queue.remove(&bi);
        let blk = &ir.blocks[bi];
        let init_params: Vec<SymVal> = param_lattice[&bi]
            .iter()
            .map(|opt| opt.clone().unwrap_or(SymVal::Unknown))
            .collect();
        let env = eval_block_sym(blk, init_params);

        let mut push_edge = |tgt: usize, args: &[usize]| {
            if tgt == header || !loop_blocks.contains(&tgt) {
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
                let v = lookup_sym(&env, db);
                if join_sym(&mut tgt_slots[k], v) {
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

    block_envs
}

fn invert_cc(cc: CondCode) -> Option<CondCode> {
    match cc {
        CondCode::EQ => Some(CondCode::NE),
        CondCode::NE => Some(CondCode::EQ),
        CondCode::CC => Some(CondCode::CS),
        CondCode::CS => Some(CondCode::CC),
        CondCode::LS => Some(CondCode::HI),
        CondCode::HI => Some(CondCode::LS),
        CondCode::LT => Some(CondCode::GE),
        CondCode::GE => Some(CondCode::LT),
        CondCode::LE => Some(CondCode::GT),
        CondCode::GT => Some(CondCode::LE),
        CondCode::MI => Some(CondCode::PL),
        CondCode::PL => Some(CondCode::MI),
        CondCode::VS => Some(CondCode::VC),
        CondCode::VC => Some(CondCode::VS),
        CondCode::AL | CondCode::NV => None,
    }
}

/// Normalized binary comparison `(lhs, rhs, cont_cc)` representing the loop continuation guard,
/// with `cont_cc` interpreted as `SubFlags64(lhs, rhs)` semantics.
struct NormalizedCmp {
    lhs: SymVal,
    rhs: SymVal,
    cont_cc: CondCode,
}

fn normalize_guard_cond(
    cond: &Cond,
    continue_on_true: bool,
    env: &[SymVal],
) -> Option<NormalizedCmp> {
    match *cond {
        Cond::Flags(cc, db) => {
            let cont_cc = if continue_on_true {
                cc
            } else {
                invert_cc(cc)?
            };
            match lookup_sym(env, db) {
                SymVal::SubFlags {
                    is_64: true,
                    lhs,
                    rhs,
                } => Some(NormalizedCmp {
                    lhs: *lhs,
                    rhs: *rhs,
                    cont_cc,
                }),
                SymVal::AddFlags {
                    is_64: true,
                    lhs,
                    rhs,
                } if cont_cc == CondCode::NE => match (*lhs, *rhs) {
                    (v, SymVal::Const64(k)) | (SymVal::Const64(k), v) => Some(NormalizedCmp {
                        lhs: v,
                        rhs: SymVal::Const64(k.wrapping_neg()),
                        cont_cc: CondCode::NE,
                    }),
                    _ => None,
                },
                _ => None,
            }
        }
        Cond::NeZero64(db) | Cond::EqZero64(db) => {
            let is_ne = matches!(cond, Cond::NeZero64(_)) == continue_on_true;
            if !is_ne {
                return None;
            }
            match lookup_sym(env, db) {
                SymVal::Sub {
                    is_64: true,
                    lhs,
                    rhs,
                } => Some(NormalizedCmp {
                    lhs: *lhs,
                    rhs: *rhs,
                    cont_cc: CondCode::NE,
                }),
                _ => None,
            }
        }
        Cond::EqZero32(_) | Cond::NeZero32(_) | Cond::BitZero64(_, _) | Cond::BitOne64(_, _) => {
            None
        }
    }
}

fn match_iv_sym(v: &SymVal, iv_param_idx: usize, stride: u64) -> Option<bool> {
    match *v {
        SymVal::HeaderParamAdd { param, offset } if param == iv_param_idx => {
            if offset == 0 {
                Some(false)
            } else if offset == stride {
                Some(true)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn match_bound_sym(
    v: &SymVal,
    iv_param_idx: usize,
    invariants: &BTreeSet<usize>,
    header_params: &[ParamTy],
) -> Option<LoopBound> {
    match *v {
        SymVal::HeaderParamAdd { param, offset: 0 }
            if param != iv_param_idx
                && invariants.contains(&param)
                && header_params.get(param) == Some(&ParamTy::I64) =>
        {
            Some(LoopBound::HeaderParam(param))
        }
        SymVal::Const64(c) => Some(LoopBound::Const(c)),
        _ => None,
    }
}

fn match_guard_for_iv(
    cmp: &NormalizedCmp,
    iv_param_idx: usize,
    stride: u64,
    invariants: &BTreeSet<usize>,
    header_params: &[ParamTy],
) -> Option<(CountedGuardKind, LoopBound, bool)> {
    // Direct order: (lhs = IV, rhs = Bound)
    if let (Some(tests_next), Some(bound)) = (
        match_iv_sym(&cmp.lhs, iv_param_idx, stride),
        match_bound_sym(&cmp.rhs, iv_param_idx, invariants, header_params),
    ) {
        let guard = match cmp.cont_cc {
            CondCode::CC => Some(CountedGuardKind::Ult),
            CondCode::NE => Some(CountedGuardKind::Ne),
            CondCode::LS => Some(CountedGuardKind::Ule),
            _ => None,
        };
        if let Some(g) = guard {
            return Some((g, bound, tests_next));
        }
    }
    // Swapped order: (lhs = Bound, rhs = IV)
    if let (Some(bound), Some(tests_next)) = (
        match_bound_sym(&cmp.lhs, iv_param_idx, invariants, header_params),
        match_iv_sym(&cmp.rhs, iv_param_idx, stride),
    ) {
        let guard = match cmp.cont_cc {
            CondCode::HI => Some(CountedGuardKind::Ult),
            CondCode::NE => Some(CountedGuardKind::Ne),
            CondCode::CS => Some(CountedGuardKind::Ule),
            _ => None,
        };
        if let Some(g) = guard {
            return Some((g, bound, tests_next));
        }
    }
    None
}

/// Evaluate all external entry edges into `header` to see if `iv_param_idx` always enters with a constant.
fn detect_iv_entry_const(
    ir: &IrFn,
    header: usize,
    loop_blocks: &BTreeSet<usize>,
    iv_param_idx: usize,
) -> Option<u64> {
    if header == ir.entry {
        return None;
    }
    let mut found_entry = false;
    let mut common_const: Option<u64> = None;

    for pred_bi in 0..ir.blocks.len() {
        if loop_blocks.contains(&pred_bi) {
            continue;
        }
        let pblk = &ir.blocks[pred_bi];
        let mut entry_dbs = Vec::new();
        match &pblk.term {
            Term::Jump { target, args } if *target == header => {
                if let Some(&db) = args.get(iv_param_idx) {
                    entry_dbs.push(db);
                } else {
                    return None;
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
                    if let Some(&db) = t_args.get(iv_param_idx) {
                        entry_dbs.push(db);
                    } else {
                        return None;
                    }
                }
                if *f_bid == header {
                    if let Some(&db) = f_args.get(iv_param_idx) {
                        entry_dbs.push(db);
                    } else {
                        return None;
                    }
                }
            }
            Term::Switch { cases, .. } => {
                for (_, tgt, args) in cases {
                    if *tgt == header {
                        if let Some(&db) = args.get(iv_param_idx) {
                            entry_dbs.push(db);
                        } else {
                            return None;
                        }
                    }
                }
            }
            _ => {}
        }
        if entry_dbs.is_empty() {
            continue;
        }
        let init_params = vec![SymVal::Unknown; pblk.params.len()];
        let env = eval_block_sym(pblk, init_params);
        for db in entry_dbs {
            found_entry = true;
            let SymVal::Const64(c) = lookup_sym(&env, db) else {
                return None;
            };
            match common_const {
                None => common_const = Some(c),
                Some(prev) if prev == c => {}
                Some(_) => return None,
            }
        }
    }

    if found_entry { common_const } else { None }
}

fn block_effects(blk: &BasicBlock) -> (bool, bool) {
    let mut has_load = false;
    let mut has_write_or_call = false;
    for op in &blk.ops {
        match op {
            Op::Pure(_, _) | Op::Undef64 => {}
            Op::Load { .. }
            | Op::LoadD { .. }
            | Op::LoadQ { .. }
            | Op::LoadPair64 { .. }
            | Op::LoadPairQ { .. }
            | Op::LoadVecN { .. }
            | Op::LoadAtomic { .. } => {
                has_load = true;
            }
            Op::Store { .. }
            | Op::StoreD { .. }
            | Op::StoreQ { .. }
            | Op::StorePair64 { .. }
            | Op::StorePairQ { .. }
            | Op::StoreVecN { .. }
            | Op::StoreAtomic { .. }
            | Op::AtomicRmw { .. }
            | Op::Cas { .. }
            | Op::Stxr { .. }
            | Op::Call { .. }
            | Op::CallIndirect { .. } => {
                has_write_or_call = true;
            }
        }
    }
    (has_load, has_write_or_call)
}

fn collect_early_exits(
    ir: &IrFn,
    loop_blocks: &BTreeSet<usize>,
    guard_block: usize,
    normal_exit_block: usize,
) -> Vec<EarlyExitInfo> {
    let mut exits: BTreeSet<EarlyExitInfo> = BTreeSet::new();
    for &bi in loop_blocks {
        match &ir.blocks[bi].term {
            Term::Jump { target, .. } => {
                if !loop_blocks.contains(target) {
                    exits.insert(EarlyExitInfo {
                        from_block: bi,
                        target_block: Some(*target),
                    });
                }
            }
            Term::CondBr { t_bid, f_bid, .. } => {
                for &tgt in &[*t_bid, *f_bid] {
                    if !loop_blocks.contains(&tgt)
                        && !(bi == guard_block && tgt == normal_exit_block)
                    {
                        exits.insert(EarlyExitInfo {
                            from_block: bi,
                            target_block: Some(tgt),
                        });
                    }
                }
            }
            Term::Switch { cases, .. } => {
                for &(_, tgt, _) in cases {
                    if !loop_blocks.contains(&tgt) {
                        exits.insert(EarlyExitInfo {
                            from_block: bi,
                            target_block: Some(tgt),
                        });
                    }
                }
            }
            Term::Ret(_)
            | Term::TailCall { .. }
            | Term::CallNoRet { .. }
            | Term::TailCallIndirect { .. } => {
                exits.insert(EarlyExitInfo {
                    from_block: bi,
                    target_block: None,
                });
            }
            Term::Unreachable => {}
        }
    }
    exits.into_iter().collect()
}

/// Detect whether a natural loop `(header, body_blocks)` in `ir` is a counted `Nat`-indexed loop.
///
/// - `header`: block ID of the loop header.
/// - `body_blocks`: slice of block IDs belonging to the natural loop (may or may not include `header`).
/// - `cond_in_body`: `false` for pre-tested loops whose continuation guard is in `header`
///   (e.g. `HeaderBody`), `true` for post-tested loops whose guard is in a body/latch block
///   (e.g. `SelfLoop` or do-while `MultiBlock`).
pub fn detect_counted_loop(
    ir: &IrFn,
    header: usize,
    body_blocks: &[usize],
    cond_in_body: bool,
) -> Option<CountedLoopInfo> {
    if header >= ir.blocks.len() {
        return None;
    }
    let mut loop_blocks: BTreeSet<usize> = BTreeSet::new();
    loop_blocks.insert(header);
    for &bi in body_blocks {
        if bi >= ir.blocks.len() {
            return None;
        }
        loop_blocks.insert(bi);
    }

    let hblk = &ir.blocks[header];
    let n_params = hblk.params.len();
    if n_params == 0 {
        return None;
    }

    // Collect all back-edges targeting `header` from within `loop_blocks`.
    let mut back_edges: Vec<(usize, &[usize])> = Vec::new();
    for &bi in &loop_blocks {
        match &ir.blocks[bi].term {
            Term::Jump { target, args } if *target == header => {
                back_edges.push((bi, args.as_slice()));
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
                }
                if *f_bid == header {
                    back_edges.push((bi, f_args.as_slice()));
                }
            }
            Term::Switch { cases, .. } => {
                for (_, tgt, args) in cases {
                    if *tgt == header {
                        back_edges.push((bi, args.as_slice()));
                    }
                }
            }
            _ => {}
        }
    }
    if back_edges.is_empty() {
        return None;
    }
    if back_edges.iter().any(|(_, args)| args.len() != n_params) {
        return None;
    }

    // Propagate symbolic expressions from `header` through the internal loop DAG.
    let block_envs = propagate_loop_symvals(ir, header, &loop_blocks);

    // Partition header parameters into loop-invariant parameters and positive-stride IV candidates.
    let mut all_invariants: BTreeSet<usize> = BTreeSet::new();
    let mut iv_candidates: Vec<(usize, u64)> = Vec::new();

    for pi in 0..n_params {
        let mut common_offset: Option<u64> = None;
        let mut consistent = true;
        for &(latch_bi, back_args) in &back_edges {
            let Some(env) = block_envs.get(&latch_bi) else {
                consistent = false;
                break;
            };
            match lookup_sym(env, back_args[pi]) {
                SymVal::HeaderParamAdd { param, offset } if param == pi => match common_offset {
                    None => common_offset = Some(offset),
                    Some(prev) if prev == offset => {}
                    Some(_) => {
                        consistent = false;
                        break;
                    }
                },
                _ => {
                    consistent = false;
                    break;
                }
            }
        }
        if !consistent {
            continue;
        }
        if let Some(off) = common_offset {
            if off == 0 {
                all_invariants.insert(pi);
            } else if hblk.params[pi] == ParamTy::I64 && (off as i64) > 0 {
                iv_candidates.push((pi, off));
            }
        }
    }

    if iv_candidates.is_empty() {
        return None;
    }

    // Identify candidate guard blocks according to `cond_in_body`.
    let latch_set: BTreeSet<usize> = back_edges.iter().map(|&(bi, _)| bi).collect();
    let mut guard_blocks: Vec<usize> = Vec::new();
    if !cond_in_body {
        guard_blocks.push(header);
    } else {
        // Prioritize latch blocks that directly branch back to `header` (covers `SelfLoop`
        // and post-tested `MultiBlock`), then any other block in `loop_blocks`.
        for &bi in &latch_set {
            guard_blocks.push(bi);
        }
        for &bi in &loop_blocks {
            if !latch_set.contains(&bi) {
                guard_blocks.push(bi);
            }
        }
    }

    // Match the guard condition against candidate IVs; prefer ZeroBasedUnit, then lower iv_param_idx.
    let mut best_match: Option<CountedLoopInfo> = None;

    let mut any_load = false;
    let mut any_write_or_call = false;
    for &bi in &loop_blocks {
        let (ld, wr) = block_effects(&ir.blocks[bi]);
        any_load |= ld;
        any_write_or_call |= wr;
    }
    let is_read_only = !any_write_or_call;
    let is_pure = !any_write_or_call && !any_load;

    for g_bi in guard_blocks {
        let gblk = &ir.blocks[g_bi];
        let Term::CondBr {
            cond, t_bid, f_bid, ..
        } = &gblk.term
        else {
            continue;
        };
        let t_in = loop_blocks.contains(t_bid);
        let f_in = loop_blocks.contains(f_bid);
        let (continue_on_true, normal_exit_block) = match (t_in, f_in) {
            (true, false) => (true, *f_bid),
            (false, true) => (false, *t_bid),
            _ => continue,
        };
        let Some(env) = block_envs.get(&g_bi) else {
            continue;
        };
        let Some(cmp) = normalize_guard_cond(cond, continue_on_true, env) else {
            continue;
        };

        for &(iv_param_idx, stride) in &iv_candidates {
            let Some((guard, bound, guard_tests_next_iv)) =
                match_guard_for_iv(&cmp, iv_param_idx, stride, &all_invariants, &hblk.params)
            else {
                continue;
            };
            // Post-tested `whileFuel_post_eq_forRange_{nat,affine}` bridges assume the
            // continuation guard tests the post-increment IV (`iv + stride`) with `<`
            // or `!=` so the loop executes `n` iterations (`0..n`) when `0 < n`. Reject
            // pre-increment guards (`!guard_tests_next_iv`, which run `n + 1` iterations)
            // and inclusive `Ule` guards (whose `hend` uses `s_bp + stride = end` with `≤`).
            if cond_in_body && (!guard_tests_next_iv || matches!(guard, CountedGuardKind::Ule)) {
                continue;
            }
            let entry_const = detect_iv_entry_const(ir, header, &loop_blocks, iv_param_idx);
            let kind = if entry_const == Some(0)
                && stride == 1
                && matches!(guard, CountedGuardKind::Ult | CountedGuardKind::Ne)
            {
                CountedLoopKind::ZeroBasedUnit
            } else {
                CountedLoopKind::AffinePtr { stride }
            };

            let invariant_params: Vec<usize> = all_invariants.iter().copied().collect();
            let acc_params: Vec<usize> = (0..n_params)
                .filter(|&p| p != iv_param_idx && !all_invariants.contains(&p))
                .collect();
            let early_exits = collect_early_exits(ir, &loop_blocks, g_bi, normal_exit_block);

            let candidate = CountedLoopInfo {
                header,
                iv_param_idx,
                stride,
                guard,
                bound,
                kind,
                entry_const,
                guard_block: g_bi,
                continue_on_true,
                cond_in_body,
                guard_tests_next_iv,
                normal_exit_block,
                invariant_params,
                acc_params,
                early_exits,
                is_read_only,
                is_pure,
            };

            let replace = match &best_match {
                None => true,
                Some(prev) => {
                    (!prev.is_zero_based_unit() && candidate.is_zero_based_unit())
                        || (prev.is_zero_based_unit() == candidate.is_zero_based_unit()
                            && candidate.iv_param_idx < prev.iv_param_idx)
                }
            };
            if replace {
                best_match = Some(candidate);
            }
        }
    }

    best_match
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode::MemWidth;

    /// Helper to compute the De Bruijn index of `val_id` when `env_len` values are in scope.
    fn db(env_len: usize, val_id: usize) -> usize {
        env_len - 1 - val_id
    }

    /// Construct `for (i = 0; i < n; i++) sum += i;` as a two-block `HeaderBody` loop.
    /// - Block 0 (entry): params `[n]`, jumps to header `(0#64, n, 0#64)`
    /// - Block 1 (header): params `[i, n, sum]`, compares `i` vs `n` using `cc`,
    ///   branches to body (if `body_on_true`) or exit
    /// - Block 2 (body): params `[i, n, sum]`, computes `sum' = sum + i`, `i' = i + 1`, jumps to header
    /// - Block 3 (exit): params `[sum]`, returns `sum`
    fn make_sum_header_body(cc: CondCode, body_on_true: bool) -> IrFn {
        // Block 0: param 0 = n; op 0 (id 1) = Const64(0)
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(2, 1), db(2, 0), db(2, 1)],
            },
        };
        // Block 1 (header): params 0=i, 1=n, 2=sum; op 0 (id 3) = SubFlags64(i, n)
        let to_body = vec![db(4, 0), db(4, 1), db(4, 2)];
        let to_exit = vec![db(4, 2)];
        let (t_bid, t_args, f_bid, f_args) = if body_on_true {
            (2, to_body, 3, to_exit)
        } else {
            (3, to_exit, 2, to_body)
        };
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::SubFlags64, vec![db(3, 0), db(3, 1)])],
            term: Term::CondBr {
                cond: Cond::Flags(cc, db(4, 3)),
                t_bid,
                t_args,
                f_bid,
                f_args,
            },
        };
        // Block 2 (body): params 0=i, 1=n, 2=sum
        // id 3: Add64(sum, i)
        // id 4: Const64(1)
        // id 5: Add64(i, 1)
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Add64, vec![db(3, 2), db(3, 0)]),
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Add64, vec![db(5, 0), db(5, 4)]),
            ],
            term: Term::Jump {
                target: 1,
                args: vec![db(6, 5), db(6, 1), db(6, 3)],
            },
        };
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3],
        }
    }

    /// Construct `for (i = 0; i < n; i++) sum += i;` as a post-tested `SelfLoop` (guarded on entry).
    /// - Block 0 (entry): params `[n]`, if `n == 0` -> exit(0), else -> header(0, n, 0)
    /// - Block 1 (self-loop): params `[i, n, sum]`, computes `sum' = sum + i`, `i' = i + 1`,
    ///   compares `i'` vs `n` with `cc`, loops back if `cc` holds else exits with `sum'`.
    /// - Block 2 (exit): params `[sum]`, returns `sum`.
    fn make_sum_self_loop(cc: CondCode) -> IrFn {
        // Block 0: param 0 = n; id 1 = Const64(0)
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::CondBr {
                cond: Cond::EqZero64(db(2, 0)),
                t_bid: 2,
                t_args: vec![db(2, 1)],
                f_bid: 1,
                f_args: vec![db(2, 1), db(2, 0), db(2, 1)],
            },
        };
        // Block 1 (self-loop): params 0=i, 1=n, 2=sum
        // id 3: Add64(sum, i)
        // id 4: Const64(1)
        // id 5: Add64(i, 1)
        // id 6: SubFlags64(i', n)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Add64, vec![db(3, 2), db(3, 0)]),
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Add64, vec![db(5, 0), db(5, 4)]),
                Op::Pure(PureOp::SubFlags64, vec![db(6, 5), db(6, 1)]),
            ],
            term: Term::CondBr {
                cond: Cond::Flags(cc, db(7, 6)),
                t_bid: 1,
                t_args: vec![db(7, 5), db(7, 1), db(7, 3)],
                f_bid: 2,
                f_args: vec![db(7, 3)],
            },
        };
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2],
        }
    }

    /// Construct `for (p = base; p < end; p += 8) sum += *p;` (`HeaderBody`, `AffinePtr` stride 8).
    fn make_affine_ptr_loop(cc: CondCode, stride: u64, with_store: bool) -> IrFn {
        // Block 0: params 0=base, 1=end; id 2 = Const64(0)
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(3, 0), db(3, 1), db(3, 2)],
            },
        };
        // Block 1 (header): params 0=p, 1=end, 2=sum; id 3 = SubFlags64(p, end)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::SubFlags64, vec![db(3, 0), db(3, 1)])],
            term: Term::CondBr {
                cond: Cond::Flags(cc, db(4, 3)),
                t_bid: 2,
                t_args: vec![db(4, 0), db(4, 1), db(4, 2)],
                f_bid: 3,
                f_args: vec![db(4, 2)],
            },
        };
        // Block 2 (body): params 0=p, 1=end, 2=sum
        let b2 = if with_store {
            // Store sum at p (0 defs), id 3 = Const64(stride), id 4 = Add64(p, stride)
            BasicBlock {
                id: 2,
                params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Store {
                        width: MemWidth::X64,
                        addr: db(3, 0),
                        val: db(3, 2),
                    },
                    Op::Pure(PureOp::Const64(stride), vec![]),
                    Op::Pure(PureOp::Add64, vec![db(4, 0), db(4, 3)]),
                ],
                term: Term::Jump {
                    target: 1,
                    args: vec![db(5, 4), db(5, 1), db(5, 2)],
                },
            }
        } else {
            // id 3 = Load(p), id 4 = Add64(sum, v), id 5 = Const64(stride), id 6 = Add64(p, stride)
            BasicBlock {
                id: 2,
                params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
                ops: vec![
                    Op::Load {
                        width: MemWidth::X64,
                        signed: false,
                        out64: true,
                        addr: db(3, 0),
                    },
                    Op::Pure(PureOp::Add64, vec![db(4, 2), db(4, 3)]),
                    Op::Pure(PureOp::Const64(stride), vec![]),
                    Op::Pure(PureOp::Add64, vec![db(6, 0), db(6, 5)]),
                ],
                term: Term::Jump {
                    target: 1,
                    args: vec![db(7, 6), db(7, 1), db(7, 4)],
                },
            }
        };
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3],
        }
    }

    #[test]
    fn test_zero_based_header_body_ult() {
        let ir = make_sum_header_body(CondCode::CC, true);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).expect("should detect counted loop");
        assert_eq!(info.header, 1);
        assert_eq!(info.iv_param_idx, 0);
        assert_eq!(info.stride, 1);
        assert_eq!(info.guard, CountedGuardKind::Ult);
        assert_eq!(info.bound, LoopBound::HeaderParam(1));
        assert_eq!(info.bound_param_idx(), Some(1));
        assert_eq!(info.bound_const(), None);
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert_eq!(info.entry_const, Some(0));
        assert_eq!(info.guard_block, 1);
        assert!(info.continue_on_true);
        assert!(!info.cond_in_body);
        assert!(!info.guard_tests_next_iv);
        assert_eq!(info.normal_exit_block, 3);
        assert_eq!(info.invariant_params, vec![1]);
        assert_eq!(info.acc_params, vec![2]);
        assert!(!info.has_early_exit());
        assert!(info.is_read_only);
        assert!(info.is_pure);
    }

    #[test]
    fn test_zero_based_header_body_ult_inverted_cs() {
        // `cmp i, n; b.hs exit` -> exit on CS (true), continue on false -> Ult.
        let ir = make_sum_header_body(CondCode::CS, false);
        let info = detect_counted_loop(&ir, 1, &[2], false).expect("should detect inverted CS loop");
        assert_eq!(info.guard, CountedGuardKind::Ult);
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert!(!info.continue_on_true);
        assert_eq!(info.normal_exit_block, 3);
    }

    #[test]
    fn test_zero_based_header_body_ne() {
        let ir = make_sum_header_body(CondCode::NE, true);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).expect("should detect NE loop");
        assert_eq!(info.guard, CountedGuardKind::Ne);
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert_eq!(info.iv_param_idx, 0);
        assert_eq!(info.stride, 1);
        assert_eq!(info.invariant_params, vec![1]);
        assert_eq!(info.acc_params, vec![2]);
    }

    #[test]
    fn test_zero_based_self_loop_ult() {
        let ir = make_sum_self_loop(CondCode::CC);
        let info = detect_counted_loop(&ir, 1, &[1], true).expect("should detect SelfLoop Ult");
        assert_eq!(info.header, 1);
        assert_eq!(info.iv_param_idx, 0);
        assert_eq!(info.stride, 1);
        assert_eq!(info.guard, CountedGuardKind::Ult);
        assert_eq!(info.bound, LoopBound::HeaderParam(1));
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert!(info.cond_in_body);
        assert!(info.guard_tests_next_iv);
        assert_eq!(info.normal_exit_block, 2);
        assert_eq!(info.invariant_params, vec![1]);
        assert_eq!(info.acc_params, vec![2]);
        assert!(info.is_pure);
    }

    #[test]
    fn test_zero_based_self_loop_ne() {
        let ir = make_sum_self_loop(CondCode::NE);
        let info = detect_counted_loop(&ir, 1, &[1], true).expect("should detect SelfLoop Ne");
        assert_eq!(info.guard, CountedGuardKind::Ne);
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert!(info.cond_in_body);
        assert!(info.guard_tests_next_iv);
        assert_eq!(info.normal_exit_block, 2);
    }

    #[test]
    fn test_affine_ptr_stride_8_ult() {
        let ir = make_affine_ptr_loop(CondCode::CC, 8, false);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).expect("should detect AffinePtr");
        assert_eq!(info.iv_param_idx, 0);
        assert_eq!(info.stride, 8);
        assert_eq!(info.guard, CountedGuardKind::Ult);
        assert_eq!(info.bound, LoopBound::HeaderParam(1));
        assert_eq!(info.kind, CountedLoopKind::AffinePtr { stride: 8 });
        assert_eq!(info.entry_const, None);
        assert_eq!(info.invariant_params, vec![1]);
        assert_eq!(info.acc_params, vec![2]);
        assert!(info.is_read_only);
        assert!(!info.is_pure);
    }

    #[test]
    fn test_affine_ptr_stride_8_with_store_and_ne() {
        let ir = make_affine_ptr_loop(CondCode::NE, 8, true);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).expect("should detect store loop");
        assert_eq!(info.guard, CountedGuardKind::Ne);
        assert_eq!(info.kind, CountedLoopKind::AffinePtr { stride: 8 });
        // `sum` is passed unchanged when only storing it -> invariant along with `end`.
        assert_eq!(info.invariant_params, vec![1, 2]);
        assert!(info.acc_params.is_empty());
        assert!(!info.is_read_only);
        assert!(!info.is_pure);
    }

    #[test]
    fn test_sub_neg_stride_and_swapped_cmp_and_const_bound_ule() {
        // Loop using `Sub64(p, Const64((-8i64) as u64))` (= `p + 8`), swapped `SubFlags64(const_bound, p)`
        // with `CS` (`const_bound >=u p` <=> `p <=u const_bound`, i.e. `Ule`).
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Jump {
                target: 1,
                args: vec![db(1, 0)],
            },
        };
        // Header: param 0 = p; id 1 = Const64(0x100), id 2 = SubFlags64(0x100, p)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64(0x100), vec![]),
                Op::Pure(PureOp::SubFlags64, vec![db(2, 1), db(2, 0)]),
            ],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::CS, db(3, 2)),
                t_bid: 2,
                t_args: vec![db(3, 0)],
                f_bid: 3,
                f_args: vec![db(3, 0)],
            },
        };
        // Body: param 0 = p; id 1 = Const64((-8i64) as u64), id 2 = Sub64(p, -8)
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64((-8i64) as u64), vec![]),
                Op::Pure(PureOp::Sub64, vec![db(2, 0), db(2, 1)]),
            ],
            term: Term::Jump {
                target: 1,
                args: vec![db(3, 2)],
            },
        };
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3],
        };
        let info = detect_counted_loop(&ir, 1, &[1, 2], false)
            .expect("should detect Sub(-8) and swapped CS guard");
        assert_eq!(info.stride, 8);
        assert_eq!(info.guard, CountedGuardKind::Ule);
        assert_eq!(info.bound, LoopBound::Const(0x100));
        assert_eq!(info.bound_const(), Some(0x100));
        assert_eq!(info.kind, CountedLoopKind::AffinePtr { stride: 8 });
    }

    #[test]
    fn test_zero_based_ule_is_not_unconditionally_non_wrapping() {
        // `for (i = 0; i <= n; i++)` wraps when `n == u64::MAX`, so must classify as `AffinePtr`.
        let ir = make_sum_header_body(CondCode::LS, true);
        let info = detect_counted_loop(&ir, 1, &[1, 2], false).expect("should detect Ule loop");
        assert_eq!(info.guard, CountedGuardKind::Ule);
        assert_eq!(info.entry_const, Some(0));
        assert_eq!(info.kind, CountedLoopKind::AffinePtr { stride: 1 });
    }

    #[test]
    fn test_early_exit_search_loop() {
        // `for (i = 0; i < n; i++) { if (*(base + i) == key) return i; } return n;`
        // Block 0: params [base, n, key]; id 3 = Const64(0) -> header(0, base, n, key)
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(4, 3), db(4, 0), db(4, 1), db(4, 2)],
            },
        };
        // Block 1 (header): params 0=i, 1=base, 2=n, 3=key; id 4 = SubFlags64(i, n)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::SubFlags64, vec![db(4, 0), db(4, 2)])],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::CC, db(5, 4)),
                t_bid: 2,
                t_args: vec![db(5, 0), db(5, 1), db(5, 2), db(5, 3)],
                f_bid: 4,
                f_args: vec![db(5, 2)],
            },
        };
        // Block 2 (body check): params 0=i, 1=base, 2=n, 3=key
        // id 4 = Add64(base, i), id 5 = Load(addr), id 6 = SubFlags64(val, key)
        // if EQ -> early exit block 4(i), else -> latch block 3(i, base, n, key)
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Add64, vec![db(4, 1), db(4, 0)]),
                Op::Load {
                    width: MemWidth::B8,
                    signed: false,
                    out64: true,
                    addr: db(5, 4),
                },
                Op::Pure(PureOp::SubFlags64, vec![db(6, 5), db(6, 3)]),
            ],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::EQ, db(7, 6)),
                t_bid: 4,
                t_args: vec![db(7, 0)],
                f_bid: 3,
                f_args: vec![db(7, 0), db(7, 1), db(7, 2), db(7, 3)],
            },
        };
        // Block 3 (latch): params 0=i, 1=base, 2=n, 3=key; id 4 = Const64(1), id 5 = Add64(i, 1)
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Add64, vec![db(5, 0), db(5, 4)]),
            ],
            term: Term::Jump {
                target: 1,
                args: vec![db(6, 5), db(6, 1), db(6, 2), db(6, 3)],
            },
        };
        // Block 4 (exit): params [ret]
        let b4 = BasicBlock {
            id: 4,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3, b4],
        };
        let info =
            detect_counted_loop(&ir, 1, &[1, 2, 3], false).expect("should detect search loop");
        assert_eq!(info.kind, CountedLoopKind::ZeroBasedUnit);
        assert_eq!(info.iv_param_idx, 0);
        assert_eq!(info.bound, LoopBound::HeaderParam(2));
        assert_eq!(info.invariant_params, vec![1, 2, 3]);
        assert!(info.acc_params.is_empty());
        assert!(info.has_early_exit());
        assert_eq!(
            info.early_exits,
            vec![EarlyExitInfo {
                from_block: 2,
                target_block: Some(4)
            }]
        );
        assert!(info.is_read_only);
        assert!(!info.is_pure);
    }

    #[test]
    fn test_non_counted_variable_stride_returns_none() {
        // `for (i = 0; i < n; i += step)` where `step` is a runtime parameter.
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(3, 2), db(3, 0), db(3, 1)],
            },
        };
        // Header: params 0=i, 1=n, 2=step; id 3 = SubFlags64(i, n)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::SubFlags64, vec![db(3, 0), db(3, 1)])],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::CC, db(4, 3)),
                t_bid: 2,
                t_args: vec![db(4, 0), db(4, 1), db(4, 2)],
                f_bid: 3,
                f_args: vec![db(4, 0)],
            },
        };
        // Body: id 3 = Add64(i, step)
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64, ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Add64, vec![db(3, 0), db(3, 2)])],
            term: Term::Jump {
                target: 1,
                args: vec![db(4, 3), db(4, 1), db(4, 2)],
            },
        };
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64, ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3],
        };
        assert_eq!(detect_counted_loop(&ir, 1, &[1, 2], false), None);
    }

    #[test]
    fn test_non_counted_data_dependent_exit_returns_none() {
        // `while (*p != 0) p += 1;` (strlen-style loop: constant stride, but exit depends on loaded byte).
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Jump {
                target: 1,
                args: vec![db(1, 0)],
            },
        };
        // Header: param 0 = p; id 1 = Load(p), id 2 = Const64(1), id 3 = Add64(p, 1)
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64],
            ops: vec![
                Op::Load {
                    width: MemWidth::B8,
                    signed: false,
                    out64: true,
                    addr: db(1, 0),
                },
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Add64, vec![db(3, 0), db(3, 2)]),
            ],
            term: Term::CondBr {
                cond: Cond::NeZero64(db(4, 1)),
                t_bid: 1,
                t_args: vec![db(4, 3)],
                f_bid: 2,
                f_args: vec![db(4, 0)],
            },
        };
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2],
        };
        assert_eq!(detect_counted_loop(&ir, 1, &[1], true), None);
    }

    #[test]
    fn test_non_counted_decrement_loop_returns_none() {
        // `for (i = n; i != 0; i -= 1)`: negative stride `-1` must not be classified as positive forward stride.
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(2, 0), db(2, 1)],
            },
        };
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Sub64, vec![db(3, 0), db(3, 2)]),
                Op::Pure(PureOp::SubFlags64, vec![db(4, 3), db(4, 1)]),
            ],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::NE, db(5, 4)),
                t_bid: 1,
                t_args: vec![db(5, 3), db(5, 1)],
                f_bid: 2,
                f_args: vec![db(5, 3)],
            },
        };
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2],
        };
        assert_eq!(detect_counted_loop(&ir, 1, &[1], true), None);
    }

    #[test]
    fn test_non_counted_mutated_bound_returns_none() {
        // `while (i < n) { i += 1; n -= 1; }`: bound is not loop-invariant.
        let b0 = BasicBlock {
            id: 0,
            params: vec![ParamTy::I64],
            ops: vec![Op::Pure(PureOp::Const64(0), vec![])],
            term: Term::Jump {
                target: 1,
                args: vec![db(2, 1), db(2, 0)],
            },
        };
        let b1 = BasicBlock {
            id: 1,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![Op::Pure(PureOp::SubFlags64, vec![db(2, 0), db(2, 1)])],
            term: Term::CondBr {
                cond: Cond::Flags(CondCode::CC, db(3, 2)),
                t_bid: 2,
                t_args: vec![db(3, 0), db(3, 1)],
                f_bid: 3,
                f_args: vec![db(3, 0)],
            },
        };
        let b2 = BasicBlock {
            id: 2,
            params: vec![ParamTy::I64, ParamTy::I64],
            ops: vec![
                Op::Pure(PureOp::Const64(1), vec![]),
                Op::Pure(PureOp::Add64, vec![db(3, 0), db(3, 2)]),
                Op::Pure(PureOp::Sub64, vec![db(4, 1), db(4, 2)]),
            ],
            term: Term::Jump {
                target: 1,
                args: vec![db(5, 3), db(5, 4)],
            },
        };
        let b3 = BasicBlock {
            id: 3,
            params: vec![ParamTy::I64],
            ops: vec![],
            term: Term::Ret(vec![db(1, 0)]),
        };
        let ir = IrFn {
            entry: 0,
            params: vec![ParamTy::I64],
            ret_tys: vec![ParamTy::I64],
            allocas: vec![],
            blocks: vec![b0, b1, b2, b3],
        };
        assert_eq!(detect_counted_loop(&ir, 1, &[1, 2], false), None);
    }

    #[test]
    fn test_post_tested_ule_and_pre_increment_guards_return_none() {
        // Post-tested `Ule` (`LS`) is rejected because post-tested bridges emit strict `<`/`!=`
        // step-guard lemmas rather than `≤` against `s_bp`.
        let ule_ir = make_sum_self_loop(CondCode::LS);
        assert_eq!(detect_counted_loop(&ule_ir, 1, &[1], true), None);

        // Post-tested loop whose guard compares pre-increment `i` (`guard_tests_next_iv == false`)
        // runs `n + 1` iterations instead of `n`, so it must not emit a `0..n` `forRange` bridge.
        let mut pre_ir = make_sum_self_loop(CondCode::CC);
        pre_ir.blocks[1].ops[3] = Op::Pure(PureOp::SubFlags64, vec![db(6, 0), db(6, 1)]);
        assert_eq!(detect_counted_loop(&pre_ir, 1, &[1], true), None);
    }
}
