// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Canonical `L2` raising pass pipeline and Cert 2 hint plan.
//!
//! Produces `fn2` and a compact [`L2HintPlan`] checked in one composed Lean certificate
//! (`raise fn1 hints = some fn2`). Respects [`LeakModel`]:
//! - Pure algebraic, exploded-flag, partial-register `insertBits`, and `.rodata` rewrites
//!   preserve leakage unconditionally.
//! - In `LeakModel::Traced` mode, DCE never eliminates leaking operations (`Load`, `Store`,
//!   `Div`, `LeakInputs`/`VarTime` `IsaRaw`, `Assert`, `Syscall`, `Call`), and width-changing
//!   `StoreCoalesce` is disabled unless explicitly annotated.

use crate::ir::{
    BlockId, CorePureOp, MemW, Op, Stmt, SymId, Term, Ty, V4Block, V4Fn, VarId, W,
};
use crate::leak::{LeakModel, op_is_dce_eligible};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Optional read-only constant data provider for `.rodata` inlining in `L2`.
pub trait RodataLookup {
    fn read_rodata(&self, sym: SymId, addend: i64, w: MemW) -> Option<u128>;
}

/// Individual canonical `L2` rewrite passes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum L2PassKind {
    /// Fuse exploded `bool` flag computations (`boolNot (cmp p a b) -> cmp p.invert() a b`,
    /// `boolNot (boolNot b) -> b`).
    ExplodedFlagCmpFusion,
    /// Fold partial-register `InsertBits` followed by `Trunc`/`Zext` (e.g. `trunc32->8 (insertBits w32 0 8 base x) -> x`).
    PartialRegInsertFold,
    /// Inline constant loads from read-only `.rodata` addresses (`SymAddr`).
    RodataConstFold,
    /// Total algebraic simplifications (`select c x x -> x`, `select (constBool true) t f -> t`, etc.).
    AlgebraicSimplify,
    /// Leakage-safe dead-code elimination (respects [`LeakModel`]).
    DeadCodeElim,
    /// Contiguous constant-offset store coalescing (disabled for width changes in `LeakModel::Traced`).
    StoreCoalesce,
}

impl L2PassKind {
    pub const fn to_lean(self) -> &'static str {
        match self {
            L2PassKind::ExplodedFlagCmpFusion => ".explodedFlagCmpFusion",
            L2PassKind::PartialRegInsertFold => ".partialRegInsertFold",
            L2PassKind::RodataConstFold => ".rodataConstFold",
            L2PassKind::AlgebraicSimplify => ".algebraicSimplify",
            L2PassKind::DeadCodeElim => ".deadCodeElim",
            L2PassKind::StoreCoalesce => ".storeCoalesce",
        }
    }
}

/// Recorded pass execution step for Cert 2 (`L2Hints`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct L2PassStep {
    pub pass: L2PassKind,
    pub rewrites: usize,
    pub touched_blocks: Vec<BlockId>,
}

/// Composed `L2` raising hint certificate emitted into Cert 2.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct L2HintPlan {
    pub leak_model: LeakModel,
    pub passes: Vec<L2PassStep>,
    pub total_rewrites: usize,
    pub store_coalesce_enabled: bool,
}

/// Run the canonical `L2` raising pipeline on `fn1` under `leak_model`, returning `(fn2, plan)`.
pub fn run_l2_raising(
    fn1: &V4Fn,
    leak_model: LeakModel,
    rodata: Option<&dyn RodataLookup>,
) -> (V4Fn, L2HintPlan) {
    let mut fn2 = fn1.clone();
    let mut passes = Vec::new();
    let mut total_rewrites = 0usize;

    // 1. Exploded-flag & boolean comparison fusion.
    let (r1, b1) = pass_exploded_flag_fusion(&mut fn2);
    total_rewrites += r1;
    passes.push(L2PassStep {
        pass: L2PassKind::ExplodedFlagCmpFusion,
        rewrites: r1,
        touched_blocks: b1,
    });

    // 2. Partial-register `InsertBits` / `Zext` / `Trunc` folding.
    let (r2, b2) = pass_partial_reg_fold(&mut fn2);
    total_rewrites += r2;
    passes.push(L2PassStep {
        pass: L2PassKind::PartialRegInsertFold,
        rewrites: r2,
        touched_blocks: b2,
    });

    // 3. `.rodata` constant inlining (erases `Op::Load` / `LeakEvent::MemRead`, so only
    //    trace-preserving when `leak_model == LeakModel::Erased`).
    let (r3, b3) = if leak_model == LeakModel::Erased
        && let Some(rd) = rodata
    {
        pass_rodata_const_fold(&mut fn2, rd)
    } else {
        (0, Vec::new())
    };
    total_rewrites += r3;
    passes.push(L2PassStep {
        pass: L2PassKind::RodataConstFold,
        rewrites: r3,
        touched_blocks: b3,
    });

    // 4. Total algebraic simplifications.
    let (r4, b4) = pass_algebraic_simplify(&mut fn2);
    total_rewrites += r4;
    passes.push(L2PassStep {
        pass: L2PassKind::AlgebraicSimplify,
        rewrites: r4,
        touched_blocks: b4,
    });

    // 5. Store coalescing: disabled in `LeakModel::Traced` (width changes alter `MemWrite`
    //    leakage) and not yet active in `L2` skeleton; report `false` honestly until implemented.
    let store_coalesce_enabled = false;
    passes.push(L2PassStep {
        pass: L2PassKind::StoreCoalesce,
        rewrites: 0,
        touched_blocks: Vec::new(),
    });

    // 6. Leakage-safe dead-code elimination.
    let (r6, b6) = pass_ct_safe_dce(&mut fn2, leak_model);
    total_rewrites += r6;
    passes.push(L2PassStep {
        pass: L2PassKind::DeadCodeElim,
        rewrites: r6,
        touched_blocks: b6,
    });

    let plan = L2HintPlan {
        leak_model,
        passes,
        total_rewrites,
        store_coalesce_enabled,
    };
    (fn2, plan)
}

fn pass_exploded_flag_fusion(fn_ir: &mut V4Fn) -> (usize, Vec<BlockId>) {
    let mut rewrites = 0usize;
    let mut touched = BTreeSet::new();

    for blk in &mut fn_ir.blocks {
        let mut def_map: BTreeMap<VarId, (CorePureOp, Vec<VarId>)> = BTreeMap::new();
        let mut alias: BTreeMap<VarId, VarId> = BTreeMap::new();
        let mut block_changed = false;

        for stmt in &mut blk.stmts {
            stmt.op.remap_vars(|v| resolve_alias(&alias, v));
            if let Op::Pure { op, args } = &mut stmt.op {
                if *op == CorePureOp::BoolNot && args.len() == 1 {
                    let inner = args[0];
                    if let Some((inner_op, inner_args)) = def_map.get(&inner) {
                        match inner_op {
                            CorePureOp::BoolNot if inner_args.len() == 1 => {
                                // `boolNot (boolNot x) -> x`
                                if let Some(&(dst, _)) = stmt.dsts.first() {
                                    alias.insert(dst, inner_args[0]);
                                    rewrites += 1;
                                    block_changed = true;
                                }
                            }
                            CorePureOp::Cmp(pred, w) if inner_args.len() == 2 => {
                                // `boolNot (cmp p a b) -> cmp p.invert() a b`
                                *op = CorePureOp::Cmp(pred.invert(), *w);
                                *args = inner_args.clone();
                                rewrites += 1;
                                block_changed = true;
                            }
                            CorePureOp::ConstBool(b) => {
                                *op = CorePureOp::ConstBool(!b);
                                args.clear();
                                rewrites += 1;
                                block_changed = true;
                            }
                            _ => {}
                        }
                    }
                }
                if let Some(&(dst, _)) = stmt.dsts.first()
                    && !alias.contains_key(&dst)
                {
                    def_map.insert(dst, (op.clone(), args.clone()));
                }
            }
        }
        blk.term.remap_vars(|v| resolve_alias(&alias, v));
        // If `CondBr` branches on `boolNot x`, flip arms directly.
        if let Term::CondBr {
            cond,
            then_blk,
            then_args,
            else_blk,
            else_args,
        } = &mut blk.term
            && let Some((CorePureOp::BoolNot, inner_args)) = def_map.get(cond)
            && inner_args.len() == 1
        {
            *cond = inner_args[0];
            std::mem::swap(then_blk, else_blk);
            std::mem::swap(then_args, else_args);
            rewrites += 1;
            block_changed = true;
        }
        if block_changed {
            touched.insert(blk.id);
        }
    }

    (rewrites, touched.into_iter().collect())
}

fn pass_partial_reg_fold(fn_ir: &mut V4Fn) -> (usize, Vec<BlockId>) {
    let mut rewrites = 0usize;
    let mut touched = BTreeSet::new();

    for blk in &mut fn_ir.blocks {
        let mut def_map: BTreeMap<VarId, (CorePureOp, Vec<VarId>)> = BTreeMap::new();
        let mut alias: BTreeMap<VarId, VarId> = BTreeMap::new();
        let mut block_changed = false;

        for stmt in &mut blk.stmts {
            stmt.op.remap_vars(|v| resolve_alias(&alias, v));
            if let Op::Pure { op, args } = &mut stmt.op {
                // Fold `Trunc { src, dst } (InsertBits { w: src, lo: 0, width: dst.bits() } base val)`:
                // - When `val = Zext { src: dst, dst: src } inner`, fold directly to `inner`
                //   (matching `ProofLib.V4.trunc_w{8,16,32}_insertBits_low{8,16,32}`).
                // - Otherwise rewrite `args[0]` to `val` (simplifying to `Trunc { src, dst } val`).
                if let CorePureOp::Trunc { src, dst: dst_w } = *op
                    && args.len() == 1
                {
                    let inner = args[0];
                    if let Some((
                        CorePureOp::InsertBits { w, lo: 0, width },
                        inner_args,
                    )) = def_map.get(&inner)
                        && *w == src
                        && *width == dst_w.bits()
                        && inner_args.len() == 2
                        && let Some(&(dst_var, _)) = stmt.dsts.first()
                    {
                        let val_var = inner_args[1];
                        if let Some((
                            CorePureOp::Zext {
                                src: zsrc,
                                dst: zdst,
                            },
                            zargs,
                        )) = def_map.get(&val_var)
                            && *zsrc == dst_w
                            && *zdst == src
                            && zargs.len() == 1
                        {
                            alias.insert(dst_var, zargs[0]);
                        } else {
                            args[0] = val_var;
                        }
                        rewrites += 1;
                        block_changed = true;
                    }
                }
                // Fold `Zext { src, dst } (Trunc { src: w, dst: src } (InsertBits { w, lo: 0, width: src.bits() } base val))`
                // directly into `Zext { src, dst } val` via the alias map above!
                // Fold identity casts `Zext { src, dst } x` / `Trunc { src, dst } x` where `src == dst`.
                if let (
                    CorePureOp::Zext { src, dst }
                    | CorePureOp::Sext { src, dst }
                    | CorePureOp::Trunc { src, dst },
                    1,
                ) = (&*op, args.len())
                    && src == dst
                    && let Some(&(dst_var, _)) = stmt.dsts.first()
                {
                    alias.insert(dst_var, args[0]);
                    rewrites += 1;
                    block_changed = true;
                }
                if let Some(&(dst_var, _)) = stmt.dsts.first()
                    && !alias.contains_key(&dst_var)
                {
                    def_map.insert(dst_var, (op.clone(), args.clone()));
                }
            }
        }
        blk.term.remap_vars(|v| resolve_alias(&alias, v));
        if block_changed {
            touched.insert(blk.id);
        }
    }

    (rewrites, touched.into_iter().collect())
}

fn pass_rodata_const_fold(fn_ir: &mut V4Fn, rodata: &dyn RodataLookup) -> (usize, Vec<BlockId>) {
    let mut rewrites = 0usize;
    let mut touched = BTreeSet::new();

    for blk in &mut fn_ir.blocks {
        let mut sym_addrs: BTreeMap<VarId, (SymId, i64)> = BTreeMap::new();
        let mut block_changed = false;

        for stmt in &mut blk.stmts {
            match &stmt.op {
                Op::Pure {
                    op: CorePureOp::SymAddr { sym, addend },
                    ..
                } => {
                    if let Some(&(dst, _)) = stmt.dsts.first() {
                        sym_addrs.insert(dst, (*sym, *addend));
                    }
                }
                Op::Load { w, addr } => {
                    if let Some(&(sym, addend)) = sym_addrs.get(addr)
                        && let Some(raw_val) = rodata.read_rodata(sym, addend, *w)
                    {
                        stmt.op = match *w {
                            MemW::W8 => Op::Pure {
                                op: CorePureOp::Const(W::W8, raw_val as u64),
                                args: vec![],
                            },
                            MemW::W16 => Op::Pure {
                                op: CorePureOp::Const(W::W16, raw_val as u64),
                                args: vec![],
                            },
                            MemW::W32 => Op::Pure {
                                op: CorePureOp::Const(W::W32, raw_val as u64),
                                args: vec![],
                            },
                            MemW::W64 => Op::Pure {
                                op: CorePureOp::Const(W::W64, raw_val as u64),
                                args: vec![],
                            },
                            MemW::W128 => Op::Pure {
                                op: CorePureOp::Const128(raw_val),
                                args: vec![],
                            },
                        };
                        rewrites += 1;
                        block_changed = true;
                    }
                }
                _ => {}
            }
        }
        if block_changed {
            touched.insert(blk.id);
        }
    }

    (rewrites, touched.into_iter().collect())
}

fn pass_algebraic_simplify(fn_ir: &mut V4Fn) -> (usize, Vec<BlockId>) {
    let mut rewrites = 0usize;
    let mut touched = BTreeSet::new();

    for blk in &mut fn_ir.blocks {
        let mut const_bool: BTreeMap<VarId, bool> = BTreeMap::new();
        let mut alias: BTreeMap<VarId, VarId> = BTreeMap::new();
        let mut block_changed = false;

        for stmt in &mut blk.stmts {
            stmt.op.remap_vars(|v| resolve_alias(&alias, v));
            if let Op::Pure { op, args } = &stmt.op {
                match op {
                    CorePureOp::ConstBool(b) => {
                        if let Some(&(dst, _)) = stmt.dsts.first() {
                            const_bool.insert(dst, *b);
                        }
                    }
                    CorePureOp::Select(_) if args.len() == 3 => {
                        if let Some(&(dst, _)) = stmt.dsts.first() {
                            if args[1] == args[2] {
                                alias.insert(dst, args[1]);
                                rewrites += 1;
                                block_changed = true;
                            } else if let Some(&c) = const_bool.get(&args[0]) {
                                alias.insert(dst, if c { args[1] } else { args[2] });
                                rewrites += 1;
                                block_changed = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        blk.term.remap_vars(|v| resolve_alias(&alias, v));
        if block_changed {
            touched.insert(blk.id);
        }
    }

    (rewrites, touched.into_iter().collect())
}

fn pass_ct_safe_dce(fn_ir: &mut V4Fn, leak_model: LeakModel) -> (usize, Vec<BlockId>) {
    let mut removed = 0usize;
    let mut touched = BTreeSet::new();
    let raw_table = fn_ir.raw_table.clone();

    for blk in &mut fn_ir.blocks {
        let before = blk.stmts.len();
        let mut used: BTreeSet<VarId> = blk.term.used_vars().into_iter().collect();
        let mut kept: Vec<Stmt> = Vec::with_capacity(blk.stmts.len());

        for stmt in blk.stmts.iter().rev() {
            let any_dst_used = stmt.dsts.iter().any(|(v, _)| used.contains(v));
            let must_keep = !op_is_dce_eligible(&stmt.op, leak_model, &raw_table);
            if any_dst_used || must_keep {
                for u in stmt.op.used_vars() {
                    used.insert(u);
                }
                kept.push(stmt.clone());
            }
        }
        kept.reverse();
        let delta = before - kept.len();
        if delta > 0 {
            removed += delta;
            touched.insert(blk.id);
            blk.stmts = kept;
        }
    }

    (removed, touched.into_iter().collect())
}

fn resolve_alias(alias: &BTreeMap<VarId, VarId>, mut v: VarId) -> VarId {
    let mut hops = 0;
    while let Some(&next) = alias.get(&v) {
        if next == v || hops > 64 {
            break;
        }
        v = next;
        hops += 1;
    }
    v
}

#[allow(dead_code)]
fn _block_has_ty(blk: &V4Block, target: Ty) -> bool {
    blk.params.iter().any(|&(_, t)| t == target)
}
