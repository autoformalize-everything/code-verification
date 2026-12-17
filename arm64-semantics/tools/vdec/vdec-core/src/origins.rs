// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Legible origin-hint analysis for ProofLib V4 Shallow `L4` (`OriginMem` + `CallSummary`).
//!
//! Tracks affine pointer derivations (`base + const_off` / `base + dyn_off`) from entry
//! pointer parameters, stack allocas (`CorePureOp::AllocaAddr`), global symbols
//! (`CorePureOp::SymAddr`), and fresh allocation calls so Lean's shallow `OriginMem` layer
//! can resolve each memory access to `o.ext.base + off` (closing cross-call framing by `rfl`
//! and reducing CT public-address checks to showing `off` depends only on public inputs).
//!
//! Allocator-style negative or unknown-base offsets are flagged with `fallback_flat = true`
//! so the flat memory model remains a first-class fallback.

use crate::ir::{
    AllocaId, BinOp, BlockId, CorePureOp, MemW, Op, SymId, Term, Ty, V4Fn, VarId, W,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub type OriginId = u32;

/// Mutability classification matching `ProofLib.V4.Shallow.Origins.Kind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum OriginKind {
    Mut,
    Immut,
}

impl OriginKind {
    pub const fn to_lean(self) -> &'static str {
        match self {
            OriginKind::Mut => ".mut",
            OriginKind::Immut => ".immut q",
        }
    }
}

/// Provenance root of a discovered memory origin.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum OriginSource {
    EntryParam {
        param_idx: usize,
        var: VarId,
    },
    Alloca {
        slot: AllocaId,
        size: u64,
    },
    GlobalSym {
        sym: SymId,
        sym_name: String,
    },
    FreshCall {
        blk: BlockId,
        stmt_idx: usize,
        sym_name: Option<String>,
    },
}

/// Origin declaration emitted in the legible origin table.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OriginDecl {
    pub id: OriginId,
    pub name: String,
    pub kind: OriginKind,
    pub source: OriginSource,
    pub known_len: Option<u64>,
    /// True when the origin base pointer is a public address (stack/global/entry-arg) so CT
    /// public-address obligations reduce to checking the offset expression.
    pub is_public_base: bool,
}

/// Resolved slice hint for a single load/store/atomic or call-site pointer argument.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OriginSliceHint {
    pub origin: OriginId,
    pub origin_name: String,
    /// Constant byte offset from the origin base, or `None` when the offset varies across
    /// control-flow joins/loops (distinct from a known fixed `+0` offset).
    pub const_off: Option<i64>,
    pub dynamic_off_var: Option<VarId>,
    pub len_bytes: u32,
    /// Human-readable hint expression (e.g. `buf + 8 (4B)`, `buf + v4 (8B)`, or `buf + <varying> (8B)`).
    pub legible_expr: String,
}

/// Origin resolution hint for one memory operation in a `V4Fn`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MemAccessHint {
    pub blk: BlockId,
    pub stmt_idx: usize,
    pub is_write: bool,
    pub addr_var: VarId,
    pub width: MemW,
    pub slice: Option<OriginSliceHint>,
    /// True if offset is negative or base origin could not be resolved (use flat memory model).
    pub fallback_flat: bool,
}

/// Origin resolution hint for pointer arguments passed to a call site (`InstOk` witness aid).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallSiteOriginHint {
    pub blk: BlockId,
    pub stmt_idx: usize,
    pub callee: Option<String>,
    pub arg_slices: Vec<(usize, OriginSliceHint)>,
    /// True if two arguments share the same origin ID (allowed iff both are immutable, e.g. `memcmp(p, p, n)`).
    pub has_same_origin_args: bool,
}

/// Complete origin-hint analysis output for a `V4Fn`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct OriginHints {
    pub origins: Vec<OriginDecl>,
    pub accesses: Vec<MemAccessHint>,
    pub call_sites: Vec<CallSiteOriginHint>,
    /// True if any access had negative/unresolvable base offsets (allocator internals).
    pub needs_flat_fallback: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PtrExpr {
    Known {
        origin: OriginId,
        /// `Some(off)` for a known constant offset; `None` for a varying/joined offset within `origin`.
        const_off: Option<i64>,
        dyn_off: Option<VarId>,
    },
    Unknown,
}

impl PtrExpr {
    fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (
                PtrExpr::Known {
                    origin: o1,
                    const_off: c1,
                    dyn_off: d1,
                },
                PtrExpr::Known {
                    origin: o2,
                    const_off: c2,
                    dyn_off: d2,
                },
            ) if o1 == o2 => {
                if c1 == c2 && d1 == d2 {
                    self.clone()
                } else {
                    // Preserve origin identity for mutability/origin resolution, but never collapse
                    // distinct offsets into a bogus fixed `+0` offset.
                    PtrExpr::Known {
                        origin: *o1,
                        const_off: None,
                        dyn_off: None,
                    }
                }
            }
            _ => PtrExpr::Unknown,
        }
    }
}

/// Analyze a [`V4Fn`] to infer legible [`OriginHints`] for shallow `L4` (`OriginMem`).
pub fn analyze_origin_hints(fn_ir: &V4Fn, param_names: &[Option<String>]) -> OriginHints {
    let mut origins: Vec<OriginDecl> = Vec::new();
    let mut entry_param_origin: BTreeMap<VarId, OriginId> = BTreeMap::new();
    let mut alloca_origin: BTreeMap<AllocaId, OriginId> = BTreeMap::new();
    let mut sym_origin: BTreeMap<SymId, OriginId> = BTreeMap::new();
    let mut mutated_origins: BTreeSet<OriginId> = BTreeSet::new();

    // Seed origins for all 64-bit integer entry parameters (candidate pointers).
    for (idx, &(var, ty)) in fn_ir.params.iter().enumerate() {
        if ty == Ty::Int(W::W64) {
            let id = origins.len() as OriginId;
            let name = param_names
                .get(idx)
                .and_then(|o| o.clone())
                .unwrap_or_else(|| format!("arg{}", idx));
            origins.push(OriginDecl {
                id,
                name,
                kind: OriginKind::Immut,
                source: OriginSource::EntryParam {
                    param_idx: idx,
                    var,
                },
                known_len: None,
                is_public_base: true,
            });
            entry_param_origin.insert(var, id);
        }
    }

    // Seed origins for stack allocas.
    for slot in &fn_ir.allocas {
        let id = origins.len() as OriginId;
        let name = slot
            .name
            .clone()
            .unwrap_or_else(|| format!("stack_{}", slot.id));
        origins.push(OriginDecl {
            id,
            name,
            kind: OriginKind::Immut,
            source: OriginSource::Alloca {
                slot: slot.id,
                size: slot.size,
            },
            known_len: Some(slot.size),
            is_public_base: true,
        });
        alloca_origin.insert(slot.id, id);
    }

    // Seed origins for global symbols referenced by `SymAddr`.
    for sym in &fn_ir.sym_table {
        let used_as_addr = fn_ir.blocks.iter().any(|b| {
            b.stmts.iter().any(|s| {
                matches!(
                    s.op,
                    Op::Pure {
                        op: CorePureOp::SymAddr { sym: sid, .. },
                        ..
                    } if sid == sym.id
                )
            })
        });
        if used_as_addr {
            let id = origins.len() as OriginId;
            origins.push(OriginDecl {
                id,
                name: format!("sym_{}", sanitize_ident(&sym.name)),
                kind: OriginKind::Immut,
                source: OriginSource::GlobalSym {
                    sym: sym.id,
                    sym_name: sym.name.clone(),
                },
                known_len: None,
                is_public_base: true,
            });
            sym_origin.insert(sym.id, id);
        }
    }

    // Seed per-block parameter environments via a simple forward fixpoint.
    let mut blk_param_env: BTreeMap<BlockId, Vec<Option<PtrExpr>>> = BTreeMap::new();
    for blk in &fn_ir.blocks {
        if blk.id == fn_ir.entry {
            let init = blk
                .params
                .iter()
                .map(|&(v, _)| {
                    entry_param_origin.get(&v).map(|&oid| PtrExpr::Known {
                        origin: oid,
                        const_off: Some(0),
                        dyn_off: None,
                    })
                })
                .collect();
            blk_param_env.insert(blk.id, init);
        } else {
            blk_param_env.insert(blk.id, vec![None; blk.params.len()]);
        }
    }

    // Track allocator-like fresh origins per call site `(blk, stmt_idx)`.
    let mut call_fresh_origin: BTreeMap<(BlockId, usize), OriginId> = BTreeMap::new();
    for blk in &fn_ir.blocks {
        for (si, stmt) in blk.stmts.iter().enumerate() {
            if let Op::Call { sym, .. } = &stmt.op
                && stmt.dsts.len() == 1
                && stmt.dsts[0].1 == Ty::Int(W::W64)
            {
                let sym_name = fn_ir.lookup_sym(*sym).map(|s| s.name.clone());
                let is_alloc = sym_name.as_deref().is_some_and(is_allocator_sym);
                if is_alloc {
                    let id = origins.len() as OriginId;
                    origins.push(OriginDecl {
                        id,
                        name: format!("fresh_b{}_s{}", blk.id, si),
                        kind: OriginKind::Mut,
                        source: OriginSource::FreshCall {
                            blk: blk.id,
                            stmt_idx: si,
                            sym_name,
                        },
                        known_len: None,
                        is_public_base: true,
                    });
                    call_fresh_origin.insert((blk.id, si), id);
                }
            }
        }
    }

    let eval_block = |blk: &crate::ir::V4Block,
                      param_vals: &[Option<PtrExpr>],
                      alloca_origin: &BTreeMap<AllocaId, OriginId>,
                      sym_origin: &BTreeMap<SymId, OriginId>,
                      call_fresh_origin: &BTreeMap<(BlockId, usize), OriginId>|
     -> (BTreeMap<VarId, PtrExpr>, BTreeMap<VarId, i64>) {
        let mut ptrs: BTreeMap<VarId, PtrExpr> = BTreeMap::new();
        let mut consts: BTreeMap<VarId, i64> = BTreeMap::new();
        for (&(v, _), p) in blk.params.iter().zip(param_vals.iter()) {
            if let Some(expr) = p {
                ptrs.insert(v, expr.clone());
            }
        }
        for (si, stmt) in blk.stmts.iter().enumerate() {
            match &stmt.op {
                Op::Pure { op, args } => {
                    if let Some(&(dst, _)) = stmt.dsts.first() {
                        match *op {
                            CorePureOp::Const(W::W64, v) => {
                                consts.insert(dst, v as i64);
                            }
                            CorePureOp::Const(W::W32, v) => {
                                consts.insert(dst, (v as u32) as i64);
                            }
                            CorePureOp::AllocaAddr { slot, off } => {
                                if let Some(&oid) = alloca_origin.get(&slot) {
                                    ptrs.insert(
                                        dst,
                                        PtrExpr::Known {
                                            origin: oid,
                                            const_off: Some(off),
                                            dyn_off: None,
                                        },
                                    );
                                }
                            }
                            CorePureOp::SymAddr { sym, addend } => {
                                if let Some(&oid) = sym_origin.get(&sym) {
                                    ptrs.insert(
                                        dst,
                                        PtrExpr::Known {
                                            origin: oid,
                                            const_off: Some(addend),
                                            dyn_off: None,
                                        },
                                    );
                                }
                            }
                            CorePureOp::Bin(BinOp::Add, W::W64) if args.len() == 2 => {
                                let (a, b) = (args[0], args[1]);
                                if let Some(PtrExpr::Known {
                                    origin,
                                    const_off,
                                    dyn_off,
                                }) = ptrs.get(&a)
                                {
                                    if let Some(&c) = consts.get(&b) {
                                        ptrs.insert(
                                            dst,
                                            PtrExpr::Known {
                                                origin: *origin,
                                                const_off: const_off.map(|co| co.saturating_add(c)),
                                                dyn_off: *dyn_off,
                                            },
                                        );
                                    } else {
                                        ptrs.insert(
                                            dst,
                                            PtrExpr::Known {
                                                origin: *origin,
                                                const_off: *const_off,
                                                dyn_off: Some(b),
                                            },
                                        );
                                    }
                                } else if let Some(PtrExpr::Known {
                                    origin,
                                    const_off,
                                    dyn_off,
                                }) = ptrs.get(&b)
                                {
                                    if let Some(&c) = consts.get(&a) {
                                        ptrs.insert(
                                            dst,
                                            PtrExpr::Known {
                                                origin: *origin,
                                                const_off: const_off.map(|co| co.saturating_add(c)),
                                                dyn_off: *dyn_off,
                                            },
                                        );
                                    } else {
                                        ptrs.insert(
                                            dst,
                                            PtrExpr::Known {
                                                origin: *origin,
                                                const_off: *const_off,
                                                dyn_off: Some(a),
                                            },
                                        );
                                    }
                                }
                            }
                            CorePureOp::Bin(BinOp::Sub, W::W64) if args.len() == 2 => {
                                let (a, b) = (args[0], args[1]);
                                if let Some(PtrExpr::Known {
                                    origin,
                                    const_off,
                                    dyn_off,
                                }) = ptrs.get(&a)
                                    && let Some(&c) = consts.get(&b)
                                {
                                    ptrs.insert(
                                        dst,
                                        PtrExpr::Known {
                                            origin: *origin,
                                            const_off: const_off.map(|co| co.saturating_sub(c)),
                                            dyn_off: *dyn_off,
                                        },
                                    );
                                }
                            }
                            CorePureOp::Select(Ty::Int(W::W64)) if args.len() == 3 => {
                                if let (Some(p1), Some(p2)) =
                                    (ptrs.get(&args[1]), ptrs.get(&args[2]))
                                {
                                    let joined = p1.join(p2);
                                    if !matches!(joined, PtrExpr::Unknown) {
                                        ptrs.insert(dst, joined);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                Op::Call { .. } => {
                    if let (Some(&(dst, _)), Some(&oid)) =
                        (stmt.dsts.first(), call_fresh_origin.get(&(blk.id, si)))
                    {
                        ptrs.insert(
                            dst,
                            PtrExpr::Known {
                                origin: oid,
                                const_off: Some(0),
                                dyn_off: None,
                            },
                        );
                    }
                }
                _ => {}
            }
        }
        (ptrs, consts)
    };

    // Iterate block-argument pointer propagation to fixpoint (bounded by 16 rounds).
    for _ in 0..16 {
        let mut changed = false;
        for blk in &fn_ir.blocks {
            let param_vals = blk_param_env[&blk.id].clone();
            let (ptrs, _) = eval_block(
                blk,
                &param_vals,
                &alloca_origin,
                &sym_origin,
                &call_fresh_origin,
            );
            let mut propagate_edge = |target: BlockId, args: &[VarId]| {
                if let Some(target_env) = blk_param_env.get_mut(&target) {
                    for (slot, &arg_v) in target_env.iter_mut().zip(args.iter()) {
                        let incoming = ptrs.get(&arg_v).cloned().unwrap_or(PtrExpr::Unknown);
                        let merged = match slot {
                            None => incoming,
                            Some(cur) => cur.join(&incoming),
                        };
                        if slot.as_ref() != Some(&merged) {
                            *slot = Some(merged);
                            changed = true;
                        }
                    }
                }
            };
            match &blk.term {
                Term::Br { target, args } => propagate_edge(*target, args),
                Term::CondBr {
                    then_blk,
                    then_args,
                    else_blk,
                    else_args,
                    ..
                } => {
                    propagate_edge(*then_blk, then_args);
                    propagate_edge(*else_blk, else_args);
                }
                Term::Switch { arms, .. } => {
                    for (t, a) in arms {
                        propagate_edge(*t, a);
                    }
                }
                _ => {}
            }
        }
        if !changed {
            break;
        }
    }

    // Collect memory accesses and call-site argument hints.
    let mut accesses = Vec::new();
    let mut call_sites = Vec::new();
    let mut needs_flat_fallback = false;
    let mut used_origins = BTreeSet::new();

    for blk in &fn_ir.blocks {
        let param_vals = blk_param_env[&blk.id].clone();
        let (ptrs, _) = eval_block(
            blk,
            &param_vals,
            &alloca_origin,
            &sym_origin,
            &call_fresh_origin,
        );

        let make_slice = |addr: VarId, width_bytes: u32, origins: &[OriginDecl]| -> Option<OriginSliceHint> {
            match ptrs.get(&addr) {
                Some(PtrExpr::Known {
                    origin,
                    const_off,
                    dyn_off,
                }) => {
                    let oname = origins[*origin as usize].name.clone();
                    let legible_expr = match (dyn_off, *const_off) {
                        (None, Some(0)) => format!("{} ({}B)", oname, width_bytes),
                        (None, Some(c)) if c > 0 => format!("{} + {} ({}B)", oname, c, width_bytes),
                        (None, Some(c)) => {
                            format!("{} - {} ({}B)", oname, c.unsigned_abs(), width_bytes)
                        }
                        (None, None) => format!("{} + <varying> ({}B)", oname, width_bytes),
                        (Some(dv), Some(0)) => format!("{} + v{} ({}B)", oname, dv, width_bytes),
                        (Some(dv), Some(c)) if c > 0 => {
                            format!("{} + v{} + {} ({}B)", oname, dv, c, width_bytes)
                        }
                        (Some(dv), Some(c)) => format!(
                            "{} + v{} - {} ({}B)",
                            oname,
                            dv,
                            c.unsigned_abs(),
                            width_bytes
                        ),
                        (Some(dv), None) => {
                            format!("{} + v{} + <varying> ({}B)", oname, dv, width_bytes)
                        }
                    };
                    Some(OriginSliceHint {
                        origin: *origin,
                        origin_name: oname,
                        const_off: *const_off,
                        dynamic_off_var: *dyn_off,
                        len_bytes: width_bytes,
                        legible_expr,
                    })
                }
                _ => None,
            }
        };

        for (si, stmt) in blk.stmts.iter().enumerate() {
            match &stmt.op {
                Op::Load { w, addr } | Op::LoadAtm { w, addr, .. } => {
                    let slice = make_slice(*addr, w.bytes(), &origins);
                    let fallback = slice
                        .as_ref()
                        .is_none_or(|s| s.const_off.is_some_and(|c| c < 0));
                    if let Some(s) = &slice {
                        used_origins.insert(s.origin);
                    }
                    needs_flat_fallback |= fallback;
                    accesses.push(MemAccessHint {
                        blk: blk.id,
                        stmt_idx: si,
                        is_write: false,
                        addr_var: *addr,
                        width: *w,
                        slice,
                        fallback_flat: fallback,
                    });
                }
                Op::Store { w, addr, .. }
                | Op::StoreAtm { w, addr, .. }
                | Op::StoreExcl { w, addr, .. }
                | Op::RmwAtm { w, addr, .. }
                | Op::CasAtm { w, addr, .. } => {
                    let slice = make_slice(*addr, w.bytes(), &origins);
                    let fallback = slice
                        .as_ref()
                        .is_none_or(|s| s.const_off.is_some_and(|c| c < 0));
                    if let Some(s) = &slice {
                        used_origins.insert(s.origin);
                        mutated_origins.insert(s.origin);
                    }
                    needs_flat_fallback |= fallback;
                    accesses.push(MemAccessHint {
                        blk: blk.id,
                        stmt_idx: si,
                        is_write: true,
                        addr_var: *addr,
                        width: *w,
                        slice,
                        fallback_flat: fallback,
                    });
                }
                Op::Call { sym, args, .. } => {
                    let callee = fn_ir.lookup_sym(*sym).map(|s| s.name.clone());
                    let mut arg_slices = Vec::new();
                    let mut seen_ids = BTreeSet::new();
                    let mut has_same_origin_args = false;
                    for (ai, &av) in args.iter().enumerate() {
                        if let Some(s) = make_slice(av, 0, &origins) {
                            used_origins.insert(s.origin);
                            if !seen_ids.insert(s.origin) {
                                has_same_origin_args = true;
                            }
                            arg_slices.push((ai, s));
                        }
                    }
                    if !arg_slices.is_empty() {
                        call_sites.push(CallSiteOriginHint {
                            blk: blk.id,
                            stmt_idx: si,
                            callee,
                            arg_slices,
                            has_same_origin_args,
                        });
                    }
                }
                Op::CallInd { args, .. } => {
                    let mut arg_slices = Vec::new();
                    let mut seen_ids = BTreeSet::new();
                    let mut has_same_origin_args = false;
                    for (ai, &av) in args.iter().enumerate() {
                        if let Some(s) = make_slice(av, 0, &origins) {
                            used_origins.insert(s.origin);
                            if !seen_ids.insert(s.origin) {
                                has_same_origin_args = true;
                            }
                            arg_slices.push((ai, s));
                        }
                    }
                    if !arg_slices.is_empty() {
                        call_sites.push(CallSiteOriginHint {
                            blk: blk.id,
                            stmt_idx: si,
                            callee: None,
                            arg_slices,
                            has_same_origin_args,
                        });
                    }
                }
                _ => {}
            }
        }
    }

    for o in &mut origins {
        if mutated_origins.contains(&o.id) {
            o.kind = OriginKind::Mut;
        }
    }

    // Keep only origins actually observed in memory accesses, call sites, or stack allocas.
    let active_origins: Vec<OriginDecl> = origins
        .into_iter()
        .filter(|o| {
            used_origins.contains(&o.id)
                || matches!(o.source, OriginSource::Alloca { .. } | OriginSource::FreshCall { .. })
        })
        .collect();

    OriginHints {
        origins: active_origins,
        accesses,
        call_sites,
        needs_flat_fallback,
    }
}

fn is_allocator_sym(name: &str) -> bool {
    let bare = name.strip_prefix("__").unwrap_or(name);
    matches!(bare, "malloc" | "calloc" | "realloc" | "mmap" | "aligned_alloc")
}

fn sanitize_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect()
}
