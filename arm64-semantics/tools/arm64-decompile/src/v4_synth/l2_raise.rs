// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Bit-for-bit Rust port of ProofLib V4 L2 raising (`raiseFn` across all 6 canonical passes):
//! 1. `explodedFlagCmpFusion`
//! 2. `partialRegInsertFold`
//! 3. `rodataConstFold`
//! 4. `algebraicSimplify`
//! 5. `storeCoalesce` (4 iterations)
//! 6. `deadCodeElim`

use std::collections::HashSet;

use super::ir::{
    AllocaId, BinOp, CmpPred, CorePureOp, L2Hints, L2PassKind, LeakModel, MemW, Op, OvfPred,
    RawEffect, RawId, RawTableEntry, RawTiming, RodataEntry, SymId, Term, Ty, UnOp, V4Block, V4Fn,
    VarId, W,
};

// ============================================================================
// Pure BitVec Evaluators (`ProofLib/Core/V4/Core/IR.lean`)
// ============================================================================

/// Low-`k`-bit mask without shifting by 64.
#[inline]
pub const fn low_mask(k: usize) -> u64 {
    if k == 0 {
        0
    } else if k >= 64 {
        u64::MAX
    } else {
        (1u64 << k) - 1
    }
}

/// Sign-extend a width-`w` value stored in the low bits of `a` to `i64`.
#[inline]
pub const fn to_signed_i64(a: u64, w: W) -> i64 {
    match w {
        W::W8 => (a as u8 as i8) as i64,
        W::W16 => (a as u16 as i16) as i64,
        W::W32 => (a as u32 as i32) as i64,
        W::W64 => a as i64,
    }
}

/// Total binary operator evaluator matching `ProofLib.V4.evalBinOp`.
pub fn eval_bin_op(op: BinOp, w: W, a: u64, b: u64) -> u64 {
    let m = w.mask();
    let a = a & m;
    let b = b & m;
    let bits = w.bits();
    let sh = (b % (bits as u64)) as u32;
    match op {
        BinOp::Add => a.wrapping_add(b) & m,
        BinOp::Sub => a.wrapping_sub(b) & m,
        BinOp::Mul => a.wrapping_mul(b) & m,
        BinOp::MulhU => (((a as u128) * (b as u128)) >> bits) as u64 & m,
        // Lean `Int.ediv` by `2^bits` equals two's-complement arithmetic right shift `>> bits`,
        // NOT Rust's truncating `/`.
        BinOp::MulhS => {
            let prod = (to_signed_i64(a, w) as i128) * (to_signed_i64(b, w) as i128);
            ((prod >> bits) as u64) & m
        }
        BinOp::Udiv => {
            if b == 0 {
                0
            } else {
                (a / b) & m
            }
        }
        BinOp::Sdiv => {
            if b == 0 {
                0
            } else {
                match w {
                    W::W8 => (a as u8 as i8).wrapping_div(b as u8 as i8) as u8 as u64,
                    W::W16 => (a as u16 as i16).wrapping_div(b as u16 as i16) as u16 as u64,
                    W::W32 => (a as u32 as i32).wrapping_div(b as u32 as i32) as u32 as u64,
                    W::W64 => (a as i64).wrapping_div(b as i64) as u64,
                }
            }
        }
        BinOp::Urem => {
            if b == 0 {
                0
            } else {
                (a % b) & m
            }
        }
        BinOp::Srem => {
            if b == 0 {
                0
            } else {
                match w {
                    W::W8 => (a as u8 as i8).wrapping_rem(b as u8 as i8) as u8 as u64,
                    W::W16 => (a as u16 as i16).wrapping_rem(b as u16 as i16) as u16 as u64,
                    W::W32 => (a as u32 as i32).wrapping_rem(b as u32 as i32) as u32 as u64,
                    W::W64 => (a as i64).wrapping_rem(b as i64) as u64,
                }
            }
        }
        BinOp::And => (a & b) & m,
        BinOp::Or => (a | b) & m,
        BinOp::Xor => (a ^ b) & m,
        BinOp::Shl => a.wrapping_shl(sh) & m,
        BinOp::Lshr => (a >> sh) & m,
        BinOp::Ashr => ((to_signed_i64(a, w) >> sh) as u64) & m,
        BinOp::Rol => match w {
            W::W8 => (a as u8).rotate_left(sh) as u64,
            W::W16 => (a as u16).rotate_left(sh) as u64,
            W::W32 => (a as u32).rotate_left(sh) as u64,
            W::W64 => a.rotate_left(sh),
        },
        BinOp::Ror => match w {
            W::W8 => (a as u8).rotate_right(sh) as u64,
            W::W16 => (a as u16).rotate_right(sh) as u64,
            W::W32 => (a as u32).rotate_right(sh) as u64,
            W::W64 => a.rotate_right(sh),
        },
    }
}

/// Total unary operator evaluator matching `ProofLib.V4.evalUnOp`.
pub fn eval_un_op(op: UnOp, w: W, a: u64) -> u64 {
    let m = w.mask();
    let a = a & m;
    match op {
        UnOp::Neg => a.wrapping_neg() & m,
        UnOp::Not => (!a) & m,
        UnOp::Clz => match w {
            W::W8 => (a as u8).leading_zeros() as u64,
            W::W16 => (a as u16).leading_zeros() as u64,
            W::W32 => (a as u32).leading_zeros() as u64,
            W::W64 => a.leading_zeros() as u64,
        },
        UnOp::Ctz => match w {
            W::W8 => (a as u8).trailing_zeros() as u64,
            W::W16 => (a as u16).trailing_zeros() as u64,
            W::W32 => (a as u32).trailing_zeros() as u64,
            W::W64 => a.trailing_zeros() as u64,
        },
        UnOp::Popcnt => match w {
            W::W8 => (a as u8).count_ones() as u64,
            W::W16 => (a as u16).count_ones() as u64,
            W::W32 => (a as u32).count_ones() as u64,
            W::W64 => a.count_ones() as u64,
        },
        UnOp::Bswap => match w {
            W::W8 => a,
            W::W16 => (a as u16).swap_bytes() as u64,
            W::W32 => (a as u32).swap_bytes() as u64,
            W::W64 => a.swap_bytes(),
        },
        UnOp::Rbit => match w {
            W::W8 => (a as u8).reverse_bits() as u64,
            W::W16 => (a as u16).reverse_bits() as u64,
            W::W32 => (a as u32).reverse_bits() as u64,
            W::W64 => a.reverse_bits(),
        },
    }
}

/// Total comparison evaluator matching `ProofLib.V4.evalCmpPred`.
pub fn eval_cmp_pred(p: CmpPred, w: W, a: u64, b: u64) -> bool {
    let a = a & w.mask();
    let b = b & w.mask();
    match p {
        CmpPred::Eq => a == b,
        CmpPred::Ne => a != b,
        CmpPred::Ult => a < b,
        CmpPred::Ule => a <= b,
        CmpPred::Ugt => b < a,
        CmpPred::Uge => b <= a,
        CmpPred::Slt => to_signed_i64(a, w) < to_signed_i64(b, w),
        CmpPred::Sle => to_signed_i64(a, w) <= to_signed_i64(b, w),
        CmpPred::Sgt => to_signed_i64(b, w) < to_signed_i64(a, w),
        CmpPred::Sge => to_signed_i64(b, w) <= to_signed_i64(a, w),
    }
}

#[inline]
pub const fn zero_extend(a: u64, src: W, dst: W) -> u64 {
    (a & src.mask()) & dst.mask()
}

#[inline]
pub const fn sign_extend(a: u64, src: W, dst: W) -> u64 {
    (to_signed_i64(a & src.mask(), src) as u64) & dst.mask()
}

#[inline]
pub const fn truncate(a: u64, src: W, dst: W) -> u64 {
    (a & src.mask()) & dst.mask()
}

// ============================================================================
// Variable Mapping, Remapping, & Used-Var Helpers (`L2/Base.lean`)
// ============================================================================

pub fn op_map_vars<F: FnMut(VarId) -> VarId>(op: &Op, mut f: F) -> Op {
    match op {
        Op::Pure(pop, args) => Op::Pure(pop.clone(), args.iter().map(|&v| f(v)).collect()),
        Op::Undef(ty) => Op::Undef(*ty),
        Op::Assert(c) => Op::Assert(f(*c)),
        Op::Load(w, a) => Op::Load(*w, f(*a)),
        Op::Store(w, a, v) => Op::Store(*w, f(*a), f(*v)),
        Op::LoadAtm(w, ord, a) => Op::LoadAtm(*w, *ord, f(*a)),
        Op::StoreAtm(w, ord, a, v) => Op::StoreAtm(*w, *ord, f(*a), f(*v)),
        Op::RmwAtm(rop, w, ord, a, v) => Op::RmwAtm(*rop, *w, *ord, f(*a), f(*v)),
        Op::CasAtm(w, os, of, a, e, d) => Op::CasAtm(*w, *os, *of, f(*a), f(*e), f(*d)),
        Op::StoreExcl(w, ord, a, v) => Op::StoreExcl(*w, *ord, f(*a), f(*v)),
        Op::Call(sym, cc, args) => Op::Call(*sym, *cc, args.iter().map(|&v| f(v)).collect()),
        Op::CallInd(tgt, cc, args) => {
            Op::CallInd(f(*tgt), *cc, args.iter().map(|&v| f(v)).collect())
        }
        Op::Syscall(nr, args) => Op::Syscall(f(*nr), args.iter().map(|&v| f(v)).collect()),
        Op::IsaRaw(id, args) => Op::IsaRaw(*id, args.iter().map(|&v| f(v)).collect()),
    }
}

pub fn term_map_vars<F: FnMut(VarId) -> VarId>(term: &Term, mut f: F) -> Term {
    match term {
        Term::Br(tgt, args) => Term::Br(*tgt, args.iter().map(|&v| f(v)).collect()),
        Term::CondBr(c, tb, ta, eb, ea) => Term::CondBr(
            f(*c),
            *tb,
            ta.iter().map(|&v| f(v)).collect(),
            *eb,
            ea.iter().map(|&v| f(v)).collect(),
        ),
        Term::Switch(scrut, arms, def_tgt) => Term::Switch(
            f(*scrut),
            arms.iter()
                .map(|(b, args)| (*b, args.iter().map(|&v| f(v)).collect()))
                .collect(),
            def_tgt
                .as_ref()
                .map(|(b, args)| (*b, args.iter().map(|&v| f(v)).collect())),
        ),
        Term::Ret(vals) => Term::Ret(vals.iter().map(|&v| f(v)).collect()),
        Term::TailCall(sym, cc, args) => {
            Term::TailCall(*sym, *cc, args.iter().map(|&v| f(v)).collect())
        }
        Term::TailCallInd(tgt, cc, args) => {
            Term::TailCallInd(f(*tgt), *cc, args.iter().map(|&v| f(v)).collect())
        }
        Term::Unreachable => Term::Unreachable,
    }
}

pub fn op_remap_vars_m<F: FnMut(VarId) -> Option<VarId>>(op: &Op, mut f: F) -> Option<Op> {
    let map_list = |xs: &[VarId], f: &mut F| -> Option<Vec<VarId>> {
        xs.iter().map(|&v| f(v)).collect()
    };
    Some(match op {
        Op::Pure(pop, args) => Op::Pure(pop.clone(), map_list(args, &mut f)?),
        Op::Undef(ty) => Op::Undef(*ty),
        Op::Assert(c) => Op::Assert(f(*c)?),
        Op::Load(w, a) => Op::Load(*w, f(*a)?),
        Op::Store(w, a, v) => Op::Store(*w, f(*a)?, f(*v)?),
        Op::LoadAtm(w, ord, a) => Op::LoadAtm(*w, *ord, f(*a)?),
        Op::StoreAtm(w, ord, a, v) => Op::StoreAtm(*w, *ord, f(*a)?, f(*v)?),
        Op::RmwAtm(rop, w, ord, a, v) => Op::RmwAtm(*rop, *w, *ord, f(*a)?, f(*v)?),
        Op::CasAtm(w, os, of, a, e, d) => Op::CasAtm(*w, *os, *of, f(*a)?, f(*e)?, f(*d)?),
        Op::StoreExcl(w, ord, a, v) => Op::StoreExcl(*w, *ord, f(*a)?, f(*v)?),
        Op::Call(sym, cc, args) => Op::Call(*sym, *cc, map_list(args, &mut f)?),
        Op::CallInd(tgt, cc, args) => Op::CallInd(f(*tgt)?, *cc, map_list(args, &mut f)?),
        Op::Syscall(nr, args) => Op::Syscall(f(*nr)?, map_list(args, &mut f)?),
        Op::IsaRaw(id, args) => Op::IsaRaw(*id, map_list(args, &mut f)?),
    })
}

pub fn term_remap_vars_m<F: FnMut(VarId) -> Option<VarId>>(term: &Term, mut f: F) -> Option<Term> {
    let map_list = |xs: &[VarId], f: &mut F| -> Option<Vec<VarId>> {
        xs.iter().map(|&v| f(v)).collect()
    };
    Some(match term {
        Term::Br(tgt, args) => Term::Br(*tgt, map_list(args, &mut f)?),
        Term::CondBr(c, tb, ta, eb, ea) => Term::CondBr(
            f(*c)?,
            *tb,
            map_list(ta, &mut f)?,
            *eb,
            map_list(ea, &mut f)?,
        ),
        Term::Switch(scrut, arms, def_tgt) => {
            let s = f(*scrut)?;
            let mut new_arms = Vec::with_capacity(arms.len());
            for (b, args) in arms {
                new_arms.push((*b, map_list(args, &mut f)?));
            }
            let new_def = match def_tgt {
                None => None,
                Some((b, args)) => Some((*b, map_list(args, &mut f)?)),
            };
            Term::Switch(s, new_arms, new_def)
        }
        Term::Ret(vals) => Term::Ret(map_list(vals, &mut f)?),
        Term::TailCall(sym, cc, args) => Term::TailCall(*sym, *cc, map_list(args, &mut f)?),
        Term::TailCallInd(tgt, cc, args) => {
            Term::TailCallInd(f(*tgt)?, *cc, map_list(args, &mut f)?)
        }
        Term::Unreachable => Term::Unreachable,
    })
}

pub fn op_used_vars(op: &Op) -> Vec<VarId> {
    match op {
        Op::Pure(_, args) | Op::Call(_, _, args) | Op::IsaRaw(_, args) => args.clone(),
        Op::Undef(_) => Vec::new(),
        Op::Assert(c) | Op::Load(_, c) | Op::LoadAtm(_, _, c) => vec![*c],
        Op::Store(_, a, v)
        | Op::StoreAtm(_, _, a, v)
        | Op::RmwAtm(_, _, _, a, v)
        | Op::StoreExcl(_, _, a, v) => vec![*a, *v],
        Op::CasAtm(_, _, _, a, e, d) => vec![*a, *e, *d],
        Op::CallInd(t, _, args) | Op::Syscall(t, args) => {
            let mut out = Vec::with_capacity(1 + args.len());
            out.push(*t);
            out.extend_from_slice(args);
            out
        }
    }
}

pub fn term_used_vars(term: &Term) -> Vec<VarId> {
    match term {
        Term::Br(_, args) | Term::Ret(args) | Term::TailCall(_, _, args) => args.clone(),
        Term::CondBr(c, _, ta, _, ea) => {
            let mut out = Vec::with_capacity(1 + ta.len() + ea.len());
            out.push(*c);
            out.extend_from_slice(ta);
            out.extend_from_slice(ea);
            out
        }
        Term::Switch(s, arms, def_tgt) => {
            let mut out = vec![*s];
            for (_, args) in arms {
                out.extend_from_slice(args);
            }
            if let Some((_, args)) = def_tgt {
                out.extend_from_slice(args);
            }
            out
        }
        Term::TailCallInd(t, _, args) => {
            let mut out = Vec::with_capacity(1 + args.len());
            out.push(*t);
            out.extend_from_slice(args);
            out
        }
        Term::Unreachable => Vec::new(),
    }
}

// ============================================================================
// Symbolic Fact Table (`L2/Base.lean`)
// ============================================================================

#[derive(Debug, Clone)]
enum Fact {
    Unknown,
    HasTy(Ty),
    PureOp(CorePureOp, Vec<VarId>),
    AliasOf(VarId),
}

/// Front-indexed De Bruijn fact stack backed by a `Vec` (most recent entry at back).
#[derive(Debug, Clone, Default)]
struct FactStack(Vec<Fact>);

impl FactStack {
    fn new() -> Self {
        Self(Vec::new())
    }

    #[inline]
    fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    fn get(&self, idx: VarId) -> Option<&Fact> {
        let len = self.0.len();
        if idx < len {
            Some(&self.0[len - 1 - idx])
        } else {
            None
        }
    }

    #[inline]
    fn push(&mut self, fact: Fact) {
        self.0.push(fact);
    }

    #[inline]
    fn clear(&mut self) {
        self.0.clear();
    }

    fn resolve_alias(&self, mut v: VarId) -> VarId {
        for _ in 0..self.len() {
            match self.get(v) {
                Some(Fact::AliasOf(rel_var)) => v = rel_var + (v + 1),
                _ => break,
            }
        }
        v
    }

    fn resolve_pure_op(&self, v: VarId) -> Option<(CorePureOp, Vec<VarId>)> {
        let v1 = self.resolve_alias(v);
        match self.get(v1) {
            Some(Fact::PureOp(pop, rel_args)) => {
                let abs_args = rel_args.iter().map(|&r| r + (v1 + 1)).collect();
                Some((pop.clone(), abs_args))
            }
            _ => None,
        }
    }

    fn known_ty(&self, v: VarId) -> Option<Ty> {
        let v1 = self.resolve_alias(v);
        match self.get(v1) {
            Some(Fact::HasTy(ty)) => Some(*ty),
            Some(Fact::PureOp(pop, _)) => Some(pop.ret_ty()),
            _ => None,
        }
    }

    #[inline]
    fn is_known_ty(&self, v: VarId, ty: Ty) -> bool {
        self.known_ty(v) == Some(ty)
    }

    fn step_op(&mut self, op: &Op) {
        match op {
            Op::Pure(pop, args) => self.push(Fact::PureOp(pop.clone(), args.clone())),
            Op::Undef(ty) => self.push(Fact::HasTy(*ty)),
            Op::Assert(_) | Op::Store(..) | Op::StoreAtm(..) => {}
            Op::Load(w, _)
            | Op::LoadAtm(w, _, _)
            | Op::RmwAtm(_, w, _, _, _)
            | Op::CasAtm(w, _, _, _, _, _) => self.push(Fact::HasTy(w.to_ty())),
            Op::StoreExcl(..) => self.push(Fact::HasTy(Ty::Bool)),
            Op::Syscall(..) => self.push(Fact::Unknown),
            Op::Call(..) | Op::CallInd(..) | Op::IsaRaw(..) => self.clear(),
        }
    }
}

fn rewrite_block_with_facts<FS, FT>(step: &mut FS, step_term: &mut FT, blk: &V4Block) -> V4Block
where
    FS: FnMut(&mut FactStack, &Op) -> Op,
    FT: FnMut(&FactStack, &Term) -> Term,
{
    let mut st = FactStack::new();
    let mut ops_out = Vec::with_capacity(blk.ops.len());
    for op in &blk.ops {
        let op_prime = step(&mut st, op);
        ops_out.push(op_prime);
    }
    let term_out = step_term(&st, &blk.term);
    V4Block {
        params: blk.params.clone(),
        ops: ops_out,
        term: term_out,
    }
}

fn rewrite_fn_with_facts<FS, FT>(mut step: FS, mut step_term: FT, fn1: &V4Fn) -> V4Fn
where
    FS: FnMut(&mut FactStack, &Op) -> Op,
    FT: FnMut(&FactStack, &Term) -> Term,
{
    V4Fn {
        cc: fn1.cc,
        entry: fn1.entry,
        allocas: fn1.allocas.clone(),
        blocks: fn1
            .blocks
            .iter()
            .map(|b| rewrite_block_with_facts(&mut step, &mut step_term, b))
            .collect(),
    }
}

// ============================================================================
// Pass 1: `explodedFlagCmpFusion` (`L2/ExplodedFlags.lean`)
// ============================================================================

fn is_const_zero(w: W, st: &FactStack, v: VarId) -> bool {
    matches!(
        st.resolve_pure_op(v),
        Some((CorePureOp::Const(w_prime, 0), ref args)) if w_prime == w && args.is_empty()
    )
}

fn is_const_false(st: &FactStack, v: VarId) -> bool {
    matches!(
        st.resolve_pure_op(v),
        Some((CorePureOp::ConstBool(false), ref args)) if args.is_empty()
    )
}

fn match_sub(w: W, st: &FactStack, v: VarId) -> Option<(VarId, VarId)> {
    match st.resolve_pure_op(v) {
        Some((CorePureOp::Bin(BinOp::Sub, w_prime), args)) if w_prime == w && args.len() == 2 => {
            Some((args[0], args[1]))
        }
        _ => None,
    }
}

fn match_sub_zero_pair(w: W, st: &FactStack, x: VarId, y: VarId) -> Option<(VarId, VarId)> {
    if let Some((a, b)) = match_sub(w, st, x) {
        if is_const_zero(w, st, y) {
            return Some((a, b));
        }
        return None;
    }
    if is_const_zero(w, st, x) {
        return match_sub(w, st, y);
    }
    None
}

fn match_sub_slt_zero(st: &FactStack, v: VarId) -> Option<(W, VarId, VarId)> {
    let (pop, args) = st.resolve_pure_op(v)?;
    if let CorePureOp::Cmp(CmpPred::Slt, w) = pop {
        if args.len() == 2 && is_const_zero(w, st, args[1]) {
            let (a, b) = match_sub(w, st, args[0])?;
            return Some((w, a, b));
        }
    }
    None
}

#[inline]
fn same_unordered_pair(w1: W, w2: W, a1: VarId, b1: VarId, a2: VarId, b2: VarId) -> bool {
    w1 == w2 && ((a1 == a2 && b1 == b2) || (a1 == b2 && b1 == a2))
}

fn match_or_cmp_ordered(
    st: &FactStack,
    lt_var: VarId,
    eq_var: VarId,
) -> Option<(CorePureOp, Vec<VarId>)> {
    let (p1, a1s) = st.resolve_pure_op(lt_var)?;
    let (p2, a2s) = st.resolve_pure_op(eq_var)?;
    if a1s.len() != 2 || a2s.len() != 2 {
        return None;
    }
    match (p1, p2) {
        (CorePureOp::Cmp(CmpPred::Ult, w1), CorePureOp::Cmp(CmpPred::Eq, w2))
            if same_unordered_pair(w1, w2, a1s[0], a1s[1], a2s[0], a2s[1]) =>
        {
            Some((CorePureOp::Cmp(CmpPred::Ule, w1), vec![a1s[0], a1s[1]]))
        }
        (CorePureOp::Cmp(CmpPred::Slt, w1), CorePureOp::Cmp(CmpPred::Eq, w2))
            if same_unordered_pair(w1, w2, a1s[0], a1s[1], a2s[0], a2s[1]) =>
        {
            Some((CorePureOp::Cmp(CmpPred::Sle, w1), vec![a1s[0], a1s[1]]))
        }
        _ => None,
    }
}

fn match_and_cmp_ordered(
    st: &FactStack,
    ge_var: VarId,
    ne_var: VarId,
) -> Option<(CorePureOp, Vec<VarId>)> {
    let (p1, a1s) = st.resolve_pure_op(ge_var)?;
    let (p2, a2s) = st.resolve_pure_op(ne_var)?;
    if a1s.len() != 2 || a2s.len() != 2 {
        return None;
    }
    match (p1, p2) {
        (CorePureOp::Cmp(CmpPred::Uge, w1), CorePureOp::Cmp(CmpPred::Ne, w2))
            if same_unordered_pair(w1, w2, a1s[0], a1s[1], a2s[0], a2s[1]) =>
        {
            Some((CorePureOp::Cmp(CmpPred::Ugt, w1), vec![a1s[0], a1s[1]]))
        }
        (CorePureOp::Cmp(CmpPred::Sge, w1), CorePureOp::Cmp(CmpPred::Ne, w2))
            if same_unordered_pair(w1, w2, a1s[0], a1s[1], a2s[0], a2s[1]) =>
        {
            Some((CorePureOp::Cmp(CmpPred::Sgt, w1), vec![a1s[0], a1s[1]]))
        }
        _ => None,
    }
}

fn match_xor_slt_ordered(
    st: &FactStack,
    n_var: VarId,
    v_var: VarId,
) -> Option<(CorePureOp, Vec<VarId>)> {
    let (w1, a1, b1) = match_sub_slt_zero(st, n_var)?;
    let (p2, a2s) = st.resolve_pure_op(v_var)?;
    if let CorePureOp::Ovf(OvfPred::SubS, w2) = p2 {
        if a2s.len() == 2 && w1 == w2 && a1 == a2s[0] && b1 == a2s[1] {
            return Some((CorePureOp::Cmp(CmpPred::Slt, w1), vec![a1, b1]));
        }
    }
    None
}

fn fold_carry_false(pop: &CorePureOp) -> Option<CorePureOp> {
    match *pop {
        CorePureOp::Adc(w) => Some(CorePureOp::Bin(BinOp::Add, w)),
        CorePureOp::AdcCarry(w) => Some(CorePureOp::Ovf(OvfPred::AddU, w)),
        CorePureOp::AdcOvf(w) => Some(CorePureOp::Ovf(OvfPred::AddS, w)),
        CorePureOp::Sbb(w) => Some(CorePureOp::Bin(BinOp::Sub, w)),
        CorePureOp::SbbBorrow(w) => Some(CorePureOp::Cmp(CmpPred::Ult, w)),
        CorePureOp::SbbOvf(w) => Some(CorePureOp::Ovf(OvfPred::SubS, w)),
        _ => None,
    }
}

fn rewrite_exploded_pure_op(
    st: &FactStack,
    pop: &CorePureOp,
    args: &[VarId],
) -> Option<(CorePureOp, Vec<VarId>)> {
    match (pop, args) {
        (CorePureOp::BoolNot, &[x]) => match st.resolve_pure_op(x) {
            Some((CorePureOp::Cmp(p, w), inner)) if inner.len() == 2 => {
                Some((CorePureOp::Cmp(p.invert(), w), inner))
            }
            Some((CorePureOp::ConstBool(b), inner)) if inner.is_empty() => {
                Some((CorePureOp::ConstBool(!b), Vec::new()))
            }
            Some((CorePureOp::Ovf(OvfPred::SubU, w), inner)) if inner.len() == 2 => {
                Some((CorePureOp::Cmp(CmpPred::Uge, w), inner))
            }
            _ => None,
        },
        (CorePureOp::Ovf(OvfPred::SubU, w), &[a, b]) => {
            Some((CorePureOp::Cmp(CmpPred::Ult, *w), vec![a, b]))
        }
        (CorePureOp::Cmp(CmpPred::Eq, w), &[x, y]) => {
            match_sub_zero_pair(*w, st, x, y).map(|(a, b)| (CorePureOp::Cmp(CmpPred::Eq, *w), vec![a, b]))
        }
        (CorePureOp::Cmp(CmpPred::Ne, w), &[x, y]) => {
            match_sub_zero_pair(*w, st, x, y).map(|(a, b)| (CorePureOp::Cmp(CmpPred::Ne, *w), vec![a, b]))
        }
        (CorePureOp::BoolOr, &[x, y]) => {
            match_or_cmp_ordered(st, x, y).or_else(|| match_or_cmp_ordered(st, y, x))
        }
        (CorePureOp::BoolAnd, &[x, y]) => {
            match_and_cmp_ordered(st, x, y).or_else(|| match_and_cmp_ordered(st, y, x))
        }
        (CorePureOp::BoolXor, &[x, y]) => {
            match_xor_slt_ordered(st, x, y).or_else(|| match_xor_slt_ordered(st, y, x))
        }
        (p, &[a, b, c]) => {
            if is_const_false(st, c) {
                fold_carry_false(p).map(|p_prime| (p_prime, vec![a, b]))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn match_double_not_alias(st: &FactStack, pop: &CorePureOp, args: &[VarId]) -> Option<VarId> {
    if !matches!(pop, CorePureOp::BoolNot) || args.len() != 1 {
        return None;
    }
    let (inner_pop, inner_args) = st.resolve_pure_op(args[0])?;
    if matches!(inner_pop, CorePureOp::BoolNot)
        && inner_args.len() == 1
        && st.known_ty(inner_args[0]) == Some(Ty::Bool)
    {
        Some(inner_args[0])
    } else {
        None
    }
}

fn step_exploded_flags(st: &mut FactStack, op: &Op) -> Op {
    let op1 = op_map_vars(op, |v| st.resolve_alias(v));
    if let Op::Pure(ref pop, ref args) = op1 {
        if let Some((pop_prime, args_prime)) = rewrite_exploded_pure_op(st, pop, args) {
            let op_out = Op::Pure(pop_prime.clone(), args_prime.clone());
            st.push(Fact::PureOp(pop_prime, args_prime));
            return op_out;
        }
        if let Some(y) = match_double_not_alias(st, pop, args) {
            st.push(Fact::AliasOf(y));
            return op1;
        }
    }
    st.step_op(&op1);
    op1
}

fn step_exploded_flags_term(lm: LeakModel, st: &FactStack, term: &Term) -> Term {
    let t1 = term_map_vars(term, |v| st.resolve_alias(v));
    if lm == LeakModel::Traced {
        return t1;
    }
    if let Term::CondBr(cond, t_blk, ref t_args, e_blk, ref e_args) = t1 {
        if t_blk == e_blk && t_args == e_args {
            return Term::Br(t_blk, t_args.clone());
        }
        match st.resolve_pure_op(cond) {
            Some((CorePureOp::ConstBool(true), ref args)) if args.is_empty() => {
                return Term::Br(t_blk, t_args.clone());
            }
            Some((CorePureOp::ConstBool(false), ref args)) if args.is_empty() => {
                return Term::Br(e_blk, e_args.clone());
            }
            Some((CorePureOp::BoolNot, ref args)) if args.len() == 1 => {
                return Term::CondBr(args[0], e_blk, e_args.clone(), t_blk, t_args.clone());
            }
            _ => {}
        }
    }
    t1
}

pub fn exploded_flags_block(lm: LeakModel, blk: &V4Block) -> V4Block {
    rewrite_block_with_facts(
        &mut step_exploded_flags,
        &mut |st, t| step_exploded_flags_term(lm, st, t),
        blk,
    )
}

pub fn exploded_flags_pass(lm: LeakModel, fn1: &V4Fn) -> V4Fn {
    rewrite_fn_with_facts(
        step_exploded_flags,
        |st, t| step_exploded_flags_term(lm, st, t),
        fn1,
    )
}

// ============================================================================
// Pass 2: `partialRegInsertFold` (`L2/PartialReg.lean`)
// ============================================================================

fn fold_and_mask(st: &FactStack, w: W, x: VarId, m: VarId) -> Option<(Op, Fact)> {
    let (CorePureOp::Const(wm, mask_val), _) = st.resolve_pure_op(m)? else {
        return None;
    };
    if wm != w {
        return None;
    }
    let mask = mask_val & w.mask();
    match st.resolve_pure_op(x)? {
        (CorePureOp::Zext(src, w_prime), args) if args.len() == 1 => {
            if w_prime == w && src.bits() <= w.bits() && mask == (low_mask(src.bits()) & w.mask()) {
                Some((
                    Op::Pure(CorePureOp::Zext(w, w), vec![x]),
                    Fact::AliasOf(x),
                ))
            } else {
                None
            }
        }
        (CorePureOp::InsertBits(w_prime, 0, k), args) if args.len() == 2 => {
            if w_prime == w && k <= w.bits() && mask == (low_mask(k) & w.mask()) {
                let pop = CorePureOp::Bin(BinOp::And, w);
                let out_args = vec![args[1], m];
                Some((
                    Op::Pure(pop.clone(), out_args.clone()),
                    Fact::PureOp(pop, out_args),
                ))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn fold_trunc_insert_bits(st: &FactStack, src_w: W, dst_w: W, x: VarId) -> Option<(Op, Fact)> {
    let (CorePureOp::InsertBits(w, 0, k), args) = st.resolve_pure_op(x)? else {
        return None;
    };
    if args.len() != 2 || w != src_w || dst_w.bits() > k || k > w.bits() {
        return None;
    }
    let ins = args[1];
    if let Some((CorePureOp::Zext(s_w, w_prime), ins_args)) = st.resolve_pure_op(ins) {
        if ins_args.len() == 1
            && w_prime == src_w
            && s_w == dst_w
            && st.is_known_ty(ins_args[0], Ty::Int(dst_w))
        {
            let orig = ins_args[0];
            return Some((
                Op::Pure(CorePureOp::Zext(dst_w, dst_w), vec![orig]),
                Fact::AliasOf(orig),
            ));
        }
    }
    let pop = CorePureOp::Trunc(src_w, dst_w);
    Some((
        Op::Pure(pop.clone(), vec![ins]),
        Fact::PureOp(pop, vec![ins]),
    ))
}

fn rewrite_trunc_pure(st: &FactStack, src_w: W, dst_w: W, x: VarId) -> Option<(Op, Fact)> {
    if let Some(res) = fold_trunc_insert_bits(st, src_w, dst_w, x) {
        return Some(res);
    }
    if src_w == dst_w && st.is_known_ty(x, Ty::Int(dst_w)) {
        return Some((
            Op::Pure(CorePureOp::Trunc(dst_w, dst_w), vec![x]),
            Fact::AliasOf(x),
        ));
    }
    match st.resolve_pure_op(x)? {
        (CorePureOp::Zext(src, mid_prime), args) if args.len() == 1 => {
            if mid_prime != src_w || src.bits() > src_w.bits() {
                return None;
            }
            let orig = args[0];
            if dst_w == src && st.is_known_ty(orig, Ty::Int(src)) {
                Some((
                    Op::Pure(CorePureOp::Zext(src, src), vec![orig]),
                    Fact::AliasOf(orig),
                ))
            } else if dst_w.bits() <= src.bits() {
                let pop = CorePureOp::Trunc(src, dst_w);
                Some((
                    Op::Pure(pop.clone(), vec![orig]),
                    Fact::PureOp(pop, vec![orig]),
                ))
            } else if src.bits() <= dst_w.bits() && dst_w.bits() <= src_w.bits() {
                let pop = CorePureOp::Zext(src, dst_w);
                Some((
                    Op::Pure(pop.clone(), vec![orig]),
                    Fact::PureOp(pop, vec![orig]),
                ))
            } else {
                None
            }
        }
        (CorePureOp::Sext(src, mid_prime), args) if args.len() == 1 => {
            if mid_prime != src_w || src.bits() > src_w.bits() {
                return None;
            }
            let orig = args[0];
            if dst_w == src && st.is_known_ty(orig, Ty::Int(src)) {
                // Intentionally emits `Zext`, matching Lean `PartialReg.lean`.
                Some((
                    Op::Pure(CorePureOp::Zext(src, src), vec![orig]),
                    Fact::AliasOf(orig),
                ))
            } else if dst_w.bits() <= src.bits() {
                let pop = CorePureOp::Trunc(src, dst_w);
                Some((
                    Op::Pure(pop.clone(), vec![orig]),
                    Fact::PureOp(pop, vec![orig]),
                ))
            } else if src.bits() <= dst_w.bits() && dst_w.bits() <= src_w.bits() {
                let pop = CorePureOp::Sext(src, dst_w);
                Some((
                    Op::Pure(pop.clone(), vec![orig]),
                    Fact::PureOp(pop, vec![orig]),
                ))
            } else {
                None
            }
        }
        (CorePureOp::Trunc(src, mid_prime), args) if args.len() == 1 => {
            if mid_prime == src_w && dst_w.bits() <= src_w.bits() && src_w.bits() <= src.bits() {
                let orig = args[0];
                let pop = CorePureOp::Trunc(src, dst_w);
                Some((
                    Op::Pure(pop.clone(), vec![orig]),
                    Fact::PureOp(pop, vec![orig]),
                ))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn rewrite_partial_reg_pure(
    st: &FactStack,
    pop: &CorePureOp,
    args: &[VarId],
) -> Option<(Op, Fact)> {
    match (pop, args) {
        (CorePureOp::Trunc(src_w, dst_w), &[x]) => rewrite_trunc_pure(st, *src_w, *dst_w, x),
        (CorePureOp::Zext(mid, dst), &[x]) => {
            if mid == dst && st.is_known_ty(x, Ty::Int(*dst)) {
                Some((
                    Op::Pure(CorePureOp::Zext(*dst, *dst), vec![x]),
                    Fact::AliasOf(x),
                ))
            } else if let Some((CorePureOp::Zext(src, mid_prime), inner)) = st.resolve_pure_op(x) {
                if inner.len() == 1
                    && mid_prime == *mid
                    && src.bits() <= mid.bits()
                    && mid.bits() <= dst.bits()
                {
                    let pop_out = CorePureOp::Zext(src, *dst);
                    Some((
                        Op::Pure(pop_out.clone(), inner.clone()),
                        Fact::PureOp(pop_out, inner),
                    ))
                } else {
                    None
                }
            } else {
                None
            }
        }
        (CorePureOp::Sext(mid, dst), &[x]) => {
            if mid == dst && st.is_known_ty(x, Ty::Int(*dst)) {
                Some((
                    Op::Pure(CorePureOp::Sext(*dst, *dst), vec![x]),
                    Fact::AliasOf(x),
                ))
            } else if let Some((CorePureOp::Sext(src, mid_prime), inner)) = st.resolve_pure_op(x) {
                if inner.len() == 1
                    && mid_prime == *mid
                    && src.bits() <= mid.bits()
                    && mid.bits() <= dst.bits()
                {
                    let pop_out = CorePureOp::Sext(src, *dst);
                    Some((
                        Op::Pure(pop_out.clone(), inner.clone()),
                        Fact::PureOp(pop_out, inner),
                    ))
                } else {
                    None
                }
            } else {
                None
            }
        }
        (CorePureOp::InsertBits(w, lo, width), &[base, src]) => {
            if *lo == 0 && *width == w.bits() && st.is_known_ty(src, Ty::Int(*w)) {
                Some((
                    Op::Pure(CorePureOp::Zext(*w, *w), vec![src]),
                    Fact::AliasOf(src),
                ))
            } else if *width == 0 && st.is_known_ty(base, Ty::Int(*w)) {
                Some((
                    Op::Pure(CorePureOp::Zext(*w, *w), vec![base]),
                    Fact::AliasOf(base),
                ))
            } else if lo + width <= w.bits() {
                if let Some((CorePureOp::InsertBits(w_p, lo_p, width_p), inner)) =
                    st.resolve_pure_op(base)
                {
                    if inner.len() == 2 && w_p == *w && lo_p == *lo && width_p == *width {
                        let pop_out = CorePureOp::InsertBits(*w, *lo, *width);
                        let out_args = vec![inner[0], src];
                        return Some((
                            Op::Pure(pop_out.clone(), out_args.clone()),
                            Fact::PureOp(pop_out, out_args),
                        ));
                    }
                }
                None
            } else {
                None
            }
        }
        (CorePureOp::Bin(BinOp::And, w), &[a, b]) => {
            fold_and_mask(st, *w, a, b).or_else(|| fold_and_mask(st, *w, b, a))
        }
        _ => None,
    }
}

fn step_partial_reg(st: &mut FactStack, op: &Op) -> Op {
    let op1 = op_map_vars(op, |v| st.resolve_alias(v));
    if let Op::Pure(ref pop, ref args) = op1 {
        if let Some((op_prime, fact)) = rewrite_partial_reg_pure(st, pop, args) {
            st.push(fact);
            return op_prime;
        }
    }
    st.step_op(&op1);
    op1
}

pub fn partial_reg_block(blk: &V4Block) -> V4Block {
    rewrite_block_with_facts(
        &mut step_partial_reg,
        &mut |st, t| term_map_vars(t, |v| st.resolve_alias(v)),
        blk,
    )
}

pub fn partial_reg_pass(fn1: &V4Fn) -> V4Fn {
    rewrite_fn_with_facts(
        step_partial_reg,
        |st, t| term_map_vars(t, |v| st.resolve_alias(v)),
        fn1,
    )
}

// ============================================================================
// Pass 3: `rodataConstFold` (`L2/Rodata.lean`)
// ============================================================================

fn fn_has_syscall(fn1: &V4Fn) -> bool {
    fn1.blocks
        .iter()
        .any(|b| b.ops.iter().any(|op| matches!(op, Op::Syscall(..))))
}

fn resolve_sym_addr_aux(st: &FactStack, fuel: usize, v: VarId) -> Option<(SymId, i128)> {
    if fuel == 0 {
        return None;
    }
    match st.resolve_pure_op(v)? {
        (CorePureOp::SymAddr(sym, addend), args) if args.is_empty() => Some((sym, addend as i128)),
        (CorePureOp::Bin(BinOp::Add, W::W64), args) if args.len() == 2 => {
            if let Some((CorePureOp::Const(W::W64, c), c_args)) = st.resolve_pure_op(args[1]) {
                if c_args.is_empty() {
                    if let Some((sym, a)) = resolve_sym_addr_aux(st, fuel - 1, args[0]) {
                        return Some((sym, a + (c as i64 as i128)));
                    }
                }
            }
            if let Some((CorePureOp::Const(W::W64, c), c_args)) = st.resolve_pure_op(args[0]) {
                if c_args.is_empty() {
                    if let Some((sym, a)) = resolve_sym_addr_aux(st, fuel - 1, args[1]) {
                        return Some((sym, a + (c as i64 as i128)));
                    }
                }
            }
            None
        }
        (CorePureOp::Bin(BinOp::Sub, W::W64), args) if args.len() == 2 => {
            if let Some((CorePureOp::Const(W::W64, c), c_args)) = st.resolve_pure_op(args[1]) {
                if c_args.is_empty() {
                    if let Some((sym, a)) = resolve_sym_addr_aux(st, fuel - 1, args[0]) {
                        return Some((sym, a - (c as i64 as i128)));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn rodata_lookup<'a>(ro: &'a [RodataEntry], sym: SymId, addend: i128, w: MemW) -> Option<&'a [u8]> {
    for e in ro {
        let e_addend = e.addend as i128;
        if e.sym == sym && e_addend <= addend {
            let off = (addend - e_addend) as usize;
            if off.saturating_add(w.bytes()) <= e.bytes.len() {
                return Some(&e.bytes[off..off + w.bytes()]);
            }
        }
    }
    None
}

fn const_op_of_bytes(w: MemW, bs: &[u8]) -> CorePureOp {
    match w {
        MemW::W8 => CorePureOp::Const(W::W8, bs[0] as u64),
        MemW::W16 => CorePureOp::Const(W::W16, u16::from_le_bytes([bs[0], bs[1]]) as u64),
        MemW::W32 => CorePureOp::Const(
            W::W32,
            u32::from_le_bytes([bs[0], bs[1], bs[2], bs[3]]) as u64,
        ),
        MemW::W64 => CorePureOp::Const(
            W::W64,
            u64::from_le_bytes([bs[0], bs[1], bs[2], bs[3], bs[4], bs[5], bs[6], bs[7]]),
        ),
        MemW::W128 => {
            let mut arr = [0u8; 16];
            arr.copy_from_slice(&bs[..16]);
            CorePureOp::Const128(u128::from_le_bytes(arr))
        }
    }
}

fn rodata_step_op(ro: &[RodataEntry], st: &mut FactStack, op: &Op) -> Op {
    if let Op::Load(w, addr) = *op {
        if let Some((sym, addend)) = resolve_sym_addr_aux(st, st.len() + 1, addr) {
            if let Some(bs) = rodata_lookup(ro, sym, addend, w) {
                let pop = const_op_of_bytes(w, bs);
                st.push(Fact::PureOp(pop.clone(), Vec::new()));
                return Op::Pure(pop, Vec::new());
            }
        }
    }
    st.step_op(op);
    op.clone()
}

pub fn rodata_block(lm: LeakModel, ro: &[RodataEntry], blk: &V4Block) -> V4Block {
    if lm == LeakModel::Traced || ro.is_empty() {
        return blk.clone();
    }
    rewrite_block_with_facts(
        &mut |st, op| rodata_step_op(ro, st, op),
        &mut |_, t| t.clone(),
        blk,
    )
}

pub fn rodata_pass(lm: LeakModel, ro: &[RodataEntry], fn1: &V4Fn) -> V4Fn {
    if lm == LeakModel::Traced || ro.is_empty() || fn_has_syscall(fn1) {
        return fn1.clone();
    }
    rewrite_fn_with_facts(
        |st, op| rodata_step_op(ro, st, op),
        |_, t| t.clone(),
        fn1,
    )
}

// ============================================================================
// Pass 4: `algebraicSimplify` (`L2/Algebraic.lean`)
// ============================================================================

fn resolve_const_bool(st: &FactStack, v: VarId) -> Option<bool> {
    match st.resolve_pure_op(v) {
        Some((CorePureOp::ConstBool(b), args)) if args.is_empty() => Some(b),
        _ => None,
    }
}

fn resolve_const_int(st: &FactStack, w: W, v: VarId) -> Option<u64> {
    match st.resolve_pure_op(v) {
        Some((CorePureOp::Const(w_prime, c), args)) if w_prime == w && args.is_empty() => {
            Some(c & w.mask())
        }
        _ => None,
    }
}

enum PureSimplifyResult {
    Replace(CorePureOp, Vec<VarId>),
    Alias(VarId),
    Keep,
}

fn simplify_bin_op_alg(st: &FactStack, bop: BinOp, w: W, x: VarId, y: VarId) -> PureSimplifyResult {
    let cx = resolve_const_int(st, w, x);
    let cy = resolve_const_int(st, w, y);
    let ty = Ty::Int(w);
    match bop {
        BinOp::Add => {
            if cy == Some(0) && st.is_known_ty(x, ty) {
                PureSimplifyResult::Alias(x)
            } else if cx == Some(0) && st.is_known_ty(y, ty) {
                PureSimplifyResult::Alias(y)
            } else {
                PureSimplifyResult::Keep
            }
        }
        BinOp::Sub => {
            if x == y {
                PureSimplifyResult::Replace(CorePureOp::Const(w, 0), Vec::new())
            } else if cy == Some(0) && st.is_known_ty(x, ty) {
                PureSimplifyResult::Alias(x)
            } else {
                PureSimplifyResult::Keep
            }
        }
        BinOp::Xor => {
            if x == y {
                PureSimplifyResult::Replace(CorePureOp::Const(w, 0), Vec::new())
            } else if cy == Some(0) && st.is_known_ty(x, ty) {
                PureSimplifyResult::Alias(x)
            } else if cx == Some(0) && st.is_known_ty(y, ty) {
                PureSimplifyResult::Alias(y)
            } else {
                PureSimplifyResult::Keep
            }
        }
        BinOp::And => {
            if cx == Some(0) || cy == Some(0) {
                PureSimplifyResult::Replace(CorePureOp::Const(w, 0), Vec::new())
            } else if x == y && st.is_known_ty(x, ty) {
                PureSimplifyResult::Alias(x)
            } else {
                PureSimplifyResult::Keep
            }
        }
        BinOp::Or => {
            if cy == Some(0) && st.is_known_ty(x, ty) {
                PureSimplifyResult::Alias(x)
            } else if cx == Some(0) && st.is_known_ty(y, ty) {
                PureSimplifyResult::Alias(y)
            } else if x == y && st.is_known_ty(x, ty) {
                PureSimplifyResult::Alias(x)
            } else {
                PureSimplifyResult::Keep
            }
        }
        BinOp::Mul => {
            if cx == Some(0) || cy == Some(0) {
                PureSimplifyResult::Replace(CorePureOp::Const(w, 0), Vec::new())
            } else if cy == Some(1) && st.is_known_ty(x, ty) {
                PureSimplifyResult::Alias(x)
            } else if cx == Some(1) && st.is_known_ty(y, ty) {
                PureSimplifyResult::Alias(y)
            } else {
                PureSimplifyResult::Keep
            }
        }
        _ => PureSimplifyResult::Keep,
    }
}

fn simplify_pure(
    lm: LeakModel,
    st: &FactStack,
    pop: &CorePureOp,
    args: &[VarId],
) -> PureSimplifyResult {
    match (pop, args) {
        (CorePureOp::Select(ty), &[c, t, f]) => {
            if t == f && st.is_known_ty(t, *ty) {
                PureSimplifyResult::Alias(t)
            } else {
                match resolve_const_bool(st, c) {
                    Some(true) if st.is_known_ty(t, *ty) => PureSimplifyResult::Alias(t),
                    Some(false) if st.is_known_ty(f, *ty) => PureSimplifyResult::Alias(f),
                    _ => PureSimplifyResult::Keep,
                }
            }
        }
        (CorePureOp::BoolNot, &[x]) => {
            if let Some(b) = resolve_const_bool(st, x) {
                PureSimplifyResult::Replace(CorePureOp::ConstBool(!b), Vec::new())
            } else if let Some((CorePureOp::BoolNot, inner)) = st.resolve_pure_op(x) {
                if inner.len() == 1 && st.is_known_ty(inner[0], Ty::Bool) {
                    PureSimplifyResult::Alias(st.resolve_alias(inner[0]))
                } else {
                    PureSimplifyResult::Keep
                }
            } else {
                PureSimplifyResult::Keep
            }
        }
        (CorePureOp::BoolAnd, &[x, y]) => {
            match (resolve_const_bool(st, x), resolve_const_bool(st, y)) {
                (Some(a), Some(b)) => {
                    PureSimplifyResult::Replace(CorePureOp::ConstBool(a && b), Vec::new())
                }
                (Some(false), _) | (_, Some(false)) => {
                    PureSimplifyResult::Replace(CorePureOp::ConstBool(false), Vec::new())
                }
                (Some(true), None) => {
                    if st.is_known_ty(y, Ty::Bool) {
                        PureSimplifyResult::Alias(y)
                    } else {
                        PureSimplifyResult::Keep
                    }
                }
                (None, Some(true)) => {
                    if st.is_known_ty(x, Ty::Bool) {
                        PureSimplifyResult::Alias(x)
                    } else {
                        PureSimplifyResult::Keep
                    }
                }
                (None, None) => {
                    if x == y && st.is_known_ty(x, Ty::Bool) {
                        PureSimplifyResult::Alias(x)
                    } else {
                        PureSimplifyResult::Keep
                    }
                }
            }
        }
        (CorePureOp::BoolOr, &[x, y]) => {
            match (resolve_const_bool(st, x), resolve_const_bool(st, y)) {
                (Some(a), Some(b)) => {
                    PureSimplifyResult::Replace(CorePureOp::ConstBool(a || b), Vec::new())
                }
                (Some(true), _) | (_, Some(true)) => {
                    PureSimplifyResult::Replace(CorePureOp::ConstBool(true), Vec::new())
                }
                (Some(false), None) => {
                    if st.is_known_ty(y, Ty::Bool) {
                        PureSimplifyResult::Alias(y)
                    } else {
                        PureSimplifyResult::Keep
                    }
                }
                (None, Some(false)) => {
                    if st.is_known_ty(x, Ty::Bool) {
                        PureSimplifyResult::Alias(x)
                    } else {
                        PureSimplifyResult::Keep
                    }
                }
                (None, None) => {
                    if x == y && st.is_known_ty(x, Ty::Bool) {
                        PureSimplifyResult::Alias(x)
                    } else {
                        PureSimplifyResult::Keep
                    }
                }
            }
        }
        (CorePureOp::BoolXor, &[x, y]) => {
            match (resolve_const_bool(st, x), resolve_const_bool(st, y)) {
                (Some(a), Some(b)) => {
                    PureSimplifyResult::Replace(CorePureOp::ConstBool(a != b), Vec::new())
                }
                (Some(false), None) => {
                    if st.is_known_ty(y, Ty::Bool) {
                        PureSimplifyResult::Alias(y)
                    } else {
                        PureSimplifyResult::Keep
                    }
                }
                (None, Some(false)) => {
                    if st.is_known_ty(x, Ty::Bool) {
                        PureSimplifyResult::Alias(x)
                    } else {
                        PureSimplifyResult::Keep
                    }
                }
                (Some(true), None) => PureSimplifyResult::Replace(CorePureOp::BoolNot, vec![y]),
                (None, Some(true)) => PureSimplifyResult::Replace(CorePureOp::BoolNot, vec![x]),
                (None, None) => {
                    if x == y {
                        PureSimplifyResult::Replace(CorePureOp::ConstBool(false), Vec::new())
                    } else {
                        PureSimplifyResult::Keep
                    }
                }
            }
        }
        (CorePureOp::Bin(bop, w), &[x, y]) => {
            if bop.is_div() && lm == LeakModel::Traced {
                return PureSimplifyResult::Keep;
            }
            if let (Some(a), Some(b)) = (resolve_const_int(st, *w, x), resolve_const_int(st, *w, y))
            {
                PureSimplifyResult::Replace(
                    CorePureOp::Const(*w, eval_bin_op(*bop, *w, a, b)),
                    Vec::new(),
                )
            } else {
                simplify_bin_op_alg(st, *bop, *w, x, y)
            }
        }
        (CorePureOp::Un(uop, w), &[x]) => {
            if let Some(a) = resolve_const_int(st, *w, x) {
                PureSimplifyResult::Replace(
                    CorePureOp::Const(*w, eval_un_op(*uop, *w, a)),
                    Vec::new(),
                )
            } else if matches!(uop, UnOp::Neg) {
                if let Some((CorePureOp::Un(UnOp::Neg, w_prime), inner)) = st.resolve_pure_op(x) {
                    if w_prime == *w && inner.len() == 1 && st.is_known_ty(inner[0], Ty::Int(*w)) {
                        return PureSimplifyResult::Alias(st.resolve_alias(inner[0]));
                    }
                }
                PureSimplifyResult::Keep
            } else if matches!(uop, UnOp::Not) {
                if let Some((CorePureOp::Un(UnOp::Not, w_prime), inner)) = st.resolve_pure_op(x) {
                    if w_prime == *w && inner.len() == 1 && st.is_known_ty(inner[0], Ty::Int(*w)) {
                        return PureSimplifyResult::Alias(st.resolve_alias(inner[0]));
                    }
                }
                PureSimplifyResult::Keep
            } else {
                PureSimplifyResult::Keep
            }
        }
        (CorePureOp::Cmp(p, w), &[x, y]) => {
            if let (Some(a), Some(b)) = (resolve_const_int(st, *w, x), resolve_const_int(st, *w, y))
            {
                PureSimplifyResult::Replace(
                    CorePureOp::ConstBool(eval_cmp_pred(*p, *w, a, b)),
                    Vec::new(),
                )
            } else {
                PureSimplifyResult::Keep
            }
        }
        (CorePureOp::Zext(src, dst), &[x]) => {
            if let Some(a) = resolve_const_int(st, *src, x) {
                PureSimplifyResult::Replace(
                    CorePureOp::Const(*dst, zero_extend(a, *src, *dst)),
                    Vec::new(),
                )
            } else {
                PureSimplifyResult::Keep
            }
        }
        (CorePureOp::Sext(src, dst), &[x]) => {
            if let Some(a) = resolve_const_int(st, *src, x) {
                PureSimplifyResult::Replace(
                    CorePureOp::Const(*dst, sign_extend(a, *src, *dst)),
                    Vec::new(),
                )
            } else {
                PureSimplifyResult::Keep
            }
        }
        (CorePureOp::Trunc(src, dst), &[x]) => {
            if let Some(a) = resolve_const_int(st, *src, x) {
                PureSimplifyResult::Replace(
                    CorePureOp::Const(*dst, truncate(a, *src, *dst)),
                    Vec::new(),
                )
            } else {
                PureSimplifyResult::Keep
            }
        }
        _ => PureSimplifyResult::Keep,
    }
}

fn step_algebraic(lm: LeakModel, st: &mut FactStack, op: &Op) -> Op {
    let op1 = op_map_vars(op, |v| st.resolve_alias(v));
    if let Op::Pure(ref pop, ref args) = op1 {
        match simplify_pure(lm, st, pop, args) {
            PureSimplifyResult::Replace(pop_prime, args_prime) => {
                let out = Op::Pure(pop_prime.clone(), args_prime.clone());
                st.push(Fact::PureOp(pop_prime, args_prime));
                return out;
            }
            PureSimplifyResult::Alias(target) => {
                st.push(Fact::AliasOf(target));
                return op1;
            }
            PureSimplifyResult::Keep => {
                st.push(Fact::PureOp(pop.clone(), args.clone()));
                return op1;
            }
        }
    }
    st.step_op(&op1);
    op1
}

pub fn algebraic_block(lm: LeakModel, blk: &V4Block) -> V4Block {
    rewrite_block_with_facts(
        &mut |st, op| step_algebraic(lm, st, op),
        &mut |st, t| term_map_vars(t, |v| st.resolve_alias(v)),
        blk,
    )
}

pub fn algebraic_pass(lm: LeakModel, fn1: &V4Fn) -> V4Fn {
    rewrite_fn_with_facts(
        |st, op| step_algebraic(lm, st, op),
        |st, t| term_map_vars(t, |v| st.resolve_alias(v)),
        fn1,
    )
}

// ============================================================================
// Pass 5: `storeCoalesce` (`L2/StoreCoalesce.lean`)
// ============================================================================

fn count_stores(ops: &[Op]) -> usize {
    ops.iter()
        .filter(|op| matches!(op, Op::Store(..)))
        .count()
}

fn hoist_pure_past_stores(ops: &[Op]) -> Vec<Op> {
    let mut out = Vec::with_capacity(ops.len());
    let mut pending: Vec<(MemW, VarId, VarId)> = Vec::new();
    for op in ops {
        match op {
            Op::Store(w, a, v) => {
                pending.push((*w, *a, *v));
            }
            Op::Pure(pop, args) => {
                out.push(Op::Pure(pop.clone(), args.clone()));
                for item in &mut pending {
                    item.1 += 1;
                    item.2 += 1;
                }
            }
            other => {
                for (w, a, v) in pending.drain(..) {
                    out.push(Op::Store(w, a, v));
                }
                out.push(other.clone());
            }
        }
    }
    for (w, a, v) in pending {
        out.push(Op::Store(w, a, v));
    }
    out
}

#[inline]
fn op_has_fixed_arity(op: &Op) -> bool {
    !matches!(op, Op::Call(..) | Op::CallInd(..) | Op::IsaRaw(..))
}

#[inline]
fn sc_op_push_count(op: &Op) -> usize {
    match op {
        Op::Assert(_)
        | Op::Store(..)
        | Op::StoreAtm(..)
        | Op::Call(..)
        | Op::CallInd(..)
        | Op::IsaRaw(..) => 0,
        Op::Pure(..)
        | Op::Undef(_)
        | Op::Load(..)
        | Op::LoadAtm(..)
        | Op::RmwAtm(..)
        | Op::CasAtm(..)
        | Op::StoreExcl(..)
        | Op::Syscall(..) => 1,
    }
}

fn ops_push_count(ops: &[Op]) -> usize {
    ops.iter().map(sc_op_push_count).sum()
}

#[inline]
fn shift_var(d: usize, k: usize, v: VarId) -> VarId {
    if v < d { v } else { v + k }
}

fn shift_ops(d: usize, k: usize, ops: &[Op]) -> Vec<Op> {
    let mut depth = d;
    let mut out = Vec::with_capacity(ops.len());
    for op in ops {
        out.push(op_map_vars(op, |v| shift_var(depth, k, v)));
        depth += sc_op_push_count(op);
    }
    out
}

fn shift_term(d: usize, k: usize, term: &Term) -> Term {
    term_map_vars(term, |v| shift_var(d, k, v))
}

fn sc_resolve_const(st: &FactStack, w: W, v: VarId) -> Option<u64> {
    match st.resolve_pure_op(v) {
        Some((CorePureOp::Const(w_prime, c), _)) if w_prime == w => Some(c & w.mask()),
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AddrBase {
    Var(VarId),
    Alloca(AllocaId),
    Sym(SymId),
    Zero,
}

fn resolve_addr_offset_aux(st: &FactStack, fuel: usize, v: VarId) -> (AddrBase, u64) {
    if fuel == 0 {
        return (AddrBase::Var(st.resolve_alias(v)), 0);
    }
    let v_prime = st.resolve_alias(v);
    match st.resolve_pure_op(v_prime) {
        Some((CorePureOp::AllocaAddr(slot, off), _)) => (AddrBase::Alloca(slot), off as u64),
        Some((CorePureOp::SymAddr(sym, off), _)) => (AddrBase::Sym(sym), off as u64),
        Some((CorePureOp::Const(W::W64, k), _)) => (AddrBase::Zero, k),
        Some((CorePureOp::Bin(BinOp::Add, W::W64), args)) if args.len() == 2 => {
            if let Some(k) = sc_resolve_const(st, W::W64, args[1]) {
                let (base, off) = resolve_addr_offset_aux(st, fuel - 1, args[0]);
                (base, off.wrapping_add(k))
            } else if let Some(k) = sc_resolve_const(st, W::W64, args[0]) {
                let (base, off) = resolve_addr_offset_aux(st, fuel - 1, args[1]);
                (base, off.wrapping_add(k))
            } else {
                (AddrBase::Var(v_prime), 0)
            }
        }
        Some((CorePureOp::Bin(BinOp::Sub, W::W64), args)) if args.len() == 2 => {
            if let Some(k) = sc_resolve_const(st, W::W64, args[1]) {
                let (base, off) = resolve_addr_offset_aux(st, fuel - 1, args[0]);
                (base, off.wrapping_sub(k))
            } else {
                (AddrBase::Var(v_prime), 0)
            }
        }
        _ => (AddrBase::Var(v_prime), 0),
    }
}

fn resolve_addr_offset(st: &FactStack, v: VarId) -> (AddrBase, u64) {
    resolve_addr_offset_aux(st, st.len(), v)
}

fn same_addr(st: &FactStack, a1: VarId, a2: VarId) -> bool {
    let (b1, o1) = resolve_addr_offset(st, a1);
    let (b2, o2) = resolve_addr_offset(st, a2);
    b1 == b2 && o1 == o2
}

fn adjacent_addr(st: &FactStack, a1: VarId, a2: VarId, delta: usize) -> bool {
    let (b1, o1) = resolve_addr_offset(st, a1);
    let (b2, o2) = resolve_addr_offset(st, a2);
    b1 == b2 && o2 == o1.wrapping_add(delta as u64)
}

fn resolve_const_pair_op(st: &FactStack, w: MemW, v1: VarId, v2: VarId) -> Option<CorePureOp> {
    let w_int = w.to_int_w()?;
    let c1 = sc_resolve_const(st, w_int, v1)?;
    let c2 = sc_resolve_const(st, w_int, v2)?;
    match w {
        MemW::W8 => Some(CorePureOp::Const(W::W16, (c2 << 8) | c1)),
        MemW::W16 => Some(CorePureOp::Const(W::W32, (c2 << 16) | c1)),
        MemW::W32 => Some(CorePureOp::Const(W::W64, (c2 << 32) | c1)),
        MemW::W64 => Some(CorePureOp::Const128(((c2 as u128) << 64) | (c1 as u128))),
        MemW::W128 => None,
    }
}

fn try_coalesce_pair(
    st: &FactStack,
    w: MemW,
    a1: VarId,
    v1: VarId,
    a2: VarId,
    v2: VarId,
) -> Option<(Vec<Op>, usize)> {
    let w_big = w.double()?;
    if !adjacent_addr(st, a1, a2, w.bytes()) {
        return None;
    }
    if let Some(pop) = resolve_const_pair_op(st, w, v1, v2) {
        return Some((
            vec![Op::Pure(pop, Vec::new()), Op::Store(w_big, a1 + 1, 0)],
            1,
        ));
    }
    let w_int = w.to_int_w()?;
    let w_big_int = w_big.to_int_w()?;
    let prefix = vec![
        Op::Pure(CorePureOp::Zext(w_int, w_big_int), vec![v1]),
        Op::Pure(CorePureOp::Zext(w_int, w_big_int), vec![v2 + 1]),
        Op::Pure(
            CorePureOp::InsertBits(w_big_int, w_int.bits(), w_int.bits()),
            vec![1, 0],
        ),
        Op::Store(w_big, a1 + 3, 0),
    ];
    Some((prefix, 3))
}

enum StorePairAction {
    DropFirst,
    Coalesce(Vec<Op>, usize),
}

#[allow(clippy::too_many_arguments)]
fn classify_store_pair(
    st: &FactStack,
    w: MemW,
    a1: VarId,
    v1: VarId,
    w_prime: MemW,
    a2: VarId,
    v2: VarId,
    rest_fixed: bool,
) -> Option<StorePairAction> {
    if w != w_prime {
        return None;
    }
    if same_addr(st, a1, a2) {
        Some(StorePairAction::DropFirst)
    } else if rest_fixed {
        try_coalesce_pair(st, w, a1, v1, a2, v2)
            .map(|(prefix, k)| StorePairAction::Coalesce(prefix, k))
    } else {
        None
    }
}

fn store_coalesce_ops_aux(
    fuel: usize,
    st: &FactStack,
    ops: &[Op],
    term: &Term,
) -> (Vec<Op>, Term) {
    if fuel == 0 || ops.len() <= 1 {
        return (ops.to_vec(), term.clone());
    }
    let op1 = &ops[0];
    let op2 = &ops[1];
    let rest2 = &ops[2..];
    if let (Op::Store(w, a1, v1), Op::Store(w_prime, a2, v2)) = (op1, op2) {
        let rest_fixed = rest2.iter().all(op_has_fixed_arity);
        match classify_store_pair(st, *w, *a1, *v1, *w_prime, *a2, *v2, rest_fixed) {
            Some(StorePairAction::DropFirst) => {
                return store_coalesce_ops_aux(fuel - 1, st, &ops[1..], term);
            }
            Some(StorePairAction::Coalesce(mut prefix_ops, k)) => {
                // Recurse on `rest2` FIRST with unchanged `st`, then shift using post-coalesce `rest'`.
                let (rest_prime, term_prime) = store_coalesce_ops_aux(fuel - 1, st, rest2, term);
                let term_shifted = shift_term(ops_push_count(&rest_prime), k, &term_prime);
                let mut rest_shifted = shift_ops(0, k, &rest_prime);
                prefix_ops.append(&mut rest_shifted);
                return (prefix_ops, term_shifted);
            }
            None => {
                let (mut tail_prime, term_prime) =
                    store_coalesce_ops_aux(fuel - 1, st, &ops[1..], term);
                let mut out = Vec::with_capacity(1 + tail_prime.len());
                out.push(op1.clone());
                out.append(&mut tail_prime);
                return (out, term_prime);
            }
        }
    }
    let mut st_next = st.clone();
    st_next.step_op(op1);
    let (mut rest_prime, term_prime) = store_coalesce_ops_aux(fuel - 1, &st_next, &ops[1..], term);
    let mut out = Vec::with_capacity(1 + rest_prime.len());
    out.push(op1.clone());
    out.append(&mut rest_prime);
    (out, term_prime)
}

fn store_coalesce_block_step(blk: &V4Block) -> V4Block {
    let hoisted = hoist_pure_past_stores(&blk.ops);
    let st = FactStack::new();
    let (ops_prime, term_prime) = store_coalesce_ops_aux(hoisted.len(), &st, &hoisted, &blk.term);
    if count_stores(&ops_prime) < count_stores(&blk.ops) {
        V4Block {
            params: blk.params.clone(),
            ops: ops_prime,
            term: term_prime,
        }
    } else {
        blk.clone()
    }
}

pub fn store_coalesce_block(lm: LeakModel, enabled: bool, blk: &V4Block) -> V4Block {
    if lm == LeakModel::Traced || !enabled {
        return blk.clone();
    }
    let mut cur = blk.clone();
    for _ in 0..4 {
        cur = store_coalesce_block_step(&cur);
    }
    cur
}

pub fn store_coalesce_pass(lm: LeakModel, enabled: bool, fn1: &V4Fn) -> V4Fn {
    if lm == LeakModel::Traced || !enabled {
        return fn1.clone();
    }
    V4Fn {
        cc: fn1.cc,
        entry: fn1.entry,
        allocas: fn1.allocas.clone(),
        blocks: fn1
            .blocks
            .iter()
            .map(|b| store_coalesce_block(lm, enabled, b))
            .collect(),
    }
}

// ============================================================================
// Pass 6: `deadCodeElim` (`L2/DCE.lean`)
// ============================================================================

fn raw_table_lookup(raw_table: &[RawTableEntry], id: RawId) -> Option<(RawEffect, RawTiming, usize)> {
    raw_table
        .iter()
        .find(|e| e.id == id)
        .map(|e| (e.effect, e.timing, e.ret_tys.len()))
}

fn dce_op_push_count(raw_table: &[RawTableEntry], op: &Op) -> Option<usize> {
    match op {
        Op::Pure(..)
        | Op::Undef(_)
        | Op::Load(..)
        | Op::LoadAtm(..)
        | Op::RmwAtm(..)
        | Op::CasAtm(..)
        | Op::StoreExcl(..)
        | Op::Syscall(..) => Some(1),
        Op::Assert(_) | Op::Store(..) | Op::StoreAtm(..) => Some(0),
        Op::IsaRaw(id, _) => raw_table_lookup(raw_table, *id).map(|(_, _, n)| n),
        Op::Call(..) | Op::CallInd(..) => None,
    }
}

fn dce_op_is_eligible(lm: LeakModel, raw_table: &[RawTableEntry], op: &Op) -> bool {
    match op {
        Op::Pure(pop, _) => match lm {
            LeakModel::Erased => true,
            LeakModel::Traced => !pop.is_div(),
        },
        Op::Undef(_) => true,
        Op::IsaRaw(id, _) => match raw_table_lookup(raw_table, *id) {
            Some((_, timing, _)) => match lm {
                LeakModel::Erased => true,
                LeakModel::Traced => timing == RawTiming::DitSafe,
            },
            None => false,
        },
        _ => false,
    }
}

fn compute_dce_plan(lm: LeakModel, raw_table: &[RawTableEntry], blk: &V4Block) -> Vec<bool> {
    let mut plan = vec![false; blk.ops.len()];
    let mut live: HashSet<VarId> = term_used_vars(&blk.term).into_iter().collect();
    let mut has_barrier = false;

    for (i, op) in blk.ops.iter().enumerate().rev() {
        match dce_op_push_count(raw_table, op) {
            None => {
                // Barrier (`.call`, `.callInd`, or unregistered `.isaRaw`):
                // keep this op and forbid dropping ANY earlier op.
                plan[i] = true;
                live.clear();
                has_barrier = true;
            }
            Some(k) => {
                let drop = !has_barrier
                    && dce_op_is_eligible(lm, raw_table, op)
                    && !live.iter().any(|&v| v < k);
                let mut next_live: HashSet<VarId> = live
                    .iter()
                    .filter_map(|&v| if v < k { None } else { Some(v - k) })
                    .collect();
                if !drop {
                    for v in op_used_vars(op) {
                        next_live.insert(v);
                    }
                }
                live = next_live;
                plan[i] = !drop;
            }
        }
    }
    plan
}

/// Front-indexed boolean mask stored with newest slot at the back of `Vec<bool>` for O(1) push.
struct DceMask(Vec<bool>);

impl DceMask {
    fn new() -> Self {
        Self(Vec::new())
    }

    fn prepend_repeat(&mut self, k: usize, b: bool) {
        for _ in 0..k {
            self.0.push(b);
        }
    }

    fn all_true(&self) -> bool {
        self.0.iter().all(|&b| b)
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    /// Exact closed-form `remapVar(mask, v)` matching `L2/Base.lean`.
    fn remap_var(&self, v: VarId) -> Option<VarId> {
        let len = self.0.len();
        if v < len {
            let slot = len - 1 - v;
            if !self.0[slot] {
                None
            } else {
                // Count `true`s in front-indexed `mask[..v]`, which is `self.0[len - v .. len]`.
                let count = self.0[len - v..len].iter().filter(|&&b| b).count();
                Some(count)
            }
        } else {
            let kept = self.0.iter().filter(|&&b| b).count();
            Some(kept + (v - len))
        }
    }
}

fn apply_dce_plan(
    lm: LeakModel,
    raw_table: &[RawTableEntry],
    plan: &[bool],
    blk: &V4Block,
) -> Option<V4Block> {
    if plan.len() != blk.ops.len() {
        return None;
    }
    let mut mask = DceMask::new();
    let mut ops_out = Vec::with_capacity(blk.ops.len());
    for (&keep, op) in plan.iter().zip(&blk.ops) {
        if keep {
            let op_prime = op_remap_vars_m(op, |v| mask.remap_var(v))?;
            match dce_op_push_count(raw_table, op) {
                Some(k) => mask.prepend_repeat(k, true),
                None => {
                    if !mask.all_true() {
                        return None;
                    }
                    mask.clear();
                }
            }
            ops_out.push(op_prime);
        } else {
            if !dce_op_is_eligible(lm, raw_table, op) {
                return None;
            }
            let k = dce_op_push_count(raw_table, op)?;
            mask.prepend_repeat(k, false);
        }
    }
    let term_out = term_remap_vars_m(&blk.term, |v| mask.remap_var(v))?;
    Some(V4Block {
        params: blk.params.clone(),
        ops: ops_out,
        term: term_out,
    })
}

pub fn dce_block(lm: LeakModel, raw_table: &[RawTableEntry], blk: &V4Block) -> V4Block {
    let plan = compute_dce_plan(lm, raw_table, blk);
    apply_dce_plan(lm, raw_table, &plan, blk).unwrap_or_else(|| blk.clone())
}

pub fn dce_pass(lm: LeakModel, raw_table: &[RawTableEntry], fn1: &V4Fn) -> V4Fn {
    V4Fn {
        cc: fn1.cc,
        entry: fn1.entry,
        allocas: fn1.allocas.clone(),
        blocks: fn1
            .blocks
            .iter()
            .map(|b| dce_block(lm, raw_table, b))
            .collect(),
    }
}

// ============================================================================
// Composed Pipeline (`L2/Raise.lean`)
// ============================================================================

/// Run a single L2 pass on a `V4Fn`.
pub fn run_l2_pass(lm: LeakModel, hints: &L2Hints, pass: L2PassKind, fn1: &V4Fn) -> V4Fn {
    match pass {
        L2PassKind::ExplodedFlagCmpFusion => exploded_flags_pass(lm, fn1),
        L2PassKind::PartialRegInsertFold => partial_reg_pass(fn1),
        L2PassKind::RodataConstFold => rodata_pass(lm, &hints.rodata, fn1),
        L2PassKind::AlgebraicSimplify => algebraic_pass(lm, fn1),
        L2PassKind::StoreCoalesce => store_coalesce_pass(lm, hints.store_coalesce_enabled, fn1),
        L2PassKind::DeadCodeElim => dce_pass(lm, &hints.raw_table, fn1),
    }
}

/// Exact Rust port of `ProofLib.V4.L2.raiseFn`.
pub fn raise_fn(lm: LeakModel, fn1: &V4Fn, hints: &L2Hints) -> V4Fn {
    let mut cur = fn1.clone();
    for &pass in &hints.passes {
        cur = run_l2_pass(lm, hints, pass, &cur);
    }
    cur
}

/// Convenience wrapper for `raiseFn .erased fn1 L2Hints.default`.
pub fn raise_fn_default(fn1: &V4Fn) -> V4Fn {
    raise_fn(LeakModel::Erased, fn1, &L2Hints::default())
}

/// Per-block equivalent of `raiseFn` (exact whenever `hints.rodata` is empty or the function has
/// no `.syscall`).
pub fn raise_block(lm: LeakModel, hints: &L2Hints, blk: &V4Block) -> V4Block {
    let mut cur = blk.clone();
    for &pass in &hints.passes {
        cur = match pass {
            L2PassKind::ExplodedFlagCmpFusion => exploded_flags_block(lm, &cur),
            L2PassKind::PartialRegInsertFold => partial_reg_block(&cur),
            L2PassKind::RodataConstFold => rodata_block(lm, &hints.rodata, &cur),
            L2PassKind::AlgebraicSimplify => algebraic_block(lm, &cur),
            L2PassKind::StoreCoalesce => {
                store_coalesce_block(lm, hints.store_coalesce_enabled, &cur)
            }
            L2PassKind::DeadCodeElim => dce_block(lm, &hints.raw_table, &cur),
        };
    }
    cur
}

/// Convert a `vdec_core::ir::V4Fn` (SSA `VarId`s) to a de Bruijn `v4_synth::ir::V4Fn`, run
/// Lean-exact `L2` raising under `LeakModel::Erased` with `store_coalesce_enabled = store_coalesce`,
/// and format each raised `V4Block` as a Lean expression.
pub fn materialize_vdec_l2_blocks(
    fn_ir: &vdec_core::ir::V4Fn,
    store_coalesce: bool,
) -> anyhow::Result<Vec<String>> {
    use std::collections::BTreeMap;
    use vdec_core::ir as vc;

    let cvt_w = |w: vc::W| -> W {
        match w {
            vc::W::W8 => W::W8,
            vc::W::W16 => W::W16,
            vc::W::W32 => W::W32,
            vc::W::W64 => W::W64,
        }
    };
    let cvt_mem_w = |w: vc::MemW| -> MemW {
        match w {
            vc::MemW::W8 => MemW::W8,
            vc::MemW::W16 => MemW::W16,
            vc::MemW::W32 => MemW::W32,
            vc::MemW::W64 => MemW::W64,
            vc::MemW::W128 => MemW::W128,
        }
    };
    let cvt_ty = |t: vc::Ty| -> Ty {
        match t {
            vc::Ty::Int(w) => Ty::Int(cvt_w(w)),
            vc::Ty::V128 => Ty::V128,
            vc::Ty::Bool => Ty::Bool,
        }
    };
    let cvt_bin = |op: vc::BinOp| -> BinOp {
        match op {
            vc::BinOp::Add => BinOp::Add,
            vc::BinOp::Sub => BinOp::Sub,
            vc::BinOp::Mul => BinOp::Mul,
            vc::BinOp::MulhU => BinOp::MulhU,
            vc::BinOp::MulhS => BinOp::MulhS,
            vc::BinOp::UDiv => BinOp::Udiv,
            vc::BinOp::SDiv => BinOp::Sdiv,
            vc::BinOp::URem => BinOp::Urem,
            vc::BinOp::SRem => BinOp::Srem,
            vc::BinOp::And => BinOp::And,
            vc::BinOp::Or => BinOp::Or,
            vc::BinOp::Xor => BinOp::Xor,
            vc::BinOp::Shl => BinOp::Shl,
            vc::BinOp::LShr => BinOp::Lshr,
            vc::BinOp::AShr => BinOp::Ashr,
            vc::BinOp::RotL => BinOp::Rol,
            vc::BinOp::RotR => BinOp::Ror,
        }
    };
    let cvt_un = |op: vc::UnOp| -> UnOp {
        match op {
            vc::UnOp::Neg => UnOp::Neg,
            vc::UnOp::Not => UnOp::Not,
            vc::UnOp::Clz => UnOp::Clz,
            vc::UnOp::Ctz => UnOp::Ctz,
            vc::UnOp::Popcnt => UnOp::Popcnt,
            vc::UnOp::Bswap => UnOp::Bswap,
            vc::UnOp::Rbit => UnOp::Rbit,
        }
    };
    let cvt_cmp = |p: vc::CmpPred| -> CmpPred {
        match p {
            vc::CmpPred::Eq => CmpPred::Eq,
            vc::CmpPred::Ne => CmpPred::Ne,
            vc::CmpPred::Ult => CmpPred::Ult,
            vc::CmpPred::Ule => CmpPred::Ule,
            vc::CmpPred::Ugt => CmpPred::Ugt,
            vc::CmpPred::Uge => CmpPred::Uge,
            vc::CmpPred::Slt => CmpPred::Slt,
            vc::CmpPred::Sle => CmpPred::Sle,
            vc::CmpPred::Sgt => CmpPred::Sgt,
            vc::CmpPred::Sge => CmpPred::Sge,
        }
    };
    let cvt_ovf = |p: vc::OvfPred| -> OvfPred {
        match p {
            vc::OvfPred::AddSigned => OvfPred::AddS,
            vc::OvfPred::AddUnsigned => OvfPred::AddU,
            vc::OvfPred::SubSigned => OvfPred::SubS,
            vc::OvfPred::SubUnsigned => OvfPred::SubU,
            vc::OvfPred::MulSigned => OvfPred::MulS,
            vc::OvfPred::MulUnsigned => OvfPred::MulU,
            vc::OvfPred::NegSigned => OvfPred::NegS,
        }
    };
    let cvt_ord = |o: vc::MemOrder| -> crate::v4_synth::ir::AtomOrd {
        match o {
            vc::MemOrder::Relaxed => crate::v4_synth::ir::AtomOrd::Relaxed,
            vc::MemOrder::Acquire => crate::v4_synth::ir::AtomOrd::Acquire,
            vc::MemOrder::Release => crate::v4_synth::ir::AtomOrd::Release,
            vc::MemOrder::AcqRel => crate::v4_synth::ir::AtomOrd::AcqRel,
            vc::MemOrder::SeqCst => crate::v4_synth::ir::AtomOrd::SeqCst,
        }
    };
    let cvt_rmw = |op: vc::RmwOp| -> crate::v4_synth::ir::RmwOp {
        match op {
            vc::RmwOp::Xchg => crate::v4_synth::ir::RmwOp::Xchg,
            vc::RmwOp::Add => crate::v4_synth::ir::RmwOp::Add,
            vc::RmwOp::Sub => crate::v4_synth::ir::RmwOp::Sub,
            vc::RmwOp::And => crate::v4_synth::ir::RmwOp::And,
            vc::RmwOp::Or => crate::v4_synth::ir::RmwOp::Or,
            vc::RmwOp::Xor => crate::v4_synth::ir::RmwOp::Xor,
            vc::RmwOp::SMax => crate::v4_synth::ir::RmwOp::Smax,
            vc::RmwOp::SMin => crate::v4_synth::ir::RmwOp::Smin,
            vc::RmwOp::UMax => crate::v4_synth::ir::RmwOp::Umax,
            vc::RmwOp::UMin => crate::v4_synth::ir::RmwOp::Umin,
        }
    };

    let blk_idx: BTreeMap<vc::BlockId, usize> = fn_ir
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let alloca_idx: BTreeMap<vc::AllocaId, usize> = fn_ir
        .allocas
        .iter()
        .enumerate()
        .map(|(i, a)| (a.id, i))
        .collect();

    let debruijn = |stack: &[vc::VarId], v: vc::VarId| -> anyhow::Result<usize> {
        let pos = stack
            .iter()
            .rposition(|&x| x == v)
            .ok_or_else(|| anyhow::anyhow!("SSA variable v{v} not in scope during V4 L2 materialization"))?;
        Ok(stack.len() - 1 - pos)
    };
    let map_vars = |stack: &[vc::VarId], vars: &[vc::VarId]| -> anyhow::Result<Vec<usize>> {
        vars.iter().map(|&v| debruijn(stack, v)).collect()
    };
    let map_blk = |b: vc::BlockId| -> usize { blk_idx.get(&b).copied().unwrap_or(b as usize) };

    let mut synth_blocks = Vec::with_capacity(fn_ir.blocks.len());
    for blk in &fn_ir.blocks {
        let params: Vec<Ty> = blk.params.iter().map(|&(_, ty)| cvt_ty(ty)).collect();
        let mut stack: Vec<vc::VarId> = blk.params.iter().map(|&(v, _)| v).collect();
        let mut ops = Vec::with_capacity(blk.stmts.len());
        for stmt in &blk.stmts {
            let op = match &stmt.op {
                vc::Op::Pure { op, args } => {
                    let pop = match *op {
                        vc::CorePureOp::Const(w, v) => CorePureOp::Const(cvt_w(w), v & w.mask()),
                        vc::CorePureOp::Const128(v) => CorePureOp::Const128(v),
                        vc::CorePureOp::ConstBool(b) => CorePureOp::ConstBool(b),
                        vc::CorePureOp::SymAddr { sym, addend } => {
                            CorePureOp::SymAddr(sym as usize, addend)
                        }
                        vc::CorePureOp::AllocaAddr { slot, off } => {
                            let mapped = alloca_idx.get(&slot).copied().unwrap_or(slot as usize);
                            CorePureOp::AllocaAddr(mapped, off)
                        }
                        vc::CorePureOp::TlsBase => CorePureOp::TlsBase,
                        vc::CorePureOp::Bin(bop, w) => CorePureOp::Bin(cvt_bin(bop), cvt_w(w)),
                        vc::CorePureOp::Un(uop, w) => CorePureOp::Un(cvt_un(uop), cvt_w(w)),
                        vc::CorePureOp::Adc(w) => CorePureOp::Adc(cvt_w(w)),
                        vc::CorePureOp::AdcCarry(w) => CorePureOp::AdcCarry(cvt_w(w)),
                        vc::CorePureOp::AdcOvf(w) => CorePureOp::AdcOvf(cvt_w(w)),
                        vc::CorePureOp::Sbb(w) => CorePureOp::Sbb(cvt_w(w)),
                        vc::CorePureOp::SbbBorrow(w) => CorePureOp::SbbBorrow(cvt_w(w)),
                        vc::CorePureOp::SbbOvf(w) => CorePureOp::SbbOvf(cvt_w(w)),
                        vc::CorePureOp::Cmp(p, w) => CorePureOp::Cmp(cvt_cmp(p), cvt_w(w)),
                        vc::CorePureOp::Ovf(p, w) => CorePureOp::Ovf(cvt_ovf(p), cvt_w(w)),
                        vc::CorePureOp::Zext { src, dst } => {
                            CorePureOp::Zext(cvt_w(src), cvt_w(dst))
                        }
                        vc::CorePureOp::Sext { src, dst } => {
                            CorePureOp::Sext(cvt_w(src), cvt_w(dst))
                        }
                        vc::CorePureOp::Trunc { src, dst } => {
                            CorePureOp::Trunc(cvt_w(src), cvt_w(dst))
                        }
                        vc::CorePureOp::InsertBits { w, lo, width } => {
                            CorePureOp::InsertBits(cvt_w(w), lo as usize, width as usize)
                        }
                        vc::CorePureOp::InsertLane128 { lo, width } => {
                            CorePureOp::InsertLane128(lo as usize, width as usize)
                        }
                        vc::CorePureOp::Parity8 => CorePureOp::Parity8,
                        vc::CorePureOp::Select(ty) => CorePureOp::Select(cvt_ty(ty)),
                        vc::CorePureOp::BoolNot => CorePureOp::BoolNot,
                        vc::CorePureOp::BoolAnd => CorePureOp::BoolAnd,
                        vc::CorePureOp::BoolOr => CorePureOp::BoolOr,
                        vc::CorePureOp::BoolXor => CorePureOp::BoolXor,
                    };
                    Op::Pure(pop, map_vars(&stack, args)?)
                }
                vc::Op::Undef(ty) => Op::Undef(cvt_ty(*ty)),
                vc::Op::Assert { cond } => Op::Assert(debruijn(&stack, *cond)?),
                vc::Op::Load { w, addr } => Op::Load(cvt_mem_w(*w), debruijn(&stack, *addr)?),
                vc::Op::Store { w, addr, val } => Op::Store(
                    cvt_mem_w(*w),
                    debruijn(&stack, *addr)?,
                    debruijn(&stack, *val)?,
                ),
                vc::Op::LoadAtm { w, order, addr } => {
                    Op::LoadAtm(cvt_mem_w(*w), cvt_ord(*order), debruijn(&stack, *addr)?)
                }
                vc::Op::StoreAtm { w, order, addr, val } => Op::StoreAtm(
                    cvt_mem_w(*w),
                    cvt_ord(*order),
                    debruijn(&stack, *addr)?,
                    debruijn(&stack, *val)?,
                ),
                vc::Op::RmwAtm { op, w, order, addr, val } => Op::RmwAtm(
                    cvt_rmw(*op),
                    cvt_mem_w(*w),
                    cvt_ord(*order),
                    debruijn(&stack, *addr)?,
                    debruijn(&stack, *val)?,
                ),
                vc::Op::CasAtm { w, order, fail_order, addr, expected, desired } => Op::CasAtm(
                    cvt_mem_w(*w),
                    cvt_ord(*order),
                    cvt_ord(*fail_order),
                    debruijn(&stack, *addr)?,
                    debruijn(&stack, *expected)?,
                    debruijn(&stack, *desired)?,
                ),
                vc::Op::StoreExcl { w, order, addr, val } => Op::StoreExcl(
                    cvt_mem_w(*w),
                    cvt_ord(*order),
                    debruijn(&stack, *addr)?,
                    debruijn(&stack, *val)?,
                ),
                vc::Op::Call { sym, cc, args } => {
                    Op::Call(*sym as usize, *cc as usize, map_vars(&stack, args)?)
                }
                vc::Op::CallInd { target, cc, args } => Op::CallInd(
                    debruijn(&stack, *target)?,
                    *cc as usize,
                    map_vars(&stack, args)?,
                ),
                vc::Op::Syscall { nr, args } => {
                    Op::Syscall(debruijn(&stack, *nr)?, map_vars(&stack, args)?)
                }
                vc::Op::IsaRaw { id, args } => Op::IsaRaw(*id as usize, map_vars(&stack, args)?),
            };
            ops.push(op);
            for &(dv, _) in &stmt.dsts {
                stack.push(dv);
            }
        }
        let term = match &blk.term {
            vc::Term::Br { target, args } => Term::Br(map_blk(*target), map_vars(&stack, args)?),
            vc::Term::CondBr { cond, then_blk, then_args, else_blk, else_args } => Term::CondBr(
                debruijn(&stack, *cond)?,
                map_blk(*then_blk),
                map_vars(&stack, then_args)?,
                map_blk(*else_blk),
                map_vars(&stack, else_args)?,
            ),
            vc::Term::Switch { idx, arms } => {
                let mut s_arms = Vec::with_capacity(arms.len());
                for (b, args) in arms {
                    s_arms.push((map_blk(*b), map_vars(&stack, args)?));
                }
                Term::Switch(debruijn(&stack, *idx)?, s_arms, None)
            }
            vc::Term::Ret { vals } => Term::Ret(map_vars(&stack, vals)?),
            vc::Term::TailCall { sym, cc, args } => {
                Term::TailCall(*sym as usize, *cc as usize, map_vars(&stack, args)?)
            }
            vc::Term::TailCallInd { target, cc, args } => Term::TailCallInd(
                debruijn(&stack, *target)?,
                *cc as usize,
                map_vars(&stack, args)?,
            ),
            vc::Term::Unreachable => Term::Unreachable,
        };
        synth_blocks.push(V4Block { params, ops, term });
    }

    let synth_l1 = V4Fn {
        cc: fn_ir.cc as usize,
        entry: map_blk(fn_ir.entry),
        allocas: fn_ir
            .allocas
            .iter()
            .map(|a| crate::v4_synth::ir::AllocaSlot {
                size: a.size as usize,
                align: a.align.max(1) as usize,
            })
            .collect(),
        blocks: synth_blocks,
    };
    let mut hints = L2Hints::default();
    hints.store_coalesce_enabled = store_coalesce;
    let synth_l2 = raise_fn(LeakModel::Erased, &synth_l1, &hints);
    Ok(synth_l2.blocks.iter().map(V4Block::fmt_lean).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4_synth::ir::AllocaSlot;

    fn mk_single_block_fn(params: Vec<Ty>, ops: Vec<Op>, term: Term) -> V4Fn {
        V4Fn {
            cc: 0,
            entry: 0,
            allocas: vec![AllocaSlot { size: 32, align: 8 }],
            blocks: vec![V4Block { params, ops, term }],
        }
    }

    #[test]
    fn eval_mulhs_uses_floor_division_like_lean_int_ediv() {
        // (-1) * 1 = -1; floor(-1 / 256) = -1 = 0xff (NOT 0 from truncating division!)
        assert_eq!(eval_bin_op(BinOp::MulhS, W::W8, 0xff, 0x01), 0xff);
        assert_eq!(eval_bin_op(BinOp::MulhS, W::W64, u64::MAX, 1), u64::MAX);
        // (-2) * (-3) = 6; floor(6 / 256) = 0
        assert_eq!(eval_bin_op(BinOp::MulhS, W::W8, 0xfe, 0xfd), 0x00);
        // (-128) * (-128) = 16384; 16384 >> 8 = 64 = 0x40
        assert_eq!(eval_bin_op(BinOp::MulhS, W::W8, 0x80, 0x80), 0x40);
        // sdiv / srem edge cases: div-by-0 -> 0, INT_MIN / -1 -> INT_MIN, INT_MIN % -1 -> 0
        assert_eq!(eval_bin_op(BinOp::Sdiv, W::W8, 0x80, 0), 0);
        assert_eq!(eval_bin_op(BinOp::Sdiv, W::W8, 0x80, 0xff), 0x80);
        assert_eq!(eval_bin_op(BinOp::Srem, W::W8, 0x80, 0xff), 0);
        assert_eq!(eval_bin_op(BinOp::Srem, W::W8, 0xf9, 0x03), 0xff); // -7 % 3 = -1
    }

    #[test]
    fn pass1_exploded_flags_fuses_sub_cmp_and_condbr_not() {
        // Entry params: [a (var 1), b (var 0)]
        // op0: sub a b  (var 0; a=2, b=1)
        // op1: const 0  (var 0; sub=1, a=3, b=2)
        // op2: cmp eq sub 0 -> fused to cmp eq a b
        // op3: boolNot (op2) -> fused to cmp ne a b
        // op4: boolNot (op3) -> fused to cmp eq a b
        // term: condBr 0 ...
        let fn1 = mk_single_block_fn(
            vec![Ty::Int(W::W64), Ty::Int(W::W64)],
            vec![
                Op::Pure(CorePureOp::Bin(BinOp::Sub, W::W64), vec![1, 0]),
                Op::Pure(CorePureOp::Const(W::W64, 0), vec![]),
                Op::Pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![1, 0]),
                Op::Pure(CorePureOp::BoolNot, vec![0]),
            ],
            Term::CondBr(0, 1, vec![], 2, vec![]),
        );
        let out = exploded_flags_pass(LeakModel::Erased, &fn1);
        let ops = &out.blocks[0].ops;
        assert_eq!(ops[2], Op::Pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![3, 2]));
        assert_eq!(ops[3], Op::Pure(CorePureOp::Cmp(CmpPred::Ne, W::W64), vec![4, 3]));
        // After full default pipeline, dead sub & const 0 & eq are DCE'd leaving just cmp ne [1, 0].
        let raised = raise_fn_default(&fn1);
        assert_eq!(
            raised.blocks[0].ops,
            vec![Op::Pure(CorePureOp::Cmp(CmpPred::Ne, W::W64), vec![1, 0])]
        );
        assert_eq!(
            raised.blocks[0].term,
            Term::CondBr(0, 1, vec![], 2, vec![])
        );
    }

    #[test]
    fn pass2_partial_reg_emits_dummy_op_and_respects_empty_param_facts() {
        // Param 0 is NOT in `st`, so `trunc .w64 .w64 [0]` does NOT fold to alias!
        let fn_param = mk_single_block_fn(
            vec![Ty::Int(W::W64)],
            vec![Op::Pure(CorePureOp::Trunc(W::W64, W::W64), vec![0])],
            Term::Ret(vec![0]),
        );
        let out_param = partial_reg_pass(&fn_param);
        assert_eq!(out_param.blocks[0].ops, fn_param.blocks[0].ops);

        // Whereas a defined `.const .w32 7` -> `.zext .w32 .w64` -> `.trunc .w64 .w32`
        // DOES have known type for `orig`, so emits dummy `.zext .w32 .w32 [1]` and aliases to `orig`!
        let fn_def = mk_single_block_fn(
            vec![],
            vec![
                Op::Pure(CorePureOp::Const(W::W32, 7), vec![]),
                Op::Pure(CorePureOp::Zext(W::W32, W::W64), vec![0]),
                Op::Pure(CorePureOp::Trunc(W::W64, W::W32), vec![0]),
            ],
            Term::Ret(vec![0]),
        );
        let out_def = partial_reg_pass(&fn_def);
        assert_eq!(
            out_def.blocks[0].ops[2],
            Op::Pure(CorePureOp::Zext(W::W32, W::W32), vec![1])
        );
        // Term resolves alias to var 2 (the original const 7).
        assert_eq!(out_def.blocks[0].term, Term::Ret(vec![2]));
    }

    #[test]
    fn pass3_rodata_const_fold_inlines_little_endian_slice() {
        let fn1 = mk_single_block_fn(
            vec![],
            vec![
                Op::Pure(CorePureOp::SymAddr(1, 2), vec![]),
                Op::Load(MemW::W16, 0),
            ],
            Term::Ret(vec![0]),
        );
        let ro = vec![RodataEntry {
            sym: 1,
            addend: 0,
            bytes: vec![0x00, 0x00, 0x34, 0x12],
        }];
        let out = rodata_pass(LeakModel::Erased, &ro, &fn1);
        assert_eq!(
            out.blocks[0].ops[1],
            Op::Pure(CorePureOp::Const(W::W16, 0x1234), vec![])
        );
        // Empty rodata is strict no-op.
        assert_eq!(rodata_pass(LeakModel::Erased, &[], &fn1), fn1);
    }

    #[test]
    fn pass4_algebraic_folds_consts_and_identities() {
        // const 5, const 3, add -> const 8; param x - x -> const 0 (without needing known_ty)
        let fn1 = mk_single_block_fn(
            vec![Ty::Int(W::W64)],
            vec![
                Op::Pure(CorePureOp::Const(W::W64, 5), vec![]),
                Op::Pure(CorePureOp::Const(W::W64, 3), vec![]),
                Op::Pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![1, 0]),
                Op::Pure(CorePureOp::Bin(BinOp::Sub, W::W64), vec![3, 3]),
            ],
            Term::Ret(vec![1, 0]),
        );
        let out = algebraic_pass(LeakModel::Erased, &fn1);
        assert_eq!(
            out.blocks[0].ops[2],
            Op::Pure(CorePureOp::Const(W::W64, 8), vec![])
        );
        assert_eq!(
            out.blocks[0].ops[3],
            Op::Pure(CorePureOp::Const(W::W64, 0), vec![])
        );
    }

    #[test]
    fn pass5_store_coalesce_merges_adjacent_const_stores_and_reverts_when_no_decrease() {
        // Two adjacent w32 const stores at alloca 0 + 0 and alloca 0 + 4 -> one w64 const store.
        let fn_merge = mk_single_block_fn(
            vec![],
            vec![
                Op::Pure(CorePureOp::AllocaAddr(0, 0), vec![]), // var 0
                Op::Pure(CorePureOp::Const(W::W32, 0x11223344), vec![]), // var 0; addr=1
                Op::Store(MemW::W32, 1, 0),
                Op::Pure(CorePureOp::AllocaAddr(0, 4), vec![]), // var 0; c1=1, a0=2
                Op::Pure(CorePureOp::Const(W::W32, 0x55667788), vec![]), // var 0; a4=1, c1=2, a0=3
                Op::Store(MemW::W32, 1, 0),
            ],
            Term::Ret(vec![]),
        );
        let out = store_coalesce_pass(LeakModel::Erased, true, &fn_merge);
        assert_eq!(count_stores(&out.blocks[0].ops), 1);
        assert!(out.blocks[0].ops.contains(&Op::Pure(
            CorePureOp::Const(W::W64, 0x5566_7788_1122_3344),
            vec![]
        )));

        // Non-coalesceable store followed by a pure op MUST revert hoisting completely!
        let fn_no_merge = mk_single_block_fn(
            vec![Ty::Int(W::W64)],
            vec![
                Op::Pure(CorePureOp::Const(W::W64, 9), vec![]),
                Op::Store(MemW::W64, 1, 0),
                Op::Pure(CorePureOp::Const(W::W64, 10), vec![]),
            ],
            Term::Ret(vec![0]),
        );
        let out_no = store_coalesce_pass(LeakModel::Erased, true, &fn_no_merge);
        assert_eq!(out_no, fn_no_merge);
    }

    #[test]
    fn pass6_dce_respects_call_barrier_and_drops_dead_pure_ops_after() {
        // Dead pure op BEFORE a call MUST survive (barrier), dead pure op AFTER call is dropped.
        let fn1 = mk_single_block_fn(
            vec![Ty::Int(W::W64)],
            vec![
                Op::Pure(CorePureOp::Const(W::W64, 111), vec![]), // dead before call -> KEPT
                Op::Call(0, 0, vec![1]),                          // barrier
                Op::Pure(CorePureOp::Const(W::W64, 222), vec![]), // dead after call -> DROPPED
                Op::Pure(CorePureOp::Const(W::W64, 333), vec![]), // live -> KEPT
            ],
            Term::Ret(vec![0]),
        );
        let out = dce_pass(LeakModel::Erased, &[], &fn1);
        assert_eq!(
            out.blocks[0].ops,
            vec![
                Op::Pure(CorePureOp::Const(W::W64, 111), vec![]),
                Op::Call(0, 0, vec![1]),
                Op::Pure(CorePureOp::Const(W::W64, 333), vec![]),
            ]
        );
        assert_eq!(out.blocks[0].term, Term::Ret(vec![0]));
    }
}
