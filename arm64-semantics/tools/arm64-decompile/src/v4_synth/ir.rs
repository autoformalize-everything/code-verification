// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Rust AST mirrors and compact Lean 4 serializers for `ProofLib.Core.V4` IR,
//! `CallConv`, `L2Hints`, `Arm64AtomHints`, `CpsAtomHints`, and `ConcreteAtomHints`.

use std::fmt::Write as _;

pub type BlockId = usize;
pub type SymId = usize;
pub type AllocaId = usize;
pub type VarId = usize;
pub type RawId = usize;
pub type CallConvId = usize;

/// Format a signed 64-bit integer as a Lean 4 argument (parenthesizing negative values so
/// they never parse as binary subtraction).
pub fn fmt_lean_int_arg(v: i64) -> String {
    if v < 0 {
        format!("({v})")
    } else {
        v.to_string()
    }
}

/// Escape a Rust string into a Lean 4 string literal.
pub fn fmt_lean_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Format a `Vec<T>` as a compact Lean list `[a, b, c]`.
pub fn fmt_lean_list<T, F: Fn(&T) -> String>(items: &[T], f: F) -> String {
    if items.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[");
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&f(item));
    }
    out.push(']');
    out
}

/// Format a `Vec<usize>` as a compact Lean `List Nat`.
pub fn fmt_lean_nat_list(items: &[usize]) -> String {
    fmt_lean_list(items, |n| n.to_string())
}

/// Format a `Vec<i64>` as a compact Lean `List Int`.
pub fn fmt_lean_int_list(items: &[i64]) -> String {
    fmt_lean_list(items, |n| n.to_string())
}

/// Format a `BitVec w.bits` literal (`0x...#N`), masking `v` to `w.bits`.
pub fn fmt_lean_bv(w: W, v: u64) -> String {
    format!("0x{:x}#{}", v & w.mask(), w.bits())
}

/// Format a `BitVec 128` literal (`0x...#128`).
pub fn fmt_lean_bv128(v: u128) -> String {
    format!("0x{:x}#128", v)
}

/// Format a `BitVec 16` literal (`0x...#16`).
pub fn fmt_lean_bv16(v: u16) -> String {
    format!("0x{:x}#16", v)
}

/// Format a `BitVec 8` literal (`0x...#8`).
pub fn fmt_lean_bv8(v: u8) -> String {
    format!("0x{:x}#8", v)
}

// ============================================================================
// Core V4 IR (`ProofLib.Core.V4.Core.IR`)
// ============================================================================

/// Integer bit-width (`ProofLib.V4.W`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum W {
    W8,
    W16,
    W32,
    W64,
}

impl W {
    #[inline]
    pub const fn bits(self) -> usize {
        match self {
            W::W8 => 8,
            W::W16 => 16,
            W::W32 => 32,
            W::W64 => 64,
        }
    }

    #[inline]
    pub const fn bytes(self) -> usize {
        match self {
            W::W8 => 1,
            W::W16 => 2,
            W::W32 => 4,
            W::W64 => 8,
        }
    }

    #[inline]
    pub const fn mask(self) -> u64 {
        match self {
            W::W8 => 0xff,
            W::W16 => 0xffff,
            W::W32 => 0xffff_ffff,
            W::W64 => u64::MAX,
        }
    }

    pub fn fmt_lean(self) -> String {
        match self {
            W::W8 => ".w8",
            W::W16 => ".w16",
            W::W32 => ".w32",
            W::W64 => ".w64",
        }
        .to_string()
    }
}

/// Memory access width (`ProofLib.V4.MemW`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MemW {
    W8,
    W16,
    W32,
    W64,
    W128,
}

impl MemW {
    #[inline]
    pub const fn bytes(self) -> usize {
        match self {
            MemW::W8 => 1,
            MemW::W16 => 2,
            MemW::W32 => 4,
            MemW::W64 => 8,
            MemW::W128 => 16,
        }
    }

    #[inline]
    pub const fn bits(self) -> usize {
        self.bytes() * 8
    }

    #[inline]
    pub const fn to_ty(self) -> Ty {
        match self {
            MemW::W8 => Ty::Int(W::W8),
            MemW::W16 => Ty::Int(W::W16),
            MemW::W32 => Ty::Int(W::W32),
            MemW::W64 => Ty::Int(W::W64),
            MemW::W128 => Ty::V128,
        }
    }

    #[inline]
    pub const fn to_int_w(self) -> Option<W> {
        match self {
            MemW::W8 => Some(W::W8),
            MemW::W16 => Some(W::W16),
            MemW::W32 => Some(W::W32),
            MemW::W64 => Some(W::W64),
            MemW::W128 => None,
        }
    }

    #[inline]
    pub const fn double(self) -> Option<MemW> {
        match self {
            MemW::W8 => Some(MemW::W16),
            MemW::W16 => Some(MemW::W32),
            MemW::W32 => Some(MemW::W64),
            MemW::W64 => Some(MemW::W128),
            MemW::W128 => None,
        }
    }

    pub fn fmt_lean(self) -> String {
        match self {
            MemW::W8 => ".w8",
            MemW::W16 => ".w16",
            MemW::W32 => ".w32",
            MemW::W64 => ".w64",
            MemW::W128 => ".w128",
        }
        .to_string()
    }
}

/// SSA value type (`ProofLib.V4.Ty`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Ty {
    Int(W),
    V128,
    Bool,
}

impl Ty {
    pub fn fmt_lean(self) -> String {
        match self {
            Ty::Int(w) => format!(".int {}", w.fmt_lean()),
            Ty::V128 => ".v128".to_string(),
            Ty::Bool => ".bool".to_string(),
        }
    }

    /// Parenthesized when passed as an argument to another Lean constructor.
    pub fn fmt_lean_arg(self) -> String {
        match self {
            Ty::Int(w) => format!("(.int {})", w.fmt_lean()),
            Ty::V128 => ".v128".to_string(),
            Ty::Bool => ".bool".to_string(),
        }
    }
}

/// Runtime SSA value (`ProofLib.V4.Val`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Val {
    Int(W, u64),
    V128(u128),
    Bool(bool),
}

impl Val {
    pub fn fmt_lean(self) -> String {
        match self {
            Val::Int(w, v) => format!(".int {} {}", w.fmt_lean(), fmt_lean_bv(w, v)),
            Val::V128(v) => format!(".v128 {}", fmt_lean_bv128(v)),
            Val::Bool(b) => format!(".bool {b}"),
        }
    }
}

/// Binary integer operator (`ProofLib.V4.BinOp`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    MulhU,
    MulhS,
    Udiv,
    Sdiv,
    Urem,
    Srem,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
    Rol,
    Ror,
}

impl BinOp {
    #[inline]
    pub const fn is_div(self) -> bool {
        matches!(self, BinOp::Udiv | BinOp::Sdiv | BinOp::Urem | BinOp::Srem)
    }

    pub fn fmt_lean(self) -> String {
        match self {
            BinOp::Add => ".add",
            BinOp::Sub => ".sub",
            BinOp::Mul => ".mul",
            BinOp::MulhU => ".mulhU",
            BinOp::MulhS => ".mulhS",
            BinOp::Udiv => ".udiv",
            BinOp::Sdiv => ".sdiv",
            BinOp::Urem => ".urem",
            BinOp::Srem => ".srem",
            BinOp::And => ".and",
            BinOp::Or => ".or",
            BinOp::Xor => ".xor",
            BinOp::Shl => ".shl",
            BinOp::Lshr => ".lshr",
            BinOp::Ashr => ".ashr",
            BinOp::Rol => ".rol",
            BinOp::Ror => ".ror",
        }
        .to_string()
    }
}

/// Unary integer operator (`ProofLib.V4.UnOp`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnOp {
    Neg,
    Not,
    Clz,
    Ctz,
    Popcnt,
    Bswap,
    Rbit,
}

impl UnOp {
    pub fn fmt_lean(self) -> String {
        match self {
            UnOp::Neg => ".neg",
            UnOp::Not => ".not",
            UnOp::Clz => ".clz",
            UnOp::Ctz => ".ctz",
            UnOp::Popcnt => ".popcnt",
            UnOp::Bswap => ".bswap",
            UnOp::Rbit => ".rbit",
        }
        .to_string()
    }
}

/// Integer comparison predicate (`ProofLib.V4.CmpPred`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CmpPred {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

impl CmpPred {
    #[inline]
    pub const fn invert(self) -> CmpPred {
        match self {
            CmpPred::Eq => CmpPred::Ne,
            CmpPred::Ne => CmpPred::Eq,
            CmpPred::Ult => CmpPred::Uge,
            CmpPred::Uge => CmpPred::Ult,
            CmpPred::Ule => CmpPred::Ugt,
            CmpPred::Ugt => CmpPred::Ule,
            CmpPred::Slt => CmpPred::Sge,
            CmpPred::Sge => CmpPred::Slt,
            CmpPred::Sle => CmpPred::Sgt,
            CmpPred::Sgt => CmpPred::Sle,
        }
    }

    pub fn fmt_lean(self) -> String {
        match self {
            CmpPred::Eq => ".eq",
            CmpPred::Ne => ".ne",
            CmpPred::Ult => ".ult",
            CmpPred::Ule => ".ule",
            CmpPred::Ugt => ".ugt",
            CmpPred::Uge => ".uge",
            CmpPred::Slt => ".slt",
            CmpPred::Sle => ".sle",
            CmpPred::Sgt => ".sgt",
            CmpPred::Sge => ".sge",
        }
        .to_string()
    }
}

/// Arithmetic overflow predicate (`ProofLib.V4.OvfPred`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OvfPred {
    AddU,
    AddS,
    SubU,
    SubS,
    MulU,
    MulS,
    NegS,
}

impl OvfPred {
    pub fn fmt_lean(self) -> String {
        match self {
            OvfPred::AddU => ".addU",
            OvfPred::AddS => ".addS",
            OvfPred::SubU => ".subU",
            OvfPred::SubS => ".subS",
            OvfPred::MulU => ".mulU",
            OvfPred::MulS => ".mulS",
            OvfPred::NegS => ".negS",
        }
        .to_string()
    }
}

/// Atomic memory ordering (`ProofLib.V4.AtomOrd`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomOrd {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl AtomOrd {
    pub fn fmt_lean(self) -> String {
        match self {
            AtomOrd::Relaxed => ".relaxed",
            AtomOrd::Acquire => ".acquire",
            AtomOrd::Release => ".release",
            AtomOrd::AcqRel => ".acqRel",
            AtomOrd::SeqCst => ".seqCst",
        }
        .to_string()
    }
}

/// Atomic read-modify-write operator (`ProofLib.V4.RmwOp`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RmwOp {
    Xchg,
    Add,
    Sub,
    And,
    Or,
    Xor,
    Umax,
    Umin,
    Smax,
    Smin,
}

impl RmwOp {
    pub fn fmt_lean(self) -> String {
        match self {
            RmwOp::Xchg => ".xchg",
            RmwOp::Add => ".add",
            RmwOp::Sub => ".sub",
            RmwOp::And => ".and",
            RmwOp::Or => ".or",
            RmwOp::Xor => ".xor",
            RmwOp::Umax => ".umax",
            RmwOp::Umin => ".umin",
            RmwOp::Smax => ".smax",
            RmwOp::Smin => ".smin",
        }
        .to_string()
    }
}

/// Pure SSA operator (`ProofLib.V4.CorePureOp`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CorePureOp {
    Const(W, u64),
    Const128(u128),
    ConstBool(bool),
    SymAddr(SymId, i64),
    AllocaAddr(AllocaId, i64),
    TlsBase,
    Bin(BinOp, W),
    Un(UnOp, W),
    Adc(W),
    AdcCarry(W),
    AdcOvf(W),
    Sbb(W),
    SbbBorrow(W),
    SbbOvf(W),
    Cmp(CmpPred, W),
    Ovf(OvfPred, W),
    Zext(W, W),
    Sext(W, W),
    Trunc(W, W),
    InsertBits(W, usize, usize),
    InsertLane128(usize, usize),
    Parity8,
    Select(Ty),
    BoolNot,
    BoolAnd,
    BoolOr,
    BoolXor,
}

impl CorePureOp {
    /// Result type matching `CorePureOp.sig.2` in `ProofLib/Core/V4/Core/IR.lean`.
    pub const fn ret_ty(&self) -> Ty {
        match self {
            CorePureOp::Const(w, _)
            | CorePureOp::Bin(_, w)
            | CorePureOp::Un(_, w)
            | CorePureOp::Adc(w)
            | CorePureOp::Sbb(w)
            | CorePureOp::InsertBits(w, _, _) => Ty::Int(*w),
            CorePureOp::Const128(_) | CorePureOp::InsertLane128(_, _) => Ty::V128,
            CorePureOp::ConstBool(_)
            | CorePureOp::AdcCarry(_)
            | CorePureOp::AdcOvf(_)
            | CorePureOp::SbbBorrow(_)
            | CorePureOp::SbbOvf(_)
            | CorePureOp::Cmp(_, _)
            | CorePureOp::Ovf(_, _)
            | CorePureOp::Parity8
            | CorePureOp::BoolNot
            | CorePureOp::BoolAnd
            | CorePureOp::BoolOr
            | CorePureOp::BoolXor => Ty::Bool,
            CorePureOp::SymAddr(_, _) | CorePureOp::AllocaAddr(_, _) | CorePureOp::TlsBase => {
                Ty::Int(W::W64)
            }
            CorePureOp::Zext(_, dst) | CorePureOp::Sext(_, dst) | CorePureOp::Trunc(_, dst) => {
                Ty::Int(*dst)
            }
            CorePureOp::Select(ty) => *ty,
        }
    }

    #[inline]
    pub const fn is_div(&self) -> bool {
        match self {
            CorePureOp::Bin(bop, _) => bop.is_div(),
            _ => false,
        }
    }

    pub fn fmt_lean(&self) -> String {
        match self {
            CorePureOp::Const(w, v) => format!(".const {} {}", w.fmt_lean(), fmt_lean_bv(*w, *v)),
            CorePureOp::Const128(v) => format!(".const128 {}", fmt_lean_bv128(*v)),
            CorePureOp::ConstBool(b) => format!(".constBool {b}"),
            CorePureOp::SymAddr(sym, addend) => {
                format!(".symAddr {sym} {}", fmt_lean_int_arg(*addend))
            }
            CorePureOp::AllocaAddr(slot, off) => {
                format!(".allocaAddr {slot} {}", fmt_lean_int_arg(*off))
            }
            CorePureOp::TlsBase => ".tlsBase".to_string(),
            CorePureOp::Bin(op, w) => format!(".bin {} {}", op.fmt_lean(), w.fmt_lean()),
            CorePureOp::Un(op, w) => format!(".un {} {}", op.fmt_lean(), w.fmt_lean()),
            CorePureOp::Adc(w) => format!(".adc {}", w.fmt_lean()),
            CorePureOp::AdcCarry(w) => format!(".adcCarry {}", w.fmt_lean()),
            CorePureOp::AdcOvf(w) => format!(".adcOvf {}", w.fmt_lean()),
            CorePureOp::Sbb(w) => format!(".sbb {}", w.fmt_lean()),
            CorePureOp::SbbBorrow(w) => format!(".sbbBorrow {}", w.fmt_lean()),
            CorePureOp::SbbOvf(w) => format!(".sbbOvf {}", w.fmt_lean()),
            CorePureOp::Cmp(p, w) => format!(".cmp {} {}", p.fmt_lean(), w.fmt_lean()),
            CorePureOp::Ovf(p, w) => format!(".ovf {} {}", p.fmt_lean(), w.fmt_lean()),
            CorePureOp::Zext(src, dst) => format!(".zext {} {}", src.fmt_lean(), dst.fmt_lean()),
            CorePureOp::Sext(src, dst) => format!(".sext {} {}", src.fmt_lean(), dst.fmt_lean()),
            CorePureOp::Trunc(src, dst) => format!(".trunc {} {}", src.fmt_lean(), dst.fmt_lean()),
            CorePureOp::InsertBits(w, lo, width) => {
                format!(".insertBits {} {lo} {width}", w.fmt_lean())
            }
            CorePureOp::InsertLane128(lo, width) => format!(".insertLane128 {lo} {width}"),
            CorePureOp::Parity8 => ".parity8".to_string(),
            CorePureOp::Select(ty) => format!(".select {}", ty.fmt_lean_arg()),
            CorePureOp::BoolNot => ".boolNot".to_string(),
            CorePureOp::BoolAnd => ".boolAnd".to_string(),
            CorePureOp::BoolOr => ".boolOr".to_string(),
            CorePureOp::BoolXor => ".boolXor".to_string(),
        }
    }

    /// Format as an argument to `Op.pure` (parenthesizing non-nullary constructors).
    pub fn fmt_lean_arg(&self) -> String {
        match self {
            CorePureOp::TlsBase
            | CorePureOp::Parity8
            | CorePureOp::BoolNot
            | CorePureOp::BoolAnd
            | CorePureOp::BoolOr
            | CorePureOp::BoolXor => self.fmt_lean(),
            _ => format!("({})", self.fmt_lean()),
        }
    }
}

/// SSA operation (`ProofLib.V4.Op`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Op {
    Pure(CorePureOp, Vec<VarId>),
    Undef(Ty),
    Assert(VarId),
    Load(MemW, VarId),
    Store(MemW, VarId, VarId),
    LoadAtm(MemW, AtomOrd, VarId),
    StoreAtm(MemW, AtomOrd, VarId, VarId),
    RmwAtm(RmwOp, MemW, AtomOrd, VarId, VarId),
    CasAtm(MemW, AtomOrd, AtomOrd, VarId, VarId, VarId),
    StoreExcl(MemW, AtomOrd, VarId, VarId),
    Call(SymId, CallConvId, Vec<VarId>),
    CallInd(VarId, CallConvId, Vec<VarId>),
    Syscall(VarId, Vec<VarId>),
    IsaRaw(RawId, Vec<VarId>),
}

impl Op {
    pub fn fmt_lean(&self) -> String {
        match self {
            Op::Pure(pop, args) => {
                format!(".pure {} {}", pop.fmt_lean_arg(), fmt_lean_nat_list(args))
            }
            Op::Undef(ty) => format!(".undef {}", ty.fmt_lean_arg()),
            Op::Assert(cond) => format!(".assert {cond}"),
            Op::Load(w, addr) => format!(".load {} {addr}", w.fmt_lean()),
            Op::Store(w, addr, val) => format!(".store {} {addr} {val}", w.fmt_lean()),
            Op::LoadAtm(w, ord, addr) => {
                format!(".loadAtm {} {} {addr}", w.fmt_lean(), ord.fmt_lean())
            }
            Op::StoreAtm(w, ord, addr, val) => {
                format!(
                    ".storeAtm {} {} {addr} {val}",
                    w.fmt_lean(),
                    ord.fmt_lean()
                )
            }
            Op::RmwAtm(op, w, ord, addr, val) => format!(
                ".rmwAtm {} {} {} {addr} {val}",
                op.fmt_lean(),
                w.fmt_lean(),
                ord.fmt_lean()
            ),
            Op::CasAtm(w, ord_s, ord_f, addr, exp, des) => format!(
                ".casAtm {} {} {} {addr} {exp} {des}",
                w.fmt_lean(),
                ord_s.fmt_lean(),
                ord_f.fmt_lean()
            ),
            Op::StoreExcl(w, ord, addr, val) => format!(
                ".storeExcl {} {} {addr} {val}",
                w.fmt_lean(),
                ord.fmt_lean()
            ),
            Op::Call(sym, cc, args) => format!(".call {sym} {cc} {}", fmt_lean_nat_list(args)),
            Op::CallInd(tgt, cc, args) => {
                format!(".callInd {tgt} {cc} {}", fmt_lean_nat_list(args))
            }
            Op::Syscall(nr, args) => format!(".syscall {nr} {}", fmt_lean_nat_list(args)),
            Op::IsaRaw(id, args) => format!(".isaRaw 0x{id:x} {}", fmt_lean_nat_list(args)),
        }
    }
}

/// Basic-block terminator (`ProofLib.V4.Term`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Br(BlockId, Vec<VarId>),
    CondBr(VarId, BlockId, Vec<VarId>, BlockId, Vec<VarId>),
    Switch(VarId, Vec<(BlockId, Vec<VarId>)>, Option<(BlockId, Vec<VarId>)>),
    Ret(Vec<VarId>),
    TailCall(SymId, CallConvId, Vec<VarId>),
    TailCallInd(VarId, CallConvId, Vec<VarId>),
    Unreachable,
}

impl Term {
    pub fn fmt_lean(&self) -> String {
        match self {
            Term::Br(tgt, args) => format!(".br {tgt} {}", fmt_lean_nat_list(args)),
            Term::CondBr(cond, t_blk, t_args, e_blk, e_args) => format!(
                ".condBr {cond} {t_blk} {} {e_blk} {}",
                fmt_lean_nat_list(t_args),
                fmt_lean_nat_list(e_args)
            ),
            Term::Switch(scrut, arms, def_tgt) => {
                let arms_s = fmt_lean_list(arms, |(b, args)| {
                    format!("({b}, {})", fmt_lean_nat_list(args))
                });
                let def_s = match def_tgt {
                    None => "none".to_string(),
                    Some((b, args)) => format!("(some ({b}, {}))", fmt_lean_nat_list(args)),
                };
                format!(".switch {scrut} {arms_s} {def_s}")
            }
            Term::Ret(vals) => format!(".ret {}", fmt_lean_nat_list(vals)),
            Term::TailCall(sym, cc, args) => {
                format!(".tailCall {sym} {cc} {}", fmt_lean_nat_list(args))
            }
            Term::TailCallInd(tgt, cc, args) => {
                format!(".tailCallInd {tgt} {cc} {}", fmt_lean_nat_list(args))
            }
            Term::Unreachable => ".unreachable".to_string(),
        }
    }
}

/// Stack allocation slot (`ProofLib.V4.AllocaSlot`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AllocaSlot {
    pub size: usize,
    pub align: usize,
}

impl AllocaSlot {
    pub fn fmt_lean(&self) -> String {
        format!("{{ size := {}, align := {} }}", self.size, self.align)
    }
}

/// Basic block (`ProofLib.V4.V4Block`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V4Block {
    pub params: Vec<Ty>,
    pub ops: Vec<Op>,
    pub term: Term,
}

impl V4Block {
    pub fn fmt_lean(&self) -> String {
        format!(
            "{{ params := {}, ops := {}, term := {} }}",
            fmt_lean_list(&self.params, |t| t.fmt_lean()),
            fmt_lean_list(&self.ops, |o| o.fmt_lean()),
            self.term.fmt_lean()
        )
    }
}

/// Function IR (`ProofLib.V4.V4Fn`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V4Fn {
    pub cc: CallConvId,
    pub entry: BlockId,
    pub allocas: Vec<AllocaSlot>,
    pub blocks: Vec<V4Block>,
}

impl V4Fn {
    pub fn fmt_lean(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "{{ cc := {}, entry := {}, allocas := {}, blocks := [",
            self.cc,
            self.entry,
            fmt_lean_list(&self.allocas, |a| a.fmt_lean())
        );
        for (i, blk) in self.blocks.iter().enumerate() {
            let sep = if i + 1 < self.blocks.len() { "," } else { "" };
            let _ = writeln!(out, "  {}{sep}", blk.fmt_lean());
        }
        out.push_str("] }");
        out
    }
}

// ============================================================================
// CallConv, Leakage Model, & L2 Hints (`Core/CallConv.lean`, `L2/Raise.lean`)
// ============================================================================

/// Side-channel leakage model (`ProofLib.V4.LeakModel`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LeakModel {
    Erased,
    Traced,
}

impl LeakModel {
    pub fn fmt_lean(self) -> String {
        match self {
            LeakModel::Erased => ".erased",
            LeakModel::Traced => ".traced",
        }
        .to_string()
    }
}

/// Pure-island effect class (`ProofLib.V4.RawEffect`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RawEffect {
    PureDet,
    PureUndef,
}

impl RawEffect {
    pub fn fmt_lean(self) -> String {
        match self {
            RawEffect::PureDet => ".pureDet",
            RawEffect::PureUndef => ".pureUndef",
        }
        .to_string()
    }
}

/// Pure-island timing class (`ProofLib.V4.RawTiming`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RawTiming {
    DitSafe,
    LeakInputs,
    VarTime,
}

impl RawTiming {
    pub fn fmt_lean(self) -> String {
        match self {
            RawTiming::DitSafe => ".ditSafe",
            RawTiming::LeakInputs => ".leakInputs",
            RawTiming::VarTime => ".varTime",
        }
        .to_string()
    }
}

/// Individual canonical L2 raising pass (`ProofLib.V4.L2.L2PassKind`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum L2PassKind {
    ExplodedFlagCmpFusion,
    PartialRegInsertFold,
    RodataConstFold,
    AlgebraicSimplify,
    StoreCoalesce,
    DeadCodeElim,
}

impl L2PassKind {
    pub fn fmt_lean(self) -> String {
        match self {
            L2PassKind::ExplodedFlagCmpFusion => ".explodedFlagCmpFusion",
            L2PassKind::PartialRegInsertFold => ".partialRegInsertFold",
            L2PassKind::RodataConstFold => ".rodataConstFold",
            L2PassKind::AlgebraicSimplify => ".algebraicSimplify",
            L2PassKind::StoreCoalesce => ".storeCoalesce",
            L2PassKind::DeadCodeElim => ".deadCodeElim",
        }
        .to_string()
    }
}

/// Contiguous read-only byte slice anchored at `sym + addend` (`ProofLib.V4.L2.RodataEntry`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RodataEntry {
    pub sym: SymId,
    pub addend: i64,
    pub bytes: Vec<u8>,
}

impl RodataEntry {
    pub fn fmt_lean(&self) -> String {
        format!(
            "{{ sym := {}, addend := {}, bytes := {} }}",
            self.sym,
            self.addend,
            fmt_lean_list(&self.bytes, |b| fmt_lean_bv8(*b))
        )
    }
}

/// Pure-island metadata entry for L2 DCE (`ProofLib.V4.L2.RawTableEntry`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RawTableEntry {
    pub id: RawId,
    pub effect: RawEffect,
    pub timing: RawTiming,
    pub ret_tys: Vec<Ty>,
}

impl RawTableEntry {
    pub fn fmt_lean(&self) -> String {
        format!(
            "(0x{:x}, {}, {}, {})",
            self.id,
            self.effect.fmt_lean(),
            self.timing.fmt_lean(),
            fmt_lean_list(&self.ret_tys, |t| t.fmt_lean())
        )
    }
}

/// Composed L2 raising hints (`ProofLib.V4.L2.L2Hints`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct L2Hints {
    pub passes: Vec<L2PassKind>,
    pub rodata: Vec<RodataEntry>,
    pub raw_table: Vec<RawTableEntry>,
    pub store_coalesce_enabled: bool,
}

impl Default for L2Hints {
    fn default() -> Self {
        Self::canonical_erased()
    }
}

impl L2Hints {
    pub fn canonical_erased() -> Self {
        Self {
            passes: vec![
                L2PassKind::ExplodedFlagCmpFusion,
                L2PassKind::PartialRegInsertFold,
                L2PassKind::RodataConstFold,
                L2PassKind::AlgebraicSimplify,
                L2PassKind::StoreCoalesce,
                L2PassKind::DeadCodeElim,
            ],
            rodata: Vec::new(),
            raw_table: Vec::new(),
            store_coalesce_enabled: true,
        }
    }

    pub fn fmt_lean(&self) -> String {
        format!(
            "{{ passes := {}, rodata := {}, rawTable := {}, storeCoalesceEnabled := {} }}",
            fmt_lean_list(&self.passes, |p| p.fmt_lean()),
            fmt_lean_list(&self.rodata, |r| r.fmt_lean()),
            fmt_lean_list(&self.raw_table, |r| r.fmt_lean()),
            self.store_coalesce_enabled
        )
    }
}

// ============================================================================
// Object Linking & ABI Types (`AtomSep.ObjLink`, `ProofLib.Arm64.V4`)
// ============================================================================

/// Collision-free section atom identifier (`AtomSep.ObjLink.AtomId`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AtomId {
    pub unit: String,
    pub idx: usize,
}

impl AtomId {
    pub fn new(unit: impl Into<String>, idx: usize) -> Self {
        Self {
            unit: unit.into(),
            idx,
        }
    }

    pub fn fmt_lean(&self) -> String {
        format!(
            "{{ unit := {}, idx := {} }}",
            fmt_lean_string(&self.unit),
            self.idx
        )
    }
}

/// Relocation target (`AtomSep.ObjLink.TargetRef`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetRef {
    Atom { id: AtomId, sec_off: usize },
    Sym { name: String, weak: bool },
}

impl TargetRef {
    pub fn fmt_lean(&self) -> String {
        match self {
            TargetRef::Atom { id, sec_off } => format!(".atom {} {sec_off}", id.fmt_lean()),
            TargetRef::Sym { name, weak } => format!(".sym {} {weak}", fmt_lean_string(name)),
        }
    }
}

/// Calling-convention flavor (`ProofLib.Arm64.V4.AbiFlavor` / `AtomSep.ABI.AbiFlavor`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum AbiFlavor {
    #[default]
    Sysv,
    FixedX18,
}

impl AbiFlavor {
    pub fn fmt_lean(self) -> String {
        match self {
            AbiFlavor::Sysv => ".sysv",
            AbiFlavor::FixedX18 => ".fixedX18",
        }
        .to_string()
    }
}

/// Architectural AArch64 register / flag location (`ProofLib.Arm64.V4.Arm64Loc`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Arm64Loc {
    /// General-purpose register `x0..x30` (`0..=30`).
    X(u8),
    /// Stack pointer `sp`.
    Sp,
    /// SIMD/FP vector register `v0..v31` (`0..=31`).
    V(u8),
    FlagN,
    FlagZ,
    FlagC,
    FlagV,
}

impl Arm64Loc {
    /// Canonical total ordering rank matching Lean `arm64LocRank` (`0..=67`):
    /// - `.x n` => `n` (`0..=30`)
    /// - `.sp` => `31`
    /// - `.v n` => `32 + n` (`32..=63`)
    /// - `.flagN` => `64`, `.flagZ` => `65`, `.flagC` => `66`, `.flagV` => `67`.
    #[inline]
    pub const fn arm64_loc_rank(self) -> usize {
        match self {
            Arm64Loc::X(n) => n as usize,
            Arm64Loc::Sp => 31,
            Arm64Loc::V(n) => 32 + n as usize,
            Arm64Loc::FlagN => 64,
            Arm64Loc::FlagZ => 65,
            Arm64Loc::FlagC => 66,
            Arm64Loc::FlagV => 67,
        }
    }

    #[inline]
    pub const fn ty(self) -> Ty {
        match self {
            Arm64Loc::X(_) | Arm64Loc::Sp => Ty::Int(W::W64),
            Arm64Loc::V(_) => Ty::V128,
            Arm64Loc::FlagN | Arm64Loc::FlagZ | Arm64Loc::FlagC | Arm64Loc::FlagV => Ty::Bool,
        }
    }

    #[inline]
    pub const fn is_eligible_island_loc(self) -> bool {
        !matches!(self, Arm64Loc::Sp)
    }

    pub fn fmt_lean(self) -> String {
        match self {
            Arm64Loc::X(n) => format!(".x {n}"),
            Arm64Loc::Sp => ".sp".to_string(),
            Arm64Loc::V(n) => format!(".v {n}"),
            Arm64Loc::FlagN => ".flagN".to_string(),
            Arm64Loc::FlagZ => ".flagZ".to_string(),
            Arm64Loc::FlagC => ".flagC".to_string(),
            Arm64Loc::FlagV => ".flagV".to_string(),
        }
    }
}

impl PartialOrd for Arm64Loc {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Arm64Loc {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.arm64_loc_rank().cmp(&other.arm64_loc_rank())
    }
}

/// Callee-saved location tracking state (`ProofLib.V4.L1.SavedLocState`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum SavedLocState {
    #[default]
    InReg,
    Spilled {
        off_from_entry_sp: i64,
        w: MemW,
    },
}

impl SavedLocState {
    pub fn fmt_lean(self) -> String {
        match self {
            SavedLocState::InReg => ".inReg".to_string(),
            SavedLocState::Spilled {
                off_from_entry_sp,
                w,
            } => format!(
                ".spilled {} {}",
                fmt_lean_int_arg(off_from_entry_sp),
                w.fmt_lean()
            ),
        }
    }
}

/// Stack spill slot descriptor (`ProofLib.V4.L1.SpillSlotDesc`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SpillSlotDesc {
    pub slot: AllocaId,
    pub offset_from_entry_sp: i64,
    pub size: usize,
}

impl SpillSlotDesc {
    pub fn fmt_lean(&self) -> String {
        format!(
            "{{ slot := {}, offsetFromEntrySp := {}, size := {} }}",
            self.slot, self.offset_from_entry_sp, self.size
        )
    }
}

/// Stack frame layout chunk (`ProofLib.Arm64.V4.FrameChunk`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameChunk {
    Saved,
    LocalAlloca { slot: AllocaId, size: usize },
    Pad(usize),
}

impl FrameChunk {
    #[inline]
    pub const fn bytes(self) -> usize {
        match self {
            FrameChunk::Saved => 8,
            FrameChunk::LocalAlloca { size, .. } | FrameChunk::Pad(size) => size,
        }
    }

    pub fn fmt_lean(self) -> String {
        match self {
            FrameChunk::Saved => ".saved".to_string(),
            FrameChunk::LocalAlloca { slot, size } => format!(".localAlloca {slot} {size}"),
            FrameChunk::Pad(size) => format!(".pad {size}"),
        }
    }
}

/// Calling convention descriptor (`ProofLib.V4.CallConv Arm64Loc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallConvSpec {
    pub arg_locs: Vec<Arm64Loc>,
    pub ret_locs: Vec<Arm64Loc>,
    pub preserved_locs: Vec<Arm64Loc>,
    pub arg_tys: Vec<Ty>,
    pub ret_tys: Vec<Ty>,
    pub stack_align: usize,
    pub caller_return_slot: bool,
}

impl CallConvSpec {
    /// Construct an AAPCS64 calling convention with standard preserved registers
    /// (`x19..x29, v8..v15, sp`) and inferred argument/return types.
    pub fn aapcs64(arg_locs: Vec<Arm64Loc>, ret_locs: Vec<Arm64Loc>) -> Self {
        let mut preserved_locs = Vec::with_capacity(20);
        for n in 19..=29u8 {
            preserved_locs.push(Arm64Loc::X(n));
        }
        for n in 8..=15u8 {
            preserved_locs.push(Arm64Loc::V(n));
        }
        preserved_locs.push(Arm64Loc::Sp);
        let arg_tys = arg_locs.iter().map(|l| l.ty()).collect();
        let ret_tys = ret_locs.iter().map(|l| l.ty()).collect();
        Self {
            arg_locs,
            ret_locs,
            preserved_locs,
            arg_tys,
            ret_tys,
            stack_align: 16,
            caller_return_slot: false,
        }
    }

    pub fn fmt_lean(&self) -> String {
        format!(
            "{{ argLocs := {}, retLocs := {}, preservedLocs := {}, argTys := {}, retTys := {}, stackAlign := {}, callerReturnSlot := {} }}",
            fmt_lean_list(&self.arg_locs, |l| l.fmt_lean()),
            fmt_lean_list(&self.ret_locs, |l| l.fmt_lean()),
            fmt_lean_list(&self.preserved_locs, |l| l.fmt_lean()),
            fmt_lean_list(&self.arg_tys, |t| t.fmt_lean()),
            fmt_lean_list(&self.ret_tys, |t| t.fmt_lean()),
            self.stack_align,
            self.caller_return_slot
        )
    }
}

// ============================================================================
// Placement-Generic Bridge Hints (`ProofLib/Arm64/V4/Arm64AtomBridge.lean`)
// ============================================================================

/// Direct callee descriptor (`Arm64AtomCalleeDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64CalleeDesc {
    pub sym: SymId,
    pub target: TargetRef,
    pub addend: i64,
    pub cc_id: CallConvId,
    pub stack_need: usize,
    pub flavor: AbiFlavor,
    pub preserve_d_regs: Vec<usize>,
}

pub type Arm64AtomCalleeDesc = Arm64CalleeDesc;
pub type Arm64TailAllocCalleeDesc = Arm64CalleeDesc;

impl Arm64CalleeDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("sym := {}", self.sym),
            format!("target := {}", self.target.fmt_lean()),
        ];
        if self.addend != 0 {
            fields.push(format!("addend := {}", self.addend));
        }
        fields.push(format!("ccId := {}", self.cc_id));
        fields.push(format!("stackNeed := {}", self.stack_need));
        if self.flavor != AbiFlavor::Sysv {
            fields.push(format!("flavor := {}", self.flavor.fmt_lean()));
        }
        if !self.preserve_d_regs.is_empty() {
            fields.push(format!(
                "preserveDRegs := {}",
                fmt_lean_nat_list(&self.preserve_d_regs)
            ));
        }
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Static data reference descriptor (`Arm64DataRefDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64DataRefDesc {
    pub sym: SymId,
    pub target: TargetRef,
    pub addend: i64,
    pub sym_addend: i64,
}

impl Arm64DataRefDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("sym := {}", self.sym),
            format!("target := {}", self.target.fmt_lean()),
        ];
        if self.addend != 0 {
            fields.push(format!("addend := {}", self.addend));
        }
        if self.sym_addend != 0 {
            fields.push(format!("symAddend := {}", self.sym_addend));
        }
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Symbol address descriptor (`Arm64AtomSymDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64AtomSymDesc {
    pub sym: SymId,
    pub target: TargetRef,
    pub addend: i64,
}

impl Arm64AtomSymDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("sym := {}", self.sym),
            format!("target := {}", self.target.fmt_lean()),
        ];
        if self.addend != 0 {
            fields.push(format!("addend := {}", self.addend));
        }
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Standalone GOT reference descriptor (`Arm64GotRefDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64GotRefDesc {
    pub page_sym: SymId,
    pub target_sym: SymId,
    pub target: TargetRef,
}

impl Arm64GotRefDesc {
    pub fn fmt_lean(&self) -> String {
        format!(
            "{{ pageSym := {}, targetSym := {}, target := {} }}",
            self.page_sym,
            self.target_sym,
            self.target.fmt_lean()
        )
    }
}

/// Fused or standalone GOT pair descriptor (`Arm64GotPairDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64GotPairDesc {
    pub sym: SymId,
    pub target: TargetRef,
    pub addend: i64,
    pub sym_addend: i64,
}

impl Arm64GotPairDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("sym := {}", self.sym),
            format!("target := {}", self.target.fmt_lean()),
        ];
        if self.addend != 0 {
            fields.push(format!("addend := {}", self.addend));
        }
        if self.sym_addend != 0 {
            fields.push(format!("symAddend := {}", self.sym_addend));
        }
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Static-ELF TLSDESC sequence descriptor (`Arm64TlsDescRefDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64TlsDescRefDesc {
    pub sym: SymId,
    pub target: TargetRef,
    pub addend: i64,
    pub sym_addend: i64,
}

impl Arm64TlsDescRefDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("sym := {}", self.sym),
            format!("target := {}", self.target.fmt_lean()),
        ];
        if self.addend != 0 {
            fields.push(format!("addend := {}", self.addend));
        }
        if self.sym_addend != 0 {
            fields.push(format!("symAddend := {}", self.sym_addend));
        }
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Indirect call/tail-call descriptor (`Arm64IndCallDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64IndCallDesc {
    pub offset: usize,
    pub cc_id: CallConvId,
    pub flavor: AbiFlavor,
    pub is_tail: bool,
    pub off: usize,
    pub stack_need: usize,
}

impl Arm64IndCallDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = Vec::new();
        if self.offset != 0 {
            fields.push(format!("offset := {}", self.offset));
        }
        fields.push(format!("ccId := {}", self.cc_id));
        if self.flavor != AbiFlavor::Sysv {
            fields.push(format!("flavor := {}", self.flavor.fmt_lean()));
        }
        if self.is_tail {
            fields.push("isTail := true".to_string());
        }
        if self.off != 0 {
            fields.push(format!("off := {}", self.off));
        }
        if self.stack_need != 0 {
            fields.push(format!("stackNeed := {}", self.stack_need));
        }
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Jump-table `BR` hint (`Arm64JumpTableHint`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64JumpTableHint {
    pub off: usize,
    pub self_sym: SymId,
    pub shift: usize,
    pub scrut_loc: Arm64Loc,
    pub arm_offsets: Vec<usize>,
    pub def_offset: Option<usize>,
    pub is_stride: bool,
}

impl Arm64JumpTableHint {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("off := {}", self.off),
            format!("selfSym := {}", self.self_sym),
        ];
        if self.shift != 0 {
            fields.push(format!("shift := {}", self.shift));
        }
        fields.push(format!("scrutLoc := {}", self.scrut_loc.fmt_lean()));
        fields.push(format!(
            "armOffsets := {}",
            fmt_lean_nat_list(&self.arm_offsets)
        ));
        if let Some(d) = self.def_offset {
            fields.push(format!("defOffset? := some {d}"));
        }
        if !self.is_stride {
            fields.push("isStride := false".to_string());
        }
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Extended indirect callee descriptor (`Arm64IndCalleeDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64IndCalleeExtDesc {
    pub off: usize,
    pub cc_id: CallConvId,
    pub stack_need: usize,
    pub flavor: AbiFlavor,
}

pub type Arm64IndCalleeDesc = Arm64IndCalleeExtDesc;

impl Arm64IndCalleeExtDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("off := {}", self.off),
            format!("ccId := {}", self.cc_id),
            format!("stackNeed := {}", self.stack_need),
        ];
        if self.flavor != AbiFlavor::Sysv {
            fields.push(format!("flavor := {}", self.flavor.fmt_lean()));
        }
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Fused 6-instruction relative jump table descriptor (`Arm64JumpTableDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64JumpTableExtDesc {
    pub off: usize,
    pub tbl_sym: SymId,
    pub tbl_addend: i64,
    pub entries: Vec<u16>,
    pub arms: Vec<BlockId>,
}

pub type Arm64JumpTableDesc = Arm64JumpTableExtDesc;

impl Arm64JumpTableExtDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("off := {}", self.off),
            format!("tblSym := {}", self.tbl_sym),
        ];
        if self.tbl_addend != 0 {
            fields.push(format!("tblAddend := {}", self.tbl_addend));
        }
        fields.push(format!(
            "entries := {}",
            fmt_lean_list(&self.entries, |e| fmt_lean_bv16(*e))
        ));
        fields.push(format!("arms := {}", fmt_lean_nat_list(&self.arms)));
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Per-block verification hint (`Arm64AtomBlockHint`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64AtomBlockHint {
    pub off: usize,
    pub insns_len: usize,
    pub entry_locs: Vec<(Arm64Loc, VarId)>,
    pub sp_off: i64,
    pub saved: Vec<(Arm64Loc, SavedLocState)>,
    pub ret_state: SavedLocState,
    pub free_slots: Vec<i64>,
    pub dead: bool,
    pub stop: bool,
    pub undef_locs: Vec<Arm64Loc>,
    pub d64_spills: Vec<(Arm64Loc, i64)>,
}

impl Arm64AtomBlockHint {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("off := {}", self.off),
            format!("insnsLen := {}", self.insns_len),
            format!(
                "entryLocs := {}",
                fmt_lean_list(&self.entry_locs, |(l, v)| format!(
                    "({}, {v})",
                    l.fmt_lean()
                ))
            ),
            format!("spOff := {}", self.sp_off),
            format!(
                "saved := {}",
                fmt_lean_list(&self.saved, |(l, s)| format!(
                    "({}, {})",
                    l.fmt_lean(),
                    s.fmt_lean()
                ))
            ),
            format!("retState := {}", self.ret_state.fmt_lean()),
            format!("freeSlots := {}", fmt_lean_int_list(&self.free_slots)),
        ];
        if self.dead {
            fields.push("dead := true".to_string());
        }
        if self.stop {
            fields.push("stop := true".to_string());
        }
        if !self.undef_locs.is_empty() {
            fields.push(format!(
                "undefLocs := {}",
                fmt_lean_list(&self.undef_locs, |l| l.fmt_lean())
            ));
        }
        if !self.d64_spills.is_empty() {
            fields.push(format!(
                "d64Spills := {}",
                fmt_lean_list(&self.d64_spills, |(l, o)| format!(
                    "({}, {o})",
                    l.fmt_lean()
                ))
            ));
        }
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Whole-atom Cert 1 verification hints (`Arm64AtomHints`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Arm64AtomHints {
    pub frame_size: usize,
    pub max_callee_stack: usize,
    pub chunks: Vec<FrameChunk>,
    pub spills: Vec<SpillSlotDesc>,
    pub callees: Vec<Arm64CalleeDesc>,
    pub blocks: Vec<Arm64AtomBlockHint>,
    pub data_refs: Vec<Arm64DataRefDesc>,
    pub got_refs: Vec<Arm64GotRefDesc>,
    pub ind_calls: Vec<Arm64IndCallDesc>,
    pub syms: Vec<Arm64AtomSymDesc>,
    pub ind_callees: Vec<Arm64IndCallDesc>,
    pub jump_tables: Vec<Arm64JumpTableHint>,
    pub got_pairs: Vec<Arm64GotPairDesc>,
    pub tls_desc_refs: Vec<Arm64TlsDescRefDesc>,
    pub tail_alloc_callees: Vec<Arm64TailAllocCalleeDesc>,
    pub ind_callees_ext: Vec<Arm64IndCalleeExtDesc>,
    pub tail_alloc_ind_callees: Vec<Arm64IndCalleeExtDesc>,
    pub jump_tables_ext: Vec<Arm64JumpTableExtDesc>,
}

impl Arm64AtomHints {
    pub fn fmt_lean(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "{{ frameSize := {}, maxCalleeStack := {}, chunks := {}, spills := {},",
            self.frame_size,
            self.max_callee_stack,
            fmt_lean_list(&self.chunks, |c| c.fmt_lean()),
            fmt_lean_list(&self.spills, |s| s.fmt_lean())
        );
        let _ = writeln!(
            out,
            "  callees := {},",
            fmt_lean_list(&self.callees, |c| c.fmt_lean())
        );
        if !self.data_refs.is_empty() {
            let _ = writeln!(
                out,
                "  dataRefs := {},",
                fmt_lean_list(&self.data_refs, |d| d.fmt_lean())
            );
        }
        if !self.got_refs.is_empty() {
            let _ = writeln!(
                out,
                "  gotRefs := {},",
                fmt_lean_list(&self.got_refs, |g| g.fmt_lean())
            );
        }
        if !self.ind_calls.is_empty() {
            let _ = writeln!(
                out,
                "  indCalls := {},",
                fmt_lean_list(&self.ind_calls, |c| c.fmt_lean())
            );
        }
        if !self.syms.is_empty() {
            let _ = writeln!(
                out,
                "  syms := {},",
                fmt_lean_list(&self.syms, |s| s.fmt_lean())
            );
        }
        if !self.ind_callees.is_empty() {
            let _ = writeln!(
                out,
                "  indCallees := {},",
                fmt_lean_list(&self.ind_callees, |c| c.fmt_lean())
            );
        }
        if !self.jump_tables.is_empty() {
            let _ = writeln!(
                out,
                "  jumpTables := {},",
                fmt_lean_list(&self.jump_tables, |j| j.fmt_lean())
            );
        }
        if !self.got_pairs.is_empty() {
            let _ = writeln!(
                out,
                "  gotPairs := {},",
                fmt_lean_list(&self.got_pairs, |g| g.fmt_lean())
            );
        }
        if !self.tls_desc_refs.is_empty() {
            let _ = writeln!(
                out,
                "  tlsDescRefs := {},",
                fmt_lean_list(&self.tls_desc_refs, |t| t.fmt_lean())
            );
        }
        if !self.tail_alloc_callees.is_empty() {
            let _ = writeln!(
                out,
                "  tailAllocCallees := {},",
                fmt_lean_list(&self.tail_alloc_callees, |c| c.fmt_lean())
            );
        }
        if !self.ind_callees_ext.is_empty() {
            let _ = writeln!(
                out,
                "  indCalleesExt := {},",
                fmt_lean_list(&self.ind_callees_ext, |c| c.fmt_lean())
            );
        }
        if !self.tail_alloc_ind_callees.is_empty() {
            let _ = writeln!(
                out,
                "  tailAllocIndCallees := {},",
                fmt_lean_list(&self.tail_alloc_ind_callees, |c| c.fmt_lean())
            );
        }
        if !self.jump_tables_ext.is_empty() {
            let _ = writeln!(
                out,
                "  jumpTablesExt := {},",
                fmt_lean_list(&self.jump_tables_ext, |j| j.fmt_lean())
            );
        }
        out.push_str("  blocks := [\n");
        for (i, blk) in self.blocks.iter().enumerate() {
            let sep = if i + 1 < self.blocks.len() { "," } else { "" };
            let _ = writeln!(out, "    {}{sep}", blk.fmt_lean());
        }
        out.push_str("  ] }");
        out
    }
}

// ============================================================================
// CPS / Exception-Handling Hints (`ProofLib/Arm64/V4/Arm64AtomCps.lean`)
// ============================================================================

/// Relocated `ADRP+ADD` symbol descriptor for CPS atoms (`CpsAdrpSymDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CpsAdrpSymDesc {
    pub off: usize,
    pub sym: SymId,
    pub target: TargetRef,
    pub addend: i64,
}

impl CpsAdrpSymDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("off := {}", self.off),
            format!("sym := {}", self.sym),
            format!("target := {}", self.target.fmt_lean()),
        ];
        if self.addend != 0 {
            fields.push(format!("addend := {}", self.addend));
        }
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Noreturn CPS call descriptor (`CpsNoreturnDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CpsNoreturnDesc {
    pub off: usize,
    pub sym: SymId,
    pub target: TargetRef,
    pub addend: i64,
    pub cc_id: CallConvId,
    pub arg_locs: Vec<Arm64Loc>,
    pub sp_off: i64,
    pub saved: Vec<(Arm64Loc, SavedLocState)>,
    pub ret_state: SavedLocState,
    pub free_slots: Vec<i64>,
}

impl CpsNoreturnDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("off := {}", self.off),
            format!("sym := {}", self.sym),
            format!("target := {}", self.target.fmt_lean()),
        ];
        if self.addend != 0 {
            fields.push(format!("addend := {}", self.addend));
        }
        fields.push(format!("ccId := {}", self.cc_id));
        fields.push(format!(
            "argLocs := {}",
            fmt_lean_list(&self.arg_locs, |l| l.fmt_lean())
        ));
        fields.push(format!("spOff := {}", self.sp_off));
        fields.push(format!(
            "saved := {}",
            fmt_lean_list(&self.saved, |(l, s)| format!(
                "({}, {})",
                l.fmt_lean(),
                s.fmt_lean()
            ))
        ));
        fields.push(format!("retState := {}", self.ret_state.fmt_lean()));
        fields.push(format!(
            "freeSlots := {}",
            fmt_lean_int_list(&self.free_slots)
        ));
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Throwing invoke call descriptor with landing pad (`CpsInvokeDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CpsInvokeDesc {
    pub off: usize,
    pub lp_off: usize,
    pub sym: SymId,
    pub target: TargetRef,
    pub addend: i64,
    pub cc_id: CallConvId,
    pub arg_locs: Vec<Arm64Loc>,
    pub sp_off: i64,
    pub saved: Vec<(Arm64Loc, SavedLocState)>,
    pub ret_state: SavedLocState,
    pub free_slots: Vec<i64>,
}

impl CpsInvokeDesc {
    pub fn fmt_lean(&self) -> String {
        let mut fields = vec![
            format!("off := {}", self.off),
            format!("lpOff := {}", self.lp_off),
            format!("sym := {}", self.sym),
            format!("target := {}", self.target.fmt_lean()),
        ];
        if self.addend != 0 {
            fields.push(format!("addend := {}", self.addend));
        }
        fields.push(format!("ccId := {}", self.cc_id));
        fields.push(format!(
            "argLocs := {}",
            fmt_lean_list(&self.arg_locs, |l| l.fmt_lean())
        ));
        fields.push(format!("spOff := {}", self.sp_off));
        fields.push(format!(
            "saved := {}",
            fmt_lean_list(&self.saved, |(l, s)| format!(
                "({}, {})",
                l.fmt_lean(),
                s.fmt_lean()
            ))
        ));
        fields.push(format!("retState := {}", self.ret_state.fmt_lean()));
        fields.push(format!(
            "freeSlots := {}",
            fmt_lean_int_list(&self.free_slots)
        ));
        format!("{{ {} }}", fields.join(", "))
    }
}

/// Per-block hint in `CpsAtomHints` (identical Lean type `Arm64AtomBlockHint`).
pub type CpsBlockHint = Arm64AtomBlockHint;

/// Whole-atom CPS / landing-pad verification hints (`CpsAtomHints`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CpsAtomHints {
    pub entry_off: usize,
    pub entry_arg_locs: Vec<Arm64Loc>,
    pub entry_sp_off: i64,
    pub entry_saved: Vec<(Arm64Loc, SavedLocState)>,
    pub entry_ret_state: SavedLocState,
    pub frame_size: usize,
    pub max_callee_stack: usize,
    pub chunks: Vec<FrameChunk>,
    pub spills: Vec<SpillSlotDesc>,
    pub callees: Vec<Arm64CalleeDesc>,
    pub adrp_syms: Vec<CpsAdrpSymDesc>,
    pub cps_calls: Vec<CpsNoreturnDesc>,
    pub invokes: Vec<CpsInvokeDesc>,
    pub blocks: Vec<CpsBlockHint>,
}

impl CpsAtomHints {
    pub fn fmt_lean(&self) -> String {
        let mut out = String::new();
        out.push_str("{\n");
        if self.entry_off != 0 {
            let _ = writeln!(out, "  entryOff := {},", self.entry_off);
        }
        let _ = writeln!(
            out,
            "  entryArgLocs := {},",
            fmt_lean_list(&self.entry_arg_locs, |l| l.fmt_lean())
        );
        if self.entry_sp_off != 0 {
            let _ = writeln!(out, "  entrySpOff := {},", self.entry_sp_off);
        }
        let _ = writeln!(
            out,
            "  entrySaved := {},",
            fmt_lean_list(&self.entry_saved, |(l, s)| format!(
                "({}, {})",
                l.fmt_lean(),
                s.fmt_lean()
            ))
        );
        if self.entry_ret_state != SavedLocState::InReg {
            let _ = writeln!(out, "  entryRetState := {},", self.entry_ret_state.fmt_lean());
        }
        let _ = writeln!(
            out,
            "  frameSize := {}, maxCalleeStack := {}, chunks := {},",
            self.frame_size,
            self.max_callee_stack,
            fmt_lean_list(&self.chunks, |c| c.fmt_lean())
        );
        if !self.spills.is_empty() {
            let _ = writeln!(
                out,
                "  spills := {},",
                fmt_lean_list(&self.spills, |s| s.fmt_lean())
            );
        }
        if !self.callees.is_empty() {
            let _ = writeln!(
                out,
                "  callees := {},",
                fmt_lean_list(&self.callees, |c| c.fmt_lean())
            );
        }
        if !self.adrp_syms.is_empty() {
            let _ = writeln!(
                out,
                "  adrpSyms := {},",
                fmt_lean_list(&self.adrp_syms, |a| a.fmt_lean())
            );
        }
        if !self.cps_calls.is_empty() {
            let _ = writeln!(
                out,
                "  cpsCalls := {},",
                fmt_lean_list(&self.cps_calls, |c| c.fmt_lean())
            );
        }
        if !self.invokes.is_empty() {
            let _ = writeln!(
                out,
                "  invokes := {},",
                fmt_lean_list(&self.invokes, |inv| inv.fmt_lean())
            );
        }
        out.push_str("  blocks := [\n");
        for (i, blk) in self.blocks.iter().enumerate() {
            let sep = if i + 1 < self.blocks.len() { "," } else { "" };
            let _ = writeln!(out, "    {}{sep}", blk.fmt_lean());
        }
        out.push_str("  ] }");
        out
    }
}

// ============================================================================
// Concrete-ELF Atom Hints (`ConcreteAtomHints`, `ConcreteCustomKind`)
// ============================================================================

/// Custom-block specification for concrete-ELF V4 synthesis (`ConcreteCustomSpec`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConcreteCustomKind {
    InvokeCall26 {
        off: usize,
        sym: SymId,
        cc_id: CallConvId,
        arg_locs: Vec<Arm64Loc>,
        preserved_locs: Vec<Arm64Loc>,
        norm_off: usize,
        lp_off: usize,
    },
    StopAtOff {
        off: usize,
        ret_locs: Vec<Arm64Loc>,
    },
    AndSpNeg16 {
        off: usize,
        next_off: usize,
    },
}

impl ConcreteCustomKind {
    #[inline]
    pub const fn off(&self) -> usize {
        match self {
            ConcreteCustomKind::InvokeCall26 { off, .. }
            | ConcreteCustomKind::StopAtOff { off, .. }
            | ConcreteCustomKind::AndSpNeg16 { off, .. } => *off,
        }
    }

    pub fn fmt_lean(&self) -> String {
        match self {
            ConcreteCustomKind::InvokeCall26 {
                off,
                sym,
                cc_id,
                arg_locs,
                preserved_locs,
                norm_off,
                lp_off,
            } => format!(
                ".invokeCall26 {off} {sym} {cc_id} {} {} {norm_off} {lp_off}",
                fmt_lean_list(arg_locs, |l| l.fmt_lean()),
                fmt_lean_list(preserved_locs, |l| l.fmt_lean())
            ),
            ConcreteCustomKind::StopAtOff { off, ret_locs } => {
                format!(
                    ".stopAtOff {off} {}",
                    fmt_lean_list(ret_locs, |l| l.fmt_lean())
                )
            }
            ConcreteCustomKind::AndSpNeg16 { off, next_off } => {
                format!(".andSpNeg16 {off} {next_off}")
            }
        }
    }
}

/// Per-block hint in `ConcreteAtomHints` (identical Lean type `Arm64AtomBlockHint`).
pub type ConcreteBlockHint = Arm64AtomBlockHint;

/// Concrete-ELF whole-atom hints (`ConcreteAtomHints`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ConcreteAtomHints {
    pub entry_off: usize,
    pub entry_sp_off: i64,
    pub frame_size: usize,
    pub chunks: Vec<FrameChunk>,
    pub spills: Vec<SpillSlotDesc>,
    pub custom_blocks: Vec<BlockId>,
    pub blocks: Vec<ConcreteBlockHint>,
}

impl ConcreteAtomHints {
    pub fn fmt_lean(&self) -> String {
        let mut out = String::new();
        out.push_str("{\n");
        if self.entry_off != 0 {
            let _ = writeln!(out, "  entryOff := {},", self.entry_off);
        }
        if self.entry_sp_off != 0 {
            let _ = writeln!(out, "  entrySpOff := {},", self.entry_sp_off);
        }
        let _ = writeln!(
            out,
            "  frameSize := {}, chunks := {},",
            self.frame_size,
            fmt_lean_list(&self.chunks, |c| c.fmt_lean())
        );
        if !self.spills.is_empty() {
            let _ = writeln!(
                out,
                "  spills := {},",
                fmt_lean_list(&self.spills, |s| s.fmt_lean())
            );
        }
        if !self.custom_blocks.is_empty() {
            let _ = writeln!(
                out,
                "  customBlocks := {},",
                fmt_lean_nat_list(&self.custom_blocks)
            );
        }
        out.push_str("  blocks := [\n");
        for (i, blk) in self.blocks.iter().enumerate() {
            let sep = if i + 1 < self.blocks.len() { "," } else { "" };
            let _ = writeln!(out, "    {}{sep}", blk.fmt_lean());
        }
        out.push_str("  ] }");
        out
    }
}

/// Metadata describing one GOT-indirect symbol reference for the extended syscall/GOT bridge
/// (`MuslGotRefDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MuslGotRefDesc {
    pub sym: SymId,
    pub got_page_sym: SymId,
    pub target: TargetRef,
}

impl MuslGotRefDesc {
    pub fn fmt_lean(&self) -> String {
        format!(
            "{{ sym := {}, gotPageSym := {}, target := {} }}",
            self.sym,
            self.got_page_sym,
            self.target.fmt_lean()
        )
    }
}

/// Metadata describing one indirect call (`BLR`) or indirect tail call (`BR`) site (`MuslIndCallDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MuslIndCallDesc {
    pub off: usize,
    pub cc_id: CallConvId,
    pub stack_need: usize,
    pub flavor: AbiFlavor,
}

impl MuslIndCallDesc {
    pub fn fmt_lean(&self) -> String {
        format!(
            "{{ off := {}, ccId := {}, stackNeed := {}, flavor := {} }}",
            self.off,
            self.cc_id,
            self.stack_need,
            self.flavor.fmt_lean()
        )
    }
}

/// Metadata describing one `SVC #0` syscall site (`MuslSvcCallDesc`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MuslSvcCallDesc {
    pub off: usize,
    pub sym: SymId,
    pub cc_id: CallConvId,
    pub arg_locs: Vec<Arm64Loc>,
    pub exiting: bool,
}

impl MuslSvcCallDesc {
    pub fn fmt_lean(&self) -> String {
        format!(
            "{{ off := {}, sym := {}, ccId := {}, argLocs := {}, exiting := {} }}",
            self.off,
            self.sym,
            self.cc_id,
            fmt_lean_list(&self.arg_locs, |l| l.fmt_lean()),
            self.exiting
        )
    }
}

/// Whole-atom Cert 1 hints for `checkMuslAtom` (`MuslAtomHints`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MuslAtomHints {
    pub frame_size: usize,
    pub max_callee_stack: usize,
    pub chunks: Vec<FrameChunk>,
    pub spills: Vec<SpillSlotDesc>,
    pub callees: Vec<Arm64AtomCalleeDesc>,
    pub blocks: Vec<Arm64AtomBlockHint>,
    pub data_refs: Vec<Arm64DataRefDesc>,
    pub got_refs: Vec<MuslGotRefDesc>,
    pub ind_calls: Vec<MuslIndCallDesc>,
    pub svc_calls: Vec<MuslSvcCallDesc>,
}

impl MuslAtomHints {
    pub fn fmt_lean(&self) -> String {
        let mut out = String::new();
        out.push_str("{\n");
        let _ = writeln!(
            out,
            "  frameSize := {}, maxCalleeStack := {}, chunks := {},",
            self.frame_size,
            self.max_callee_stack,
            fmt_lean_list(&self.chunks, |c| c.fmt_lean())
        );
        if !self.spills.is_empty() {
            let _ = writeln!(
                out,
                "  spills := {},",
                fmt_lean_list(&self.spills, |s| s.fmt_lean())
            );
        }
        if !self.callees.is_empty() {
            let _ = writeln!(
                out,
                "  callees := {},",
                fmt_lean_list(&self.callees, |c| c.fmt_lean())
            );
        }
        if !self.data_refs.is_empty() {
            let _ = writeln!(
                out,
                "  dataRefs := {},",
                fmt_lean_list(&self.data_refs, |d| d.fmt_lean())
            );
        }
        if !self.got_refs.is_empty() {
            let _ = writeln!(
                out,
                "  gotRefs := {},",
                fmt_lean_list(&self.got_refs, |g| g.fmt_lean())
            );
        }
        if !self.ind_calls.is_empty() {
            let _ = writeln!(
                out,
                "  indCalls := {},",
                fmt_lean_list(&self.ind_calls, |c| c.fmt_lean())
            );
        }
        if !self.svc_calls.is_empty() {
            let _ = writeln!(
                out,
                "  svcCalls := {},",
                fmt_lean_list(&self.svc_calls, |s| s.fmt_lean())
            );
        }
        out.push_str("  blocks := [\n");
        for (i, blk) in self.blocks.iter().enumerate() {
            let sep = if i + 1 < self.blocks.len() { "," } else { "" };
            let _ = writeln!(out, "    {}{sep}", blk.fmt_lean());
        }
        out.push_str("  ] }");
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arm64_loc_ranks_cover_0_through_67() {
        let mut ranks = Vec::new();
        for n in 0..=30u8 {
            assert_eq!(Arm64Loc::X(n).arm64_loc_rank(), n as usize);
            ranks.push(Arm64Loc::X(n).arm64_loc_rank());
        }
        assert_eq!(Arm64Loc::Sp.arm64_loc_rank(), 31);
        ranks.push(Arm64Loc::Sp.arm64_loc_rank());
        for n in 0..=31u8 {
            assert_eq!(Arm64Loc::V(n).arm64_loc_rank(), 32 + n as usize);
            ranks.push(Arm64Loc::V(n).arm64_loc_rank());
        }
        assert_eq!(Arm64Loc::FlagN.arm64_loc_rank(), 64);
        assert_eq!(Arm64Loc::FlagZ.arm64_loc_rank(), 65);
        assert_eq!(Arm64Loc::FlagC.arm64_loc_rank(), 66);
        assert_eq!(Arm64Loc::FlagV.arm64_loc_rank(), 67);
        ranks.extend([64, 65, 66, 67]);
        assert_eq!(ranks, (0..68).collect::<Vec<_>>());
    }

    #[test]
    fn lean_serialization_parenthesizes_negatives_and_compound_args() {
        let op_sym = Op::Pure(CorePureOp::SymAddr(3, -16), vec![]);
        assert_eq!(op_sym.fmt_lean(), ".pure (.symAddr 3 (-16)) []");

        let op_alloca = Op::Pure(CorePureOp::AllocaAddr(0, -8), vec![]);
        assert_eq!(op_alloca.fmt_lean(), ".pure (.allocaAddr 0 (-8)) []");

        let op_undef = Op::Undef(Ty::Int(W::W64));
        assert_eq!(op_undef.fmt_lean(), ".undef (.int .w64)");

        let op_sel = Op::Pure(CorePureOp::Select(Ty::Int(W::W32)), vec![2, 1, 0]);
        assert_eq!(op_sel.fmt_lean(), ".pure (.select (.int .w32)) [2, 1, 0]");

        let op_not = Op::Pure(CorePureOp::BoolNot, vec![0]);
        assert_eq!(op_not.fmt_lean(), ".pure .boolNot [0]");

        let op_const = Op::Pure(CorePureOp::Const(W::W8, 0x1ff), vec![]);
        assert_eq!(op_const.fmt_lean(), ".pure (.const .w8 0xff#8) []");

        let spilled = SavedLocState::Spilled {
            off_from_entry_sp: -16,
            w: MemW::W64,
        };
        assert_eq!(spilled.fmt_lean(), ".spilled (-16) .w64");

        let sw = Term::Switch(0, vec![(1, vec![0]), (2, vec![])], Some((3, vec![1])));
        assert_eq!(
            sw.fmt_lean(),
            ".switch 0 [(1, [0]), (2, [])] (some (3, [1]))"
        );
        let sw_none = Term::Switch(0, vec![], None);
        assert_eq!(sw_none.fmt_lean(), ".switch 0 [] none");
    }

    #[test]
    fn lean_serialization_v4fn_and_hints_compact() {
        let fn_ir = V4Fn {
            cc: 0,
            entry: 0,
            allocas: vec![AllocaSlot { size: 32, align: 8 }],
            blocks: vec![V4Block {
                params: vec![Ty::Int(W::W64)],
                ops: vec![Op::Pure(CorePureOp::Const(W::W64, 42), vec![])],
                term: Term::Ret(vec![0]),
            }],
        };
        let s = fn_ir.fmt_lean();
        assert!(s.contains("allocas := [{ size := 32, align := 8 }]"));
        assert!(s.contains("params := [.int .w64]"));
        assert!(s.contains(".const .w64 0x2a#64"));
        assert!(s.contains("term := .ret [0]"));

        let c_kind = ConcreteCustomKind::StopAtOff {
            off: 0x40,
            ret_locs: vec![Arm64Loc::X(0)],
        };
        assert_eq!(c_kind.fmt_lean(), ".stopAtOff 64 [.x 0]");
    }
}
