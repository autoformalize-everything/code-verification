// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` ProofLib V4 ISA-neutral Core IR types and static well-formedness checker.
//!
//! Directly mirrors `ProofLib/Core/V4/Core/IR.lean`:
//! - Closed scalar width (`W`) and memory width (`MemW`) enums eliminate illegal widths.
//! - Zero `IsaFlags` / `Val.flags` type: live flags explode to per-bit `Ty::Bool` SSA values,
//!   paired with fixed-polarity `adc`/`sbb` carry operations.
//! - All `CorePureOp` operations are total; machine fault preconditions lower to `Op::Assert`.
//! - `Op::IsaRaw` is pure-only; its `(RawEffect, RawTiming, ret_tys)` metadata lives in the
//!   function's `raw_table` keyed by `RawId`.
//! - `Op::Syscall` carries 6 arguments and returns 1 `w64` result against a whitelisted
//!   ISA-neutral `SyscallId` table.
//! - `Op::StoreExcl` models LL/SC status-returning exclusive stores; `Term::Switch` has
//!   default `unreachable`; `Term::Unreachable` merges inline traps.

use crate::call_conv::CallConvSpec;
use anyhow::{Result, bail};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub type VarId = u32;
pub type BlockId = u32;
pub type SymId = u32;
pub type AllocaId = u32;
pub type CallConvId = u32;
pub type RawId = u32;

/// Closed integer bit-width enum (`ProofLib.V4.Core.W`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum W {
    W8,
    W16,
    W32,
    W64,
}

impl W {
    pub const fn bits(self) -> u32 {
        match self {
            W::W8 => 8,
            W::W16 => 16,
            W::W32 => 32,
            W::W64 => 64,
        }
    }

    pub const fn bytes(self) -> u32 {
        self.bits() / 8
    }

    pub const fn mask(self) -> u64 {
        match self {
            W::W8 => 0xff,
            W::W16 => 0xffff,
            W::W32 => 0xffff_ffff,
            W::W64 => u64::MAX,
        }
    }

    pub const fn to_lean(self) -> &'static str {
        match self {
            W::W8 => ".w8",
            W::W16 => ".w16",
            W::W32 => ".w32",
            W::W64 => ".w64",
        }
    }

    pub const fn to_mem_w(self) -> MemW {
        match self {
            W::W8 => MemW::W8,
            W::W16 => MemW::W16,
            W::W32 => MemW::W32,
            W::W64 => MemW::W64,
        }
    }
}

/// Closed memory access width enum (`ProofLib.V4.Core.MemW`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MemW {
    W8,
    W16,
    W32,
    W64,
    W128,
}

impl MemW {
    pub const fn bits(self) -> u32 {
        match self {
            MemW::W8 => 8,
            MemW::W16 => 16,
            MemW::W32 => 32,
            MemW::W64 => 64,
            MemW::W128 => 128,
        }
    }

    pub const fn bytes(self) -> u32 {
        self.bits() / 8
    }

    pub const fn val_ty(self) -> Ty {
        match self {
            MemW::W8 => Ty::Int(W::W8),
            MemW::W16 => Ty::Int(W::W16),
            MemW::W32 => Ty::Int(W::W32),
            MemW::W64 => Ty::Int(W::W64),
            MemW::W128 => Ty::V128,
        }
    }

    pub const fn to_lean(self) -> &'static str {
        match self {
            MemW::W8 => ".w8",
            MemW::W16 => ".w16",
            MemW::W32 => ".w32",
            MemW::W64 => ".w64",
            MemW::W128 => ".w128",
        }
    }
}

/// Closed SSA value type (`ProofLib.V4.Core.Ty`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Ty {
    Int(W),
    V128,
    Bool,
}

impl Ty {
    pub fn to_lean(self) -> String {
        match self {
            Ty::Int(w) => format!("(.int {})", w.to_lean()),
            Ty::V128 => ".v128".to_string(),
            Ty::Bool => ".bool".to_string(),
        }
    }
}

/// Concrete SSA value (`ProofLib.V4.Core.Val`). No `Val.flags` constructor.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Val {
    Int(W, u64),
    V128(u128),
    Bool(bool),
}

impl Val {
    pub const fn ty(self) -> Ty {
        match self {
            Val::Int(w, _) => Ty::Int(w),
            Val::V128(_) => Ty::V128,
            Val::Bool(_) => Ty::Bool,
        }
    }

    pub fn to_lean(self) -> String {
        match self {
            Val::Int(w, v) => format!("(.int {} ({}#{}))", w.to_lean(), v & w.mask(), w.bits()),
            Val::V128(v) => format!("(.v128 ({}#128))", v),
            Val::Bool(b) => format!("(.bool {})", b),
        }
    }
}

/// Total binary integer operations (`CorePureOp.bin`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    MulhU,
    MulhS,
    UDiv,
    SDiv,
    URem,
    SRem,
    And,
    Or,
    Xor,
    Shl,
    LShr,
    AShr,
    RotR,
    RotL,
}

impl BinOp {
    pub const fn is_div_or_rem(self) -> bool {
        matches!(self, BinOp::UDiv | BinOp::SDiv | BinOp::URem | BinOp::SRem)
    }

    pub const fn is_signed_div(self) -> bool {
        matches!(self, BinOp::SDiv | BinOp::SRem)
    }

    pub const fn to_lean(self) -> &'static str {
        match self {
            BinOp::Add => ".add",
            BinOp::Sub => ".sub",
            BinOp::Mul => ".mul",
            BinOp::MulhU => ".mulhU",
            BinOp::MulhS => ".mulhS",
            BinOp::UDiv => ".udiv",
            BinOp::SDiv => ".sdiv",
            BinOp::URem => ".urem",
            BinOp::SRem => ".srem",
            BinOp::And => ".and",
            BinOp::Or => ".or",
            BinOp::Xor => ".xor",
            BinOp::Shl => ".shl",
            BinOp::LShr => ".lshr",
            BinOp::AShr => ".ashr",
            BinOp::RotR => ".ror",
            BinOp::RotL => ".rol",
        }
    }
}

/// Total unary integer operations (`CorePureOp.un`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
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
    pub const fn to_lean(self) -> &'static str {
        match self {
            UnOp::Neg => ".neg",
            UnOp::Not => ".not",
            UnOp::Clz => ".clz",
            UnOp::Ctz => ".ctz",
            UnOp::Popcnt => ".popcnt",
            UnOp::Bswap => ".bswap",
            UnOp::Rbit => ".rbit",
        }
    }
}

/// Integer comparison predicates producing `Ty::Bool` (`CorePureOp.cmp`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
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
    pub const fn invert(self) -> Self {
        match self {
            CmpPred::Eq => CmpPred::Ne,
            CmpPred::Ne => CmpPred::Eq,
            CmpPred::Ult => CmpPred::Uge,
            CmpPred::Ule => CmpPred::Ugt,
            CmpPred::Ugt => CmpPred::Ule,
            CmpPred::Uge => CmpPred::Ult,
            CmpPred::Slt => CmpPred::Sge,
            CmpPred::Sle => CmpPred::Sgt,
            CmpPred::Sgt => CmpPred::Sle,
            CmpPred::Sge => CmpPred::Slt,
        }
    }

    pub const fn to_lean(self) -> &'static str {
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
    }
}

/// Overflow predicates producing `Ty::Bool` (`CorePureOp.ovf`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum OvfPred {
    AddSigned,
    AddUnsigned,
    SubSigned,
    SubUnsigned,
    MulSigned,
    MulUnsigned,
    NegSigned,
}

impl OvfPred {
    pub const fn to_lean(self) -> &'static str {
        match self {
            OvfPred::AddSigned => ".addS",
            OvfPred::AddUnsigned => ".addU",
            OvfPred::SubSigned => ".subS",
            OvfPred::SubUnsigned => ".subU",
            OvfPred::MulSigned => ".mulS",
            OvfPred::MulUnsigned => ".mulU",
            OvfPred::NegSigned => ".negS",
        }
    }
}

/// Total ISA-neutral pure operations (`ProofLib.V4.Core.CorePureOp`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CorePureOp {
    Const(W, u64),
    Const128(u128),
    ConstBool(bool),
    SymAddr { sym: SymId, addend: i64 },
    AllocaAddr { slot: AllocaId, off: i64 },
    TlsBase,
    Bin(BinOp, W),
    Un(UnOp, W),
    /// Fixed-polarity add-with-carry: `a + b + (if c then 1 else 0)`.
    Adc(W),
    /// Fixed-polarity unsigned carry-out of `a + b + c`.
    AdcCarry(W),
    /// Fixed-polarity signed overflow of `a + b + c`.
    AdcOvf(W),
    /// Fixed-polarity subtract-with-borrow: `a - b - (if borrow then 1 else 0)`.
    /// ARM `sbcs` inserts one `BoolNot` on the incoming carry flag at L1.
    Sbb(W),
    /// Fixed-polarity unsigned borrow-out of `a - b - borrow`.
    SbbBorrow(W),
    /// Fixed-polarity signed overflow of `a - b - borrow`.
    SbbOvf(W),
    Cmp(CmpPred, W),
    Ovf(OvfPred, W),
    Zext { src: W, dst: W },
    Sext { src: W, dst: W },
    Trunc { src: W, dst: W },
    /// Partial-register / bitfield insertion (`lo + width <= w.bits()`).
    InsertBits { w: W, lo: u32, width: u32 },
    /// 128-bit lane insertion (`lo + width <= 128`).
    InsertLane128 { lo: u32, width: u32 },
    /// Low-byte even parity (`Bool`, used by x86 `PF`).
    Parity8,
    /// Syntactically branchless conditional select (zero CT branch leakage).
    Select(Ty),
    BoolNot,
    BoolAnd,
    BoolOr,
    BoolXor,
}

impl CorePureOp {
    /// Expected `(arg_tys, ret_ty)` signature of this pure operation.
    pub fn signature(&self) -> (Vec<Ty>, Ty) {
        match *self {
            CorePureOp::Const(w, _) => (vec![], Ty::Int(w)),
            CorePureOp::Const128(_) => (vec![], Ty::V128),
            CorePureOp::ConstBool(_) => (vec![], Ty::Bool),
            CorePureOp::SymAddr { .. }
            | CorePureOp::AllocaAddr { .. }
            | CorePureOp::TlsBase => (vec![], Ty::Int(W::W64)),
            CorePureOp::Bin(_, w) => (vec![Ty::Int(w), Ty::Int(w)], Ty::Int(w)),
            CorePureOp::Un(_, w) => (vec![Ty::Int(w)], Ty::Int(w)),
            CorePureOp::Adc(w) | CorePureOp::Sbb(w) => {
                (vec![Ty::Int(w), Ty::Int(w), Ty::Bool], Ty::Int(w))
            }
            CorePureOp::AdcCarry(w)
            | CorePureOp::AdcOvf(w)
            | CorePureOp::SbbBorrow(w)
            | CorePureOp::SbbOvf(w) => (vec![Ty::Int(w), Ty::Int(w), Ty::Bool], Ty::Bool),
            CorePureOp::Ovf(OvfPred::NegSigned, w) => (vec![Ty::Int(w)], Ty::Bool),
            CorePureOp::Cmp(_, w) | CorePureOp::Ovf(_, w) => {
                (vec![Ty::Int(w), Ty::Int(w)], Ty::Bool)
            }
            CorePureOp::Zext { src, dst }
            | CorePureOp::Sext { src, dst }
            | CorePureOp::Trunc { src, dst } => (vec![Ty::Int(src)], Ty::Int(dst)),
            CorePureOp::InsertBits { w, .. } => (vec![Ty::Int(w), Ty::Int(w)], Ty::Int(w)),
            CorePureOp::InsertLane128 { .. } => (vec![Ty::V128, Ty::V128], Ty::V128),
            CorePureOp::Parity8 => (vec![Ty::Int(W::W8)], Ty::Bool),
            CorePureOp::Select(ty) => (vec![Ty::Bool, ty, ty], ty),
            CorePureOp::BoolNot => (vec![Ty::Bool], Ty::Bool),
            CorePureOp::BoolAnd | CorePureOp::BoolOr | CorePureOp::BoolXor => {
                (vec![Ty::Bool, Ty::Bool], Ty::Bool)
            }
        }
    }

    pub fn to_lean(&self) -> String {
        match *self {
            CorePureOp::Const(w, v) => {
                format!("(.const {} ({}#{}))", w.to_lean(), v & w.mask(), w.bits())
            }
            CorePureOp::Const128(v) => format!("(.const128 ({}#128))", v),
            CorePureOp::ConstBool(b) => format!("(.constBool {})", b),
            CorePureOp::SymAddr { sym, addend } => {
                format!("(.symAddr {} ({}))", sym, addend)
            }
            CorePureOp::AllocaAddr { slot, off } => {
                format!("(.allocaAddr {} ({}))", slot, off)
            }
            CorePureOp::TlsBase => ".tlsBase".to_string(),
            CorePureOp::Bin(op, w) => format!("(.bin {} {})", op.to_lean(), w.to_lean()),
            CorePureOp::Un(op, w) => format!("(.un {} {})", op.to_lean(), w.to_lean()),
            CorePureOp::Adc(w) => format!("(.adc {})", w.to_lean()),
            CorePureOp::AdcCarry(w) => format!("(.adcCarry {})", w.to_lean()),
            CorePureOp::AdcOvf(w) => format!("(.adcOvf {})", w.to_lean()),
            CorePureOp::Sbb(w) => format!("(.sbb {})", w.to_lean()),
            CorePureOp::SbbBorrow(w) => format!("(.sbbBorrow {})", w.to_lean()),
            CorePureOp::SbbOvf(w) => format!("(.sbbOvf {})", w.to_lean()),
            CorePureOp::Cmp(p, w) => format!("(.cmp {} {})", p.to_lean(), w.to_lean()),
            CorePureOp::Ovf(p, w) => format!("(.ovf {} {})", p.to_lean(), w.to_lean()),
            CorePureOp::Zext { src, dst } => {
                format!("(.zext {} {})", src.to_lean(), dst.to_lean())
            }
            CorePureOp::Sext { src, dst } => {
                format!("(.sext {} {})", src.to_lean(), dst.to_lean())
            }
            CorePureOp::Trunc { src, dst } => {
                format!("(.trunc {} {})", src.to_lean(), dst.to_lean())
            }
            CorePureOp::InsertBits { w, lo, width } => {
                format!("(.insertBits {} {} {})", w.to_lean(), lo, width)
            }
            CorePureOp::InsertLane128 { lo, width } => {
                format!("(.insertLane128 {} {})", lo, width)
            }
            CorePureOp::Parity8 => ".parity8".to_string(),
            CorePureOp::Select(ty) => format!("(.select {})", ty.to_lean()),
            CorePureOp::BoolNot => ".boolNot".to_string(),
            CorePureOp::BoolAnd => ".boolAnd".to_string(),
            CorePureOp::BoolOr => ".boolOr".to_string(),
            CorePureOp::BoolXor => ".boolXor".to_string(),
        }
    }
}

/// Effect class of a pure `Op::IsaRaw` island (`ProofLib.V4.Core.RawEffect`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RawEffect {
    PureDet,
    PureUndef,
}

impl RawEffect {
    pub const fn to_lean(self) -> &'static str {
        match self {
            RawEffect::PureDet => ".pureDet",
            RawEffect::PureUndef => ".pureUndef",
        }
    }
}

/// Constant-time timing classification of an `Op::IsaRaw` island (`ProofLib.V4.Core.RawTiming`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RawTiming {
    /// Constant-time under `FEAT_DIT` / DOITM (e.g. AES/SHA/PMULL/integer SIMD).
    DitSafe,
    /// Timing depends on explicit operand values; emits `LeakEvent::RawInputs`.
    LeakInputs,
    /// Data-dependent variable time (e.g. FP divide/sqrt); fails closed in CT mode,
    /// usable in functional (`LeakModel::Erased`) proofs.
    VarTime,
}

impl RawTiming {
    pub const fn to_lean(self) -> &'static str {
        match self {
            RawTiming::DitSafe => ".ditSafe",
            RawTiming::LeakInputs => ".leakInputs",
            RawTiming::VarTime => ".varTime",
        }
    }
}

/// Table entry for a pure-only target ISA island (`IsaIslandSpec.table`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RawOpSpec {
    pub id: RawId,
    pub name: String,
    pub effect: RawEffect,
    pub timing: RawTiming,
    pub arg_tys: Vec<Ty>,
    pub ret_tys: Vec<Ty>,
}

/// Atomic memory ordering (`MemOrder`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MemOrder {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl MemOrder {
    pub const fn to_lean(self) -> &'static str {
        match self {
            MemOrder::Relaxed => ".relaxed",
            MemOrder::Acquire => ".acquire",
            MemOrder::Release => ".release",
            MemOrder::AcqRel => ".acqRel",
            MemOrder::SeqCst => ".seqCst",
        }
    }
}

/// Atomic read-modify-write operation (`RmwOp`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RmwOp {
    Xchg,
    Add,
    Sub,
    And,
    Or,
    Xor,
    SMax,
    SMin,
    UMax,
    UMin,
}

impl RmwOp {
    pub const fn to_lean(self) -> &'static str {
        match self {
            RmwOp::Xchg => ".xchg",
            RmwOp::Add => ".add",
            RmwOp::Sub => ".sub",
            RmwOp::And => ".and",
            RmwOp::Or => ".or",
            RmwOp::Xor => ".xor",
            RmwOp::SMax => ".smax",
            RmwOp::SMin => ".smin",
            RmwOp::UMax => ".umax",
            RmwOp::UMin => ".umin",
        }
    }
}

/// Whitelisted ISA-neutral Linux syscall identifiers (`ProofLib.V4.SyscallId`, 28 entries).
///
/// Explicitly excludes syscalls that violate L1 invariants (`clone`, `vfork`, `execve`,
/// `rt_sigreturn`, `arch_prctl`, `clone3`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SyscallId {
    Read,
    Write,
    Pread64,
    Readv,
    Writev,
    Openat,
    Close,
    Lseek,
    Fstat,
    Ppoll,
    Brk,
    Mmap,
    Munmap,
    Mprotect,
    Mremap,
    Madvise,
    ClockGettime,
    Getrandom,
    Getpid,
    Gettid,
    SetTidAddress,
    Futex,
    SchedGetaffinity,
    RtSigaction,
    RtSigprocmask,
    Sigaltstack,
    Exit,
    ExitGroup,
}

impl SyscallId {
    pub const fn is_noreturn(self) -> bool {
        matches!(self, SyscallId::Exit | SyscallId::ExitGroup)
    }

    /// Map a Linux AArch64 (`asm-generic/unistd.h`) syscall number to a whitelisted `SyscallId`.
    /// Matches `ProofLib.Arm64.V4.arm64SyscallTable` (28 entries).
    pub const fn from_linux_arm64_nr(nr: u64) -> Option<Self> {
        match nr {
            56 => Some(SyscallId::Openat),
            57 => Some(SyscallId::Close),
            62 => Some(SyscallId::Lseek),
            63 => Some(SyscallId::Read),
            64 => Some(SyscallId::Write),
            65 => Some(SyscallId::Readv),
            66 => Some(SyscallId::Writev),
            67 => Some(SyscallId::Pread64),
            73 => Some(SyscallId::Ppoll),
            80 => Some(SyscallId::Fstat),
            93 => Some(SyscallId::Exit),
            94 => Some(SyscallId::ExitGroup),
            96 => Some(SyscallId::SetTidAddress),
            98 => Some(SyscallId::Futex),
            113 => Some(SyscallId::ClockGettime),
            123 => Some(SyscallId::SchedGetaffinity),
            132 => Some(SyscallId::Sigaltstack),
            134 => Some(SyscallId::RtSigaction),
            135 => Some(SyscallId::RtSigprocmask),
            172 => Some(SyscallId::Getpid),
            178 => Some(SyscallId::Gettid),
            214 => Some(SyscallId::Brk),
            215 => Some(SyscallId::Munmap),
            216 => Some(SyscallId::Mremap),
            222 => Some(SyscallId::Mmap),
            226 => Some(SyscallId::Mprotect),
            233 => Some(SyscallId::Madvise),
            278 => Some(SyscallId::Getrandom),
            _ => None,
        }
    }

    /// Map a Linux x86-64 (`unistd_64.h`) syscall number to a whitelisted `SyscallId`.
    pub const fn from_linux_x86_64_nr(nr: u64) -> Option<Self> {
        match nr {
            0 => Some(SyscallId::Read),
            1 => Some(SyscallId::Write),
            3 => Some(SyscallId::Close),
            5 => Some(SyscallId::Fstat),
            8 => Some(SyscallId::Lseek),
            9 => Some(SyscallId::Mmap),
            10 => Some(SyscallId::Mprotect),
            11 => Some(SyscallId::Munmap),
            12 => Some(SyscallId::Brk),
            13 => Some(SyscallId::RtSigaction),
            14 => Some(SyscallId::RtSigprocmask),
            17 => Some(SyscallId::Pread64),
            19 => Some(SyscallId::Readv),
            20 => Some(SyscallId::Writev),
            25 => Some(SyscallId::Mremap),
            28 => Some(SyscallId::Madvise),
            39 => Some(SyscallId::Getpid),
            60 => Some(SyscallId::Exit),
            131 => Some(SyscallId::Sigaltstack),
            186 => Some(SyscallId::Gettid),
            202 => Some(SyscallId::Futex),
            204 => Some(SyscallId::SchedGetaffinity),
            218 => Some(SyscallId::SetTidAddress),
            228 => Some(SyscallId::ClockGettime),
            231 => Some(SyscallId::ExitGroup),
            257 => Some(SyscallId::Openat),
            271 => Some(SyscallId::Ppoll),
            318 => Some(SyscallId::Getrandom),
            _ => None,
        }
    }

    pub const fn to_lean(self) -> &'static str {
        match self {
            SyscallId::Read => ".read",
            SyscallId::Write => ".write",
            SyscallId::Pread64 => ".pread64",
            SyscallId::Readv => ".readv",
            SyscallId::Writev => ".writev",
            SyscallId::Openat => ".openat",
            SyscallId::Close => ".close",
            SyscallId::Lseek => ".lseek",
            SyscallId::Fstat => ".fstat",
            SyscallId::Ppoll => ".ppoll",
            SyscallId::Brk => ".brk",
            SyscallId::Mmap => ".mmap",
            SyscallId::Munmap => ".munmap",
            SyscallId::Mprotect => ".mprotect",
            SyscallId::Mremap => ".mremap",
            SyscallId::Madvise => ".madvise",
            SyscallId::ClockGettime => ".clockGettime",
            SyscallId::Getrandom => ".getrandom",
            SyscallId::Getpid => ".getpid",
            SyscallId::Gettid => ".gettid",
            SyscallId::SetTidAddress => ".setTidAddress",
            SyscallId::Futex => ".futex",
            SyscallId::SchedGetaffinity => ".schedGetaffinity",
            SyscallId::RtSigaction => ".rtSigaction",
            SyscallId::RtSigprocmask => ".rtSigprocmask",
            SyscallId::Sigaltstack => ".sigaltstack",
            SyscallId::Exit => ".exit",
            SyscallId::ExitGroup => ".exitGroup",
        }
    }
}

/// Core V4 statement operation (`ProofLib.V4.Core.Op`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Op {
    Pure {
        op: CorePureOp,
        args: Vec<VarId>,
    },
    Undef(Ty),
    /// Machine fault precondition (`wp = ⌜cond⌝ ∗ K`, e.g. div-by-zero, align16).
    Assert {
        cond: VarId,
    },
    Load {
        w: MemW,
        addr: VarId,
    },
    Store {
        w: MemW,
        addr: VarId,
        val: VarId,
    },
    LoadAtm {
        w: MemW,
        order: MemOrder,
        addr: VarId,
    },
    StoreAtm {
        w: MemW,
        order: MemOrder,
        addr: VarId,
        val: VarId,
    },
    RmwAtm {
        op: RmwOp,
        w: MemW,
        order: MemOrder,
        addr: VarId,
        val: VarId,
    },
    CasAtm {
        w: MemW,
        order: MemOrder,
        fail_order: MemOrder,
        addr: VarId,
        expected: VarId,
        desired: VarId,
    },
    /// LL/SC status-returning exclusive store (returns `Ty::Bool`: `true` = committed, `false` = failed).
    StoreExcl {
        w: MemW,
        order: MemOrder,
        addr: VarId,
        val: VarId,
    },
    Call {
        sym: SymId,
        cc: CallConvId,
        args: Vec<VarId>,
    },
    CallInd {
        target: VarId,
        cc: CallConvId,
        args: Vec<VarId>,
    },
    /// Whitelisted Linux syscall (6 `w64` args -> 1 `w64` result).
    Syscall {
        nr: VarId,
        args: Vec<VarId>,
    },
    /// Pure-only ISA island; `(RawEffect, RawTiming, ret_tys)` live in `raw_table`.
    IsaRaw {
        id: RawId,
        args: Vec<VarId>,
    },
}

impl Op {
    /// Collect all SSA variables read by this operation.
    pub fn used_vars(&self) -> Vec<VarId> {
        match self {
            Op::Pure { args, .. } | Op::IsaRaw { args, .. } => args.clone(),
            Op::Undef(_) => Vec::new(),
            Op::Assert { cond } => vec![*cond],
            Op::Load { addr, .. } | Op::LoadAtm { addr, .. } => vec![*addr],
            Op::Store { addr, val, .. }
            | Op::StoreAtm { addr, val, .. }
            | Op::RmwAtm { addr, val, .. }
            | Op::StoreExcl { addr, val, .. } => vec![*addr, *val],
            Op::CasAtm {
                addr,
                expected,
                desired,
                ..
            } => vec![*addr, *expected, *desired],
            Op::Call { args, .. } => args.clone(),
            Op::CallInd { target, args, .. } => {
                let mut v = Vec::with_capacity(args.len() + 1);
                v.push(*target);
                v.extend_from_slice(args);
                v
            }
            Op::Syscall { nr, args } => {
                let mut v = Vec::with_capacity(args.len() + 1);
                v.push(*nr);
                v.extend_from_slice(args);
                v
            }
        }
    }

    pub fn remap_vars(&mut self, mut f: impl FnMut(VarId) -> VarId) {
        match self {
            Op::Pure { args, .. } | Op::IsaRaw { args, .. } | Op::Call { args, .. } => {
                for v in args {
                    *v = f(*v);
                }
            }
            Op::Undef(_) => {}
            Op::Assert { cond } => *cond = f(*cond),
            Op::Load { addr, .. } | Op::LoadAtm { addr, .. } => *addr = f(*addr),
            Op::Store { addr, val, .. }
            | Op::StoreAtm { addr, val, .. }
            | Op::RmwAtm { addr, val, .. }
            | Op::StoreExcl { addr, val, .. } => {
                *addr = f(*addr);
                *val = f(*val);
            }
            Op::CasAtm {
                addr,
                expected,
                desired,
                ..
            } => {
                *addr = f(*addr);
                *expected = f(*expected);
                *desired = f(*desired);
            }
            Op::CallInd { target, args, .. } => {
                *target = f(*target);
                for v in args {
                    *v = f(*v);
                }
            }
            Op::Syscall { nr, args } => {
                *nr = f(*nr);
                for v in args {
                    *v = f(*v);
                }
            }
        }
    }
}

/// SSA statement binding zero or more typed destinations to an [`Op`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stmt {
    pub dsts: Vec<(VarId, Ty)>,
    pub op: Op,
}

/// Block terminator (`ProofLib.V4.Core.Term`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Term {
    Br {
        target: BlockId,
        args: Vec<VarId>,
    },
    CondBr {
        cond: VarId,
        then_blk: BlockId,
        then_args: Vec<VarId>,
        else_blk: BlockId,
        else_args: Vec<VarId>,
    },
    /// Jump-table switch with default `unreachable`.
    Switch {
        idx: VarId,
        arms: Vec<(BlockId, Vec<VarId>)>,
    },
    Ret {
        vals: Vec<VarId>,
    },
    TailCall {
        sym: SymId,
        cc: CallConvId,
        args: Vec<VarId>,
    },
    TailCallInd {
        target: VarId,
        cc: CallConvId,
        args: Vec<VarId>,
    },
    /// Merges inline traps (`udf`/`ud2`/`int3`) and cold panic blocks.
    Unreachable,
}

impl Term {
    pub fn succs(&self) -> Vec<BlockId> {
        let mut out = Vec::new();
        match self {
            Term::Br { target, .. } => out.push(*target),
            Term::CondBr {
                then_blk, else_blk, ..
            } => {
                out.push(*then_blk);
                if *else_blk != *then_blk {
                    out.push(*else_blk);
                }
            }
            Term::Switch { arms, .. } => {
                for (t, _) in arms {
                    if !out.contains(t) {
                        out.push(*t);
                    }
                }
            }
            Term::Ret { .. }
            | Term::TailCall { .. }
            | Term::TailCallInd { .. }
            | Term::Unreachable => {}
        }
        out
    }

    pub fn used_vars(&self) -> Vec<VarId> {
        match self {
            Term::Br { args, .. } | Term::Ret { vals: args } | Term::TailCall { args, .. } => {
                args.clone()
            }
            Term::CondBr {
                cond,
                then_args,
                else_args,
                ..
            } => {
                let mut v = Vec::with_capacity(1 + then_args.len() + else_args.len());
                v.push(*cond);
                v.extend_from_slice(then_args);
                v.extend_from_slice(else_args);
                v
            }
            Term::Switch { idx, arms } => {
                let mut v = vec![*idx];
                for (_, a) in arms {
                    v.extend_from_slice(a);
                }
                v
            }
            Term::TailCallInd { target, args, .. } => {
                let mut v = Vec::with_capacity(1 + args.len());
                v.push(*target);
                v.extend_from_slice(args);
                v
            }
            Term::Unreachable => Vec::new(),
        }
    }

    pub fn remap_vars(&mut self, mut f: impl FnMut(VarId) -> VarId) {
        match self {
            Term::Br { args, .. } | Term::Ret { vals: args } | Term::TailCall { args, .. } => {
                for v in args {
                    *v = f(*v);
                }
            }
            Term::CondBr {
                cond,
                then_args,
                else_args,
                ..
            } => {
                *cond = f(*cond);
                for v in then_args {
                    *v = f(*v);
                }
                for v in else_args {
                    *v = f(*v);
                }
            }
            Term::Switch { idx, arms } => {
                *idx = f(*idx);
                for (_, a) in arms {
                    for v in a {
                        *v = f(*v);
                    }
                }
            }
            Term::TailCallInd { target, args, .. } => {
                *target = f(*target);
                for v in args {
                    *v = f(*v);
                }
            }
            Term::Unreachable => {}
        }
    }
}

/// Basic block in flat block-argument SSA form (`ProofLib.V4.Core.V4Block`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct V4Block {
    pub id: BlockId,
    pub params: Vec<(VarId, Ty)>,
    pub stmts: Vec<Stmt>,
    pub term: Term,
}

/// Escaped stack-alloca slot metadata.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AllocaSlot {
    pub id: AllocaId,
    pub size: u64,
    pub align: u64,
    pub name: Option<String>,
}

/// Symbol table entry referenced by `CorePureOp::SymAddr`, `Op::Call`, and `Term::TailCall`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymSpec {
    pub id: SymId,
    pub name: String,
    pub is_local_atom: bool,
}

/// Top-level V4 function IR (`ProofLib.V4.Core.V4Fn`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct V4Fn {
    pub name: String,
    pub entry: BlockId,
    pub cc: CallConvId,
    pub params: Vec<(VarId, Ty)>,
    pub ret_tys: Vec<Ty>,
    pub allocas: Vec<AllocaSlot>,
    pub blocks: Vec<V4Block>,
    pub call_convs: Vec<CallConvSpec>,
    pub sym_table: Vec<SymSpec>,
    pub raw_table: Vec<RawOpSpec>,
}

impl V4Fn {
    pub fn lookup_raw(&self, id: RawId) -> Option<&RawOpSpec> {
        self.raw_table.iter().find(|r| r.id == id)
    }

    pub fn lookup_sym(&self, id: SymId) -> Option<&SymSpec> {
        self.sym_table.iter().find(|s| s.id == id)
    }

    pub fn lookup_cc(&self, id: CallConvId) -> Option<&CallConvSpec> {
        self.call_convs.iter().find(|c| c.id == id)
    }

    pub fn block(&self, id: BlockId) -> Option<&V4Block> {
        self.blocks.iter().find(|b| b.id == id)
    }

    /// Static well-formedness check mirroring Lean's `V4Fn.wf`:
    /// - Unique block IDs and valid entry block.
    /// - Static bounds on `InsertBits` (`lo + width <= w.bits()`) and `InsertLane128` (`lo + width <= 128`).
    /// - Exact 6-argument shape on `Op::Syscall`.
    /// - Pure-only `Op::IsaRaw` entries exist in `raw_table` with matching arg/ret arity & types.
    /// - Valid `CallConvId`, `SymId`, `AllocaId`, and block-argument arity/types across edges.
    /// - SSA single-definition uniqueness within each block and defined-before-use check.
    pub fn check_wf(&self) -> Result<()> {
        if self.blocks.is_empty() {
            bail!("V4Fn `{}` has zero blocks", self.name);
        }
        let mut block_map: BTreeMap<BlockId, &V4Block> = BTreeMap::new();
        for blk in &self.blocks {
            if block_map.insert(blk.id, blk).is_some() {
                bail!("V4Fn `{}` has duplicate block id {}", self.name, blk.id);
            }
        }
        let Some(entry_blk) = block_map.get(&self.entry) else {
            bail!(
                "V4Fn `{}` entry block {} not found",
                self.name,
                self.entry
            );
        };
        if entry_blk.params.len() != self.params.len() {
            bail!(
                "V4Fn `{}` entry block params ({}) != fn params ({})",
                self.name,
                entry_blk.params.len(),
                self.params.len()
            );
        }
        if self.lookup_cc(self.cc).is_none() {
            bail!("V4Fn `{}` unknown entry CallConvId {}", self.name, self.cc);
        }

        let valid_allocas: BTreeSet<AllocaId> = self.allocas.iter().map(|a| a.id).collect();
        let valid_syms: BTreeSet<SymId> = self.sym_table.iter().map(|s| s.id).collect();
        let raw_map: BTreeMap<RawId, &RawOpSpec> =
            self.raw_table.iter().map(|r| (r.id, r)).collect();

        for blk in &self.blocks {
            let mut env: BTreeMap<VarId, Ty> = BTreeMap::new();
            for &(v, ty) in &blk.params {
                if env.insert(v, ty).is_some() {
                    bail!(
                        "V4Fn `{}` block {} duplicate param var v{}",
                        self.name,
                        blk.id,
                        v
                    );
                }
            }
            for (si, stmt) in blk.stmts.iter().enumerate() {
                // Check all operand uses are defined in block scope.
                for u in stmt.op.used_vars() {
                    if !env.contains_key(&u) {
                        bail!(
                            "V4Fn `{}` block {} stmt {} uses undefined var v{}",
                            self.name,
                            blk.id,
                            si,
                            u
                        );
                    }
                }
                match &stmt.op {
                    Op::Pure { op, args } => {
                        match *op {
                            CorePureOp::InsertBits { w, lo, width } => {
                                if width == 0 || lo + width > w.bits() {
                                    bail!(
                                        "V4Fn `{}` block {} stmt {} illegal InsertBits(w={}, lo={}, width={})",
                                        self.name,
                                        blk.id,
                                        si,
                                        w.bits(),
                                        lo,
                                        width
                                    );
                                }
                            }
                            CorePureOp::InsertLane128 { lo, width } => {
                                if width == 0 || lo + width > 128 {
                                    bail!(
                                        "V4Fn `{}` block {} stmt {} illegal InsertLane128(lo={}, width={})",
                                        self.name,
                                        blk.id,
                                        si,
                                        lo,
                                        width
                                    );
                                }
                            }
                            CorePureOp::SymAddr { sym, .. } => {
                                if !valid_syms.contains(&sym) {
                                    bail!(
                                        "V4Fn `{}` block {} stmt {} unknown SymId {}",
                                        self.name,
                                        blk.id,
                                        si,
                                        sym
                                    );
                                }
                            }
                            CorePureOp::AllocaAddr { slot, .. } => {
                                if !valid_allocas.contains(&slot) {
                                    bail!(
                                        "V4Fn `{}` block {} stmt {} unknown AllocaId {}",
                                        self.name,
                                        blk.id,
                                        si,
                                        slot
                                    );
                                }
                            }
                            CorePureOp::Zext { src, dst } | CorePureOp::Sext { src, dst } => {
                                if src.bits() > dst.bits() {
                                    bail!(
                                        "V4Fn `{}` block {} stmt {} widening op shrinks {} -> {}",
                                        self.name,
                                        blk.id,
                                        si,
                                        src.bits(),
                                        dst.bits()
                                    );
                                }
                            }
                            CorePureOp::Trunc { src, dst } => {
                                if dst.bits() > src.bits() {
                                    bail!(
                                        "V4Fn `{}` block {} stmt {} trunc widens {} -> {}",
                                        self.name,
                                        blk.id,
                                        si,
                                        src.bits(),
                                        dst.bits()
                                    );
                                }
                            }
                            _ => {}
                        }
                        let (exp_args, exp_ret) = op.signature();
                        if args.len() != exp_args.len() {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Pure op arg count {} != {}",
                                self.name,
                                blk.id,
                                si,
                                args.len(),
                                exp_args.len()
                            );
                        }
                        for (arg, exp_ty) in args.iter().zip(exp_args.iter()) {
                            let got = env[arg];
                            if got != *exp_ty {
                                bail!(
                                    "V4Fn `{}` block {} stmt {} arg v{} has type {:?}, expected {:?}",
                                    self.name,
                                    blk.id,
                                    si,
                                    arg,
                                    got,
                                    exp_ty
                                );
                            }
                        }
                        if stmt.dsts.len() != 1 || stmt.dsts[0].1 != exp_ret {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Pure op dst type mismatch (expected {:?})",
                                self.name,
                                blk.id,
                                si,
                                exp_ret
                            );
                        }
                    }
                    Op::Undef(ty) => {
                        if stmt.dsts.len() != 1 || stmt.dsts[0].1 != *ty {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Undef dst mismatch",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                    }
                    Op::Assert { cond } => {
                        if env[cond] != Ty::Bool {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Assert cond v{} must be Bool",
                                self.name,
                                blk.id,
                                si,
                                cond
                            );
                        }
                        if !stmt.dsts.is_empty() {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Assert must have 0 dsts",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                    }
                    Op::Load { w, addr } | Op::LoadAtm { w, addr, .. } => {
                        if env[addr] != Ty::Int(W::W64) {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Load addr must be Int(W64)",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                        if stmt.dsts.len() != 1 || stmt.dsts[0].1 != w.val_ty() {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Load dst type mismatch",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                    }
                    Op::Store { w, addr, val } | Op::StoreAtm { w, addr, val, .. } => {
                        if env[addr] != Ty::Int(W::W64) || env[val] != w.val_ty() {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Store operand type mismatch",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                        if !stmt.dsts.is_empty() {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Store must have 0 dsts",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                    }
                    Op::StoreExcl { w, addr, val, .. } => {
                        if env[addr] != Ty::Int(W::W64) || env[val] != w.val_ty() {
                            bail!(
                                "V4Fn `{}` block {} stmt {} StoreExcl operand type mismatch",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                        if stmt.dsts.len() != 1 || stmt.dsts[0].1 != Ty::Bool {
                            bail!(
                                "V4Fn `{}` block {} stmt {} StoreExcl must return 1 Bool commit status",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                    }
                    Op::RmwAtm { w, addr, val, .. } => {
                        if env[addr] != Ty::Int(W::W64) || env[val] != w.val_ty() {
                            bail!(
                                "V4Fn `{}` block {} stmt {} RmwAtm operand type mismatch",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                        if stmt.dsts.len() != 1 || stmt.dsts[0].1 != w.val_ty() {
                            bail!(
                                "V4Fn `{}` block {} stmt {} RmwAtm dst type mismatch",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                    }
                    Op::CasAtm {
                        w,
                        addr,
                        expected,
                        desired,
                        ..
                    } => {
                        if env[addr] != Ty::Int(W::W64)
                            || env[expected] != w.val_ty()
                            || env[desired] != w.val_ty()
                        {
                            bail!(
                                "V4Fn `{}` block {} stmt {} CasAtm operand type mismatch",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                        if stmt.dsts.len() != 1 || stmt.dsts[0].1 != w.val_ty() {
                            bail!(
                                "V4Fn `{}` block {} stmt {} CasAtm dst type mismatch",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                    }
                    Op::Call { sym, cc, args } => {
                        if !valid_syms.contains(sym) {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Call unknown SymId {}",
                                self.name,
                                blk.id,
                                si,
                                sym
                            );
                        }
                        let Some(cc_spec) = self.lookup_cc(*cc) else {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Call unknown CallConvId {}",
                                self.name,
                                blk.id,
                                si,
                                cc
                            );
                        };
                        if args.len() != cc_spec.arg_locs.len()
                            || args.len() != cc_spec.arg_tys.len()
                        {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Call arg count {} != cc {}",
                                self.name,
                                blk.id,
                                si,
                                args.len(),
                                cc_spec.arg_locs.len()
                            );
                        }
                        for (arg, exp) in args.iter().zip(cc_spec.arg_tys.iter()) {
                            if env[arg] != *exp {
                                bail!(
                                    "V4Fn `{}` block {} stmt {} Call arg v{} has type {:?}, expected {:?}",
                                    self.name,
                                    blk.id,
                                    si,
                                    arg,
                                    env[arg],
                                    exp
                                );
                            }
                        }
                        if stmt.dsts.len() != cc_spec.ret_locs.len()
                            || stmt.dsts.len() != cc_spec.ret_tys.len()
                        {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Call ret count {} != cc {}",
                                self.name,
                                blk.id,
                                si,
                                stmt.dsts.len(),
                                cc_spec.ret_locs.len()
                            );
                        }
                        for ((dv, dt), exp) in stmt.dsts.iter().zip(cc_spec.ret_tys.iter()) {
                            if dt != exp {
                                bail!(
                                    "V4Fn `{}` block {} stmt {} Call ret v{} has type {:?}, expected {:?}",
                                    self.name,
                                    blk.id,
                                    si,
                                    dv,
                                    dt,
                                    exp
                                );
                            }
                        }
                    }
                    Op::CallInd { target, cc, args } => {
                        if env[target] != Ty::Int(W::W64) {
                            bail!(
                                "V4Fn `{}` block {} stmt {} CallInd target must be Int(W64)",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                        let Some(cc_spec) = self.lookup_cc(*cc) else {
                            bail!(
                                "V4Fn `{}` block {} stmt {} CallInd unknown CallConvId {}",
                                self.name,
                                blk.id,
                                si,
                                cc
                            );
                        };
                        if args.len() != cc_spec.arg_locs.len()
                            || args.len() != cc_spec.arg_tys.len()
                        {
                            bail!(
                                "V4Fn `{}` block {} stmt {} CallInd arg count {} != cc {}",
                                self.name,
                                blk.id,
                                si,
                                args.len(),
                                cc_spec.arg_locs.len()
                            );
                        }
                        for (arg, exp) in args.iter().zip(cc_spec.arg_tys.iter()) {
                            if env[arg] != *exp {
                                bail!(
                                    "V4Fn `{}` block {} stmt {} CallInd arg v{} has type {:?}, expected {:?}",
                                    self.name,
                                    blk.id,
                                    si,
                                    arg,
                                    env[arg],
                                    exp
                                );
                            }
                        }
                        if stmt.dsts.len() != cc_spec.ret_locs.len()
                            || stmt.dsts.len() != cc_spec.ret_tys.len()
                        {
                            bail!(
                                "V4Fn `{}` block {} stmt {} CallInd ret count {} != cc {}",
                                self.name,
                                blk.id,
                                si,
                                stmt.dsts.len(),
                                cc_spec.ret_locs.len()
                            );
                        }
                        for ((dv, dt), exp) in stmt.dsts.iter().zip(cc_spec.ret_tys.iter()) {
                            if dt != exp {
                                bail!(
                                    "V4Fn `{}` block {} stmt {} CallInd ret v{} has type {:?}, expected {:?}",
                                    self.name,
                                    blk.id,
                                    si,
                                    dv,
                                    dt,
                                    exp
                                );
                            }
                        }
                    }
                    Op::Syscall { nr, args } => {
                        if env[nr] != Ty::Int(W::W64) {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Syscall nr must be Int(W64)",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                        if args.len() != 6 {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Syscall expects 6 args, got {}",
                                self.name,
                                blk.id,
                                si,
                                args.len()
                            );
                        }
                        for a in args {
                            if env[a] != Ty::Int(W::W64) {
                                bail!(
                                    "V4Fn `{}` block {} stmt {} Syscall arg v{} must be Int(W64)",
                                    self.name,
                                    blk.id,
                                    si,
                                    a
                                );
                            }
                        }
                        if stmt.dsts.len() != 1 || stmt.dsts[0].1 != Ty::Int(W::W64) {
                            bail!(
                                "V4Fn `{}` block {} stmt {} Syscall must return 1 Int(W64)",
                                self.name,
                                blk.id,
                                si
                            );
                        }
                    }
                    Op::IsaRaw { id, args } => {
                        let Some(spec) = raw_map.get(id) else {
                            bail!(
                                "V4Fn `{}` block {} stmt {} unknown RawId {}",
                                self.name,
                                blk.id,
                                si,
                                id
                            );
                        };
                        if args.len() != spec.arg_tys.len() {
                            bail!(
                                "V4Fn `{}` block {} stmt {} IsaRaw `{}` arg count {} != {}",
                                self.name,
                                blk.id,
                                si,
                                spec.name,
                                args.len(),
                                spec.arg_tys.len()
                            );
                        }
                        for (a, exp) in args.iter().zip(spec.arg_tys.iter()) {
                            if env[a] != *exp {
                                bail!(
                                    "V4Fn `{}` block {} stmt {} IsaRaw `{}` arg v{} type mismatch",
                                    self.name,
                                    blk.id,
                                    si,
                                    spec.name,
                                    a
                                );
                            }
                        }
                        if stmt.dsts.len() != spec.ret_tys.len()
                            || stmt
                                .dsts
                                .iter()
                                .zip(spec.ret_tys.iter())
                                .any(|((_, got), exp)| got != exp)
                        {
                            bail!(
                                "V4Fn `{}` block {} stmt {} IsaRaw `{}` ret types mismatch",
                                self.name,
                                blk.id,
                                si,
                                spec.name
                            );
                        }
                    }
                }
                for &(dv, dt) in &stmt.dsts {
                    if env.insert(dv, dt).is_some() {
                        bail!(
                            "V4Fn `{}` block {} stmt {} redefines var v{}",
                            self.name,
                            blk.id,
                            si,
                            dv
                        );
                    }
                }
            }

            // Check terminator operand definitions and outgoing edge arity/types.
            for u in blk.term.used_vars() {
                if !env.contains_key(&u) {
                    bail!(
                        "V4Fn `{}` block {} term uses undefined var v{}",
                        self.name,
                        blk.id,
                        u
                    );
                }
            }
            let check_edge = |target: BlockId, args: &[VarId]| -> Result<()> {
                let Some(t_blk) = block_map.get(&target) else {
                    bail!(
                        "V4Fn `{}` block {} branches to missing block {}",
                        self.name,
                        blk.id,
                        target
                    );
                };
                if args.len() != t_blk.params.len() {
                    bail!(
                        "V4Fn `{}` block {} -> {} edge arg count {} != param count {}",
                        self.name,
                        blk.id,
                        target,
                        args.len(),
                        t_blk.params.len()
                    );
                }
                for (a, &(_, pty)) in args.iter().zip(t_blk.params.iter()) {
                    if env[a] != pty {
                        bail!(
                            "V4Fn `{}` block {} -> {} arg v{} has type {:?}, expected {:?}",
                            self.name,
                            blk.id,
                            target,
                            a,
                            env[a],
                            pty
                        );
                    }
                }
                Ok(())
            };
            match &blk.term {
                Term::Br { target, args } => check_edge(*target, args)?,
                Term::CondBr {
                    cond,
                    then_blk,
                    then_args,
                    else_blk,
                    else_args,
                } => {
                    if env[cond] != Ty::Bool {
                        bail!(
                            "V4Fn `{}` block {} CondBr cond v{} must be Bool",
                            self.name,
                            blk.id,
                            cond
                        );
                    }
                    check_edge(*then_blk, then_args)?;
                    check_edge(*else_blk, else_args)?;
                }
                Term::Switch { idx, arms } => {
                    if !matches!(env[idx], Ty::Int(_)) {
                        bail!(
                            "V4Fn `{}` block {} Switch idx v{} must be Int",
                            self.name,
                            blk.id,
                            idx
                        );
                    }
                    for (t, a) in arms {
                        check_edge(*t, a)?;
                    }
                }
                Term::Ret { vals } => {
                    if vals.len() != self.ret_tys.len() {
                        bail!(
                            "V4Fn `{}` block {} Ret val count {} != fn ret count {}",
                            self.name,
                            blk.id,
                            vals.len(),
                            self.ret_tys.len()
                        );
                    }
                    for (v, exp) in vals.iter().zip(self.ret_tys.iter()) {
                        if env[v] != *exp {
                            bail!(
                                "V4Fn `{}` block {} Ret v{} type {:?} != {:?}",
                                self.name,
                                blk.id,
                                v,
                                env[v],
                                exp
                            );
                        }
                    }
                }
                Term::TailCall { sym, cc, args } => {
                    if !valid_syms.contains(sym) {
                        bail!(
                            "V4Fn `{}` block {} TailCall unknown SymId {}",
                            self.name,
                            blk.id,
                            sym
                        );
                    }
                    let Some(cc_spec) = self.lookup_cc(*cc) else {
                        bail!(
                            "V4Fn `{}` block {} TailCall unknown CallConvId {}",
                            self.name,
                            blk.id,
                            cc
                        );
                    };
                    if args.len() != cc_spec.arg_locs.len()
                        || args.len() != cc_spec.arg_tys.len()
                    {
                        bail!(
                            "V4Fn `{}` block {} TailCall arg count {} != cc {}",
                            self.name,
                            blk.id,
                            args.len(),
                            cc_spec.arg_locs.len()
                        );
                    }
                    for (arg, exp) in args.iter().zip(cc_spec.arg_tys.iter()) {
                        if env[arg] != *exp {
                            bail!(
                                "V4Fn `{}` block {} TailCall arg v{} has type {:?}, expected {:?}",
                                self.name,
                                blk.id,
                                arg,
                                env[arg],
                                exp
                            );
                        }
                    }
                }
                Term::TailCallInd { target, cc, args } => {
                    if env[target] != Ty::Int(W::W64) {
                        bail!(
                            "V4Fn `{}` block {} TailCallInd target must be Int(W64)",
                            self.name,
                            blk.id
                        );
                    }
                    let Some(cc_spec) = self.lookup_cc(*cc) else {
                        bail!(
                            "V4Fn `{}` block {} TailCallInd unknown CallConvId {}",
                            self.name,
                            blk.id,
                            cc
                        );
                    };
                    if args.len() != cc_spec.arg_locs.len()
                        || args.len() != cc_spec.arg_tys.len()
                    {
                        bail!(
                            "V4Fn `{}` block {} TailCallInd arg count {} != cc {}",
                            self.name,
                            blk.id,
                            args.len(),
                            cc_spec.arg_locs.len()
                        );
                    }
                    for (arg, exp) in args.iter().zip(cc_spec.arg_tys.iter()) {
                        if env[arg] != *exp {
                            bail!(
                                "V4Fn `{}` block {} TailCallInd arg v{} has type {:?}, expected {:?}",
                                self.name,
                                blk.id,
                                arg,
                                env[arg],
                                exp
                            );
                        }
                    }
                }
                Term::Unreachable => {}
            }
        }
        Ok(())
    }
}
