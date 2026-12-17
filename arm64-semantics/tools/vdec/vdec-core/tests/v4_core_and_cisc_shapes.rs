// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Unit & snapshot tests for `vdec-core`, including a CISC fixture ISA
//! exercising all 8 adversarial x86-shaped lifting obligations through `IsaFrontend`,
//! `LeakModel` CT safety, `OriginMem` hints, automatic cutpoint selection, and Cert 1 / Cert 2
//! Lean emission skeletons.

use anyhow::Result;
use std::collections::BTreeSet;
use vdec_core::call_conv::{CallConv, CallConvRegistry, PrologueAdjust};
use vdec_core::cfg::{CfgGraph, CutpointPolicy, compute_cfg_dom, select_cutpoints};
use vdec_core::emit_v4::{V4EmitConfig, emit_v4_certs};
use vdec_core::ir::{
    AllocaSlot, BinOp, BlockId, CmpPred, CorePureOp, MemW, Op, OvfPred, RawEffect, RawOpSpec,
    RawTiming, Stmt, SyscallId, Term, Ty, V4Block, V4Fn, W,
};
use vdec_core::isa::{
    FaultKind, InsnEffect, IsaFrontend, IsaKind, LowerCtx, MachBlock, MachCfg, RelocInfo,
    V4LiftConfig, lift_mach_cfg,
};
use vdec_core::leak::{LeakModel, analyze_leak_events};
use vdec_core::origins::{OriginKind, analyze_origin_hints};
use vdec_core::passes::{RodataLookup, run_l2_raising};
use vdec_core::sharding::partition_blocks_balanced;

/// CISC fixture locations mirroring x86-64 GPRs, 128-bit XMMs, and exploded `bool` flags.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum CiscLoc {
    Rax,
    Rcx,
    Rdx,
    Rdi,
    Rsi,
    R8,
    R9,
    R10,
    R11,
    Rsp,
    Xmm0,
    Xmm1,
    Cf,
    Zf,
    Sf,
    Of,
    Pf,
}

impl CiscLoc {
    const ALL_FLAGS: [CiscLoc; 5] = [
        CiscLoc::Cf,
        CiscLoc::Zf,
        CiscLoc::Sf,
        CiscLoc::Of,
        CiscLoc::Pf,
    ];

    fn ty(self) -> Ty {
        match self {
            CiscLoc::Xmm0 | CiscLoc::Xmm1 => Ty::V128,
            CiscLoc::Cf | CiscLoc::Zf | CiscLoc::Sf | CiscLoc::Of | CiscLoc::Pf => Ty::Bool,
            _ => Ty::Int(W::W64),
        }
    }

    fn lean_name(self) -> String {
        format!("{:?}", self).to_lowercase()
    }
}

/// Fixture instructions exercising all 8 adversarial CISC shapes from the V4 contract.
#[derive(Debug, Clone)]
enum CiscInsn {
    /// Shape 1: Multi-effect single step `add [rdi], eax` (load + add + store + exploded flags).
    AddMem32 { ptr: CiscLoc, src: CiscLoc },
    /// Shape 2: Partial-register low-byte write `mov al, bl` + zero-extend read.
    MovLow8 { dst: CiscLoc, src: CiscLoc },
    /// Read low byte of `src` via `Trunc(W64 -> W8)` + `Zext(W8 -> W64)` into `dst`.
    MovzxLow8 { dst: CiscLoc, src: CiscLoc },
    /// Shape 3a: Flag-preserving `inc rax` (updates ZF/SF/OF/PF, preserves CF!).
    IncPreservingCf { reg: CiscLoc },
    /// Shape 3b: Flag-killing `bsf rax, rdi` (sets ZF, kills CF/SF/OF/PF -> demonic undef on read).
    BsfKillingFlags { dst: CiscLoc, src: CiscLoc },
    /// Read `CF` into `rax` (0 or 1) to observe preserved vs killed flag semantics.
    ReadCf { dst: CiscLoc },
    /// Shape 4: Self-looping `rep movsq` (1-block self-loop: if rcx==0 exit else copy 8B, step, loop).
    RepMovsq { exit_blk: BlockId },
    /// Shape 5: Implicit-stack `push` / `pop` / `call` / `ret`.
    PushReg { reg: CiscLoc },
    PopReg { reg: CiscLoc },
    /// Shape 6: Faulting 128-by-64 divide `div rdi` (`Op::Assert (d != 0 && qFits)` + `UDiv`).
    FaultingDiv64 { divisor: CiscLoc },
    /// Shape 7: Aligned 128-bit SSE load `movdqa xmm0, [rdi]` (`Op::Assert (addr & 15 == 0)`).
    MovdqaLoad { dst: CiscLoc, ptr: CiscLoc },
    /// Shape 8: Linux x86-64 `syscall` (kills `rcx` & `r11`, 6 args -> `rax`).
    Syscall,
    /// Pure `IsaRaw` crypto island (`ditSafe`).
    AesEnc { dst: CiscLoc, key: CiscLoc },
    /// Pure `IsaRaw` variable-time island (`varTime`).
    VarTimeFp { dst: CiscLoc, src: CiscLoc },
    /// Return.
    Ret,
}

struct FixtureCiscFrontend;

impl IsaFrontend for FixtureCiscFrontend {
    type Loc = CiscLoc;
    type Insn = CiscInsn;

    fn isa_kind(&self) -> IsaKind {
        IsaKind::FixtureCisc
    }

    fn lean_arch_module(&self) -> &'static str {
        "ProofLib.V4.Testing.FixtureCisc"
    }

    fn lean_arch_instance(&self) -> &'static str {
        "FixtureCisc.arch"
    }

    fn loc_ty(&self, loc: Self::Loc) -> Ty {
        loc.ty()
    }

    fn loc_lean_name(&self, loc: Self::Loc) -> String {
        loc.lean_name()
    }

    fn all_tracked_locs(&self) -> Vec<Self::Loc> {
        vec![
            CiscLoc::Rax,
            CiscLoc::Rcx,
            CiscLoc::Rdx,
            CiscLoc::Rdi,
            CiscLoc::Rsi,
            CiscLoc::R8,
            CiscLoc::R9,
            CiscLoc::R10,
            CiscLoc::R11,
            CiscLoc::Rsp,
            CiscLoc::Xmm0,
            CiscLoc::Xmm1,
            CiscLoc::Cf,
            CiscLoc::Zf,
            CiscLoc::Sf,
            CiscLoc::Of,
            CiscLoc::Pf,
        ]
    }

    fn default_call_conv(&self) -> CallConv<Self::Loc> {
        CallConv {
            name: "sysv_fixture".to_string(),
            arg_locs: vec![CiscLoc::Rdi, CiscLoc::Rsi, CiscLoc::Rdx, CiscLoc::Rcx],
            ret_locs: vec![CiscLoc::Rax],
            preserved_locs: vec![CiscLoc::Rsp],
            sret_loc: None,
        }
    }

    fn raw_island_table(&self) -> Vec<RawOpSpec> {
        vec![
            RawOpSpec {
                id: 0,
                name: "fixture.aesenc".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::DitSafe,
                arg_tys: vec![Ty::V128, Ty::V128],
                ret_tys: vec![Ty::V128],
            },
            RawOpSpec {
                id: 1,
                name: "fixture.fdiv".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::V128, Ty::V128],
                ret_tys: vec![Ty::V128],
            },
        ]
    }

    fn decode_cfg(
        &self,
        fn_name: &str,
        _bytes: &[u8],
        _entry_off: u64,
        _relocs: &[RelocInfo],
    ) -> Result<MachCfg<Self::Insn, Self::Loc>> {
        Ok(MachCfg {
            name: fn_name.to_string(),
            entry: 0,
            blocks: vec![MachBlock {
                id: 0,
                start_off: 0,
                insns: vec![CiscInsn::Ret],
                succs: vec![],
                is_exit: true,
                is_cold: false,
                static_pcs: vec![0],
            }],
            prologue: PrologueAdjust::default(),
            allocas: vec![],
            relocs: vec![],
        })
    }

    fn insn_effect(&self, insn: &Self::Insn) -> InsnEffect<Self::Loc> {
        let mut eff = InsnEffect::default();
        match *insn {
            CiscInsn::AddMem32 { ptr, src } => {
                eff.reads.extend([ptr, src]);
                eff.writes.extend_from_slice(&CiscLoc::ALL_FLAGS);
                eff.split_micro_ops = 4;
            }
            CiscInsn::MovLow8 { dst, src } => {
                eff.reads.extend([dst, src]);
                eff.writes.push(dst);
            }
            CiscInsn::MovzxLow8 { dst, src } => {
                eff.reads.push(src);
                eff.writes.push(dst);
            }
            CiscInsn::IncPreservingCf { reg } => {
                eff.reads.push(reg);
                eff.writes
                    .extend([reg, CiscLoc::Zf, CiscLoc::Sf, CiscLoc::Of, CiscLoc::Pf]);
            }
            CiscInsn::BsfKillingFlags { dst, src } => {
                eff.reads.push(src);
                eff.writes.extend([dst, CiscLoc::Zf]);
                eff.kills
                    .extend([CiscLoc::Cf, CiscLoc::Sf, CiscLoc::Of, CiscLoc::Pf]);
            }
            CiscInsn::ReadCf { dst } => {
                eff.reads.push(CiscLoc::Cf);
                eff.writes.push(dst);
            }
            CiscInsn::RepMovsq { .. } => {
                eff.reads.extend([CiscLoc::Rdi, CiscLoc::Rsi, CiscLoc::Rcx]);
                eff.writes.extend([CiscLoc::Rdi, CiscLoc::Rsi, CiscLoc::Rcx]);
                eff.is_self_loop = true;
            }
            CiscInsn::PushReg { reg } => {
                eff.reads.extend([CiscLoc::Rsp, reg]);
                eff.writes.push(CiscLoc::Rsp);
                eff.split_micro_ops = 2;
            }
            CiscInsn::PopReg { reg } => {
                eff.reads.push(CiscLoc::Rsp);
                eff.writes.extend([reg, CiscLoc::Rsp]);
                eff.split_micro_ops = 2;
            }
            CiscInsn::FaultingDiv64 { divisor } => {
                eff.reads.extend([CiscLoc::Rax, CiscLoc::Rdx, divisor]);
                eff.writes.extend([CiscLoc::Rax, CiscLoc::Rdx]);
                eff.kills.extend_from_slice(&CiscLoc::ALL_FLAGS);
                eff.fault_asserts
                    .extend([FaultKind::DivByZero, FaultKind::DivOverflow128By64]);
            }
            CiscInsn::MovdqaLoad { dst, ptr } => {
                eff.reads.push(ptr);
                eff.writes.push(dst);
                eff.fault_asserts.push(FaultKind::Align16);
            }
            CiscInsn::Syscall => {
                eff.reads.extend([
                    CiscLoc::Rax,
                    CiscLoc::Rdi,
                    CiscLoc::Rsi,
                    CiscLoc::Rdx,
                    CiscLoc::R10,
                    CiscLoc::R8,
                    CiscLoc::R9,
                ]);
                eff.writes.push(CiscLoc::Rax);
                eff.kills.extend([CiscLoc::Rcx, CiscLoc::R11]);
            }
            CiscInsn::AesEnc { dst, key } => {
                eff.reads.extend([dst, key]);
                eff.writes.push(dst);
                eff.raw_timing = Some(RawTiming::DitSafe);
            }
            CiscInsn::VarTimeFp { dst, src } => {
                eff.reads.extend([dst, src]);
                eff.writes.push(dst);
                eff.raw_timing = Some(RawTiming::VarTime);
            }
            CiscInsn::Ret => {}
        }
        eff
    }

    fn lower_block(
        &self,
        blk: &MachBlock<Self::Insn>,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        _cc_registry: &CallConvRegistry<Self::Loc>,
        ctx: &mut LowerCtx<Self::Loc>,
    ) -> Result<Term> {
        for insn in &blk.insns {
            match *insn {
                CiscInsn::AddMem32 { ptr, src } => {
                    let addr = ctx.read_loc(ptr);
                    let loaded = ctx.emit_op(
                        vec![Ty::Int(W::W32)],
                        Op::Load {
                            w: MemW::W32,
                            addr,
                        },
                    )[0];
                    let src64 = ctx.read_loc(src);
                    let rhs = ctx.emit_pure(
                        CorePureOp::Trunc {
                            src: W::W64,
                            dst: W::W32,
                        },
                        vec![src64],
                    );
                    let sum = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W32), vec![loaded, rhs]);
                    ctx.emit_op(
                        vec![],
                        Op::Store {
                            w: MemW::W32,
                            addr,
                            val: sum,
                        },
                    );
                    let zero32 = ctx.emit_pure(CorePureOp::Const(W::W32, 0), vec![]);
                    let zf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W32), vec![sum, zero32]);
                    let sf =
                        ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, W::W32), vec![sum, zero32]);
                    let cf = ctx.emit_pure(
                        CorePureOp::Ovf(OvfPred::AddUnsigned, W::W32),
                        vec![loaded, rhs],
                    );
                    let of = ctx.emit_pure(
                        CorePureOp::Ovf(OvfPred::AddSigned, W::W32),
                        vec![loaded, rhs],
                    );
                    let lo8 = ctx.emit_pure(
                        CorePureOp::Trunc {
                            src: W::W32,
                            dst: W::W8,
                        },
                        vec![sum],
                    );
                    let pf = ctx.emit_pure(CorePureOp::Parity8, vec![lo8]);
                    ctx.write_loc(CiscLoc::Zf, zf);
                    ctx.write_loc(CiscLoc::Sf, sf);
                    ctx.write_loc(CiscLoc::Cf, cf);
                    ctx.write_loc(CiscLoc::Of, of);
                    ctx.write_loc(CiscLoc::Pf, pf);
                }
                CiscInsn::MovLow8 { dst, src } => {
                    let base = ctx.read_loc(dst);
                    let s64 = ctx.read_loc(src);
                    let s8 = ctx.emit_pure(
                        CorePureOp::Trunc {
                            src: W::W64,
                            dst: W::W8,
                        },
                        vec![s64],
                    );
                    let s8_ext = ctx.emit_pure(
                        CorePureOp::Zext {
                            src: W::W8,
                            dst: W::W64,
                        },
                        vec![s8],
                    );
                    let inserted = ctx.emit_pure(
                        CorePureOp::InsertBits {
                            w: W::W64,
                            lo: 0,
                            width: 8,
                        },
                        vec![base, s8_ext],
                    );
                    ctx.write_loc(dst, inserted);
                }
                CiscInsn::MovzxLow8 { dst, src } => {
                    let v64 = ctx.read_loc(src);
                    let v8 = ctx.emit_pure(
                        CorePureOp::Trunc {
                            src: W::W64,
                            dst: W::W8,
                        },
                        vec![v64],
                    );
                    let z = ctx.emit_pure(
                        CorePureOp::Zext {
                            src: W::W8,
                            dst: W::W64,
                        },
                        vec![v8],
                    );
                    ctx.write_loc(dst, z);
                }
                CiscInsn::IncPreservingCf { reg } => {
                    let v = ctx.read_loc(reg);
                    let one = ctx.emit_pure(CorePureOp::Const(W::W64, 1), vec![]);
                    let next = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![v, one]);
                    let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                    let zf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![next, zero]);
                    let sf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, W::W64), vec![next, zero]);
                    let of =
                        ctx.emit_pure(CorePureOp::Ovf(OvfPred::AddSigned, W::W64), vec![v, one]);
                    let lo8 = ctx.emit_pure(
                        CorePureOp::Trunc {
                            src: W::W64,
                            dst: W::W8,
                        },
                        vec![next],
                    );
                    let pf = ctx.emit_pure(CorePureOp::Parity8, vec![lo8]);
                    ctx.write_loc(reg, next);
                    ctx.write_loc(CiscLoc::Zf, zf);
                    ctx.write_loc(CiscLoc::Sf, sf);
                    ctx.write_loc(CiscLoc::Of, of);
                    ctx.write_loc(CiscLoc::Pf, pf);
                    // CF intentionally preserved!
                }
                CiscInsn::BsfKillingFlags { dst, src } => {
                    let v = ctx.read_loc(src);
                    let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                    let zf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![v, zero]);
                    let ctz = ctx.emit_pure(CorePureOp::Un(vdec_core::ir::UnOp::Ctz, W::W64), vec![v]);
                    ctx.write_loc(dst, ctz);
                    ctx.write_loc(CiscLoc::Zf, zf);
                    // Undefined flags killed -> subsequent read yields demonic `Op::Undef`.
                    ctx.kill_loc(CiscLoc::Cf);
                    ctx.kill_loc(CiscLoc::Sf);
                    ctx.kill_loc(CiscLoc::Of);
                    ctx.kill_loc(CiscLoc::Pf);
                }
                CiscInsn::ReadCf { dst } => {
                    let cf = ctx.read_loc(CiscLoc::Cf);
                    let one = ctx.emit_pure(CorePureOp::Const(W::W64, 1), vec![]);
                    let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                    let val = ctx.emit_pure(
                        CorePureOp::Select(Ty::Int(W::W64)),
                        vec![cf, one, zero],
                    );
                    ctx.write_loc(dst, val);
                }
                CiscInsn::RepMovsq { exit_blk } => {
                    // 1-block self-loop: check rcx == 0, else load 8B from [rsi], store to [rdi],
                    // advance rsi/rdi by +8, decrement rcx by 1, and branch back to `blk.id`.
                    let cnt = ctx.read_loc(CiscLoc::Rcx);
                    let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                    let is_done =
                        ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![cnt, zero]);
                    let exit_args = ctx.edge_args(exit_blk);

                    let src_p = ctx.read_loc(CiscLoc::Rsi);
                    let dst_p = ctx.read_loc(CiscLoc::Rdi);
                    let word = ctx.emit_op(
                        vec![Ty::Int(W::W64)],
                        Op::Load {
                            w: MemW::W64,
                            addr: src_p,
                        },
                    )[0];
                    ctx.emit_op(
                        vec![],
                        Op::Store {
                            w: MemW::W64,
                            addr: dst_p,
                            val: word,
                        },
                    );
                    let eight = ctx.emit_pure(CorePureOp::Const(W::W64, 8), vec![]);
                    let one = ctx.emit_pure(CorePureOp::Const(W::W64, 1), vec![]);
                    let next_src =
                        ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![src_p, eight]);
                    let next_dst =
                        ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![dst_p, eight]);
                    let next_cnt =
                        ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, W::W64), vec![cnt, one]);
                    ctx.write_loc(CiscLoc::Rsi, next_src);
                    ctx.write_loc(CiscLoc::Rdi, next_dst);
                    ctx.write_loc(CiscLoc::Rcx, next_cnt);
                    let loop_args = ctx.edge_args(blk.id);
                    return Ok(Term::CondBr {
                        cond: is_done,
                        then_blk: exit_blk,
                        then_args: exit_args,
                        else_blk: blk.id,
                        else_args: loop_args,
                    });
                }
                CiscInsn::PushReg { reg } => {
                    let sp = ctx.read_loc(CiscLoc::Rsp);
                    let eight = ctx.emit_pure(CorePureOp::Const(W::W64, 8), vec![]);
                    let new_sp =
                        ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, W::W64), vec![sp, eight]);
                    let val = ctx.read_loc(reg);
                    ctx.emit_op(
                        vec![],
                        Op::Store {
                            w: MemW::W64,
                            addr: new_sp,
                            val,
                        },
                    );
                    ctx.write_loc(CiscLoc::Rsp, new_sp);
                }
                CiscInsn::PopReg { reg } => {
                    let sp = ctx.read_loc(CiscLoc::Rsp);
                    let val = ctx.emit_op(
                        vec![Ty::Int(W::W64)],
                        Op::Load {
                            w: MemW::W64,
                            addr: sp,
                        },
                    )[0];
                    let eight = ctx.emit_pure(CorePureOp::Const(W::W64, 8), vec![]);
                    let new_sp =
                        ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![sp, eight]);
                    ctx.write_loc(reg, val);
                    ctx.write_loc(CiscLoc::Rsp, new_sp);
                }
                CiscInsn::FaultingDiv64 { divisor } => {
                    let lo = ctx.read_loc(CiscLoc::Rax);
                    let hi = ctx.read_loc(CiscLoc::Rdx);
                    let d = ctx.read_loc(divisor);
                    let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                    let nz = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ne, W::W64), vec![d, zero]);
                    // 128-by-64 quotient fits in 64 bits iff `hi <u d`.
                    let fits = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Ult, W::W64), vec![hi, d]);
                    let safe = ctx.emit_pure(CorePureOp::BoolAnd, vec![nz, fits]);
                    ctx.emit_assert(safe);
                    let q = ctx.emit_pure(CorePureOp::Bin(BinOp::UDiv, W::W64), vec![lo, d]);
                    let r = ctx.emit_pure(CorePureOp::Bin(BinOp::URem, W::W64), vec![lo, d]);
                    ctx.write_loc(CiscLoc::Rax, q);
                    ctx.write_loc(CiscLoc::Rdx, r);
                    for f in CiscLoc::ALL_FLAGS {
                        ctx.kill_loc(f);
                    }
                }
                CiscInsn::MovdqaLoad { dst, ptr } => {
                    let addr = ctx.read_loc(ptr);
                    let mask15 = ctx.emit_pure(CorePureOp::Const(W::W64, 15), vec![]);
                    let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                    let rem = ctx.emit_pure(CorePureOp::Bin(BinOp::And, W::W64), vec![addr, mask15]);
                    let aligned =
                        ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![rem, zero]);
                    ctx.emit_assert(aligned);
                    let v128 = ctx.emit_op(
                        vec![Ty::V128],
                        Op::Load {
                            w: MemW::W128,
                            addr,
                        },
                    )[0];
                    ctx.write_loc(dst, v128);
                }
                CiscInsn::Syscall => {
                    let nr = ctx.read_loc(CiscLoc::Rax);
                    let args = vec![
                        ctx.read_loc(CiscLoc::Rdi),
                        ctx.read_loc(CiscLoc::Rsi),
                        ctx.read_loc(CiscLoc::Rdx),
                        ctx.read_loc(CiscLoc::R10),
                        ctx.read_loc(CiscLoc::R8),
                        ctx.read_loc(CiscLoc::R9),
                    ];
                    let res = ctx.emit_op(vec![Ty::Int(W::W64)], Op::Syscall { nr, args })[0];
                    ctx.write_loc(CiscLoc::Rax, res);
                    ctx.kill_loc(CiscLoc::Rcx);
                    ctx.kill_loc(CiscLoc::R11);
                }
                CiscInsn::AesEnc { dst, key } => {
                    let a = ctx.read_loc(dst);
                    let b = ctx.read_loc(key);
                    let out = ctx.emit_op(vec![Ty::V128], Op::IsaRaw { id: 0, args: vec![a, b] })[0];
                    ctx.write_loc(dst, out);
                }
                CiscInsn::VarTimeFp { dst, src } => {
                    let a = ctx.read_loc(dst);
                    let b = ctx.read_loc(src);
                    let out = ctx.emit_op(vec![Ty::V128], Op::IsaRaw { id: 1, args: vec![a, b] })[0];
                    ctx.write_loc(dst, out);
                }
                CiscInsn::Ret => {
                    let vals = entry_cc
                        .ret_locs
                        .iter()
                        .map(|&l| ctx.read_loc(l))
                        .collect();
                    return Ok(Term::Ret { vals });
                }
            }
        }
        if let Some(&next) = blk.succs.first() {
            let args = ctx.edge_args(next);
            Ok(Term::Br { target: next, args })
        } else {
            Ok(Term::Unreachable)
        }
    }
}

#[test]
fn cisc_eight_adversarial_shapes_lift_raise_and_emit_cleanly() {
    let fe = FixtureCiscFrontend;
    let cc_reg = CallConvRegistry::new();

    // Shapes 1, 2, 3, 5, 6, 7, 8 in one multi-block fixture + Shape 4 (`rep movsq` 1-block self-loop).
    let mut prologue = PrologueAdjust::default();
    prologue.push_sp_delta(-8);
    prologue.push_sp_delta(-16);
    assert!(prologue.is_multi_sp_adjust());
    assert_eq!(prologue.total_frame_size, 24);

    let mach = MachCfg {
        name: "cisc_all_shapes".to_string(),
        entry: 0,
        blocks: vec![
            MachBlock {
                id: 0,
                start_off: 0x0,
                insns: vec![
                    CiscInsn::PushReg { reg: CiscLoc::Rdi },
                    CiscInsn::AddMem32 {
                        ptr: CiscLoc::Rdi,
                        src: CiscLoc::Rsi,
                    },
                    CiscInsn::MovLow8 {
                        dst: CiscLoc::Rax,
                        src: CiscLoc::Rsi,
                    },
                    CiscInsn::MovzxLow8 {
                        dst: CiscLoc::Rax,
                        src: CiscLoc::Rax,
                    },
                    CiscInsn::IncPreservingCf { reg: CiscLoc::Rax },
                    CiscInsn::BsfKillingFlags {
                        dst: CiscLoc::Rdx,
                        src: CiscLoc::Rdi,
                    },
                    CiscInsn::ReadCf { dst: CiscLoc::R8 },
                    CiscInsn::MovdqaLoad {
                        dst: CiscLoc::Xmm0,
                        ptr: CiscLoc::Rdi,
                    },
                    CiscInsn::AesEnc {
                        dst: CiscLoc::Xmm0,
                        key: CiscLoc::Xmm1,
                    },
                    CiscInsn::FaultingDiv64 {
                        divisor: CiscLoc::Rdx,
                    },
                    CiscInsn::Syscall,
                    CiscInsn::PopReg { reg: CiscLoc::Rdi },
                ],
                succs: vec![1],
                is_exit: false,
                is_cold: false,
                static_pcs: vec![0, 4, 8, 12],
            },
            // Shape 4: `rep movsq` 1-block self-loop targeting itself (block 1) and exit (block 2).
            MachBlock {
                id: 1,
                start_off: 0x40,
                insns: vec![CiscInsn::RepMovsq { exit_blk: 2 }],
                succs: vec![1, 2],
                is_exit: false,
                is_cold: false,
                static_pcs: vec![0x40],
            },
            MachBlock {
                id: 2,
                start_off: 0x43,
                insns: vec![CiscInsn::Ret],
                succs: vec![],
                is_exit: true,
                is_cold: false,
                static_pcs: vec![0x43],
            },
        ],
        prologue,
        allocas: vec![AllocaSlot {
            id: 0,
            size: 16,
            align: 16,
            name: Some("spill".to_string()),
        }],
        relocs: vec![],
    };

    let cfg = V4LiftConfig {
        leak_model: LeakModel::Traced,
        param_names: vec![
            Some("dst_ptr".to_string()),
            Some("src_ptr".to_string()),
            Some("extra".to_string()),
            Some("count".to_string()),
        ],
        ..V4LiftConfig::default()
    };

    let out = lift_mach_cfg(&fe, mach, None, &cc_reg, None, &cfg).expect("lift all 8 CISC shapes");

    // 1. Cutpoints must include block 1 (`rep movsq` self-loop header).
    assert!(out.cutpoints.loop_headers.contains(&1));
    assert!(out.cutpoints.cutpoints.contains(&1));

    // 2. Shape 2: L2 `PartialRegInsertFold` must fire on `Trunc(InsertBits(base, lo8))`.
    assert!(
        out.l2_plan.passes.iter().any(|p| p.rewrites > 0),
        "expected L2 partial-register fold to rewrite InsertBits+Trunc"
    );

    // 3. Shape 3b: `BsfKillingFlags` followed by `ReadCf` must emit `Op::Undef(Ty::Bool)` in L1.
    assert!(out.l1_fn.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::Undef(Ty::Bool))));

    // 4. Shapes 6 & 7: `Op::Assert` emitted for both 128-by-64 divide and align16 SSE load.
    let assert_count = out.l1_fn.blocks[0]
        .stmts
        .iter()
        .filter(|s| matches!(s.op, Op::Assert { .. }))
        .count();
    assert_eq!(assert_count, 2);

    // 5. Shape 8: `Op::Syscall` has 6 args and CT summary is admissible (`AesEnc` is `DitSafe`).
    assert!(out.l1_fn.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(&s.op, Op::Syscall { args, .. } if args.len() == 6)));
    let leaks = analyze_leak_events(&out.l2_fn);
    assert!(leaks.ct_admissible());
    assert!(leaks.div_sites >= 1);

    // 6. Traced mode disables store coalescing.
    assert!(!out.l2_plan.store_coalesce_enabled);

    // 7. Origins detect `dst_ptr` as mutable and `src_ptr` as immutable; loop-joined `rep movsq`
    //    `src_ptr` load in block 1 records `const_off: None` (<varying>) rather than `+0`.
    assert!(
        out.origin_hints
            .origins
            .iter()
            .any(|o| o.name == "dst_ptr" && o.kind == OriginKind::Mut)
    );
    assert!(out.origin_hints.accesses.iter().any(|a| {
        a.blk == 1
            && !a.is_write
            && a.slice.as_ref().is_some_and(|s| {
                s.origin_name == "src_ptr"
                    && s.const_off.is_none()
                    && s.legible_expr.contains("<varying>")
            })
    }));

    // 8. Sharded Cert 1 + composed Cert 2 Lean emission snapshots contain frozen contract symbols.
    let emit_cfg = V4EmitConfig {
        namespace: "Testing.CiscV4".to_string(),
        fn_ident: "ciscAll".to_string(),
        arch_module: fe.lean_arch_module().to_string(),
        arch_namespace: "ProofLib.Core.Testing.V4.CiscFixture".to_string(),
        arch_instance: fe.lean_arch_instance().to_string(),
        loc_type: "CiscLoc".to_string(),
        loc_prefix: "CiscLoc.".to_string(),
        raw_table_expr: "ciscRawTable".to_string(),
        insn_type: fe.lean_insn_type().to_string(),
        prologue_validator: None,
        cert1_shards: 2,
        leak_model: LeakModel::Traced,
        cert1_module_prefix: "Testing.CiscV4Cert1".to_string(),
        ..V4EmitConfig::default()
    };
    let certs = emit_v4_certs(&out, &emit_cfg);
    let sharded = certs.cert1_sharded.expect("expected sharded Cert 1");
    assert_eq!(sharded.shards.len(), 2);
    assert!(sharded.meta.contains("public import ProofLib.Core.V4.Core.IR"));
    assert!(sharded.meta.contains("public import ProofLib.Core.V4.Core.CallConv"));
    assert!(sharded.meta.contains("public import ProofLib.Core.V4.L1.Cert1"));
    assert!(!sharded.meta.contains("public section"));
    assert!(sharded.meta.contains("Op.assert"));
    assert!(sharded.meta.contains("Op.syscall"));
    assert!(sharded.meta.contains("Op.isaRaw"));
    assert!(sharded.meta.contains("(.insertBits .w64 0 8)"));
    assert!(sharded.top.contains("import Testing.CiscV4Cert1.Shard0"));
    assert!(!sharded.top.contains("public import Testing.CiscV4Cert1.Shard0"));
    assert!(sharded.top.contains("ListForall2.append_zipIdx"));
    assert!(certs.cert2.contains("ciscAll_l2.wf ciscRawTable ciscAll_callConvs.sigOf = true"));
    assert!(certs.cert2.contains("FnRefines FixtureCisc.arch .traced ctx hPers ciscAll_l2 ciscAll_l1"));
    assert!(certs.cert2.contains("origin #0 `dst_ptr` (.mut"));
    assert!(certs.cert2.contains("Kind.mut"));
}

#[test]
fn leak_model_erased_vs_traced_governs_dce_and_ct_admissibility() {
    let fe = FixtureCiscFrontend;
    let cc_reg = CallConvRegistry::new();
    let mach = MachCfg {
        name: "dead_vartime_and_div".to_string(),
        entry: 0,
        blocks: vec![MachBlock {
            id: 0,
            start_off: 0,
            insns: vec![
                // Dead variable-time FP island (writes xmm0, never returned).
                CiscInsn::VarTimeFp {
                    dst: CiscLoc::Xmm0,
                    src: CiscLoc::Xmm1,
                },
                CiscInsn::Ret,
            ],
            succs: vec![],
            is_exit: true,
            is_cold: false,
            static_pcs: vec![0, 4],
        }],
        prologue: PrologueAdjust::default(),
        allocas: vec![],
        relocs: vec![],
    };

    let erased = lift_mach_cfg(
        &fe,
        mach.clone(),
        None,
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .unwrap();
    // In Erased mode, dead VarTime IsaRaw is eliminated by DCE!
    assert!(!erased.l2_fn.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::IsaRaw { .. })));

    let traced = lift_mach_cfg(
        &fe,
        mach,
        None,
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .unwrap();
    // In Traced mode, DCE MUST preserve VarTime IsaRaw, and CT summary rejects it!
    assert!(traced.l2_fn.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::IsaRaw { id: 1, .. })));
    assert!(!analyze_leak_events(&traced.l2_fn).ct_admissible());
}

#[test]
fn cutpoints_collapse_diamond_path_explosion_and_sharding_balances() {
    // 4-stage diamond chain: 0 -> {1,2} -> 3 -> {4,5} -> 6 -> {7,8} -> 9 -> {10,11} -> 12
    // Without multi-pred cutpoints: 2^4 = 16 paths. With multi-pred cutpoints: max 2 paths!
    let cfg = CfgGraph {
        entry: 0,
        block_insns: vec![4; 13],
        succs: vec![
            vec![1, 2],
            vec![3],
            vec![3],
            vec![4, 5],
            vec![6],
            vec![6],
            vec![7, 8],
            vec![9],
            vec![9],
            vec![10, 11],
            vec![12],
            vec![12],
            vec![],
        ],
        is_exit: {
            let mut v = vec![false; 13];
            v[12] = true;
            v
        },
        is_cold: vec![false; 13],
    };
    let dom = compute_cfg_dom(&cfg);
    let hdr_only = select_cutpoints(&dom, CutpointPolicy::LoopHeadersOnly);
    let with_joins = select_cutpoints(&dom, CutpointPolicy::LoopHeadersAndMultiPred);
    assert_eq!(hdr_only.max_acyclic_paths, 16);
    assert_eq!(with_joins.max_acyclic_paths, 2);
    assert_eq!(
        with_joins.multi_pred_joins,
        BTreeSet::from([3, 6, 9, 12])
    );

    let shards = partition_blocks_balanced(&[10, 10, 1, 1, 1, 1, 20], 3);
    assert_eq!(shards.len(), 3);
    let flat: Vec<usize> = shards.into_iter().flatten().collect();
    assert_eq!(flat, vec![0, 1, 2, 3, 4, 5, 6]);

    // Minimax painter's partition must not merge a heavy block into a nearly-full shard.
    let spike_w = [20usize, 20, 20, 100, 10, 10];
    let spike_shards = partition_blocks_balanced(&spike_w, 3);
    assert_eq!(spike_shards.len(), 3);
    let max_w = spike_shards
        .iter()
        .map(|s| s.iter().map(|&i| spike_w[i]).sum::<usize>())
        .max()
        .unwrap();
    assert_eq!(max_w, 100);
}

#[test]
fn wf_rejects_illegal_insert_bits_and_bad_syscall_arity() {
    let base_cc = vdec_core::call_conv::CallConvSpec {
        id: 0,
        name: "cc0".to_string(),
        arg_locs: vec!["x0".to_string()],
        arg_tys: vec![Ty::Int(W::W64)],
        ret_locs: vec!["x0".to_string()],
        ret_tys: vec![Ty::Int(W::W64)],
        preserved_locs: vec![],
        uses_sret: false,
        stack_align: 16,
        caller_return_slot: false,
    };

    // Illegal InsertBits: lo=60, width=8 > 64.
    let bad_insert = V4Fn {
        name: "bad_insert".to_string(),
        entry: 0,
        cc: 0,
        params: vec![(0, Ty::Int(W::W64))],
        ret_tys: vec![Ty::Int(W::W64)],
        allocas: vec![],
        blocks: vec![V4Block {
            id: 0,
            params: vec![(0, Ty::Int(W::W64))],
            stmts: vec![
                Stmt {
                    dsts: vec![(1, Ty::Int(W::W64))],
                    op: Op::Pure {
                        op: CorePureOp::Const(W::W64, 1),
                        args: vec![],
                    },
                },
                Stmt {
                    dsts: vec![(2, Ty::Int(W::W64))],
                    op: Op::Pure {
                        op: CorePureOp::InsertBits {
                            w: W::W64,
                            lo: 60,
                            width: 8,
                        },
                        args: vec![0, 1],
                    },
                },
            ],
            term: Term::Ret { vals: vec![2] },
        }],
        call_convs: vec![base_cc.clone()],
        sym_table: vec![],
        raw_table: vec![],
    };
    assert!(bad_insert.check_wf().is_err());

    // Bad Syscall arity (only 2 args instead of 6).
    let bad_syscall = V4Fn {
        name: "bad_syscall".to_string(),
        entry: 0,
        cc: 0,
        params: vec![(0, Ty::Int(W::W64))],
        ret_tys: vec![Ty::Int(W::W64)],
        allocas: vec![],
        blocks: vec![V4Block {
            id: 0,
            params: vec![(0, Ty::Int(W::W64))],
            stmts: vec![Stmt {
                dsts: vec![(1, Ty::Int(W::W64))],
                op: Op::Syscall {
                    nr: 0,
                    args: vec![0, 0],
                },
            }],
            term: Term::Ret { vals: vec![1] },
        }],
        call_convs: vec![base_cc],
        sym_table: vec![],
        raw_table: vec![],
    };
    assert!(bad_syscall.check_wf().is_err());

    // Whitelisted syscall mapping excludes dangerous syscalls (`clone`, `execve`, `arch_prctl`).
    assert_eq!(SyscallId::from_linux_arm64_nr(64), Some(SyscallId::Write));
    assert_eq!(SyscallId::from_linux_x86_64_nr(1), Some(SyscallId::Write));
    assert_eq!(SyscallId::from_linux_arm64_nr(221), None); // execve excluded
    assert_eq!(SyscallId::from_linux_x86_64_nr(158), None); // arch_prctl excluded
}

#[test]
fn rodata_inlining_and_negative_offset_allocator_fallback() {
    struct ConstRodata;
    impl RodataLookup for ConstRodata {
        fn read_rodata(&self, sym: u32, addend: i64, w: MemW) -> Option<u128> {
            if sym == 0 && addend == 4 && w == MemW::W32 {
                Some(0xdead_beef)
            } else {
                None
            }
        }
    }

    let cc = vdec_core::call_conv::CallConvSpec {
        id: 0,
        name: "cc0".to_string(),
        arg_locs: vec!["p".to_string()],
        arg_tys: vec![Ty::Int(W::W64)],
        ret_locs: vec!["r".to_string()],
        ret_tys: vec![Ty::Int(W::W64)],
        preserved_locs: vec![],
        uses_sret: false,
        stack_align: 16,
        caller_return_slot: false,
    };
    let fn1 = V4Fn {
        name: "rodata_and_alloc_hdr".to_string(),
        entry: 0,
        cc: 0,
        params: vec![(0, Ty::Int(W::W64))],
        ret_tys: vec![Ty::Int(W::W64)],
        allocas: vec![],
        blocks: vec![V4Block {
            id: 0,
            params: vec![(0, Ty::Int(W::W64))],
            stmts: vec![
                Stmt {
                    dsts: vec![(1, Ty::Int(W::W64))],
                    op: Op::Pure {
                        op: CorePureOp::SymAddr { sym: 0, addend: 4 },
                        args: vec![],
                    },
                },
                Stmt {
                    dsts: vec![(2, Ty::Int(W::W32))],
                    op: Op::Load {
                        w: MemW::W32,
                        addr: 1,
                    },
                },
                // Negative offset `p - 16`: triggers flat-memory fallback!
                Stmt {
                    dsts: vec![(3, Ty::Int(W::W64))],
                    op: Op::Pure {
                        op: CorePureOp::Const(W::W64, 16),
                        args: vec![],
                    },
                },
                Stmt {
                    dsts: vec![(4, Ty::Int(W::W64))],
                    op: Op::Pure {
                        op: CorePureOp::Bin(BinOp::Sub, W::W64),
                        args: vec![0, 3],
                    },
                },
                Stmt {
                    dsts: vec![(5, Ty::Int(W::W64))],
                    op: Op::Load {
                        w: MemW::W64,
                        addr: 4,
                    },
                },
                Stmt {
                    dsts: vec![(6, Ty::Int(W::W64))],
                    op: Op::Pure {
                        op: CorePureOp::Zext {
                            src: W::W32,
                            dst: W::W64,
                        },
                        args: vec![2],
                    },
                },
                Stmt {
                    dsts: vec![(7, Ty::Int(W::W64))],
                    op: Op::Pure {
                        op: CorePureOp::Bin(BinOp::Add, W::W64),
                        args: vec![5, 6],
                    },
                },
            ],
            term: Term::Ret { vals: vec![7] },
        }],
        call_convs: vec![cc],
        sym_table: vec![vdec_core::ir::SymSpec {
            id: 0,
            name: "k_table".to_string(),
            is_local_atom: true,
        }],
        raw_table: vec![],
    };

    let (fn2, plan) = run_l2_raising(&fn1, LeakModel::Erased, Some(&ConstRodata));
    assert!(plan.total_rewrites >= 1);
    assert!(!plan.store_coalesce_enabled);
    assert!(fn2.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Const(W::W32, 0xdead_beef), .. })));
    let hints = analyze_origin_hints(&fn2, &[Some("chunk_ptr".to_string())]);
    assert!(hints.needs_flat_fallback);

    // Under `LeakModel::Traced`, `.rodata` load MUST NOT be folded away (preserves `MemRead`).
    let (fn2_traced, _plan_traced) = run_l2_raising(&fn1, LeakModel::Traced, Some(&ConstRodata));
    assert!(fn2_traced.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::Load { w: MemW::W32, addr: 1 })));
    assert!(!fn2_traced.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Const(W::W32, 0xdead_beef), .. })));
}
