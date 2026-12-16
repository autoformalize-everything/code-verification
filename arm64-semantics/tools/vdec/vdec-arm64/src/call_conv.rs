// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Data-driven AArch64 `CallConv` profiles and multi-SP-adjust prologue scanner.
//!
//! Covers:
//! - Standard AAPCS64 (`x0..x7`, `v0..v7`, optional hidden `x8` `sret` pointer).
//! - Outline atomics (`__aarch64_cas*`, `__aarch64_ldadd*`, `__aarch64_swp*`) preserving
//!   almost every register.
//! - Multi-SP-adjust prologues (chained `stp [sp, #-16]!` pushes + `sub sp, sp, #imm`).

use crate::decode::{AddSubOp, AddrMode, Instr, MemWidth, Reg, RegWidth};
use crate::loc::Arm64Loc;
use vdec_core::call_conv::{CallConv, PrologueAdjust};

/// Construct an AAPCS64 [`CallConv`] with the specified GPR/SIMD argument and return counts.
pub fn aapcs64_call_conv(
    name: impl Into<String>,
    gpr_args: usize,
    gpr_rets: usize,
    v_args: usize,
    v_rets: usize,
    uses_sret: bool,
) -> CallConv<Arm64Loc> {
    let mut arg_locs = Vec::with_capacity(gpr_args + v_args + usize::from(uses_sret));
    for i in 0..gpr_args.min(8) {
        arg_locs.push(Arm64Loc::X(i as u8));
    }
    if uses_sret {
        arg_locs.push(Arm64Loc::X(8));
    }
    for i in 0..v_args.min(8) {
        arg_locs.push(Arm64Loc::V(i as u8));
    }

    let mut ret_locs = Vec::with_capacity(gpr_rets + v_rets);
    for i in 0..gpr_rets.min(8) {
        ret_locs.push(Arm64Loc::X(i as u8));
    }
    for i in 0..v_rets.min(8) {
        ret_locs.push(Arm64Loc::V(i as u8));
    }

    CallConv {
        name: name.into(),
        arg_locs,
        ret_locs,
        preserved_locs: Arm64Loc::aapcs64_preserved(),
        sret_loc: uses_sret.then_some(Arm64Loc::X(8)),
    }
}

/// Construct an AAPCS64 [`CallConv`] from explicit argument and return location lists.
pub fn aapcs64_from_locs(
    name: impl Into<String>,
    arg_locs: Vec<Arm64Loc>,
    ret_locs: Vec<Arm64Loc>,
) -> CallConv<Arm64Loc> {
    let sret_loc = arg_locs
        .iter()
        .copied()
        .find(|&l| l == Arm64Loc::X(8));
    CallConv {
        name: name.into(),
        arg_locs,
        ret_locs,
        preserved_locs: Arm64Loc::aapcs64_preserved(),
        sret_loc,
    }
}

/// Default AAPCS64 convention (`x0`..`x1` -> `x0`, standard callee-saved set).
pub fn aapcs64_default() -> CallConv<Arm64Loc> {
    aapcs64_call_conv("aapcs64_default", 2, 1, 0, 0, false)
}

/// Preserve-almost-everything compiler outline-atomic helper convention (e.g. `__aarch64_cas8_acq`):
/// takes `(x0, x1, x2)` (or `(x0, x1)` for RMW), returns `x0`, and preserves all other GPRs (`x3..x29`)
/// and all vector registers `v0..v31`.
pub fn outline_atomic_call_conv(name: impl Into<String>, arg_count: usize) -> CallConv<Arm64Loc> {
    let args = arg_count.clamp(1, 3);
    let arg_locs: Vec<Arm64Loc> = (0..args).map(|i| Arm64Loc::X(i as u8)).collect();
    let ret_locs = vec![Arm64Loc::X(0)];
    let mut preserved_locs = Vec::new();
    for i in (args as u8)..=29 {
        preserved_locs.push(Arm64Loc::X(i));
    }
    for i in 0..=31 {
        preserved_locs.push(Arm64Loc::V(i));
    }
    preserved_locs.push(Arm64Loc::Sp);
    CallConv {
        name: name.into(),
        arg_locs,
        ret_locs,
        preserved_locs,
        sret_loc: None,
    }
}

/// Scan an entry block's leading instructions for fixed-SP prologues, including multi-SP-adjust
/// prologues (chains of 64-bit `stp [sp, #-imm]!` pushes followed by `sub sp, sp, #imm`).
/// Matches `ProofLib.Arm64.V4.scanMultiSpPrologue` (rejects 32-bit `WSP`/`W*` forms).
pub fn scan_multi_sp_prologue(entry_insns: &[Instr]) -> PrologueAdjust<Arm64Loc> {
    let mut adj = PrologueAdjust::default();
    let mut cur_sp_off: i64 = 0;

    for (idx, insn) in entry_insns.iter().enumerate() {
        match *insn {
            Instr::Stp {
                w: RegWidth::W64,
                rt1,
                rt2,
                addr: AddrMode::PreIndex(Reg::Sp, imm),
            } => {
                let delta = imm as i64;
                if delta >= 0 {
                    break;
                }
                adj.push_sp_adjust(idx, delta);
                cur_sp_off += delta;
                if let Some(l1) = Arm64Loc::from_reg(rt1) {
                    adj.saved_locs.push((l1, cur_sp_off));
                }
                if let Some(l2) = Arm64Loc::from_reg(rt2) {
                    adj.saved_locs.push((l2, cur_sp_off + 8));
                }
            }
            Instr::Str {
                mw: MemWidth::X64,
                rt,
                addr: AddrMode::PreIndex(Reg::Sp, imm),
            } => {
                let delta = imm as i64;
                if delta >= 0 {
                    break;
                }
                adj.push_sp_adjust(idx, delta);
                cur_sp_off += delta;
                if let Some(l) = Arm64Loc::from_reg(rt) {
                    adj.saved_locs.push((l, cur_sp_off));
                }
            }
            Instr::AddSubImm {
                w: RegWidth::W64,
                op: AddSubOp::SUB,
                rd: Reg::Sp,
                rn: Reg::Sp,
                imm12,
                shift12,
            } => {
                let amt = (imm12 as i64) << if shift12 { 12 } else { 0 };
                if amt > 0 {
                    adj.push_sp_adjust(idx, -amt);
                    cur_sp_off -= amt;
                }
            }
            Instr::AddSubImm {
                w: RegWidth::W64,
                op: AddSubOp::ADD,
                rd: Reg::Gpr(29),
                rn: Reg::Sp,
                ..
            } => {
                adj.uses_frame_pointer = true;
            }
            Instr::Stp {
                w: RegWidth::W64,
                rt1,
                rt2,
                addr: AddrMode::Offset(Reg::Sp, off),
            } if cur_sp_off < 0 => {
                let slot_off = cur_sp_off + (off as i64);
                if let Some(l1) = Arm64Loc::from_reg(rt1) {
                    adj.saved_locs.push((l1, slot_off));
                }
                if let Some(l2) = Arm64Loc::from_reg(rt2) {
                    adj.saved_locs.push((l2, slot_off + 8));
                }
            }
            Instr::Nop | Instr::Hint { .. } => {}
            _ => break,
        }
    }

    adj
}
