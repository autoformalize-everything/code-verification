// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Pluggable constant-time & effect-channel model (`LeakModel` + `LeakEvent`).
//!
//! Mirrors `ProofLib/V4/WP/Refinement.lean`:
//! - `LeakModel::Erased`: every operation emits `emp`, paying zero `ctTraceOwn` or `ditOwn`
//!   framing cost in functional-only proofs.
//! - `LeakModel::Traced`: tracks block-static PC skeletons interleaved with dynamic
//!   `LeakEvent`s (`memRead`, `memWrite`, `divOp`, `branch`, `switchArm`, `indTarget`,
//!   `rawInputs`, `rawVarTime`) under persistent `ditOwn .discarded true`.

use crate::ir::{BlockId, CorePureOp, MemW, Op, RawId, RawOpSpec, RawTiming, Term, V4Fn, VarId, W};
use serde::{Deserialize, Serialize};

/// Pluggable leakage / effect-channel mode (`ProofLib.V4.WP.LeakModel`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub enum LeakModel {
    #[default]
    Erased,
    Traced,
}

impl LeakModel {
    pub const fn to_lean(self) -> &'static str {
        match self {
            LeakModel::Erased => ".erased",
            LeakModel::Traced => ".traced",
        }
    }

    pub fn parse_str(s: &str) -> Option<Self> {
        match s {
            "erased" => Some(LeakModel::Erased),
            "traced" => Some(LeakModel::Traced),
            _ => None,
        }
    }
}

/// Abstract IR-level leakage event emitted when `lm = LeakModel::Traced`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum LeakEvent {
    BlockEntry {
        blk: BlockId,
    },
    Branch {
        blk: BlockId,
        cond_var: VarId,
    },
    SwitchArm {
        blk: BlockId,
        idx_var: VarId,
    },
    MemRead {
        addr_var: VarId,
        w: MemW,
    },
    MemWrite {
        addr_var: VarId,
        w: MemW,
    },
    DivOp {
        w: W,
        signed: bool,
        lhs_var: VarId,
        rhs_var: VarId,
    },
    IndTarget {
        addr_var: VarId,
    },
    RawInputs {
        id: RawId,
        arg_vars: Vec<VarId>,
    },
    /// Fails closed in CT mode; allowed when `lm = LeakModel::Erased`.
    RawVarTime {
        id: RawId,
    },
}

/// Returns `true` iff `op` emits a dynamic leakage event in `LeakModel::Traced` mode
/// (and therefore MUST NOT be dropped by dead-code elimination when `lm == Traced`).
pub fn op_has_traced_leak(op: &Op, raw_table: &[RawOpSpec]) -> bool {
    match op {
        Op::Pure {
            op: CorePureOp::Bin(bin, _),
            ..
        } => bin.is_div_or_rem(),
        Op::Pure { .. } | Op::Undef(_) => false,
        Op::Assert { .. }
        | Op::Load { .. }
        | Op::Store { .. }
        | Op::LoadAtm { .. }
        | Op::StoreAtm { .. }
        | Op::RmwAtm { .. }
        | Op::CasAtm { .. }
        | Op::StoreExcl { .. }
        | Op::Call { .. }
        | Op::CallInd { .. }
        | Op::Syscall { .. } => true,
        Op::IsaRaw { id, .. } => raw_table
            .iter()
            .find(|r| r.id == *id)
            .is_none_or(|spec| !matches!(spec.timing, RawTiming::DitSafe)),
    }
}

/// Returns `true` iff `op` is safe to dead-code-eliminate when its destinations are unused
/// under the given [`LeakModel`].
pub fn op_is_dce_eligible(op: &Op, lm: LeakModel, raw_table: &[RawOpSpec]) -> bool {
    match op {
        Op::Pure { .. } | Op::Undef(_) => match lm {
            LeakModel::Erased => true,
            LeakModel::Traced => !op_has_traced_leak(op, raw_table),
        },
        Op::IsaRaw { id, .. } => match lm {
            LeakModel::Erased => true,
            LeakModel::Traced => raw_table
                .iter()
                .find(|r| r.id == *id)
                .is_some_and(|spec| matches!(spec.timing, RawTiming::DitSafe)),
        },
        Op::Assert { .. }
        | Op::Load { .. }
        | Op::Store { .. }
        | Op::LoadAtm { .. }
        | Op::StoreAtm { .. }
        | Op::RmwAtm { .. }
        | Op::CasAtm { .. }
        | Op::StoreExcl { .. }
        | Op::Call { .. }
        | Op::CallInd { .. }
        | Op::Syscall { .. } => false,
    }
}

/// Summary of traced leakage sites in a [`V4Fn`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionLeakSummary {
    pub events: Vec<LeakEvent>,
    pub var_time_raw_ids: Vec<RawId>,
    pub div_sites: usize,
    pub mem_sites: usize,
    pub branch_sites: usize,
    pub ind_target_sites: usize,
}

impl FunctionLeakSummary {
    /// True iff no `RawTiming::VarTime` islands appear in the function.
    pub fn ct_admissible(&self) -> bool {
        self.var_time_raw_ids.is_empty()
    }
}

/// Collect the static skeleton of dynamic leakage events for a [`V4Fn`].
pub fn analyze_leak_events(fn_ir: &V4Fn) -> FunctionLeakSummary {
    let mut out = FunctionLeakSummary::default();
    for blk in &fn_ir.blocks {
        out.events.push(LeakEvent::BlockEntry { blk: blk.id });
        for stmt in &blk.stmts {
            match &stmt.op {
                Op::Pure {
                    op: CorePureOp::Bin(bin, w),
                    args,
                } if bin.is_div_or_rem() && args.len() == 2 => {
                    out.div_sites += 1;
                    out.events.push(LeakEvent::DivOp {
                        w: *w,
                        signed: bin.is_signed_div(),
                        lhs_var: args[0],
                        rhs_var: args[1],
                    });
                }
                Op::Load { w, addr } | Op::LoadAtm { w, addr, .. } => {
                    out.mem_sites += 1;
                    out.events.push(LeakEvent::MemRead {
                        addr_var: *addr,
                        w: *w,
                    });
                }
                Op::Store { w, addr, .. }
                | Op::StoreAtm { w, addr, .. }
                | Op::StoreExcl { w, addr, .. } => {
                    out.mem_sites += 1;
                    out.events.push(LeakEvent::MemWrite {
                        addr_var: *addr,
                        w: *w,
                    });
                }
                Op::RmwAtm { w, addr, .. } | Op::CasAtm { w, addr, .. } => {
                    out.mem_sites += 2;
                    out.events.push(LeakEvent::MemRead {
                        addr_var: *addr,
                        w: *w,
                    });
                    out.events.push(LeakEvent::MemWrite {
                        addr_var: *addr,
                        w: *w,
                    });
                }
                Op::CallInd { target, .. } => {
                    out.ind_target_sites += 1;
                    out.events.push(LeakEvent::IndTarget { addr_var: *target });
                }
                Op::IsaRaw { id, args } => {
                    if let Some(spec) = fn_ir.lookup_raw(*id) {
                        match spec.timing {
                            RawTiming::DitSafe => {}
                            RawTiming::LeakInputs => {
                                out.events.push(LeakEvent::RawInputs {
                                    id: *id,
                                    arg_vars: args.clone(),
                                });
                            }
                            RawTiming::VarTime => {
                                if !out.var_time_raw_ids.contains(id) {
                                    out.var_time_raw_ids.push(*id);
                                }
                                out.events.push(LeakEvent::RawVarTime { id: *id });
                            }
                        }
                    } else {
                        if !out.var_time_raw_ids.contains(id) {
                            out.var_time_raw_ids.push(*id);
                        }
                        out.events.push(LeakEvent::RawVarTime { id: *id });
                    }
                }
                _ => {}
            }
        }
        match &blk.term {
            Term::CondBr { cond, .. } => {
                out.branch_sites += 1;
                out.events.push(LeakEvent::Branch {
                    blk: blk.id,
                    cond_var: *cond,
                });
            }
            Term::Switch { idx, .. } => {
                out.branch_sites += 1;
                out.events.push(LeakEvent::SwitchArm {
                    blk: blk.id,
                    idx_var: *idx,
                });
            }
            Term::TailCallInd { target, .. } => {
                out.ind_target_sites += 1;
                out.events.push(LeakEvent::IndTarget { addr_var: *target });
            }
            _ => {}
        }
    }
    out
}
