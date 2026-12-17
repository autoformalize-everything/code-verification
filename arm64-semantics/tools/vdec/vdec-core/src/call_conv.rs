// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Data-driven `CallConv` representation, priority-layered inference,
//! and multi-SP-adjust prologue metadata.
//!
//! Mirrors `ProofLib/V4/Core/CallConv.lean`:
//! ```lean
//! structure CallConv (Loc : Type) where
//!   argLocs       : List Loc
//!   retLocs       : List Loc
//!   preservedLocs : List Loc
//! ```
//! Covers standard C ABIs (AAPCS64, SysV AMD64), `sret` returns, preserve-almost-everything
//! outline atomics, and custom `.S` helper conventions.

use crate::ir::{CallConvId, Ty};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Data-driven calling convention parameterized by an ISA's location type `Loc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallConv<Loc> {
    pub name: String,
    pub arg_locs: Vec<Loc>,
    pub ret_locs: Vec<Loc>,
    pub preserved_locs: Vec<Loc>,
    /// Optional hidden struct-return pointer location (subsumed into `arg_locs` at L1).
    pub sret_loc: Option<Loc>,
}

impl<Loc> CallConv<Loc> {
    /// Convert a typed `CallConv<Loc>` into an ISA-neutral [`CallConvSpec`] for `V4Fn`
    /// and Lean certificate emission.
    pub fn to_spec(
        &self,
        id: CallConvId,
        mut loc_name: impl FnMut(&Loc) -> String,
        mut loc_ty: impl FnMut(&Loc) -> Ty,
    ) -> CallConvSpec {
        CallConvSpec {
            id,
            name: self.name.clone(),
            arg_locs: self.arg_locs.iter().map(&mut loc_name).collect(),
            arg_tys: self.arg_locs.iter().map(&mut loc_ty).collect(),
            ret_locs: self.ret_locs.iter().map(&mut loc_name).collect(),
            ret_tys: self.ret_locs.iter().map(&mut loc_ty).collect(),
            preserved_locs: self.preserved_locs.iter().map(&mut loc_name).collect(),
            uses_sret: self.sret_loc.is_some(),
            stack_align: 16,
            caller_return_slot: false,
        }
    }
}

/// Serialized / Lean-emittable calling convention table entry stored in [`crate::ir::V4Fn`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallConvSpec {
    pub id: CallConvId,
    pub name: String,
    pub arg_locs: Vec<String>,
    pub arg_tys: Vec<Ty>,
    pub ret_locs: Vec<String>,
    pub ret_tys: Vec<Ty>,
    pub preserved_locs: Vec<String>,
    pub uses_sret: bool,
    pub stack_align: u64,
    pub caller_return_slot: bool,
}

/// Provenance of an inferred [`CallConv`] (ordered highest to lowest priority).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CallConvSource {
    Explicit,
    Dwarf,
    SameModule,
    BuiltinLibc,
    DataflowInferred,
    DefaultAbi,
}

/// Result of inferring a callee or entry `CallConv`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InferredCallConv<Loc> {
    pub cc: CallConv<Loc>,
    pub source: CallConvSource,
    pub is_noreturn: bool,
}

/// Single stack-pointer adjustment step matching `ProofLib.V4.SpAdjustStep`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpAdjustStep {
    /// Instruction index within the prologue block.
    pub insn_offset: usize,
    /// Signed byte delta applied to the stack pointer (negative for downward stack growth).
    pub delta: i64,
}

/// Multi-SP-adjust prologue record supporting both single `sub sp` prologues and chained
/// `stp [sp, #-16]!` / `push` sequences followed by `sub sp, #imm`.
/// Matches `ProofLib.V4.PrologueShape`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrologueAdjust<Loc> {
    /// Ordered `(insn_offset, delta)` stack-pointer adjustment steps executed in the prologue.
    pub sp_adjusts: Vec<SpAdjustStep>,
    /// Ordered negative stack-pointer adjustments executed in the prologue.
    pub sp_deltas: Vec<i64>,
    /// Total fixed stack frame size in bytes (`sum(-sp_deltas)`).
    pub total_frame_size: u64,
    /// Saved callee-preserved locations as `(loc, offset_from_entry_sp)`.
    pub saved_locs: Vec<(Loc, i64)>,
    /// Whether the function establishes a frame pointer (`x29`/`rbp`).
    pub uses_frame_pointer: bool,
}

impl<Loc> Default for PrologueAdjust<Loc> {
    fn default() -> Self {
        Self {
            sp_adjusts: Vec::new(),
            sp_deltas: Vec::new(),
            total_frame_size: 0,
            saved_locs: Vec::new(),
            uses_frame_pointer: false,
        }
    }
}

impl<Loc> PrologueAdjust<Loc> {
    pub fn push_sp_adjust(&mut self, insn_offset: usize, delta: i64) {
        self.sp_adjusts.push(SpAdjustStep { insn_offset, delta });
        self.sp_deltas.push(delta);
        if delta < 0 {
            self.total_frame_size = self.total_frame_size.saturating_add(delta.unsigned_abs());
        }
    }

    pub fn push_sp_delta(&mut self, delta: i64) {
        let next_off = self.sp_adjusts.last().map_or(0, |s| s.insn_offset + 1);
        self.push_sp_adjust(next_off, delta);
    }

    pub fn is_multi_sp_adjust(&self) -> bool {
        self.sp_deltas.len() > 1
    }
}

/// Built-in C/libc arity table `(gpr_args, gpr_rets, is_noreturn)` shared across ISAs.
pub fn lookup_builtin_libc_arity(sym: &str) -> Option<(usize, usize, bool)> {
    let bare = sym.strip_prefix("__").unwrap_or(sym);
    match bare {
        "memcpy" | "memmove" | "memset" | "memcmp" | "memchr" | "strncmp" | "strncpy"
        | "strlcpy" | "strlcat" | "read" | "write" | "pread" | "pwrite" => Some((3, 1, false)),
        "strlen" | "free" | "close" | "malloc" | "atoi" | "atol" | "abs" | "labs" => {
            Some((1, 1, false))
        }
        "calloc" | "realloc" | "strcmp" | "strcpy" | "strchr" | "strrchr" | "strstr" | "fopen"
        | "munmap" => Some((2, 1, false)),
        "qsort" | "fread" | "fwrite" | "snprintf" => Some((4, 1, false)),
        "mmap" => Some((6, 1, false)),
        "abort" | "exit" | "_exit" | "_Exit" | "__stack_chk_fail" | "stack_chk_fail"
        | "__assert_fail" | "assert_fail" => Some((0, 0, true)),
        _ => None,
    }
}

/// Priority-layered `CallConv` resolver shared across all ISA frontends.
#[derive(Debug, Clone)]
pub struct CallConvRegistry<Loc> {
    entries: BTreeMap<String, InferredCallConv<Loc>>,
}

impl<Loc> Default for CallConvRegistry<Loc> {
    fn default() -> Self {
        Self {
            entries: BTreeMap::new(),
        }
    }
}

impl<Loc: Clone> CallConvRegistry<Loc> {
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert a convention if no higher-priority source already recorded one for `sym`.
    pub fn register(&mut self, sym: impl Into<String>, entry: InferredCallConv<Loc>) {
        let key = sym.into();
        match self.entries.get(&key) {
            Some(existing) if existing.source <= entry.source => {}
            _ => {
                self.entries.insert(key, entry);
            }
        }
    }

    /// Look up the highest-priority convention for `sym`, falling back to `fallback_builder`
    /// (which can inspect [`lookup_builtin_libc_arity`] or caller-site dataflow).
    pub fn resolve<F>(&self, sym: &str, fallback_builder: F) -> InferredCallConv<Loc>
    where
        F: FnOnce(Option<(usize, usize, bool)>) -> InferredCallConv<Loc>,
    {
        if let Some(found) = self.entries.get(sym) {
            return found.clone();
        }
        fallback_builder(lookup_builtin_libc_arity(sym))
    }

    pub fn get(&self, sym: &str) -> Option<&InferredCallConv<Loc>> {
        self.entries.get(sym)
    }
}
