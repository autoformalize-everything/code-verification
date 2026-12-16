// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` ISA-neutral backward location liveness (with first-class location kills)
//! and canonical SSA block-argument parameter construction.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Debug;
use std::hash::Hash;

/// Per-block summary of upward-exposed reads (`use_before_def`) and definite overwrites/kills (`def_or_kill`).
///
/// First-class location-kill moves (e.g., undefined flag bits on `imul`/`bsf` or x86 `syscall`
/// clobbering `rcx`/`r11`) belong in `def_or_kill`, stopping backward liveness propagation and
/// ensuring any subsequent untracked read lowers to demonic `Op::Undef`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockLivenessSummary<L: Ord> {
    pub use_before_def: BTreeSet<L>,
    pub def_or_kill: BTreeSet<L>,
}

impl<L: Ord> Default for BlockLivenessSummary<L> {
    fn default() -> Self {
        Self {
            use_before_def: BTreeSet::new(),
            def_or_kill: BTreeSet::new(),
        }
    }
}

impl<L: Ord + Copy> BlockLivenessSummary<L> {
    /// Accumulate a single step with ordered `(reads, writes, kills)` into the block summary.
    pub fn record_step(&mut self, reads: &[L], writes: &[L], kills: &[L]) {
        for &r in reads {
            if !self.def_or_kill.contains(&r) {
                self.use_before_def.insert(r);
            }
        }
        for &w in writes {
            self.def_or_kill.insert(w);
        }
        for &k in kills {
            self.def_or_kill.insert(k);
        }
    }
}

/// Fixed-point backward liveness sets per block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LivenessResult<L: Ord> {
    pub live_in: Vec<BTreeSet<L>>,
    pub live_out: Vec<BTreeSet<L>>,
}

/// Compute standard backward dataflow liveness over arbitrary ISA location type `L`.
///
/// `exit_live_out[b]` supplies the locations required live on normal exit from block `b`
/// (e.g., return registers + callee-saved locations if modeled in the register map).
pub fn compute_backward_liveness<L: Ord + Copy>(
    num_blocks: usize,
    succs: &[Vec<usize>],
    summaries: &[BlockLivenessSummary<L>],
    exit_live_out: &[BTreeSet<L>],
) -> LivenessResult<L> {
    let mut live_in = vec![BTreeSet::new(); num_blocks];
    let mut live_out = vec![BTreeSet::new(); num_blocks];

    let mut changed = true;
    while changed {
        changed = false;
        for b in (0..num_blocks).rev() {
            let mut new_out = exit_live_out.get(b).cloned().unwrap_or_default();
            if let Some(bs) = succs.get(b) {
                for &s in bs {
                    if s < num_blocks {
                        new_out.extend(live_in[s].iter().copied());
                    }
                }
            }
            let summary = &summaries[b];
            let mut new_in = summary.use_before_def.clone();
            for &loc in &new_out {
                if !summary.def_or_kill.contains(&loc) {
                    new_in.insert(loc);
                }
            }
            if new_out != live_out[b] || new_in != live_in[b] {
                live_out[b] = new_out;
                live_in[b] = new_in;
                changed = true;
            }
        }
    }

    LivenessResult { live_in, live_out }
}

/// Ordering policy for SSA block parameters at each block header.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SsaParamOrder {
    /// Deterministic ascending `Ord` order on `L`.
    Sorted,
    /// Canonical BFS-first-use order (register-number-independent across optimization levels).
    #[default]
    BfsFirstUse,
}

/// Order each block's live-in locations into canonical SSA block-parameter lists.
///
/// The entry block's parameter list is pinned to `entry_params` (in caller ABI order),
/// while all non-entry blocks follow `order`.
pub fn compute_canonical_block_params<L: Ord + Copy + Hash + Debug>(
    entry: usize,
    succs: &[Vec<usize>],
    liveness: &LivenessResult<L>,
    entry_params: &[L],
    order: SsaParamOrder,
) -> Vec<Vec<L>> {
    let n = liveness.live_in.len();
    let mut rank: BTreeMap<L, usize> = BTreeMap::new();
    let mut next_rank = 0usize;

    for &loc in entry_params {
        rank.entry(loc).or_insert_with(|| {
            let r = next_rank;
            next_rank += 1;
            r
        });
    }

    if order == SsaParamOrder::BfsFirstUse && entry < n {
        let mut seen = vec![false; n];
        let mut q = VecDeque::new();
        seen[entry] = true;
        q.push_back(entry);
        while let Some(u) = q.pop_front() {
            for &loc in &liveness.live_in[u] {
                rank.entry(loc).or_insert_with(|| {
                    let r = next_rank;
                    next_rank += 1;
                    r
                });
            }
            if let Some(bs) = succs.get(u) {
                for &v in bs {
                    if v < n && !seen[v] {
                        seen[v] = true;
                        q.push_back(v);
                    }
                }
            }
        }
    }

    let mut params = Vec::with_capacity(n);
    for b in 0..n {
        if b == entry {
            params.push(entry_params.to_vec());
            continue;
        }
        let mut list: Vec<L> = liveness.live_in[b].iter().copied().collect();
        match order {
            SsaParamOrder::Sorted => list.sort(),
            SsaParamOrder::BfsFirstUse => {
                list.sort_by_key(|loc| (rank.get(loc).copied().unwrap_or(usize::MAX), *loc));
            }
        }
        params.push(list);
    }
    params
}
