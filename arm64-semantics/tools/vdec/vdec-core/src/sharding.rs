// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` ISA-neutral instruction-weighted balanced block sharding and proof-tree folding.
//!
//! Used by both legacy `arm64-decompile` sharded emitters and V4 Cert 1 (`L0+L1` sharded)
//! Lean emitters so large functions stay cleanly below the `< 1.2 GiB` RSS budget.

/// Partition `weights.len()` blocks into `num_shards.min(weights.len())` contiguous shards
/// minimizing the maximum cumulative shard weight (exact 1D minimax painter's partition).
/// Every shard is non-empty and the union covers `0..weights.len()` in order.
pub fn partition_blocks_balanced(weights: &[usize], num_shards: usize) -> Vec<Vec<usize>> {
    let n = weights.len();
    if n == 0 || num_shards <= 1 {
        return vec![(0..n).collect()];
    }
    let k = num_shards.min(n);
    let mut lo: usize = *weights.iter().max().unwrap_or(&0);
    let mut hi: usize = weights.iter().copied().fold(0usize, usize::saturating_add);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let mut needed = 1usize;
        let mut cur_w = 0usize;
        for &w in weights {
            if cur_w > 0 && cur_w.saturating_add(w) > mid {
                needed += 1;
                cur_w = w;
            } else {
                cur_w = cur_w.saturating_add(w);
            }
        }
        if needed <= k {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let cap = lo;
    let mut shards: Vec<Vec<usize>> = Vec::with_capacity(k);
    let mut cur = Vec::new();
    let mut cur_w = 0usize;
    for (bi, &w) in weights.iter().enumerate() {
        if !cur.is_empty() && cur_w.saturating_add(w) > cap {
            shards.push(cur);
            cur = Vec::new();
            cur_w = 0;
        }
        cur.push(bi);
        cur_w = cur_w.saturating_add(w);
    }
    if !cur.is_empty() {
        shards.push(cur);
    }
    // If a single heavy block forced `cap` large enough that greedy packing produced fewer
    // than `k` shards, split the heaviest multi-block shard until we have `k` shards
    // (never increasing the maximum shard weight).
    while shards.len() < k {
        let Some((best_idx, _)) = shards
            .iter()
            .enumerate()
            .filter(|(_, s)| s.len() > 1)
            .max_by_key(|(_, s)| s.iter().map(|&i| weights[i]).sum::<usize>())
        else {
            break;
        };
        let shard = &shards[best_idx];
        let total_w: usize = shard.iter().map(|&i| weights[i]).sum();
        let half = total_w / 2;
        let mut acc = 0usize;
        let mut split_at = 1usize;
        for (pos, &bi) in shard.iter().enumerate() {
            acc = acc.saturating_add(weights[bi]);
            if pos + 1 < shard.len() && acc >= half {
                split_at = pos + 1;
                break;
            }
            split_at = pos + 1;
        }
        split_at = split_at.clamp(1, shard.len() - 1);
        let right = shards[best_idx].split_off(split_at);
        shards.insert(best_idx + 1, right);
    }
    shards
}

/// Fold per-shard `(start_block_idx, shard_thm)` pairs into a balanced
/// `ListForall2.append_zipIdx` tree so top-level modules avoid `O(N)` linear list unfolding.
pub fn fold_forall2_zipidx_shards(items: &[(usize, String)]) -> String {
    match items.len() {
        0 => ".nil".to_string(),
        1 => items[0].1.clone(),
        n => {
            let mid = n / 2;
            let k2 = items[mid].0;
            format!(
                "(ListForall2.append_zipIdx {} {} {})",
                k2,
                fold_forall2_zipidx_shards(&items[..mid]),
                fold_forall2_zipidx_shards(&items[mid..])
            )
        }
    }
}

/// Auto-emit module-level `set_option maxRecDepth` when a function exceeds 256 blocks.
pub fn auto_max_rec_depth_line(block_count: usize) -> String {
    if block_count > 256 {
        let depth = (block_count * 16).max(4096);
        format!("set_option maxRecDepth {}\n", depth)
    } else {
        String::new()
    }
}

/// Auto-emit module-level `set_option maxRecDepth` when a function has many blocks or a long
/// single block (e.g. unrolled crypto loops) whose `checkOpsWf` recursion exceeds Lean's
/// default 512 recursion depth.
pub fn auto_max_rec_depth_for_fn(block_count: usize, max_block_ops: usize) -> String {
    if block_count > 64 || max_block_ops > 80 {
        let depth = (block_count * 16).max(max_block_ops * 32).max(4096);
        format!("set_option maxRecDepth {}\n", depth)
    } else {
        String::new()
    }
}

/// Multi-file sharded Lean emission bundle (`Meta` + `Shard0..Shard(k-1)` + `Top`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShardedLeanBundle {
    pub meta: String,
    pub shards: Vec<String>,
    pub top: String,
}
