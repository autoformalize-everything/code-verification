// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` ISA-neutral CFG representation, Cooper-Harvey-Kennedy dominators,
//! natural-loop detection, Hecht-Ullman reducibility, and automatic cutpoint selection.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Standalone ISA-neutral control-flow graph representation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CfgGraph {
    pub entry: usize,
    /// Instruction count per block (weight for instruction-weighted metrics and sharding).
    pub block_insns: Vec<usize>,
    /// Deduplicated outgoing successor block indices per block.
    pub succs: Vec<Vec<usize>>,
    /// True if block terminates in a normal function exit (`ret`, tail call, etc.).
    pub is_exit: Vec<bool>,
    /// True if block is a cold trap / noreturn block (`Term::Unreachable`).
    pub is_cold: Vec<bool>,
}

/// Dominator tree and live (non-cold, entry-reachable) CFG adjacency.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CfgDomInfo {
    pub entry: usize,
    pub num_blocks: usize,
    /// Live reachable blocks in reverse postorder (entry first).
    pub rpo: Vec<usize>,
    pub rpo_idx: Vec<Option<usize>>,
    pub idom: Vec<Option<usize>>,
    /// Outgoing edges restricted to live (non-cold, reachable) blocks.
    pub live_succs: Vec<Vec<usize>>,
    /// Incoming edges restricted to live (non-cold, reachable) blocks.
    pub live_preds: Vec<Vec<usize>>,
    /// Outgoing edges including cold targets (for cold-exit sensitivity diagnostics).
    pub all_succs: Vec<Vec<usize>>,
}

impl CfgDomInfo {
    /// True iff `a` dominates `b` in the live reachable CFG.
    pub fn dominates(&self, a: usize, mut b: usize) -> bool {
        if self.rpo_idx.get(a).copied().flatten().is_none()
            || self.rpo_idx.get(b).copied().flatten().is_none()
        {
            return false;
        }
        loop {
            if b == a {
                return true;
            }
            match self.idom[b] {
                Some(p) if p != b => b = p,
                _ => return false,
            }
        }
    }
}

/// Compute reachability and Cooper-Harvey-Kennedy dominator tree over live (non-cold) blocks.
pub fn compute_cfg_dom(cfg: &CfgGraph) -> CfgDomInfo {
    let n = cfg.block_insns.len();
    let entry = cfg.entry;
    let mut live_succs = vec![Vec::new(); n];
    let mut all_succs = vec![Vec::new(); n];

    if entry < n {
        for u in 0..n {
            if u != entry && cfg.is_cold[u] {
                continue;
            }
            for &v in &cfg.succs[u] {
                if v < n {
                    if !all_succs[u].contains(&v) {
                        all_succs[u].push(v);
                    }
                    if (v == entry || !cfg.is_cold[v]) && !live_succs[u].contains(&v) {
                        live_succs[u].push(v);
                    }
                }
            }
        }
    }

    let mut visited = vec![false; n];
    let mut postorder = Vec::with_capacity(n);
    if entry < n {
        let mut stack: Vec<(usize, usize)> = vec![(entry, 0)];
        visited[entry] = true;
        while let Some((u, idx)) = stack.last_mut() {
            let u_val = *u;
            if *idx < live_succs[u_val].len() {
                let v = live_succs[u_val][*idx];
                *idx += 1;
                if !visited[v] {
                    visited[v] = true;
                    stack.push((v, 0));
                }
            } else {
                postorder.push(u_val);
                stack.pop();
            }
        }
    }
    postorder.reverse();
    let rpo = postorder;

    let mut rpo_idx = vec![None; n];
    for (pos, &b) in rpo.iter().enumerate() {
        rpo_idx[b] = Some(pos);
    }

    let mut live_preds = vec![Vec::new(); n];
    for &u in &rpo {
        live_succs[u].retain(|&v| rpo_idx[v].is_some());
        for &v in &live_succs[u] {
            live_preds[v].push(u);
        }
    }

    let mut idom: Vec<Option<usize>> = vec![None; n];
    if entry < n {
        idom[entry] = Some(entry);
    }

    let intersect = |mut b1: usize, mut b2: usize, idom: &[Option<usize>]| -> usize {
        while b1 != b2 {
            while rpo_idx[b1].unwrap() > rpo_idx[b2].unwrap() {
                b1 = idom[b1].unwrap();
            }
            while rpo_idx[b2].unwrap() > rpo_idx[b1].unwrap() {
                b2 = idom[b2].unwrap();
            }
        }
        b1
    };

    let mut changed = true;
    while changed {
        changed = false;
        for &b in rpo.iter().skip(1) {
            let mut new_idom: Option<usize> = None;
            for &p in &live_preds[b] {
                if idom[p].is_some() {
                    new_idom = Some(match new_idom {
                        None => p,
                        Some(cur) => intersect(p, cur, &idom),
                    });
                }
            }
            if new_idom.is_some() && idom[b] != new_idom {
                idom[b] = new_idom;
                changed = true;
            }
        }
    }

    CfgDomInfo {
        entry,
        num_blocks: n,
        rpo,
        rpo_idx,
        idom,
        live_succs,
        live_preds,
        all_succs,
    }
}

/// Iterative Tarjan SCC computation on an adjacency list restricted to `nodes`.
pub fn tarjan_sccs(nodes: &[usize], n: usize, adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut index = vec![None::<usize>; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut next_idx = 0usize;
    let mut sccs = Vec::new();

    for &start in nodes {
        if index[start].is_some() {
            continue;
        }
        let mut call_stack: Vec<(usize, usize)> = vec![(start, 0)];
        index[start] = Some(next_idx);
        lowlink[start] = next_idx;
        next_idx += 1;
        stack.push(start);
        on_stack[start] = true;

        while let Some((v, ei)) = call_stack.last_mut() {
            let v_val = *v;
            if *ei < adj[v_val].len() {
                let w = adj[v_val][*ei];
                *ei += 1;
                if index[w].is_none() {
                    index[w] = Some(next_idx);
                    lowlink[w] = next_idx;
                    next_idx += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    let iw = index[w].unwrap();
                    if iw < lowlink[v_val] {
                        lowlink[v_val] = iw;
                    }
                }
            } else {
                if lowlink[v_val] == index[v_val].unwrap() {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v_val {
                            break;
                        }
                    }
                    comp.sort_unstable();
                    sccs.push(comp);
                }
                call_stack.pop();
                if let Some((parent, _)) = call_stack.last() {
                    let p = *parent;
                    if lowlink[v_val] < lowlink[p] {
                        lowlink[p] = lowlink[v_val];
                    }
                }
            }
        }
    }
    sccs
}

/// Natural loop discovered via dominator back-edges.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NaturalLoop {
    pub header: usize,
    pub latches: Vec<usize>,
    pub body: BTreeSet<usize>,
    pub exit_targets: BTreeSet<usize>,
}

/// Detect all natural loops on `dom`.
pub fn detect_natural_loops(dom: &CfgDomInfo) -> Vec<NaturalLoop> {
    let mut header_latches: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &u in &dom.rpo {
        for &h in &dom.live_succs[u] {
            if dom.dominates(h, u) {
                header_latches.entry(h).or_default().push(u);
            }
        }
    }

    let mut loops = Vec::with_capacity(header_latches.len());
    for (header, mut latches) in header_latches {
        latches.sort_unstable();
        latches.dedup();
        let mut body = BTreeSet::new();
        body.insert(header);
        let mut worklist = Vec::new();
        for &u in &latches {
            if body.insert(u) {
                worklist.push(u);
            }
        }
        while let Some(w) = worklist.pop() {
            for &p in &dom.live_preds[w] {
                if dom.rpo_idx[p].is_some() && body.insert(p) {
                    worklist.push(p);
                }
            }
        }
        let mut exit_targets = BTreeSet::new();
        for &u in &body {
            for &v in &dom.live_succs[u] {
                if !body.contains(&v) {
                    exit_targets.insert(v);
                }
            }
        }
        loops.push(NaturalLoop {
            header,
            latches,
            body,
            exit_targets,
        });
    }
    loops
}

/// Hecht-Ullman reducibility test: returns the count of non-trivial irreducible SCCs
/// remaining after removing all dominator back-edges (`0` means reducible).
pub fn count_irreducible_sccs(dom: &CfgDomInfo) -> usize {
    let mut dag_adj = vec![Vec::new(); dom.num_blocks];
    for &u in &dom.rpo {
        for &v in &dom.live_succs[u] {
            if !dom.dominates(v, u) {
                dag_adj[u].push(v);
            }
        }
    }
    let sccs = tarjan_sccs(&dom.rpo, dom.num_blocks, &dag_adj);
    sccs.into_iter()
        .filter(|comp| comp.len() > 1 || (comp.len() == 1 && dag_adj[comp[0]].contains(&comp[0])))
        .count()
}

/// Automatic cutpoint selection policy for flat-CFG verification and VC splitting.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CutpointPolicy {
    /// Place cutpoints only at loop headers (plus irreducible cycle entries).
    LoopHeadersOnly,
    /// Place cutpoints at loop headers AND all multi-predecessor join blocks (default in V4).
    LoopHeadersAndMultiPred,
    /// Explicit caller-supplied cutpoint set (always augmented with loop headers).
    Explicit(BTreeSet<usize>),
}

/// Selected cutpoints and acyclic path-count statistics between cutpoints.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CutpointPlan {
    pub cutpoints: BTreeSet<usize>,
    pub loop_headers: BTreeSet<usize>,
    pub multi_pred_joins: BTreeSet<usize>,
    pub irreducible_entries: BTreeSet<usize>,
    pub max_acyclic_paths: u128,
    pub sum_acyclic_paths: u128,
}

/// Select cutpoints on `dom` under `policy` and compute the resulting acyclic path bounds.
pub fn select_cutpoints(dom: &CfgDomInfo, policy: CutpointPolicy) -> CutpointPlan {
    let loops = detect_natural_loops(dom);
    let mut loop_headers: BTreeSet<usize> = loops.iter().map(|l| l.header).collect();

    // Also include entry nodes of irreducible cycles so every cycle has at least one cutpoint.
    let mut irreducible_entries = BTreeSet::new();
    let mut dag_adj = vec![Vec::new(); dom.num_blocks];
    for &u in &dom.rpo {
        for &v in &dom.live_succs[u] {
            if !dom.dominates(v, u) {
                dag_adj[u].push(v);
            }
        }
    }
    for comp in tarjan_sccs(&dom.rpo, dom.num_blocks, &dag_adj) {
        if comp.len() > 1 || (comp.len() == 1 && dag_adj[comp[0]].contains(&comp[0])) {
            // Pick the earliest RPO block in the irreducible SCC as a canonical cutpoint.
            if let Some(&first) = comp
                .iter()
                .min_by_key(|&&b| dom.rpo_idx[b].unwrap_or(usize::MAX))
            {
                irreducible_entries.insert(first);
                loop_headers.insert(first);
            }
        }
    }

    let mut multi_pred_joins = BTreeSet::new();
    for &b in &dom.rpo {
        if dom.live_preds[b].len() >= 2 && !loop_headers.contains(&b) {
            multi_pred_joins.insert(b);
        }
    }

    let mut cutpoints = loop_headers.clone();
    match policy {
        CutpointPolicy::LoopHeadersOnly => {}
        CutpointPolicy::LoopHeadersAndMultiPred => {
            cutpoints.extend(&multi_pred_joins);
        }
        CutpointPolicy::Explicit(extra) => {
            cutpoints.extend(extra);
        }
    }

    let (max_acyclic_paths, sum_acyclic_paths) = count_acyclic_paths(dom, &cutpoints);
    CutpointPlan {
        cutpoints,
        loop_headers,
        multi_pred_joins,
        irreducible_entries,
        max_acyclic_paths,
        sum_acyclic_paths,
    }
}

/// Count `(max_paths, sum_paths)` of acyclic paths starting from `entry` and from each cutpoint,
/// stopping whenever another cutpoint or function exit is reached (saturating on `u128`).
pub fn count_acyclic_paths(dom: &CfgDomInfo, cutpoints: &BTreeSet<usize>) -> (u128, u128) {
    if dom.rpo.is_empty() {
        return (0, 0);
    }
    let mut roots = BTreeSet::new();
    roots.insert(dom.entry);
    roots.extend(cutpoints.iter().copied());

    let mut max_paths = 0u128;
    let mut sum_paths = 0u128;

    for &root in &roots {
        if dom.rpo_idx.get(root).copied().flatten().is_none() {
            continue;
        }
        let mut memo: BTreeMap<usize, u128> = BTreeMap::new();
        let mut on_path: BTreeSet<usize> = BTreeSet::new();

        fn dfs(
            u: usize,
            is_root: bool,
            dom: &CfgDomInfo,
            cutpoints: &BTreeSet<usize>,
            memo: &mut BTreeMap<usize, u128>,
            on_path: &mut BTreeSet<usize>,
        ) -> u128 {
            if !is_root && cutpoints.contains(&u) {
                return 1;
            }
            if let Some(&cached) = memo.get(&u) {
                return cached;
            }
            if !on_path.insert(u) {
                // Defensive guard if caller omitted a loop header from `cutpoints`.
                return 1;
            }
            let succs = &dom.live_succs[u];
            let total = if succs.is_empty() {
                1u128
            } else {
                let mut acc = 0u128;
                for &v in succs {
                    acc = acc.saturating_add(dfs(v, false, dom, cutpoints, memo, on_path));
                }
                acc
            };
            on_path.remove(&u);
            memo.insert(u, total);
            total
        }

        let count = dfs(root, true, dom, cutpoints, &mut memo, &mut on_path);
        max_paths = max_paths.max(count);
        sum_paths = sum_paths.saturating_add(count);
    }

    (max_paths, sum_paths)
}
