// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Instruction-weighted CFG corpus census (Metrics M1–M5), floating-point branch prevalence,
//! and manual join-hint coverage analysis across compiled AArch64 `*Atoms.lean` suites and
//! proof directories.

use crate::atoms::{
    ParsedCodeAtom, RodataStore, parse_atoms_str, parse_data_atoms_str, parse_export_offsets,
};
use crate::config;
use crate::fn_lift::{RawMachCfg, extract_raw_cfg};
use anyhow::{Context, Result};
use regex::Regex;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

/// Promotion gate thresholds for structured-region IR consideration.
pub const M2_PROMOTION_THRESHOLD_PCT: f64 = 80.0;
pub const M4_JOIN_GAP_THRESHOLD_PCT: f64 = 20.0;

pub use vdec_core::cfg::{CfgDomInfo, CfgGraph, compute_cfg_dom};
use vdec_core::cfg::tarjan_sccs;

/// Convert a [`RawMachCfg`] extracted from AArch64 machine code into an ISA-neutral [`CfgGraph`].
pub fn cfg_graph_from_raw_mach_cfg(raw: &RawMachCfg) -> CfgGraph {
    let mut block_insns = Vec::with_capacity(raw.blocks.len());
    let mut succs = Vec::with_capacity(raw.blocks.len());
    let mut is_exit = Vec::with_capacity(raw.blocks.len());
    let mut is_cold = Vec::with_capacity(raw.blocks.len());
    for b in &raw.blocks {
        block_insns.push(b.insns);
        succs.push(b.succs.clone());
        is_exit.push(b.is_exit);
        is_cold.push(b.is_cold);
    }
    CfgGraph {
        entry: raw.entry,
        block_insns,
        succs,
        is_exit,
        is_cold,
    }
}

/// Natural loop detected via dominator back-edges.
#[derive(Debug, Clone, Serialize)]
pub struct NaturalLoopMetrics {
    pub header: usize,
    pub body_blocks: usize,
    /// Sum of instructions across all blocks in this loop body (inclusive of nested loops).
    pub body_insns: usize,
    /// Distinct non-cold outside target blocks reachable in one step from the loop body.
    pub outside_target_count: usize,
    /// True if at least one block in the loop body executes a direct function exit (`ret`/tail).
    pub has_direct_ret_exit: bool,
    /// Canonical distinct exit count: `outside_target_count + (1 if has_direct_ret_exit else 0)`.
    pub exit_count: usize,
    /// Total exiting edges from the loop body (including multiple edges to the same target or
    /// multiple direct-return blocks inside the loop).
    pub exit_edge_count: usize,
    /// Distinct exit targets when cold trap targets are also counted (sensitivity diagnostic).
    pub exit_count_incl_cold: usize,
    /// Nesting depth (`0` = outermost natural loop).
    pub depth: usize,
    #[serde(skip)]
    pub body: BTreeSet<usize>,
}

/// Reason a function fails strict single-level structured control-flow recognizability (M2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum UnstructuredReason {
    /// Function contains an irreducible cycle (multiple loop entries; also counted in M3).
    Irreducible,
    /// Loop has >=2 non-absorbable exits or exits crossing >1 enclosing loop.
    MultiExitLoop,
    /// Acyclic or intra-loop jump-threaded / shared-tail branch requiring node splitting or `br N`.
    JumpThreadedBranch,
}

/// Strict M2 structuredness verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum StructureVerdict {
    Structured,
    Unstructured(UnstructuredReason),
}

impl StructureVerdict {
    pub fn is_structured(self) -> bool {
        matches!(self, StructureVerdict::Structured)
    }
}

/// Floating-point comparison and float-fed branch statistics for a function or corpus.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct FloatBranchStats {
    pub fcmp_insns: usize,
    pub fcmp_f32: usize,
    pub fcmp_f64: usize,
    pub fcmp_f16: usize,
    pub fccmp_insns: usize,
    pub total_bcond: usize,
    pub float_bcond: usize,
    pub float_bcond_f32: usize,
    pub float_bcond_f64: usize,
    pub float_bcond_f16: usize,
    pub float_csel: usize,
}

impl FloatBranchStats {
    pub fn add_assign(&mut self, other: &Self) {
        self.fcmp_insns += other.fcmp_insns;
        self.fcmp_f32 += other.fcmp_f32;
        self.fcmp_f64 += other.fcmp_f64;
        self.fcmp_f16 += other.fcmp_f16;
        self.fccmp_insns += other.fccmp_insns;
        self.total_bcond += other.total_bcond;
        self.float_bcond += other.float_bcond;
        self.float_bcond_f32 += other.float_bcond_f32;
        self.float_bcond_f64 += other.float_bcond_f64;
        self.float_bcond_f16 += other.float_bcond_f16;
        self.float_csel += other.float_csel;
    }

    pub fn has_float_branch(&self) -> bool {
        self.float_bcond > 0
    }

    pub fn has_fcmp(&self) -> bool {
        self.fcmp_insns > 0 || self.fccmp_insns > 0
    }
}

/// Core graph-only CFG metrics (M1–M5) computed on a [`CfgGraph`].
#[derive(Debug, Clone, Serialize)]
pub struct CfgMetricsCore {
    pub total_insns: usize,
    pub live_insns: usize,
    pub live_blocks: usize,
    pub cold_blocks: usize,
    /// M1: natural loops detected in this function.
    pub loops: Vec<NaturalLoopMetrics>,
    /// Exclusive instruction weight per loop (innermost-loop ownership only, for sensitivity check).
    pub exclusive_multi_exit_loop_insns: usize,
    pub exclusive_total_loop_insns: usize,
    /// M2: strict single-level structuredness (no node splitting, no exit crossing >1 construct).
    pub structure: StructureVerdict,
    /// M2 sensitivity: structured if duplicating shared pure-`ret` epilogue blocks is permitted.
    pub structure_dup_ret_epilogue: bool,
    /// M3: true iff CFG has at least one irreducible cycle (Hecht-Ullman back-edge removal test).
    pub is_irreducible: bool,
    /// Number of non-trivial irreducible SCCs remaining after removing dominator back-edges.
    pub irreducible_scc_count: usize,
    /// M4: loop headers and non-header blocks with >=2 live predecessors.
    pub loop_header_count: usize,
    pub multi_pred_non_header_count: usize,
    pub multi_pred_non_header_insns: usize,
    /// M5: max and sum of acyclic paths between cutpoints (headers-only vs headers+multi-pred).
    pub paths_hdr_max: u128,
    pub paths_hdr_sum: u128,
    pub paths_both_max: u128,
    pub paths_both_sum: u128,
    /// Number of cutpoint-delimited regions under each policy.
    pub regions_hdr: usize,
    pub regions_both: usize,
}

/// Detect all natural loops and compute M1 exit statistics on `cfg` + `dom`.
fn detect_natural_loops(cfg: &CfgGraph, dom: &CfgDomInfo) -> Vec<NaturalLoopMetrics> {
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

        let body_insns: usize = body.iter().map(|&b| cfg.block_insns[b]).sum();
        let mut outside_targets = BTreeSet::new();
        let mut outside_targets_incl_cold = BTreeSet::new();
        let mut exit_edge_count = 0usize;
        let mut has_direct_ret_exit = false;

        for &u in &body {
            if cfg.is_exit[u] && !cfg.is_cold[u] {
                has_direct_ret_exit = true;
                exit_edge_count += 1;
            }
            for &v in &dom.live_succs[u] {
                if !body.contains(&v) {
                    outside_targets.insert(v);
                    exit_edge_count += 1;
                }
            }
            for &v in &dom.all_succs[u] {
                if !body.contains(&v) {
                    outside_targets_incl_cold.insert(v);
                }
            }
        }

        let ret_bonus = usize::from(has_direct_ret_exit);
        loops.push(NaturalLoopMetrics {
            header,
            body_blocks: body.len(),
            body_insns,
            outside_target_count: outside_targets.len(),
            has_direct_ret_exit,
            exit_count: outside_targets.len() + ret_bonus,
            exit_edge_count,
            exit_count_incl_cold: outside_targets_incl_cold.len() + ret_bonus,
            depth: 0,
            body,
        });
    }

    // Order innermost-first so every parent loop has a strictly larger index.
    loops.sort_by_key(|l| (l.body.len(), l.header));
    let m = loops.len();
    let mut parents: Vec<Option<usize>> = vec![None; m];
    for i in 0..m {
        let hi = loops[i].header;
        let len_i = loops[i].body.len();
        for j in (i + 1)..m {
            if loops[j].body.len() > len_i && loops[j].body.contains(&hi) {
                parents[i] = Some(j);
                break;
            }
        }
    }
    for i in (0..m).rev() {
        loops[i].depth = match parents[i] {
            None => 0,
            Some(p) => loops[p].depth + 1,
        };
    }

    loops
}

/// Detect irreducibility via Hecht-Ullman back-edge removal: a flow graph is reducible iff
/// removing all dominator back-edges (`v dom u`) leaves an acyclic graph.
/// Returns `(is_irreducible, irreducible_scc_count, irreducible_cutpoints)`.
fn check_reducibility(dom: &CfgDomInfo) -> (bool, usize, BTreeSet<usize>) {
    let n = dom.num_blocks;
    let mut dag_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &u in &dom.rpo {
        for &v in &dom.live_succs[u] {
            if !dom.dominates(v, u) {
                dag_adj[u].push(v);
            }
        }
    }
    let sccs = tarjan_sccs(&dom.rpo, n, &dag_adj);
    let mut irred_count = 0usize;
    let mut irred_cuts = BTreeSet::new();
    for scc in &sccs {
        let is_cyclic = scc.len() > 1 || (scc.len() == 1 && dag_adj[scc[0]].contains(&scc[0]));
        if is_cyclic {
            irred_count += 1;
            let scc_set: BTreeSet<usize> = scc.iter().copied().collect();
            // Add every entry node of the irreducible SCC (and at minimum every node in the SCC
            // if needed to break all non-back-edge cycles for M5 acyclicity).
            for &u in scc {
                let has_ext_pred = dom.live_preds[u].iter().any(|p| !scc_set.contains(p));
                if has_ext_pred {
                    irred_cuts.insert(u);
                }
            }
            // Ensure no cycle remains inside the irreducible SCC even among non-entry nodes.
            for &u in scc {
                irred_cuts.insert(u);
            }
        }
    }
    (irred_count > 0, irred_count, irred_cuts)
}

#[derive(Debug, Clone, Copy)]
struct LoopCtx {
    header: usize,
    break_target: Option<usize>,
    loop_idx: usize,
}

struct StructChecker<'a> {
    dom: &'a CfgDomInfo,
    loops: &'a [NaturalLoopMetrics],
    loop_by_header: BTreeMap<usize, usize>,
    dag_succs: Vec<Vec<usize>>,
    topo_idx: Vec<usize>,
    is_pure_ret: Vec<bool>,
    allow_dup_ret_epilogue: bool,
}

impl<'a> StructChecker<'a> {
    fn new(
        cfg: &'a CfgGraph,
        dom: &'a CfgDomInfo,
        loops: &'a [NaturalLoopMetrics],
        allow_dup_ret_epilogue: bool,
    ) -> Self {
        let n = dom.num_blocks;
        let mut loop_by_header = BTreeMap::new();
        for (idx, l) in loops.iter().enumerate() {
            loop_by_header.insert(l.header, idx);
        }
        let mut dag_succs = vec![Vec::new(); n];
        let mut indeg = vec![0usize; n];
        for &u in &dom.rpo {
            for &v in &dom.live_succs[u] {
                if !dom.dominates(v, u) {
                    dag_succs[u].push(v);
                    indeg[v] += 1;
                }
            }
        }
        // Deterministic Kahn topological order over the back-edge-free DAG.
        let mut ready = BTreeSet::new();
        for &u in &dom.rpo {
            if indeg[u] == 0 {
                ready.insert(u);
            }
        }
        let mut topo_idx = vec![usize::MAX; n];
        let mut rank = 0usize;
        while let Some(u) = ready.pop_first() {
            topo_idx[u] = rank;
            rank += 1;
            for &v in &dag_succs[u] {
                indeg[v] = indeg[v].saturating_sub(1);
                if indeg[v] == 0 {
                    ready.insert(v);
                }
            }
        }
        let is_pure_ret: Vec<bool> = (0..n)
            .map(|b| dom.live_succs[b].is_empty() && cfg.is_exit[b] && !cfg.is_cold[b])
            .collect();

        Self {
            dom,
            loops,
            loop_by_header,
            dag_succs,
            topo_idx,
            is_pure_ret,
            allow_dup_ret_epilogue,
        }
    }

    fn is_duplicable(&self, b: usize) -> bool {
        self.allow_dup_ret_epilogue && self.is_pure_ret[b]
    }

    fn is_stopper(target: usize, next: Option<usize>, cur_loop: Option<LoopCtx>) -> bool {
        next == Some(target)
            || cur_loop.is_some_and(|l| l.header == target || l.break_target == Some(target))
    }

    /// Forward reachable cone in the back-edge-free DAG from `start`, stopping before any
    /// enclosing continuation target (`next`, `cur_loop.header`, `cur_loop.break_target`).
    fn forward_cone(
        &self,
        start: usize,
        next: Option<usize>,
        cur_loop: Option<LoopCtx>,
    ) -> BTreeSet<usize> {
        let mut cone = BTreeSet::new();
        if Self::is_stopper(start, next, cur_loop) {
            return cone;
        }
        let mut q = VecDeque::new();
        cone.insert(start);
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            for &v in &self.dag_succs[u] {
                if !Self::is_stopper(v, next, cur_loop) && cone.insert(v) {
                    q.push_back(v);
                }
            }
        }
        cone
    }

    /// Choose the unique valid single `break_target` for natural loop `l` in outer scope
    /// `(outer_next, outer_loop)`, or fail with `MultiExitLoop` if >=2 unabsorbable exits exist.
    fn choose_loop_break_target(
        &self,
        l: &NaturalLoopMetrics,
        outer_next: Option<usize>,
        outer_loop: Option<LoopCtx>,
    ) -> std::result::Result<Option<usize>, UnstructuredReason> {
        let mut exits: BTreeSet<usize> = BTreeSet::new();
        for &u in &l.body {
            for &v in &self.dom.live_succs[u] {
                if !l.body.contains(&v) {
                    exits.insert(v);
                }
            }
        }
        if exits.is_empty() {
            return Ok(None);
        }

        // Any exit target with >=2 live predecessors (unless duplicable ret epilogue) cannot be
        // placed privately inside a single exit arm without node splitting.
        let forced: Vec<usize> = exits
            .iter()
            .copied()
            .filter(|&v| self.dom.live_preds[v].len() >= 2 && !self.is_duplicable(v))
            .collect();
        if forced.len() >= 2 {
            return Err(UnstructuredReason::MultiExitLoop);
        }
        if forced.len() == 1 {
            let m = forced[0];
            if exits.len() >= 2 {
                // Verify no other loop exit `v != m` converges into `m`'s downstream subgraph
                // (which would require jumping past `m` or duplicating a shared continuation).
                let mut m_reach = BTreeSet::new();
                let mut q = VecDeque::new();
                if !self.is_duplicable(m) {
                    m_reach.insert(m);
                    q.push_back(m);
                }
                while let Some(u) = q.pop_front() {
                    for &w in &self.dag_succs[u] {
                        if !l.body.contains(&w)
                            && !Self::is_stopper(w, outer_next, outer_loop)
                            && !self.is_duplicable(w)
                            && m_reach.insert(w)
                        {
                            q.push_back(w);
                        }
                    }
                }
                for &v in &exits {
                    if v == m {
                        continue;
                    }
                    let mut v_seen = BTreeSet::new();
                    let mut vq = VecDeque::new();
                    if Self::is_stopper(v, outer_next, outer_loop) {
                        return Err(UnstructuredReason::MultiExitLoop);
                    }
                    if !self.is_duplicable(v) {
                        v_seen.insert(v);
                        vq.push_back(v);
                    }
                    while let Some(u) = vq.pop_front() {
                        if m_reach.contains(&u) {
                            return Err(UnstructuredReason::MultiExitLoop);
                        }
                        for &w in &self.dag_succs[u] {
                            if l.body.contains(&w) {
                                continue;
                            }
                            if Self::is_stopper(w, outer_next, outer_loop) {
                                return Err(UnstructuredReason::MultiExitLoop);
                            }
                            if !self.is_duplicable(w) && v_seen.insert(w) {
                                vq.push_back(w);
                            }
                        }
                    }
                }
            }
            return Ok(Some(m));
        }

        if exits.len() == 1 {
            return Ok(exits.into_iter().next());
        }

        // >=2 distinct exit targets, each with in_deg == 1 (or duplicable ret epilogue).
        // Check whether they converge on a single shared merge / outer boundary or are all
        // private disjoint early-return tails.
        let mut cones: Vec<(usize, BTreeSet<usize>, BTreeSet<usize>)> = Vec::new();
        let mut shared: BTreeSet<usize> = BTreeSet::new();
        let mut all_boundaries: BTreeSet<usize> = BTreeSet::new();

        for &v in &exits {
            let mut visited_cone = BTreeSet::new();
            let mut bounds_hit = BTreeSet::new();
            let mut q = VecDeque::new();
            if Self::is_stopper(v, outer_next, outer_loop) {
                bounds_hit.insert(v);
                all_boundaries.insert(v);
            } else if !self.is_duplicable(v) {
                visited_cone.insert(v);
                q.push_back(v);
            }
            while let Some(u) = q.pop_front() {
                for &w in &self.dag_succs[u] {
                    if l.body.contains(&w) {
                        continue;
                    }
                    if Self::is_stopper(w, outer_next, outer_loop) {
                        bounds_hit.insert(w);
                        all_boundaries.insert(w);
                    } else if !self.is_duplicable(w) && visited_cone.insert(w) {
                        q.push_back(w);
                    }
                }
            }
            // Any node inside `v`'s cone (other than `v`) not dominated by `v` is shared with
            // another exit or outer path and cannot stay private to `v`.
            for &w in &visited_cone {
                if w != v && !self.dom.dominates(v, w) {
                    shared.insert(w);
                }
            }
            cones.push((v, visited_cone, bounds_hit));
        }

        for i in 0..cones.len() {
            for j in (i + 1)..cones.len() {
                for &w in cones[i].1.intersection(&cones[j].1) {
                    shared.insert(w);
                }
            }
        }

        if !shared.is_empty() {
            let best = shared
                .into_iter()
                .min_by_key(|&w| (self.topo_idx[w], w))
                .unwrap();
            return Ok(Some(best));
        }

        if all_boundaries.len() >= 2 {
            return Err(UnstructuredReason::MultiExitLoop);
        }
        if all_boundaries.len() == 1 {
            return Ok(all_boundaries.into_iter().next());
        }

        // All exit cones are completely private and disjoint (early returns).
        Ok(None)
    }

    fn follow_edge(
        &self,
        target: usize,
        next: Option<usize>,
        cur_loop: Option<LoopCtx>,
        visited: &mut [bool],
    ) -> std::result::Result<(), UnstructuredReason> {
        if next == Some(target) {
            return Ok(());
        }
        if let Some(lctx) = cur_loop {
            if lctx.header == target || lctx.break_target == Some(target) {
                return Ok(());
            }
        }
        self.parse_region(target, next, cur_loop, visited)
    }

    fn parse_region(
        &self,
        u: usize,
        next: Option<usize>,
        cur_loop: Option<LoopCtx>,
        visited: &mut [bool],
    ) -> std::result::Result<(), UnstructuredReason> {
        if let Some(&lidx) = self.loop_by_header.get(&u) {
            if cur_loop.is_none_or(|c| c.header != u) {
                if visited[u] {
                    return Err(self.classify_collision(u, cur_loop));
                }
                let l = &self.loops[lidx];
                let break_target = self.choose_loop_break_target(l, next, cur_loop)?;
                let inner_ctx = LoopCtx {
                    header: u,
                    break_target,
                    loop_idx: lidx,
                };
                self.parse_block_body(u, Some(u), Some(inner_ctx), visited)?;
                if let Some(m) = break_target {
                    self.follow_edge(m, next, cur_loop, visited)?;
                }
                return Ok(());
            }
        }
        self.parse_block_body(u, next, cur_loop, visited)
    }

    fn classify_collision(&self, target: usize, cur_loop: Option<LoopCtx>) -> UnstructuredReason {
        if let Some(lctx) = cur_loop {
            if !self.loops[lctx.loop_idx].body.contains(&target) {
                return UnstructuredReason::MultiExitLoop;
            }
        }
        UnstructuredReason::JumpThreadedBranch
    }

    fn parse_block_body(
        &self,
        u: usize,
        next: Option<usize>,
        cur_loop: Option<LoopCtx>,
        visited: &mut [bool],
    ) -> std::result::Result<(), UnstructuredReason> {
        if visited[u] {
            if self.is_duplicable(u) {
                return Ok(());
            }
            return Err(self.classify_collision(u, cur_loop));
        }
        visited[u] = true;

        let succs = &self.dom.live_succs[u];
        match succs.len() {
            0 => Ok(()),
            1 => self.follow_edge(succs[0], next, cur_loop, visited),
            _ => {
                // Find the earliest dominated local merge block shared by >=2 arms.
                let cones: Vec<BTreeSet<usize>> = succs
                    .iter()
                    .map(|&s| self.forward_cone(s, next, cur_loop))
                    .collect();
                let mut local_merge: Option<usize> = None;
                for i in 0..cones.len() {
                    for j in (i + 1)..cones.len() {
                        for &w in cones[i].intersection(&cones[j]) {
                            if !self.is_duplicable(w) && self.dom.dominates(u, w) {
                                let replace = match local_merge {
                                    None => true,
                                    Some(cur) => {
                                        (self.topo_idx[w], w) < (self.topo_idx[cur], cur)
                                    }
                                };
                                if replace {
                                    local_merge = Some(w);
                                }
                            }
                        }
                    }
                }

                if let Some(m) = local_merge {
                    for &s in succs {
                        self.follow_edge(s, Some(m), cur_loop, visited)?;
                    }
                    self.follow_edge(m, next, cur_loop, visited)
                } else {
                    for &s in succs {
                        self.follow_edge(s, next, cur_loop, visited)?;
                    }
                    Ok(())
                }
            }
        }
    }

    fn run(&self) -> StructureVerdict {
        if self.dom.rpo.is_empty() {
            return StructureVerdict::Structured;
        }
        let mut visited = vec![false; self.dom.num_blocks];
        match self.parse_region(self.dom.entry, None, None, &mut visited) {
            Ok(()) => {
                if self.dom.rpo.iter().all(|&b| visited[b]) {
                    StructureVerdict::Structured
                } else {
                    StructureVerdict::Unstructured(UnstructuredReason::JumpThreadedBranch)
                }
            }
            Err(reason) => StructureVerdict::Unstructured(reason),
        }
    }
}

/// Compute M5 acyclic path counts (`(max_region_paths, sum_region_paths, num_regions)`)
/// given cutpoint set `cutpoints` (which must hit every cycle in `dom`).
fn count_acyclic_paths(dom: &CfgDomInfo, cutpoints: &BTreeSet<usize>) -> (u128, u128, usize) {
    if dom.rpo.is_empty() {
        return (0, 0, 0);
    }
    let n = dom.num_blocks;
    let mut starts: Vec<usize> = Vec::with_capacity(cutpoints.len() + 1);
    starts.push(dom.entry);
    for &c in cutpoints {
        if c != dom.entry && dom.rpo_idx[c].is_some() {
            starts.push(c);
        }
    }

    // Memoized count of paths from a non-start node `u` until hitting any cutpoint or exit.
    // Because `cutpoints` breaks all cycles, the subgraph of non-cutpoint nodes is a DAG.
    let mut memo: Vec<Option<u128>> = vec![None; n];
    // Iterative post-order DAG evaluation for non-cutpoint nodes.
    let mut non_cut_topo: Vec<usize> = Vec::new();
    {
        let mut indeg = vec![0usize; n];
        for &u in &dom.rpo {
            if cutpoints.contains(&u) {
                continue;
            }
            for &v in &dom.live_succs[u] {
                if !cutpoints.contains(&v) {
                    indeg[v] += 1;
                }
            }
        }
        let mut q = VecDeque::new();
        for &u in &dom.rpo {
            if !cutpoints.contains(&u) && indeg[u] == 0 {
                q.push_back(u);
            }
        }
        while let Some(u) = q.pop_front() {
            non_cut_topo.push(u);
            for &v in &dom.live_succs[u] {
                if !cutpoints.contains(&v) {
                    indeg[v] -= 1;
                    if indeg[v] == 0 {
                        q.push_back(v);
                    }
                }
            }
        }
    }

    // Evaluate in reverse topological order (sinks first).
    for &u in non_cut_topo.iter().rev() {
        let succs = &dom.live_succs[u];
        let count = if succs.is_empty() {
            1u128
        } else {
            let mut acc = 0u128;
            for &v in succs {
                let c = if cutpoints.contains(&v) {
                    1u128
                } else {
                    memo[v].unwrap_or(1u128)
                };
                acc = acc.saturating_add(c);
            }
            acc
        };
        memo[u] = Some(count);
    }

    let mut max_paths = 0u128;
    let mut sum_paths = 0u128;
    for &s in &starts {
        let succs = &dom.live_succs[s];
        let paths = if succs.is_empty() {
            1u128
        } else {
            let mut acc = 0u128;
            for &v in succs {
                let c = if cutpoints.contains(&v) {
                    1u128
                } else {
                    memo[v].unwrap_or(1u128)
                };
                acc = acc.saturating_add(c);
            }
            acc
        };
        if paths > max_paths {
            max_paths = paths;
        }
        sum_paths = sum_paths.saturating_add(paths);
    }

    (max_paths, sum_paths, starts.len())
}

/// Analyze a [`CfgGraph`] to compute all five CFG metrics (M1–M5).
pub fn analyze_cfg_graph(cfg: &CfgGraph) -> CfgMetricsCore {
    let dom = compute_cfg_dom(cfg);
    let total_insns: usize = cfg.block_insns.iter().sum();
    let live_insns: usize = dom.rpo.iter().map(|&b| cfg.block_insns[b]).sum();
    let live_blocks = dom.rpo.len();
    let cold_blocks = cfg.is_cold.iter().filter(|&&c| c).count();

    let (is_irreducible, irreducible_scc_count, irred_cuts) = check_reducibility(&dom);
    let loops = detect_natural_loops(cfg, &dom);

    // Exclusive loop-body weighting: each block in >=1 natural loop is attributed to its
    // innermost enclosing natural loop (smallest body size).
    let mut exclusive_total_loop_insns = 0usize;
    let mut exclusive_multi_exit_loop_insns = 0usize;
    for &b in &dom.rpo {
        if let Some(inner) = loops.iter().find(|l| l.body.contains(&b)) {
            exclusive_total_loop_insns += cfg.block_insns[b];
            if inner.exit_count > 1 {
                exclusive_multi_exit_loop_insns += cfg.block_insns[b];
            }
        }
    }

    let (structure, structure_dup_ret_epilogue) = if is_irreducible {
        (StructureVerdict::Unstructured(UnstructuredReason::Irreducible), false)
    } else {
        let strict = StructChecker::new(cfg, &dom, &loops, false).run();
        let dup_ep = if strict.is_structured() {
            true
        } else {
            StructChecker::new(cfg, &dom, &loops, true)
                .run()
                .is_structured()
        };
        (strict, dup_ep)
    };

    let headers: BTreeSet<usize> = loops.iter().map(|l| l.header).collect();
    let mut multi_pred_non_headers: BTreeSet<usize> = BTreeSet::new();
    let mut multi_pred_non_header_insns = 0usize;
    for &b in &dom.rpo {
        if b != dom.entry && !headers.contains(&b) && dom.live_preds[b].len() >= 2 {
            multi_pred_non_headers.insert(b);
            multi_pred_non_header_insns += cfg.block_insns[b];
        }
    }

    let mut cut_hdr = headers.clone();
    cut_hdr.extend(&irred_cuts);
    let mut cut_both = cut_hdr.clone();
    cut_both.extend(&multi_pred_non_headers);

    let (paths_hdr_max, paths_hdr_sum, regions_hdr) = count_acyclic_paths(&dom, &cut_hdr);
    let (paths_both_max, paths_both_sum, regions_both) = count_acyclic_paths(&dom, &cut_both);

    CfgMetricsCore {
        total_insns,
        live_insns,
        live_blocks,
        cold_blocks,
        loops,
        exclusive_multi_exit_loop_insns,
        exclusive_total_loop_insns,
        structure,
        structure_dup_ret_epilogue,
        is_irreducible,
        irreducible_scc_count,
        loop_header_count: headers.len(),
        multi_pred_non_header_count: multi_pred_non_headers.len(),
        multi_pred_non_header_insns,
        paths_hdr_max,
        paths_hdr_sum,
        paths_both_max,
        paths_both_sum,
        regions_hdr,
        regions_both,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FpWidth {
    F16,
    F32,
    F64,
    Other,
}

fn fp_width_of(ftype: u32) -> FpWidth {
    match ftype {
        0 => FpWidth::F32,
        1 => FpWidth::F64,
        3 => FpWidth::F16,
        _ => FpWidth::Other,
    }
}

/// Match AArch64 `FCMP`/`FCMPE` (`0x1e20_2000`, mask `0xff20_3c00`) and return FP width.
fn decode_fcmp_width(w: u32) -> Option<FpWidth> {
    if (w & 0xff20_3c00) == 0x1e20_2000 {
        Some(fp_width_of((w >> 22) & 3))
    } else {
        None
    }
}

/// Match AArch64 `FCCMP`/`FCCMPE` (`0x1e20_0400`, mask `0xff20_0c00`) and return FP width.
fn decode_fccmp_width(w: u32) -> Option<FpWidth> {
    if (w & 0xff20_0c00) == 0x1e20_0400 {
        Some(fp_width_of((w >> 22) & 3))
    } else {
        None
    }
}

fn is_bcond_word(w: u32) -> bool {
    (w & 0xff00_0010) == 0x5400_0000
}

fn is_fcsel_word(w: u32) -> bool {
    (w & 0xff20_0c00) == 0x1e20_0c00
}

fn is_int_csel_word(w: u32) -> bool {
    (w & 0x1fe0_0000) == 0x1a80_0000
}

/// True if `w` is a non-FP AArch64 instruction that writes or clobbers PSTATE.NZCV.
fn writes_non_fp_nzcv(w: u32) -> bool {
    // BL / BLR clobber NZCV.
    if (w & 0xfc00_0000) == 0x9400_0000 || (w & 0xffff_fc1f) == 0xd63f_0000 {
        return true;
    }
    // ADDS / SUBS (immediate): bits 29..23 = 1_100010
    if (w & 0x3f80_0000) == 0x3100_0000 {
        return true;
    }
    // ADDS / SUBS (shifted / extended register): bits 29..24 = 1_01011
    if (w & 0x3f00_0000) == 0x2b00_0000 {
        return true;
    }
    // ADCS / SBCS: bits 29..21 = 1_11010000, bits 15..10 = 000000
    if (w & 0x3fe0_fc00) == 0x3a00_0000 {
        return true;
    }
    // CCMN / CCMP (reg or imm): bits 29..21 = 1_11010010, bit 10 = 0
    if (w & 0x3fe0_0400) == 0x3a40_0000 {
        return true;
    }
    // ANDS / BICS (shifted reg): bits 30..24 = 11_01010
    if (w & 0x7f00_0000) == 0x6a00_0000 {
        return true;
    }
    // ANDS (immediate): bits 30..23 = 11_100100
    if (w & 0x7f80_0000) == 0x7200_0000 {
        return true;
    }
    // RMIF / SETF8 / SETF16 / MSR NZCV
    if (w & 0xfffe_0000) == 0xba00_0000
        || (w & 0xffff_fc00) == 0x3a00_0800
        || (w & 0xffff_ffe0) == 0xd51b_4200
    {
        return true;
    }
    false
}

/// Analyze floating-point comparison and float-fed branch prevalence across `raw` + `bytes`,
/// propagating `NZCV = FP` across block boundaries (catching 3-way `fcmp; b.eq; b.gt` patterns).
pub fn analyze_float_branches(raw: &RawMachCfg, bytes: &[u8]) -> FloatBranchStats {
    let n = raw.blocks.len();
    if n == 0 {
        return FloatBranchStats::default();
    }
    let word_at = |o: usize| u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]);

    // Pass 1: per-block gen/kill for `exit_nzcv_fp` (whether NZCV on block exit may come from FP).
    // `gen[b]`: FP width if block writes FP NZCV without later overwriting with int NZCV.
    // `kills[b]`: true if block overwrites NZCV (int or FP) before exit.
    let mut blk_gen: Vec<Option<FpWidth>> = vec![None; n];
    let mut blk_kills: Vec<bool> = vec![false; n];
    for (bi, b) in raw.blocks.iter().enumerate() {
        if bi != raw.entry && b.is_cold {
            continue;
        }
        let mut cur: Option<FpWidth> = None;
        let mut killed = false;
        let mut off = b.start_off;
        while off + 4 <= b.end_off && off + 4 <= bytes.len() {
            let w = word_at(off);
            if let Some(fw) = decode_fcmp_width(w).or_else(|| decode_fccmp_width(w)) {
                cur = Some(fw);
                killed = true;
            } else if writes_non_fp_nzcv(w) {
                cur = None;
                killed = true;
            }
            off += 4;
        }
        blk_gen[bi] = cur;
        blk_kills[bi] = killed;
    }

    // Fixed-point forward dataflow for `in_fp[b]` / `out_fp[b]`.
    let mut in_fp: Vec<Option<FpWidth>> = vec![None; n];
    let mut out_fp: Vec<Option<FpWidth>> = blk_gen.clone();
    let mut changed = true;
    while changed {
        changed = false;
        for bi in 0..n {
            if bi != raw.entry && raw.blocks[bi].is_cold {
                continue;
            }
            let cur_out = if blk_kills[bi] { blk_gen[bi] } else { in_fp[bi] };
            if cur_out != out_fp[bi] {
                out_fp[bi] = cur_out;
                changed = true;
            }
            if let Some(fw) = out_fp[bi] {
                for &s in &raw.blocks[bi].succs {
                    if s < n && in_fp[s].is_none() {
                        in_fp[s] = Some(fw);
                        changed = true;
                    }
                }
            }
        }
    }

    // Pass 2: count exact instructions and float-fed branches/selects.
    let mut stats = FloatBranchStats::default();
    for (bi, b) in raw.blocks.iter().enumerate() {
        if bi != raw.entry && b.is_cold {
            continue;
        }
        let mut cur = in_fp[bi];
        let mut off = b.start_off;
        while off + 4 <= b.end_off && off + 4 <= bytes.len() {
            let w = word_at(off);
            if let Some(fw) = decode_fcmp_width(w) {
                stats.fcmp_insns += 1;
                match fw {
                    FpWidth::F32 => stats.fcmp_f32 += 1,
                    FpWidth::F64 => stats.fcmp_f64 += 1,
                    FpWidth::F16 => stats.fcmp_f16 += 1,
                    FpWidth::Other => {}
                }
                cur = Some(fw);
            } else if let Some(fw) = decode_fccmp_width(w) {
                stats.fccmp_insns += 1;
                match fw {
                    FpWidth::F32 => stats.fcmp_f32 += 1,
                    FpWidth::F64 => stats.fcmp_f64 += 1,
                    FpWidth::F16 => stats.fcmp_f16 += 1,
                    FpWidth::Other => {}
                }
                cur = Some(fw);
            } else if writes_non_fp_nzcv(w) {
                cur = None;
            } else if is_bcond_word(w) {
                stats.total_bcond += 1;
                if let Some(fw) = cur {
                    stats.float_bcond += 1;
                    match fw {
                        FpWidth::F32 => stats.float_bcond_f32 += 1,
                        FpWidth::F64 => stats.float_bcond_f64 += 1,
                        FpWidth::F16 => stats.float_bcond_f16 += 1,
                        FpWidth::Other => {}
                    }
                }
            } else if is_fcsel_word(w) || is_int_csel_word(w) {
                if cur.is_some() {
                    stats.float_csel += 1;
                }
            }
            off += 4;
        }
    }
    stats
}

/// Complete per-function record collected by `--cfg-census`.
#[derive(Debug, Clone, Serialize)]
pub struct FnCfgCensusRecord {
    pub cohort: String,
    pub suite: String,
    pub ident: String,
    pub debug_name: String,
    pub insns: usize,
    pub content_hash: u64,
    pub has_jump_table: bool,
    pub has_unresolved_br: bool,
    pub core: CfgMetricsCore,
    pub float_stats: FloatBranchStats,
}

fn hash_atom_content(bytes: &[u8], atom: &ParsedCodeAtom) -> u64 {
    let mut h = std::collections::hash_map::DefaultHasher::new();
    bytes.hash(&mut h);
    for r in &atom.relocs {
        r.offset.hash(&mut h);
        r.kind.hash(&mut h);
        r.addend.hash(&mut h);
    }
    h.finish()
}

/// Analyze a single `ParsedCodeAtom` for CFG metrics M1–M5 and float-branch prevalence.
pub fn analyze_atom_cfg(
    cohort: &str,
    suite: &str,
    atom: &ParsedCodeAtom,
    bytes: &[u8],
    rodata: &RodataStore,
) -> Option<FnCfgCensusRecord> {
    if bytes.len() < 4 || bytes.len() % 4 != 0 {
        return None;
    }
    let raw = extract_raw_cfg(bytes, &atom.relocs, rodata, 0);
    if raw.blocks.is_empty() {
        return None;
    }
    let has_jump_table = raw.blocks.iter().any(|b| b.is_jump_table);
    let has_unresolved_br = raw.blocks.iter().any(|b| b.is_unresolved_br);
    let graph = cfg_graph_from_raw_mach_cfg(&raw);
    let core = analyze_cfg_graph(&graph);
    let float_stats = analyze_float_branches(&raw, bytes);
    Some(FnCfgCensusRecord {
        cohort: cohort.to_string(),
        suite: suite.to_string(),
        ident: atom.ident.clone(),
        debug_name: atom.debug_name.clone(),
        insns: bytes.len() / 4,
        content_hash: hash_atom_content(bytes, atom),
        has_jump_table,
        has_unresolved_br,
        core,
        float_stats,
    })
}

/// Analyze all atoms in a single `*Atoms.lean` suite string.
pub fn analyze_suite_cfg_str(
    cohort: &str,
    suite: &str,
    src: &str,
    lean_dir: &Path,
) -> Result<Vec<FnCfgCensusRecord>> {
    let parsed = parse_atoms_str(src)?;
    let data_atoms = parse_data_atoms_str(src)?;
    let export_offsets = parse_export_offsets(src);
    let rodata = RodataStore::from_parsed(&data_atoms, &export_offsets, lean_dir);
    let mut records = Vec::with_capacity(parsed.len());
    for atom in &parsed {
        let bytes = atom
            .load_bytes(lean_dir)
            .with_context(|| format!("loading bytes for {}::{}", suite, atom.ident))?;
        if let Some(rec) = analyze_atom_cfg(cohort, suite, atom, &bytes, &rodata) {
            records.push(rec);
        }
    }
    Ok(records)
}

/// Classification of a manual proof cutpoint / join hint target block.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum JoinHintTargetClass {
    /// Target block is a natural loop header (covered by automatic loop cutpoints).
    LoopHeader,
    /// Target block is a non-header block with >=2 live predecessors (covered by automatic
    /// flat-CFG multi-predecessor cutpoints).
    MultiPredNonHeader,
    /// Target block is a non-header block with <=1 live predecessor (NOT covered by automatic
    /// flat-CFG cutpoints — contributes to the M4 join-hint gap).
    SinglePredNonHeader,
    /// Target block is the function entry block (`0`).
    EntryBlock,
    /// Could not locate the decompiled IR CFG for the referenced `*IR` definition.
    Unresolved,
}

/// Kind of manual join/cutpoint hint found in Lean proofs or decompiler configs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum JoinHintKind {
    /// Factored `wpBlock ... <fnIR> ... <bid>` continuation helper.
    WpBlockHelper,
    /// Explicit `vdec_vc`/`dag_vc`/`flat_vc` `(stopAt := [...])` directive.
    V3StopAt,
    /// Explicit `vdec_vc`/`dag_vc`/`flat_vc` `(joins := [...])` directive.
    V3Joins,
}

#[derive(Debug, Clone, Serialize)]
pub struct ManualJoinHintRecord {
    pub repo_label: String,
    pub file: String,
    pub kind: JoinHintKind,
    pub ir_name: String,
    pub block_id: usize,
    pub class: JoinHintTargetClass,
    pub live_in_deg: Option<usize>,
    pub is_single_pred_fallthrough: bool,
    pub resolved_via_decomp_file: bool,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct ManualJoinHintSummary {
    /// Total deduplicated `(ir_name, block_id)` manual hints found (excluding entry block `0`).
    pub total_non_entry_hints: usize,
    pub resolved_non_entry_hints: usize,
    pub resolved_via_decomp_file: usize,
    pub resolved_via_toml_fallback: usize,
    pub unresolved_hints: usize,
    pub on_loop_header: usize,
    pub on_multi_pred_non_header: usize,
    pub on_single_pred_non_header: usize,
    /// Subset of `on_single_pred_non_header` whose single predecessor has 1 successor (straight-line
    /// synthetic split or mid-sequence staging) vs a branch arm (`pred` has >=2 successors).
    pub single_pred_from_linear_pred: usize,
    pub single_pred_from_branch_arm: usize,
    pub v3_stop_at_count: usize,
    pub v3_joins_count: usize,
    pub wp_block_hint_count: usize,
    pub decomp_irs_indexed: usize,
    pub records: Vec<ManualJoinHintRecord>,
}

impl ManualJoinHintSummary {
    /// Non-header resolved hints (`on_multi_pred_non_header + on_single_pred_non_header`).
    pub fn resolved_non_header_hints(&self) -> usize {
        self.on_multi_pred_non_header + self.on_single_pred_non_header
    }

    /// Fraction (%) of resolved non-header manual hints that remain uncovered after automatic
    /// multi-predecessor cutpoints (`SinglePredNonHeader / (MultiPredNonHeader + SinglePredNonHeader)`).
    pub fn non_header_gap_pct(&self) -> f64 {
        let denom = self.resolved_non_header_hints();
        if denom == 0 {
            0.0
        } else {
            (self.on_single_pred_non_header as f64) * 100.0 / (denom as f64)
        }
    }

    /// Fraction (%) of ALL resolved non-entry manual hints (headers + non-headers) that remain
    /// uncovered after automatic `loop_header ∪ multi_pred` cutpoints.
    pub fn all_cutpoint_gap_pct(&self) -> f64 {
        if self.resolved_non_entry_hints == 0 {
            0.0
        } else {
            (self.on_single_pred_non_header as f64) * 100.0
                / (self.resolved_non_entry_hints as f64)
        }
    }
}

static DECOMP_IR_BLK_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^\s*(?:@\[expose\]\s+)?(?:private\s+)?def\s+([A-Za-z0-9_]+)_ir_(\d+)\s*:\s*BasicBlock\s*:=")
        .unwrap()
});
static TERM_JUMP_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"term\s*:=\s*\.jump\s+(\d+)\b").unwrap());
static TERM_CONDBR_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"term\s*:=\s*\.condBr\s+(?:\([^)]*\)|\.[A-Za-z0-9_]+)\s+(\d+)\s+\[[^\]]*\]\s+(\d+)\b")
        .unwrap()
});
static TERM_SWITCH_LINE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"term\s*:=\s*\.switch\b(.*)$").unwrap());
static TERM_SWITCH_CASE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\(\s*(?:0x[0-9a-fA-F]+|\d+)\s*,\s*(\d+)\s*,\s*\[").unwrap());
static TERM_UNREACHABLE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"term\s*:=\s*\.unreachable\b").unwrap());
static TERM_EXIT_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"term\s*:=\s*\.(?:ret|tailCall|tailCallIndirect|callNoRet)\b").unwrap()
});

/// Parse `BasicBlock` terminators from a `*Decomp.lean` or `*Decomp/Shard*.lean` file into
/// `fn_prefix -> (bid -> (succs, is_exit, is_cold))`.
fn parse_decomp_ir_blocks_into(
    src: &str,
    out: &mut BTreeMap<String, BTreeMap<usize, (Vec<usize>, bool, bool)>>,
) {
    let matches: Vec<(usize, String, usize)> = DECOMP_IR_BLK_RE
        .captures_iter(src)
        .filter_map(|cap| {
            let m = cap.get(0)?;
            let prefix = cap.get(1)?.as_str().to_string();
            let bid = cap.get(2)?.as_str().parse::<usize>().ok()?;
            Some((m.start(), prefix, bid))
        })
        .collect();

    for idx in 0..matches.len() {
        let (start, ref prefix, bid) = matches[idx];
        let end = if idx + 1 < matches.len() {
            matches[idx + 1].0
        } else {
            src.len()
        };
        let slice = &src[start..end];
        let mut succs = Vec::new();
        let mut is_exit = false;
        let mut is_cold = false;
        if let Some(cap) = TERM_JUMP_RE.captures(slice) {
            if let Ok(t) = cap[1].parse::<usize>() {
                succs.push(t);
            }
        } else if let Some(cap) = TERM_CONDBR_RE.captures(slice) {
            if let Ok(t) = cap[1].parse::<usize>() {
                succs.push(t);
            }
            if let Ok(f) = cap[2].parse::<usize>() {
                if !succs.contains(&f) {
                    succs.push(f);
                }
            }
        } else if let Some(cap) = TERM_SWITCH_LINE_RE.captures(slice) {
            for c in TERM_SWITCH_CASE_RE.captures_iter(&cap[1]) {
                if let Ok(t) = c[1].parse::<usize>() {
                    if !succs.contains(&t) {
                        succs.push(t);
                    }
                }
            }
        } else if TERM_UNREACHABLE_RE.is_match(slice) {
            is_cold = true;
        } else if TERM_EXIT_RE.is_match(slice) {
            is_exit = true;
        }
        out.entry(format!("{}IR", prefix))
            .or_default()
            .insert(bid, (succs, is_exit, is_cold));
    }
}

fn build_cfg_from_decomp_blocks(
    blocks: &BTreeMap<usize, (Vec<usize>, bool, bool)>,
) -> Option<CfgGraph> {
    let max_bid = *blocks.keys().max()?;
    let n = max_bid + 1;
    let mut succs = vec![Vec::new(); n];
    let mut is_exit = vec![false; n];
    let mut is_cold = vec![false; n];
    for (&bid, (s, ex, co)) in blocks {
        succs[bid] = s.clone();
        is_exit[bid] = *ex;
        is_cold[bid] = *co;
    }
    Some(CfgGraph {
        entry: 0,
        block_insns: vec![1; n],
        succs,
        is_exit,
        is_cold,
    })
}

static WP_BLOCK_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"\bwpBlock\s+\S+\s+(?:\([^)]*\)|\S+)\s+(?:[A-Za-z0-9_]+\.)*([A-Za-z0-9_]+IR)\s+\S+\s+(?:\([^)]*\)|\S+)\s+(\d+)\b",
    )
    .unwrap()
});
static V3_STOPAT_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\(\s*stopAt\s*:=\s*\[([^\]]*)\]\s*\)").unwrap());
static V3_JOINS_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\(\s*joins\s*:=\s*\[([^\]]*)\]\s*\)").unwrap());
static FN_IR_MENTION_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\b([A-Za-z0-9_]+IR)\b").unwrap());

fn walk_lean_files(root: &Path, skip_generated: bool, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(root) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    paths.sort();
    for p in paths {
        let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if p.is_dir() {
            if matches!(
                name,
                ".git" | ".lake" | ".upstream" | "target" | "arm64-semantics" | "Unproven" | "Testing"
            ) {
                continue;
            }
            if skip_generated && name == "Generated" {
                continue;
            }
            walk_lean_files(&p, skip_generated, out);
        } else if name.ends_with(".lean") {
            out.push(p);
        }
    }
}

/// Scan Lean proof files and decompiled `*Decomp*.lean` IR files to audit M4 manual join hints.
pub fn scan_manual_join_hints(
    proof_roots: &[(String, PathBuf)],
    decomp_roots: &[PathBuf],
) -> ManualJoinHintSummary {
    // Step 1: index all `*Decomp*.lean` / `Shard*.lean` files under both proof_roots and decomp_roots.
    let mut decomp_files = Vec::new();
    for (_, root) in proof_roots {
        walk_lean_files(root, false, &mut decomp_files);
    }
    for root in decomp_roots {
        walk_lean_files(root, false, &mut decomp_files);
    }
    decomp_files.sort();
    decomp_files.dedup();

    let mut ir_blocks_by_name: BTreeMap<String, BTreeMap<usize, (Vec<usize>, bool, bool)>> =
        BTreeMap::new();
    for path in &decomp_files {
        let path_s = path.to_string_lossy();
        let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if !(fname.ends_with("Decomp.lean")
            || fname.starts_with("Shard")
            || path_s.contains("Decomp/"))
        {
            continue;
        }
        // Skip x86-only decompilations if any exist in caches.
        if fname.contains("X86Decomp") {
            continue;
        }
        if let Ok(src) = fs::read_to_string(path) {
            if src.contains("_ir_") && src.contains(": BasicBlock") {
                parse_decomp_ir_blocks_into(&src, &mut ir_blocks_by_name);
            }
        }
    }

    // Build analyzed CFG metadata (`headers`, `live_preds`, `live_succs`) per `<fn>IR`.
    struct IndexedIrCfg {
        dom: CfgDomInfo,
        headers: BTreeSet<usize>,
        from_decomp_file: bool,
    }
    let mut indexed_irs: BTreeMap<String, IndexedIrCfg> = BTreeMap::new();
    for (ir_name, blocks) in &ir_blocks_by_name {
        if let Some(cfg) = build_cfg_from_decomp_blocks(blocks) {
            let dom = compute_cfg_dom(&cfg);
            let loops = detect_natural_loops(&cfg, &dom);
            let headers = loops.into_iter().map(|l| l.header).collect();
            indexed_irs.insert(
                ir_name.clone(),
                IndexedIrCfg {
                    dom,
                    headers,
                    from_decomp_file: true,
                },
            );
        }
    }

    // Step 1b: fallback via `decompile.toml` manifests for functions whose `*Decomp.lean` has not
    // yet been materialized on disk (rebuilds the exact raw CFG from the referenced `*Atoms.lean`).
    let mut toml_files = Vec::new();
    fn walk_toml_files(root: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(root) else {
            return;
        };
        let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
        paths.sort();
        for p in paths {
            let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if p.is_dir() {
                if matches!(
                    name,
                    ".git" | ".lake" | ".upstream" | "target" | "arm64-semantics" | "Unproven"
                ) {
                    continue;
                }
                walk_toml_files(&p, out);
            } else if name == "decompile.toml" {
                out.push(p);
            }
        }
    }
    for (_, root) in proof_roots {
        walk_toml_files(root, &mut toml_files);
    }
    let mut atoms_cache: BTreeMap<PathBuf, (Vec<ParsedCodeAtom>, RodataStore)> = BTreeMap::new();
    for toml_path in &toml_files {
        let Ok(batch) = config::load_config(toml_path, None) else {
            continue;
        };
        for tgt in &batch.targets {
            let stem = tgt
                .fn_name
                .as_deref()
                .unwrap_or_else(|| tgt.atom.strip_suffix("Atom").unwrap_or(&tgt.atom));
            let ir_name = format!("{}IR", stem);
            if indexed_irs.contains_key(&ir_name) {
                continue;
            }
            if !tgt.atoms.exists() {
                continue;
            }
            if !atoms_cache.contains_key(&tgt.atoms) {
                let Ok(src) = fs::read_to_string(&tgt.atoms) else {
                    continue;
                };
                let Ok(parsed) = parse_atoms_str(&src) else {
                    continue;
                };
                let data_atoms = parse_data_atoms_str(&src).unwrap_or_default();
                let export_offsets = parse_export_offsets(&src);
                let lean_dir = tgt.atoms.parent().unwrap_or_else(|| Path::new("."));
                let rodata = RodataStore::from_parsed(&data_atoms, &export_offsets, lean_dir);
                atoms_cache.insert(tgt.atoms.clone(), (parsed, rodata));
            }
            let Some((parsed, rodata)) = atoms_cache.get(&tgt.atoms) else {
                continue;
            };
            let query_base = tgt.atom.strip_suffix("Atom").unwrap_or(&tgt.atom);
            let Some(atom) = parsed.iter().find(|a| {
                a.ident == query_base || a.ident == tgt.atom || a.debug_name == tgt.atom
            }) else {
                continue;
            };
            let lean_dir = tgt.atoms.parent().unwrap_or_else(|| Path::new("."));
            let Ok(bytes) = atom.load_bytes(lean_dir) else {
                continue;
            };
            let raw = extract_raw_cfg(&bytes, &atom.relocs, rodata, tgt.entry_offset);
            if !raw.blocks.is_empty() {
                let mut cfg = cfg_graph_from_raw_mach_cfg(&raw);
                for &ub in &tgt.unreachable_blocks {
                    if ub < cfg.is_cold.len() {
                        cfg.is_cold[ub] = true;
                    }
                }
                let dom = compute_cfg_dom(&cfg);
                let loops = detect_natural_loops(&cfg, &dom);
                let headers = loops.into_iter().map(|l| l.header).collect();
                indexed_irs.insert(
                    ir_name,
                    IndexedIrCfg {
                        dom,
                        headers,
                        from_decomp_file: false,
                    },
                );
            }
        }
    }

    let mut summary = ManualJoinHintSummary {
        decomp_irs_indexed: indexed_irs.len(),
        ..ManualJoinHintSummary::default()
    };

    // Deduplicate manual cutpoint hints per `(repo_label, ir_name, block_id, kind)` so referencing
    // the same factored block helper multiple times inside a proof counts as one manual hint.
    let mut seen_hints: BTreeSet<(String, String, usize, JoinHintKind)> = BTreeSet::new();

    for (repo_label, root) in proof_roots {
        let mut proof_files = Vec::new();
        walk_lean_files(root, true, &mut proof_files);
        for path in proof_files {
            let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            let path_s = path.to_string_lossy();
            if fname.ends_with("Decomp.lean")
                || fname.ends_with("Atoms.lean")
                || fname.starts_with("Shard")
                || path_s.contains("Decomp/")
                || !path_s.contains("/Proofs/")
            {
                continue;
            }
            let Ok(src) = fs::read_to_string(&path) else {
                continue;
            };
            let rel_file = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .to_string();

            let mut classify_and_record =
                |ir_name: String, bid: usize, kind: JoinHintKind| {
                    if bid == 0 {
                        return;
                    }
                    if !seen_hints.insert((repo_label.clone(), ir_name.clone(), bid, kind)) {
                        return;
                    }
                    summary.total_non_entry_hints += 1;
                    match kind {
                        JoinHintKind::WpBlockHelper => summary.wp_block_hint_count += 1,
                        JoinHintKind::V3StopAt => summary.v3_stop_at_count += 1,
                        JoinHintKind::V3Joins => summary.v3_joins_count += 1,
                    }
                    let (class, live_in_deg, is_linear, via_decomp) =
                        if let Some(ir_cfg) = indexed_irs.get(&ir_name) {
                            if bid < ir_cfg.dom.num_blocks
                                && ir_cfg.dom.rpo_idx[bid].is_some()
                            {
                                summary.resolved_non_entry_hints += 1;
                                if ir_cfg.from_decomp_file {
                                    summary.resolved_via_decomp_file += 1;
                                } else {
                                    summary.resolved_via_toml_fallback += 1;
                                }
                                let indeg = ir_cfg.dom.live_preds[bid].len();
                                if ir_cfg.headers.contains(&bid) {
                                    summary.on_loop_header += 1;
                                    (
                                        JoinHintTargetClass::LoopHeader,
                                        Some(indeg),
                                        false,
                                        ir_cfg.from_decomp_file,
                                    )
                                } else if indeg >= 2 {
                                    summary.on_multi_pred_non_header += 1;
                                    (
                                        JoinHintTargetClass::MultiPredNonHeader,
                                        Some(indeg),
                                        false,
                                        ir_cfg.from_decomp_file,
                                    )
                                } else {
                                    summary.on_single_pred_non_header += 1;
                                    let lin = indeg == 1
                                        && ir_cfg.dom.live_succs[ir_cfg.dom.live_preds[bid][0]]
                                            .len()
                                            == 1;
                                    if lin {
                                        summary.single_pred_from_linear_pred += 1;
                                    } else {
                                        summary.single_pred_from_branch_arm += 1;
                                    }
                                    (
                                        JoinHintTargetClass::SinglePredNonHeader,
                                        Some(indeg),
                                        lin,
                                        ir_cfg.from_decomp_file,
                                    )
                                }
                            } else {
                                summary.unresolved_hints += 1;
                                (JoinHintTargetClass::Unresolved, None, false, false)
                            }
                        } else {
                            summary.unresolved_hints += 1;
                            (JoinHintTargetClass::Unresolved, None, false, false)
                        };
                    summary.records.push(ManualJoinHintRecord {
                        repo_label: repo_label.clone(),
                        file: rel_file.clone(),
                        kind,
                        ir_name,
                        block_id: bid,
                        class,
                        live_in_deg,
                        is_single_pred_fallthrough: is_linear,
                        resolved_via_decomp_file: via_decomp,
                    });
                };

            // 1. Factored `wpBlock ... <fnIR> ... <bid>` helpers.
            if src.contains("wpBlock") {
                for cap in WP_BLOCK_RE.captures_iter(&src) {
                    let ir_name = cap[1].to_string();
                    if let Ok(bid) = cap[2].parse::<usize>() {
                        classify_and_record(ir_name, bid, JoinHintKind::WpBlockHelper);
                    }
                }
            }

            // 2. Explicit V3 `(stopAt := [b1, b2])` / `(joins := [...])` directives.
            if src.contains("stopAt :=") {
                let fallback_ir = FN_IR_MENTION_RE
                    .captures(&src)
                    .map(|c| c[1].to_string())
                    .unwrap_or_else(|| "unknownIR".to_string());
                for cap in V3_STOPAT_RE.captures_iter(&src) {
                    for tok in cap[1].split(',') {
                        if let Ok(bid) = tok.trim().parse::<usize>() {
                            classify_and_record(fallback_ir.clone(), bid, JoinHintKind::V3StopAt);
                        }
                    }
                }
            }
            if src.contains("joins :=") {
                let fallback_ir = FN_IR_MENTION_RE
                    .captures(&src)
                    .map(|c| c[1].to_string())
                    .unwrap_or_else(|| "unknownIR".to_string());
                for cap in V3_JOINS_RE.captures_iter(&src) {
                    for (idx, tok) in cap[1].split(',').enumerate() {
                        let t = tok.trim();
                        if !t.is_empty() {
                            // Extract embedded block number if named `blkK_*` or record synthetic id.
                            let bid = t
                                .split(|c: char| !c.is_ascii_digit())
                                .find_map(|s| s.parse::<usize>().ok())
                                .unwrap_or(idx + 1);
                            classify_and_record(fallback_ir.clone(), bid, JoinHintKind::V3Joins);
                        }
                    }
                }
            }
        }
    }

    summary
}

/// Discover active `**/Generated/*Atoms.lean` files under a repository directory, skipping
/// perturbed test variants, submodules, caches, and stale directories absent from `lakefile.lean`.
pub fn discover_atoms_in_dir(root: &Path) -> Vec<(String, String, PathBuf)> {
    let lakefile_src = fs::read_to_string(root.join("lakefile.lean")).ok();
    let mut found = Vec::new();
    fn rec(dir: &Path, root: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
        paths.sort();
        for p in paths {
            let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if p.is_dir() {
                if matches!(
                    name,
                    ".git" | ".lake" | ".upstream" | "target" | "arm64-semantics" | "Unproven"
                ) {
                    continue;
                }
                rec(&p, root, out);
            } else if name.ends_with("Atoms.lean")
                && !name.contains("Perturbed")
                && p.parent()
                    .and_then(|d| d.file_name())
                    .and_then(|s| s.to_str())
                    .is_some_and(|d| d == "Generated" || d.ends_with("_Generated"))
            {
                out.push(p);
            }
        }
    }
    rec(root, root, &mut found);
    found.sort();

    let root_name = root
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("corpus");

    let mut results = Vec::new();
    for path in found {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        // Filter out stale directories when a top-level `lakefile.lean` lists active targets
        // (e.g., packages moved between top-level directories).
        if let Some(ref lf) = lakefile_src {
            let mod_name = rel.replace('/', ".").trim_end_matches(".lean").to_string();
            // Only apply lakefile filter if the lakefile actually lists `*Atoms` modules (monorepo).
            if lf.contains("Atoms") && !lf.contains(&mod_name) {
                let parent_dir = Path::new(&rel)
                    .parent()
                    .and_then(|d| d.parent())
                    .map(|d| d.to_string_lossy().replace('\\', "/"))
                    .unwrap_or_default();
                let parent_mod = parent_dir.replace('/', ".");
                if !parent_mod.is_empty() && !lf.contains(&parent_mod) {
                    continue;
                }
            }
        }
        let cohort = if rel.starts_with("VerifiedLibraries/") {
            format!("{}:VerifiedLibraries", root_name)
        } else if rel.starts_with("CaseStudies/") {
            format!("{}:CaseStudies", root_name)
        } else {
            root_name.to_string()
        };
        let suite = rel
            .trim_end_matches("Atoms.lean")
            .replace("/Generated/", "/");
        results.push((cohort, suite, path));
    }
    results
}

/// Aggregated statistics for a slice of [`FnCfgCensusRecord`]s (either a cohort, raw total,
/// or content-deduplicated corpus total).
#[derive(Debug, Clone, Default, Serialize)]
pub struct CohortCfgSummary {
    pub label: String,
    pub suites: usize,
    pub functions: usize,
    pub total_insns: usize,
    pub live_insns: usize,
    pub live_blocks: usize,
    pub cold_blocks: usize,
    pub fns_with_loops: usize,
    pub fns_with_loops_insns: usize,
    pub fns_with_jump_tables: usize,
    pub fns_with_unresolved_br: usize,

    // M1: Multi-exit loops
    pub total_loops: usize,
    pub total_loop_insns: usize,
    pub multi_exit_loops: usize,
    pub multi_exit_loop_insns: usize,
    pub exclusive_total_loop_insns: usize,
    pub exclusive_multi_exit_loop_insns: usize,
    pub multi_exit_loops_incl_cold: usize,
    pub multi_exit_loop_insns_incl_cold: usize,
    pub max_loop_exits: usize,
    /// Exit-count buckets: `0`, `1`, `2`, `3`, `4`, `5+` -> `(loop_count, insn_weight)`.
    pub exit_hist_count: [usize; 6],
    pub exit_hist_insns: [usize; 6],

    // M2: Naturally structured share
    pub structured_fns: usize,
    pub structured_insns: usize,
    pub structured_dup_ret_fns: usize,
    pub structured_dup_ret_insns: usize,
    pub unstruct_irred_fns: usize,
    pub unstruct_irred_insns: usize,
    pub unstruct_multi_exit_fns: usize,
    pub unstruct_multi_exit_insns: usize,
    pub unstruct_jump_thread_fns: usize,
    pub unstruct_jump_thread_insns: usize,

    // M3: Irreducible CFG fraction
    pub irreducible_fns: usize,
    pub irreducible_insns: usize,
    pub irreducible_sccs: usize,

    // M4: Multi-predecessor non-header blocks
    pub total_loop_headers: usize,
    pub total_multi_pred_non_headers: usize,
    pub total_multi_pred_non_header_insns: usize,
    pub fns_with_multi_pred_non_header: usize,
    pub fns_with_multi_pred_non_header_insns: usize,

    // M5: Acyclic path counts between cutpoints
    pub paths_hdr_max_overall: u128,
    pub paths_both_max_overall: u128,
    pub paths_hdr_p50_insn: u128,
    pub paths_hdr_p90_insn: u128,
    pub paths_hdr_p99_insn: u128,
    pub paths_both_p50_insn: u128,
    pub paths_both_p90_insn: u128,
    pub paths_both_p99_insn: u128,
    /// Buckets for per-function max acyclic path count:
    /// `[1, 2..=4, 5..=16, 17..=64, 65..=1024, 1025..=1_000_000, >1_000_000]`.
    pub paths_hdr_buckets_fns: [usize; 7],
    pub paths_hdr_buckets_insns: [usize; 7],
    pub paths_both_buckets_fns: [usize; 7],
    pub paths_both_buckets_insns: [usize; 7],

    // Float branches
    pub fns_with_fcmp: usize,
    pub fns_with_fcmp_insns: usize,
    pub fns_with_float_bcond: usize,
    pub fns_with_float_bcond_insns: usize,
    pub float_stats: FloatBranchStats,
}

fn path_bucket(p: u128) -> usize {
    match p {
        0..=1 => 0,
        2..=4 => 1,
        5..=16 => 2,
        17..=64 => 3,
        65..=1024 => 4,
        1025..=1_000_000 => 5,
        _ => 6,
    }
}

fn weighted_percentile(pairs: &[(u128, usize)], q: f64) -> u128 {
    let total_w: usize = pairs.iter().map(|&(_, w)| w).sum();
    if total_w == 0 {
        return 0;
    }
    let mut sorted = pairs.to_vec();
    sorted.sort_by_key(|&(v, _)| v);
    let target = ((total_w as f64) * q).ceil() as usize;
    let mut acc = 0usize;
    for (v, w) in sorted {
        acc += w;
        if acc >= target.max(1) {
            return v;
        }
    }
    0
}

pub fn summarize_cohort(label: &str, recs: &[&FnCfgCensusRecord]) -> CohortCfgSummary {
    let mut s = CohortCfgSummary {
        label: label.to_string(),
        ..CohortCfgSummary::default()
    };
    let mut suite_set = BTreeSet::new();
    let mut hdr_dist: Vec<(u128, usize)> = Vec::with_capacity(recs.len());
    let mut both_dist: Vec<(u128, usize)> = Vec::with_capacity(recs.len());

    for r in recs {
        suite_set.insert(r.suite.as_str());
        s.functions += 1;
        s.total_insns += r.insns;
        s.live_insns += r.core.live_insns;
        s.live_blocks += r.core.live_blocks;
        s.cold_blocks += r.core.cold_blocks;
        if !r.core.loops.is_empty() {
            s.fns_with_loops += 1;
            s.fns_with_loops_insns += r.insns;
        }
        if r.has_jump_table {
            s.fns_with_jump_tables += 1;
        }
        if r.has_unresolved_br {
            s.fns_with_unresolved_br += 1;
        }

        // M1
        s.exclusive_total_loop_insns += r.core.exclusive_total_loop_insns;
        s.exclusive_multi_exit_loop_insns += r.core.exclusive_multi_exit_loop_insns;
        for l in &r.core.loops {
            s.total_loops += 1;
            s.total_loop_insns += l.body_insns;
            if l.exit_count > 1 {
                s.multi_exit_loops += 1;
                s.multi_exit_loop_insns += l.body_insns;
            }
            if l.exit_count_incl_cold > 1 {
                s.multi_exit_loops_incl_cold += 1;
                s.multi_exit_loop_insns_incl_cold += l.body_insns;
            }
            if l.exit_count > s.max_loop_exits {
                s.max_loop_exits = l.exit_count;
            }
            let b = l.exit_count.min(5);
            s.exit_hist_count[b] += 1;
            s.exit_hist_insns[b] += l.body_insns;
        }

        // M2
        match r.core.structure {
            StructureVerdict::Structured => {
                s.structured_fns += 1;
                s.structured_insns += r.insns;
            }
            StructureVerdict::Unstructured(UnstructuredReason::Irreducible) => {
                s.unstruct_irred_fns += 1;
                s.unstruct_irred_insns += r.insns;
            }
            StructureVerdict::Unstructured(UnstructuredReason::MultiExitLoop) => {
                s.unstruct_multi_exit_fns += 1;
                s.unstruct_multi_exit_insns += r.insns;
            }
            StructureVerdict::Unstructured(UnstructuredReason::JumpThreadedBranch) => {
                s.unstruct_jump_thread_fns += 1;
                s.unstruct_jump_thread_insns += r.insns;
            }
        }
        if r.core.structure_dup_ret_epilogue {
            s.structured_dup_ret_fns += 1;
            s.structured_dup_ret_insns += r.insns;
        }

        // M3
        if r.core.is_irreducible {
            s.irreducible_fns += 1;
            s.irreducible_insns += r.insns;
            s.irreducible_sccs += r.core.irreducible_scc_count;
        }

        // M4
        s.total_loop_headers += r.core.loop_header_count;
        s.total_multi_pred_non_headers += r.core.multi_pred_non_header_count;
        s.total_multi_pred_non_header_insns += r.core.multi_pred_non_header_insns;
        if r.core.multi_pred_non_header_count > 0 {
            s.fns_with_multi_pred_non_header += 1;
            s.fns_with_multi_pred_non_header_insns += r.insns;
        }

        // M5
        if r.core.paths_hdr_max > s.paths_hdr_max_overall {
            s.paths_hdr_max_overall = r.core.paths_hdr_max;
        }
        if r.core.paths_both_max > s.paths_both_max_overall {
            s.paths_both_max_overall = r.core.paths_both_max;
        }
        let bh = path_bucket(r.core.paths_hdr_max);
        s.paths_hdr_buckets_fns[bh] += 1;
        s.paths_hdr_buckets_insns[bh] += r.insns;
        let bb = path_bucket(r.core.paths_both_max);
        s.paths_both_buckets_fns[bb] += 1;
        s.paths_both_buckets_insns[bb] += r.insns;
        hdr_dist.push((r.core.paths_hdr_max, r.insns));
        both_dist.push((r.core.paths_both_max, r.insns));

        // Float
        s.float_stats.add_assign(&r.float_stats);
        if r.float_stats.has_fcmp() {
            s.fns_with_fcmp += 1;
            s.fns_with_fcmp_insns += r.insns;
        }
        if r.float_stats.has_float_branch() {
            s.fns_with_float_bcond += 1;
            s.fns_with_float_bcond_insns += r.insns;
        }
    }

    s.suites = suite_set.len();
    s.paths_hdr_p50_insn = weighted_percentile(&hdr_dist, 0.50);
    s.paths_hdr_p90_insn = weighted_percentile(&hdr_dist, 0.90);
    s.paths_hdr_p99_insn = weighted_percentile(&hdr_dist, 0.99);
    s.paths_both_p50_insn = weighted_percentile(&both_dist, 0.50);
    s.paths_both_p90_insn = weighted_percentile(&both_dist, 0.90);
    s.paths_both_p99_insn = weighted_percentile(&both_dist, 0.99);
    s
}

/// Top-level serializable report emitted by `--cfg-census`.
#[derive(Debug, Clone, Serialize)]
pub struct CfgCensusReport {
    pub cohorts: Vec<CohortCfgSummary>,
    pub combined_raw: CohortCfgSummary,
    pub combined_dedup: CohortCfgSummary,
    pub join_hints: Option<ManualJoinHintSummary>,
    pub top_irreducible: Vec<(String, String, usize, usize)>,
    pub top_path_explosion: Vec<(String, String, usize, u128, u128)>,
    pub top_float_branch_fns: Vec<(String, String, usize, usize, usize)>,
}

fn pct(part: usize, total: usize) -> f64 {
    if total == 0 {
        0.0
    } else {
        (part as f64) * 100.0 / (total as f64)
    }
}

fn fmt_u128_compact(v: u128) -> String {
    if v >= 1_000_000_000_000 {
        format!("{:.2e}", v as f64)
    } else {
        v.to_string()
    }
}

/// Run the 5-metric CFG corpus census across explicit `(cohort, suite, atoms_path)` entries
/// plus optional proof/decomp directories for M4 manual join-hint auditing.
pub fn run_cfg_census(
    atom_entries: &[(String, String, PathBuf)],
    proof_roots: &[(String, PathBuf)],
    decomp_roots: &[PathBuf],
) -> Result<(String, CfgCensusReport)> {
    let mut all_records: Vec<FnCfgCensusRecord> = Vec::new();
    for (cohort, suite, path) in atom_entries {
        let src = fs::read_to_string(path)
            .with_context(|| format!("failed to read `{}`", path.display()))?;
        let lean_dir = path.parent().unwrap_or_else(|| Path::new("."));
        let recs = analyze_suite_cfg_str(cohort, suite, &src, lean_dir)?;
        all_records.extend(recs);
    }

    // Group by cohort (preserving deterministic sorted cohort order).
    let mut by_cohort: BTreeMap<String, Vec<&FnCfgCensusRecord>> = BTreeMap::new();
    for r in &all_records {
        by_cohort.entry(r.cohort.clone()).or_default().push(r);
    }
    let cohorts: Vec<CohortCfgSummary> = by_cohort
        .iter()
        .map(|(label, rs)| summarize_cohort(label, rs))
        .collect();

    let all_refs: Vec<&FnCfgCensusRecord> = all_records.iter().collect();
    let combined_raw = summarize_cohort("Combined (raw)", &all_refs);

    // Content-deduplicated corpus (dedup identical compiled function bytes + reloc shape across
    // suites so shared library helpers compiled into multiple binaries are not over-counted).
    let mut seen_hashes: BTreeSet<u64> = BTreeSet::new();
    let mut dedup_refs: Vec<&FnCfgCensusRecord> = Vec::new();
    for r in &all_records {
        if seen_hashes.insert(r.content_hash) {
            dedup_refs.push(r);
        }
    }
    let combined_dedup = summarize_cohort("Combined (deduplicated)", &dedup_refs);

    let join_hints = if proof_roots.is_empty() {
        None
    } else {
        Some(scan_manual_join_hints(proof_roots, decomp_roots))
    };

    // Collect top outliers from deduplicated set.
    let mut irred_list: Vec<(String, String, usize, usize)> = dedup_refs
        .iter()
        .filter(|r| r.core.is_irreducible)
        .map(|r| (r.suite.clone(), r.ident.clone(), r.insns, r.core.irreducible_scc_count))
        .collect();
    irred_list.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
    irred_list.truncate(15);

    let mut explosion_list: Vec<(String, String, usize, u128, u128)> = dedup_refs
        .iter()
        .filter(|r| r.core.paths_hdr_max > 64)
        .map(|r| {
            (
                r.suite.clone(),
                r.ident.clone(),
                r.insns,
                r.core.paths_hdr_max,
                r.core.paths_both_max,
            )
        })
        .collect();
    explosion_list.sort_by(|a, b| b.3.cmp(&a.3).then_with(|| b.2.cmp(&a.2)));
    explosion_list.truncate(15);

    let mut float_list: Vec<(String, String, usize, usize, usize)> = dedup_refs
        .iter()
        .filter(|r| r.float_stats.has_float_branch() || r.float_stats.has_fcmp())
        .map(|r| {
            (
                r.suite.clone(),
                r.ident.clone(),
                r.insns,
                r.float_stats.fcmp_insns + r.float_stats.fccmp_insns,
                r.float_stats.float_bcond,
            )
        })
        .collect();
    float_list.sort_by(|a, b| b.4.cmp(&a.4).then_with(|| b.3.cmp(&a.3)).then_with(|| b.2.cmp(&a.2)));
    float_list.truncate(20);

    let report = CfgCensusReport {
        cohorts,
        combined_raw,
        combined_dedup,
        join_hints,
        top_irreducible: irred_list,
        top_path_explosion: explosion_list,
        top_float_branch_fns: float_list,
    };
    let md = format_cfg_census_markdown(&report);
    Ok((md, report))
}

/// Format a [`CfgCensusReport`] as deterministic Markdown.
pub fn format_cfg_census_markdown(report: &CfgCensusReport) -> String {
    let mut out = String::new();
    let d = &report.combined_dedup;
    let r = &report.combined_raw;

    writeln!(
        out,
        "# CFG Corpus Census (M1–M5 & Float-Branch Prevalence)\n"
    )
    .unwrap();
    writeln!(
        out,
        "Measured across **{} suites** (**{} unique functions / {} instructions** after content-hash deduplication; **{} functions / {} instructions** raw across all suites).\n",
        d.suites, d.functions, d.total_insns, r.functions, r.total_insns
    )
    .unwrap();

    // Gate verdict table
    let m2_pct = pct(d.structured_insns, d.total_insns);
    let m2_trips = m2_pct >= M2_PROMOTION_THRESHOLD_PCT;
    let (m4_gap_str, m4_trips_str) = match &report.join_hints {
        Some(jh) => {
            let g = jh.non_header_gap_pct();
            let g_all = jh.all_cutpoint_gap_pct();
            (
                format!(
                    "{:.1}% non-header gap ({:.1}% all non-entry cutpoints; {}/{} resolved non-header hints sit on single-pred blocks)",
                    g,
                    g_all,
                    jh.on_single_pred_non_header,
                    jh.resolved_non_header_hints()
                ),
                if g > M4_JOIN_GAP_THRESHOLD_PCT {
                    "TRIPS (>20%)"
                } else {
                    "DOES NOT TRIP (<=20%)"
                }
                .to_string(),
            )
        }
        None => ("not measured (no `--cfg-census-proof-root`)".to_string(), "N/A".to_string()),
    };

    writeln!(out, "## Promotion Threshold Summary (Deduplicated Corpus)\n").unwrap();
    writeln!(out, "| Metric | Measured (Insn-Weighted) | Threshold | Status |").unwrap();
    writeln!(out, "| :--- | :--- | :--- | :--- |").unwrap();
    writeln!(
        out,
        "| **M1: Multi-exit loop share** | **{:.1}%** of loop insns ({}/{} loops; exclusive {:.1}%) | Diagnostic (expected high) | Recorded |",
        pct(d.multi_exit_loop_insns, d.total_loop_insns),
        d.multi_exit_loops,
        d.total_loops,
        pct(d.exclusive_multi_exit_loop_insns, d.exclusive_total_loop_insns),
    )
    .unwrap();
    writeln!(
        out,
        "| **M2: Naturally structured share** | **{:.1}%** of insns ({}/{} fns; {:.1}% if shared `ret` epilogues duplicated) | >= {:.0}% | **{}** |",
        m2_pct,
        d.structured_fns,
        d.functions,
        pct(d.structured_dup_ret_insns, d.total_insns),
        M2_PROMOTION_THRESHOLD_PCT,
        if m2_trips { "TRIPS (>=80%)" } else { "DOES NOT TRIP (<80%)" }
    )
    .unwrap();
    writeln!(
        out,
        "| **M3: Irreducible CFG fraction** | **{:.2}%** of insns ({}/{} fns, {} SCCs) | Diagnostic (expected ~0%) | Recorded |",
        pct(d.irreducible_insns, d.total_insns),
        d.irreducible_fns,
        d.functions,
        d.irreducible_sccs
    )
    .unwrap();
    writeln!(
        out,
        "| **M4: Multi-pred non-header / join-hint gap** | {} | > {:.0}% remaining gap | **{}** |",
        m4_gap_str, M4_JOIN_GAP_THRESHOLD_PCT, m4_trips_str
    )
    .unwrap();
    writeln!(
        out,
        "| **M5: Acyclic paths (hdr-only vs hdr+multi-pred)** | p90: **{} -> {}**, p99: **{} -> {}**, max: **{} -> {}** | Diagnostic (cutpoint policy) | Recorded |",
        fmt_u128_compact(d.paths_hdr_p90_insn),
        fmt_u128_compact(d.paths_both_p90_insn),
        fmt_u128_compact(d.paths_hdr_p99_insn),
        fmt_u128_compact(d.paths_both_p99_insn),
        fmt_u128_compact(d.paths_hdr_max_overall),
        fmt_u128_compact(d.paths_both_max_overall),
    )
    .unwrap();
    writeln!(
        out,
        "| **Float branches (`fcmp`/`fccmp` -> `b.cond`)** | **{}** float `b.cond` ({:.3}% of {} `b.cond`) in **{} fns** ({:.2}% of insns) | Core `fcmp` deferral check | Recorded |\n",
        d.float_stats.float_bcond,
        pct(d.float_stats.float_bcond, d.float_stats.total_bcond),
        d.float_stats.total_bcond,
        d.fns_with_float_bcond,
        pct(d.fns_with_float_bcond_insns, d.total_insns),
    )
    .unwrap();

    // Cohort overview table
    writeln!(out, "## Per-Cohort Breakdown\n").unwrap();
    writeln!(
        out,
        "| Cohort | Suites | Fns | Insns | M1 Multi-Exit Loops (insn%) | M2 Structured (insn%) | M3 Irreducible (insn%) | M4 Multi-Pred Non-Hdr Blocks | M5 Max Paths (hdr -> hdr+mp) | Float `b.cond` |"
    )
    .unwrap();
    writeln!(
        out,
        "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    )
    .unwrap();
    let mut rows: Vec<&CohortCfgSummary> = report.cohorts.iter().collect();
    rows.push(&report.combined_raw);
    rows.push(&report.combined_dedup);
    for c in rows {
        writeln!(
            out,
            "| {} | {} | {} | {} | {:.1}% ({}/{}) | {:.1}% ({}/{}) | {:.2}% ({}) | {} ({:.1}% blks) | {} -> {} | {} ({} fns) |",
            c.label,
            c.suites,
            c.functions,
            c.total_insns,
            pct(c.multi_exit_loop_insns, c.total_loop_insns),
            c.multi_exit_loops,
            c.total_loops,
            pct(c.structured_insns, c.total_insns),
            c.structured_fns,
            c.functions,
            pct(c.irreducible_insns, c.total_insns),
            c.irreducible_fns,
            c.total_multi_pred_non_headers,
            pct(c.total_multi_pred_non_headers, c.live_blocks),
            fmt_u128_compact(c.paths_hdr_max_overall),
            fmt_u128_compact(c.paths_both_max_overall),
            c.float_stats.float_bcond,
            c.fns_with_float_bcond,
        )
        .unwrap();
    }
    writeln!(out).unwrap();

    // M1 exit distribution
    writeln!(out, "## M1: Loop Exit-Count Distribution (Deduplicated Corpus)\n").unwrap();
    writeln!(
        out,
        "Total natural loops: **{}** across **{} functions** ({:.1}% of corpus insns). Including cold trap targets in exit counts: **{:.1}%** multi-exit by loop insns ({}/{} loops).\n",
        d.total_loops,
        d.fns_with_loops,
        pct(d.fns_with_loops_insns, d.total_insns),
        pct(d.multi_exit_loop_insns_incl_cold, d.total_loop_insns),
        d.multi_exit_loops_incl_cold,
        d.total_loops,
    )
    .unwrap();
    writeln!(out, "| Distinct Live Exits | Loops | Loop Share | Loop Insns | Insn-Weighted Share |").unwrap();
    writeln!(out, "| :--- | ---: | ---: | ---: | ---: |").unwrap();
    let exit_labels = ["0 (infinite)", "1 (single-exit)", "2", "3", "4", "5+"];
    for (i, lbl) in exit_labels.iter().enumerate() {
        writeln!(
            out,
            "| {} | {} | {:.1}% | {} | {:.1}% |",
            lbl,
            d.exit_hist_count[i],
            pct(d.exit_hist_count[i], d.total_loops),
            d.exit_hist_insns[i],
            pct(d.exit_hist_insns[i], d.total_loop_insns),
        )
        .unwrap();
    }
    writeln!(out, "\nMax exits on a single loop: **{}**.\n", d.max_loop_exits).unwrap();

    // M2 breakdown
    writeln!(out, "## M2: Naturally Structured Share & Unstructured Failure Breakdown\n").unwrap();
    writeln!(out, "| Category | Functions | Fn Share | Insns | Insn-Weighted Share |").unwrap();
    writeln!(out, "| :--- | ---: | ---: | ---: | ---: |").unwrap();
    writeln!(
        out,
        "| Structured (strict, 0 node splitting) | {} | {:.1}% | {} | {:.1}% |",
        d.structured_fns,
        pct(d.structured_fns, d.functions),
        d.structured_insns,
        pct(d.structured_insns, d.total_insns),
    )
    .unwrap();
    writeln!(
        out,
        "| Unstructured: Jump-threaded / shared-tail branch | {} | {:.1}% | {} | {:.1}% |",
        d.unstruct_jump_thread_fns,
        pct(d.unstruct_jump_thread_fns, d.functions),
        d.unstruct_jump_thread_insns,
        pct(d.unstruct_jump_thread_insns, d.total_insns),
    )
    .unwrap();
    writeln!(
        out,
        "| Unstructured: Multi-exit / multi-level loop | {} | {:.1}% | {} | {:.1}% |",
        d.unstruct_multi_exit_fns,
        pct(d.unstruct_multi_exit_fns, d.functions),
        d.unstruct_multi_exit_insns,
        pct(d.unstruct_multi_exit_insns, d.total_insns),
    )
    .unwrap();
    writeln!(
        out,
        "| Unstructured: Irreducible CFG | {} | {:.1}% | {} | {:.1}% |",
        d.unstruct_irred_fns,
        pct(d.unstruct_irred_fns, d.functions),
        d.unstruct_irred_insns,
        pct(d.unstruct_irred_insns, d.total_insns),
    )
    .unwrap();
    writeln!(
        out,
        "\nSensitivity check (duplicating shared pure-`ret` epilogue blocks only): **{} fns ({:.1}%) / {} insns ({:.1}%)** structured.\n",
        d.structured_dup_ret_fns,
        pct(d.structured_dup_ret_fns, d.functions),
        d.structured_dup_ret_insns,
        pct(d.structured_dup_ret_insns, d.total_insns),
    )
    .unwrap();

    // M3 irreducible
    writeln!(out, "## M3: Irreducible CFGs\n").unwrap();
    if report.top_irreducible.is_empty() {
        writeln!(out, "0 irreducible functions detected across the entire corpus.\n").unwrap();
    } else {
        writeln!(out, "| Suite | Atom | Insns | Irreducible SCCs |").unwrap();
        writeln!(out, "| :--- | :--- | ---: | ---: |").unwrap();
        for (suite, ident, insns, sccs) in &report.top_irreducible {
            writeln!(out, "| `{}` | `{}` | {} | {} |", suite, ident, insns, sccs).unwrap();
        }
        writeln!(out).unwrap();
    }

    // M4 multi-pred non-header & manual join hints
    writeln!(out, "## M4: Multi-Predecessor Non-Header Blocks & Manual Join-Hint Audit\n").unwrap();
    writeln!(
        out,
        "- **Live non-cold blocks (dedup corpus):** {} total ({} loop headers [{:.1}%], **{} multi-predecessor non-header blocks [{:.1}%]**).\n- **Functions with >=1 multi-pred non-header block:** {}/{} ({:.1}% of fns, **{:.1}%** of corpus insns).\n",
        d.live_blocks,
        d.total_loop_headers,
        pct(d.total_loop_headers, d.live_blocks),
        d.total_multi_pred_non_headers,
        pct(d.total_multi_pred_non_headers, d.live_blocks),
        d.fns_with_multi_pred_non_header,
        d.functions,
        pct(d.fns_with_multi_pred_non_header, d.functions),
        pct(d.fns_with_multi_pred_non_header_insns, d.total_insns),
    )
    .unwrap();
    if let Some(jh) = &report.join_hints {
        writeln!(
            out,
            "- **Decompiled IR functions indexed:** {}\n- **Manual non-entry cutpoint hints found:** {} total (`wpBlock` helpers: {}, V3 `stopAt`: {}, V3 `joins`: {}; resolved: {} [{} exact `*Decomp.lean`, {} `decompile.toml` fallback], unresolved: {})\n",
            jh.decomp_irs_indexed,
            jh.total_non_entry_hints,
            jh.wp_block_hint_count,
            jh.v3_stop_at_count,
            jh.v3_joins_count,
            jh.resolved_non_entry_hints,
            jh.resolved_via_decomp_file,
            jh.resolved_via_toml_fallback,
            jh.unresolved_hints,
        )
        .unwrap();
        writeln!(out, "| Manual Hint Block Class | Count | Share of All Resolved | Share of Non-Header Resolved |").unwrap();
        writeln!(out, "| :--- | ---: | ---: | ---: |").unwrap();
        writeln!(
            out,
            "| Loop header (auto loop cutpoint) | {} | {:.1}% | — |",
            jh.on_loop_header,
            pct(jh.on_loop_header, jh.resolved_non_entry_hints),
        )
        .unwrap();
        writeln!(
            out,
            "| Multi-pred non-header (`in_deg >= 2`, auto flat-CFG join cutpoint) | {} | {:.1}% | {:.1}% |",
            jh.on_multi_pred_non_header,
            pct(jh.on_multi_pred_non_header, jh.resolved_non_entry_hints),
            pct(jh.on_multi_pred_non_header, jh.resolved_non_header_hints()),
        )
        .unwrap();
        writeln!(
            out,
            "| Single-pred non-header (`in_deg <= 1`, remaining gap: {} branch-arm, {} linear-pred) | {} | {:.1}% | {:.1}% |\n",
            jh.single_pred_from_branch_arm,
            jh.single_pred_from_linear_pred,
            jh.on_single_pred_non_header,
            pct(jh.on_single_pred_non_header, jh.resolved_non_entry_hints),
            pct(jh.on_single_pred_non_header, jh.resolved_non_header_hints()),
        )
        .unwrap();
    }

    // M5 path explosion
    writeln!(out, "## M5: Acyclic Path Count Distribution Between Cutpoints\n").unwrap();
    writeln!(
        out,
        "| Max Paths per Region | Headers-Only Fns | Headers-Only Insn% | Headers+Multi-Pred Fns | Headers+Multi-Pred Insn% |"
    )
    .unwrap();
    writeln!(out, "| :--- | ---: | ---: | ---: | ---: |").unwrap();
    let bucket_labels = ["1", "2–4", "5–16", "17–64", "65–1,024", "1,025–10^6", "> 10^6"];
    for (i, lbl) in bucket_labels.iter().enumerate() {
        writeln!(
            out,
            "| {} | {} | {:.1}% | {} | {:.1}% |",
            lbl,
            d.paths_hdr_buckets_fns[i],
            pct(d.paths_hdr_buckets_insns[i], d.total_insns),
            d.paths_both_buckets_fns[i],
            pct(d.paths_both_buckets_insns[i], d.total_insns),
        )
        .unwrap();
    }
    writeln!(
        out,
        "\nInstruction-weighted percentiles (max paths per region): headers-only p50={}, p90={}, p99={}, max={}; headers+multi-pred p50={}, p90={}, p99={}, max={}.\n",
        fmt_u128_compact(d.paths_hdr_p50_insn),
        fmt_u128_compact(d.paths_hdr_p90_insn),
        fmt_u128_compact(d.paths_hdr_p99_insn),
        fmt_u128_compact(d.paths_hdr_max_overall),
        fmt_u128_compact(d.paths_both_p50_insn),
        fmt_u128_compact(d.paths_both_p90_insn),
        fmt_u128_compact(d.paths_both_p99_insn),
        fmt_u128_compact(d.paths_both_max_overall),
    )
    .unwrap();
    if !report.top_path_explosion.is_empty() {
        writeln!(out, "### Top Functions by Headers-Only Acyclic Path Count\n").unwrap();
        writeln!(out, "| Suite | Atom | Insns | Paths (Headers-Only) | Paths (Headers+Multi-Pred) |").unwrap();
        writeln!(out, "| :--- | :--- | ---: | ---: | ---: |").unwrap();
        for (suite, ident, insns, ph, pb) in &report.top_path_explosion {
            writeln!(
                out,
                "| `{}` | `{}` | {} | {} | {} |",
                suite,
                ident,
                insns,
                fmt_u128_compact(*ph),
                fmt_u128_compact(*pb)
            )
            .unwrap();
        }
        writeln!(out).unwrap();
    }

    // Float branches
    writeln!(out, "## Floating-Point Branch Prevalence\n").unwrap();
    writeln!(
        out,
        "- **`FCMP`/`FCMPE` instructions:** {} (`f32`: {}, `f64`: {}, `f16`: {}); **`FCCMP`/`FCCMPE`:** {}.\n- **Float-fed `B.cond` branches:** **{}** out of {} total `B.cond` (**{:.3}%**; `f32`: {}, `f64`: {}, `f16`: {}), across **{} functions** ({:.2}% of dedup corpus insns).\n- **Float-fed `CSEL`/`FCSEL`:** {}.\n",
        d.float_stats.fcmp_insns,
        d.float_stats.fcmp_f32,
        d.float_stats.fcmp_f64,
        d.float_stats.fcmp_f16,
        d.float_stats.fccmp_insns,
        d.float_stats.float_bcond,
        d.float_stats.total_bcond,
        pct(d.float_stats.float_bcond, d.float_stats.total_bcond),
        d.float_stats.float_bcond_f32,
        d.float_stats.float_bcond_f64,
        d.float_stats.float_bcond_f16,
        d.fns_with_float_bcond,
        pct(d.fns_with_float_bcond_insns, d.total_insns),
        d.float_stats.float_csel,
    )
    .unwrap();
    if !report.top_float_branch_fns.is_empty() {
        writeln!(out, "| Suite | Atom | Insns | `fcmp`/`fccmp` | Float `b.cond` |").unwrap();
        writeln!(out, "| :--- | :--- | ---: | ---: | ---: |").unwrap();
        for (suite, ident, insns, fcmp, fbcond) in &report.top_float_branch_fns {
            writeln!(out, "| `{}` | `{}` | {} | {} | {} |", suite, ident, insns, fcmp, fbcond).unwrap();
        }
        writeln!(out).unwrap();
    }

    writeln!(
        out,
        "---\n*Coverage notes (dedup corpus): {} functions contain recovered jump tables; {} functions contain an unresolved `BR` (indirect tail call or unrecovered dispatch).* \n",
        d.fns_with_jump_tables, d.fns_with_unresolved_br
    )
    .unwrap();

    out
}
