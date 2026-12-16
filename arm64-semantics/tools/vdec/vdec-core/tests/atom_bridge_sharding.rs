// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Deterministic unit tests for balanced `Arm64AtomBridge` block sharding.

use vdec_core::call_conv::{CallConvSpec, PrologueAdjust};
use vdec_core::cfg::{CutpointPolicy, compute_cfg_dom, select_cutpoints};
use vdec_core::emit_v4::{
    AtomBridgeEmitConfig, arm64_atom_bridge_block_weights, emit_arm64_atom_bridge,
};
use vdec_core::ir::{CorePureOp, Op, Stmt, Term, Ty, V4Block, V4Fn, W};
use vdec_core::isa::{BlockCert1Hint, MachBlock, MachCfg, V4LiftOutput};
use vdec_core::leak::LeakModel;
use vdec_core::origins::OriginHints;
use vdec_core::passes::L2HintPlan;
use vdec_core::sharding::partition_blocks_balanced;

#[derive(Clone, Copy)]
struct BlockSpec {
    insns: usize,
    l1_ops: usize,
    dead: bool,
}

fn build_synthetic_lift(name: &str, specs: &[BlockSpec]) -> V4LiftOutput<u32, String> {
    let n = specs.len();
    let mut mach_blocks = Vec::with_capacity(n);
    let mut l1_blocks = Vec::with_capacity(n);
    let mut hints = Vec::with_capacity(n);
    let mut cur_off = 0u64;

    for (bi, spec) in specs.iter().enumerate() {
        let is_last = bi + 1 == n;
        let succs = if spec.dead || is_last {
            Vec::new()
        } else {
            vec![(bi + 1) as u32]
        };
        let static_pcs: Vec<u64> = (0..spec.insns).map(|i| cur_off + (i as u64) * 4).collect();
        mach_blocks.push(MachBlock {
            id: bi as u32,
            start_off: cur_off,
            insns: vec![0xd503_201f; spec.insns],
            succs,
            is_exit: !spec.dead && is_last,
            is_cold: spec.dead,
            static_pcs,
        });
        cur_off += (spec.insns.max(1) as u64) * 4;

        let stmts: Vec<Stmt> = if spec.dead {
            Vec::new()
        } else {
            (0..spec.l1_ops)
                .map(|j| Stmt {
                    dsts: vec![(j as u32 + 1, Ty::Int(W::W64))],
                    op: Op::Pure {
                        op: CorePureOp::Const(W::W64, j as u64),
                        args: vec![],
                    },
                })
                .collect()
        };
        let term = if spec.dead {
            Term::Unreachable
        } else if is_last {
            Term::Ret { vals: vec![] }
        } else {
            Term::Br {
                target: (bi + 1) as u32,
                args: vec![],
            }
        };
        l1_blocks.push(V4Block {
            id: bi as u32,
            params: vec![],
            stmts,
            term,
        });
        hints.push(BlockCert1Hint {
            dead: spec.dead,
            ..BlockCert1Hint::default()
        });
    }

    let cc = CallConvSpec {
        id: 0,
        name: "aapcs64".to_string(),
        arg_locs: vec![],
        arg_tys: vec![],
        ret_locs: vec![],
        ret_tys: vec![],
        preserved_locs: vec![],
        uses_sret: false,
        stack_align: 16,
        caller_return_slot: false,
    };

    let mach_cfg = MachCfg {
        name: name.to_string(),
        entry: 0,
        blocks: mach_blocks,
        prologue: PrologueAdjust::default(),
        allocas: vec![],
        relocs: vec![],
    };
    let cfg_graph = mach_cfg.to_cfg_graph();
    let dom_info = compute_cfg_dom(&cfg_graph);
    let cutpoints = select_cutpoints(&dom_info, CutpointPolicy::LoopHeadersAndMultiPred);
    let l1_fn = V4Fn {
        name: name.to_string(),
        entry: 0,
        cc: 0,
        params: vec![],
        ret_tys: vec![],
        allocas: vec![],
        blocks: l1_blocks,
        call_convs: vec![cc],
        sym_table: vec![],
        raw_table: vec![],
    };

    V4LiftOutput {
        mach_cfg,
        mach_block_insns_lean: vec![Vec::new(); n],
        block_cert1_hints: hints,
        semantic_cert1_checkable: true,
        frame_size: 0,
        frame_chunks: vec![],
        callee_sites: vec![],
        sym_sites: vec![],
        data_ref_sites: vec![],
        ind_call_sites: vec![],
        cfg_graph,
        dom_info,
        cutpoints,
        l1_fn: l1_fn.clone(),
        l2_fn: l1_fn,
        l2_plan: L2HintPlan {
            leak_model: LeakModel::Erased,
            passes: vec![],
            total_rewrites: 0,
            store_coalesce_enabled: false,
        },
        origin_hints: OriginHints {
            origins: vec![],
            accesses: vec![],
            call_sites: vec![],
            needs_flat_fallback: false,
        },
    }
}

/// Extract `(start, count)` from the emitted `checkArm64AtomBlocksSlice ... <start> <count> = true`
/// line in a `Shard<i>.lean` file.
fn parse_shard_slice(shard_src: &str) -> (usize, usize) {
    let line = shard_src
        .lines()
        .find(|l| l.contains("checkArm64AtomBlocksSlice "))
        .expect("shard must emit checkArm64AtomBlocksSlice");
    let before_eq = line
        .split(" = true")
        .next()
        .expect("checkArm64AtomBlocksSlice must end with `= true`");
    let toks: Vec<&str> = before_eq.split_whitespace().collect();
    let len = toks.len();
    let start: usize = toks[len - 2].parse().expect("parse shard start");
    let count: usize = toks[len - 1].parse().expect("parse shard count");
    (start, count)
}

fn emit_shard_ranges(out: &V4LiftOutput<u32, String>, shards: usize) -> Vec<(usize, usize)> {
    let cfg = AtomBridgeEmitConfig {
        namespace: "Test.Generated.WidgetV4".to_string(),
        fn_ident: "widget".to_string(),
        atom_import: "Test.Generated.WidgetAtoms".to_string(),
        atom_expr: "widgetAtom".to_string(),
        shards,
        module_prefix: "Test.Generated.WidgetV4".to_string(),
        emit_l2: false,
        no_tpidr: true,
        emit_with: false,
        ..AtomBridgeEmitConfig::default()
    };
    let emitted = emit_arm64_atom_bridge(out, &cfg);
    let bundle = emitted.sharded.expect("expected sharded AtomBridge bundle");
    let ranges: Vec<(usize, usize)> = bundle.shards.iter().map(|s| parse_shard_slice(s)).collect();

    // Verify exact contiguous coverage `0..blocks.len()`.
    let mut expected_start = 0usize;
    for &(start, count) in &ranges {
        assert_eq!(start, expected_start, "shards must be contiguous");
        assert!(count > 0, "every shard must be non-empty");
        expected_start += count;
    }
    assert_eq!(expected_start, out.mach_cfg.blocks.len());
    ranges
}

#[test]
fn atom_bridge_sharding_181_blocks_652_insns_8_shards_is_balanced() {
    // 181 blocks totaling exactly 652 instructions (varied block sizes 1..9 insns).
    let mut specs = Vec::with_capacity(181);
    let mut total_insns = 0usize;
    for bi in 0..181 {
        let insns = if bi < 180 {
            [1, 2, 3, 4, 5, 6, 3, 4, 2, 6][bi % 10]
        } else {
            652 - total_insns
        };
        total_insns += insns;
        specs.push(BlockSpec {
            insns,
            l1_ops: insns,
            dead: false,
        });
    }
    assert_eq!(total_insns, 652);

    let out = build_synthetic_lift("widget_181_652", &specs);
    let ranges = emit_shard_ranges(&out, 8);
    assert_eq!(ranges.len(), 8);

    let mean_insns = total_insns as f64 / 8.0; // 81.5
    let shard_insns: Vec<usize> = ranges
        .iter()
        .map(|&(s, c)| specs[s..s + c].iter().map(|b| b.insns).sum())
        .collect();
    let shard_blocks: Vec<usize> = ranges.iter().map(|&(_, c)| c).collect();

    // Shard0 must NOT be overloaded (must stay close to ~20..25 blocks and ~80..95 insns).
    assert!(
        (18..=27).contains(&shard_blocks[0]),
        "Shard0 block count {} out of balanced range (all shards: {:?})",
        shard_blocks[0],
        shard_blocks
    );
    let max_insns = *shard_insns.iter().max().unwrap();
    let min_insns = *shard_insns.iter().min().unwrap();
    assert!(
        (max_insns as f64) <= mean_insns * 1.25,
        "max shard insns {max_insns} exceeded 1.25x mean {mean_insns:.1} (shards: {shard_insns:?})"
    );
    assert!(
        (min_insns as f64) >= mean_insns * 0.75,
        "min shard insns {min_insns} below 0.75x mean {mean_insns:.1} (shards: {shard_insns:?})"
    );
}

#[test]
fn atom_bridge_sharding_122_blocks_4_shards_and_186_blocks_4_shards_are_balanced() {
    for &(n_blocks, shards) in &[(122usize, 4usize), (186usize, 4usize)] {
        let specs: Vec<BlockSpec> = (0..n_blocks)
            .map(|bi| {
                let insns = [2, 4, 3, 5, 1, 6, 4, 3][bi % 8];
                BlockSpec {
                    insns,
                    l1_ops: insns,
                    dead: false,
                }
            })
            .collect();
        let total_insns: usize = specs.iter().map(|b| b.insns).sum();
        let mean_insns = total_insns as f64 / shards as f64;
        let out = build_synthetic_lift("widget_4shard", &specs);
        let ranges = emit_shard_ranges(&out, shards);
        assert_eq!(ranges.len(), shards);

        let shard_insns: Vec<usize> = ranges
            .iter()
            .map(|&(s, c)| specs[s..s + c].iter().map(|b| b.insns).sum())
            .collect();
        let max_insns = *shard_insns.iter().max().unwrap();
        let min_insns = *shard_insns.iter().min().unwrap();
        assert!(
            (max_insns as f64) <= mean_insns * 1.20,
            "{n_blocks} blocks/{shards} shards: max insns {max_insns} > 1.20x mean {mean_insns:.1} ({shard_insns:?})"
        );
        assert!(
            (min_insns as f64) >= mean_insns * 0.80,
            "{n_blocks} blocks/{shards} shards: min insns {min_insns} < 0.80x mean {mean_insns:.1} ({shard_insns:?})"
        );
    }
}

#[test]
fn atom_bridge_weights_treat_dead_blocks_lightly_and_account_for_l1_ops() {
    // Mix 120 live blocks (4 insns each) with 40 dead blocks (e.g., cold traps with raw bytes).
    let mut specs = Vec::with_capacity(160);
    for bi in 0..160 {
        let dead = bi >= 80 && bi < 120;
        specs.push(BlockSpec {
            insns: if dead { 12 } else { 4 },
            l1_ops: if dead { 0 } else { 4 },
            dead,
        });
    }
    let out = build_synthetic_lift("widget_with_dead", &specs);
    let weights = arm64_atom_bridge_block_weights(&out);

    for (bi, spec) in specs.iter().enumerate() {
        if spec.dead {
            assert_eq!(weights[bi], 1, "dead block {bi} must receive unit weight");
        } else {
            assert!(
                weights[bi] >= 12,
                "live 4-insn/4-op block {bi} weight {} unexpectedly small",
                weights[bi]
            );
        }
    }

    // Partitioning into 4 shards should spread the 120 live blocks evenly (~30 live blocks each)
    // instead of letting the 40 dead blocks starve Shard2.
    let shards = partition_blocks_balanced(&weights, 4);
    assert_eq!(shards.len(), 4);
    let live_per_shard: Vec<usize> = shards
        .iter()
        .map(|s| s.iter().filter(|&&bi| !specs[bi].dead).count())
        .collect();
    let max_live = *live_per_shard.iter().max().unwrap();
    let min_live = *live_per_shard.iter().min().unwrap();
    assert!(
        max_live <= 34 && min_live >= 26,
        "live blocks across 4 shards with 40 dead blocks should stay ~30 each, got {live_per_shard:?}"
    );

    // L1 op count sensitivity: a block with 4 insns and 24 L1 ops must outweigh 4 insns / 4 ops.
    let op_specs = vec![
        BlockSpec {
            insns: 4,
            l1_ops: 4,
            dead: false,
        },
        BlockSpec {
            insns: 4,
            l1_ops: 24,
            dead: false,
        },
    ];
    let op_out = build_synthetic_lift("widget_l1_ops", &op_specs);
    let op_weights = arm64_atom_bridge_block_weights(&op_out);
    assert_eq!(op_weights[1] - op_weights[0], 20);
}

#[test]
fn atom_bridge_sharding_500_blocks_2000_insns_stays_linear_at_high_offsets() {
    // 500 blocks, 4 insns each = 2000 insns (8,000 bytes), 8 shards.
    let specs = vec![
        BlockSpec {
            insns: 4,
            l1_ops: 4,
            dead: false,
        };
        500
    ];
    let out = build_synthetic_lift("widget_500_2000", &specs);
    let ranges = emit_shard_ranges(&out, 8);
    assert_eq!(ranges.len(), 8);

    let mean_insns = 2000.0 / 8.0; // 250.0
    let shard_insns: Vec<usize> = ranges.iter().map(|&(_, c)| c * 4).collect();
    let max_insns = *shard_insns.iter().max().unwrap();
    let min_insns = *shard_insns.iter().min().unwrap();
    assert!(
        (max_insns as f64) <= mean_insns * 1.25,
        "500-block/8KB atom max shard insns {max_insns} > 1.25x mean {mean_insns:.1} ({shard_insns:?})"
    );
    assert!(
        (min_insns as f64) >= mean_insns * 0.80,
        "500-block/8KB atom min shard insns {min_insns} < 0.80x mean {mean_insns:.1} ({shard_insns:?})"
    );
}
