// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Frozen-contract ProofLib V4 (`4.0.0`) Lean 4 emitters for:
//! - **Cert 1 (`L0 + L1` single or balanced sharded)**: plain `L0` `MachCFG` data + `PrologueShape`
//!   + `CertSchema` + data-driven `CallConvTable` + De Bruijn `L1` `V4Fn` + `V4Fn.wf` (`by decide`)
//!   + sharded `checkL0L1Slice` / balanced `ListForall2.append_zipIdx` `L0L1BlocksOk` composition
//!   parameterized by `LeakModel` (`.erased` | `.traced`).
//! - **Cert 2 (`L2` composed)**: canonical De Bruijn `L2` `V4Fn` + `V4Fn.wf` (`by decide`) +
//!   `FnRefines` scaffolding (`FnRefines.refl` when canonical) + readable `ProofLib.V4.Shallow`
//!   `OriginMem` hints.
//!
//! Emits Lean 4.35 `module` files with minimal `public import`s, private `import`s for proof-only
//! dependencies (such as Cert 1 shard modules), explicit per-declaration visibility (no blanket
//! `public section`), and Apache 2.0 headers.

use crate::call_conv::CallConvSpec;
use crate::ir::{AllocaId, BlockId, CallConvId, CorePureOp, Op, SymId, Term, V4Block, V4Fn, VarId};
use crate::isa::{AtomIndCallSite, FrameChunkSpec, SpillSlotDesc, V4LiftOutput};
use crate::leak::{LeakModel, analyze_leak_events};
use crate::origins::{OriginHints, OriginKind};
use crate::passes::L2HintPlan;
use crate::sharding::{
    ShardedLeanBundle, auto_max_rec_depth_for_fn, fold_forall2_zipidx_shards,
    partition_blocks_balanced,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;

const APACHE_LEAN_HEADER: &str = "\
/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the \"Apache 2.0\"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an \"AS IS\" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/
";

/// Configuration for V4 Cert 1 and Cert 2 Lean emission.
#[derive(Debug, Clone)]
pub struct V4EmitConfig {
    /// Lean namespace wrapping emitted definitions (e.g. `MyPkg.Generated.WidgetV4`).
    pub namespace: String,
    /// Lean identifier prefix for declarations (e.g. `widget`).
    pub fn_ident: String,
    /// Lean module exporting the target ISA's V4 backend (e.g. `ProofLib.Arm64.V4`).
    pub arch_module: String,
    /// Lean namespace opened for target ISA identifiers (e.g. `ProofLib.Arm64.V4`).
    pub arch_namespace: String,
    /// Lean expression of the target ISA's `V4Arch` instance (e.g. `arm64V4Arch`).
    pub arch_instance: String,
    /// Lean separation-logic proposition carrier type (e.g. `AtomSep.SepProp`).
    pub prop_type: String,
    /// Lean architectural location type (e.g. `Arm64Loc`).
    pub loc_type: String,
    /// Constructor prefix prepended to location names (e.g. `Arm64Loc.` -> `Arm64Loc.x0`).
    pub loc_prefix: String,
    /// Lean expression naming the ISA's `RawId → Option (RawEffect × RawTiming × List Ty)` table.
    pub raw_table_expr: String,
    /// Lean type of decoded L0 machine instructions stored in `MachCFG` (e.g. `BitVec 32`).
    pub insn_type: String,
    /// Optional Lean `PrologueShape → Bool` validator expression (e.g. `PrologueShape.isValidArm64`).
    pub prologue_validator: Option<String>,
    /// Number of Cert 1 (`L0+L1`) block shards (`<= 1` emits single-file Cert 1).
    pub cert1_shards: usize,
    /// Active leakage / effect-channel mode (`LeakModel::Erased` or `LeakModel::Traced`).
    pub leak_model: LeakModel,
    /// Base module import path used by sharded Cert 1 files (e.g. `MyPkg.Generated.WidgetV4Cert1`).
    pub cert1_module_prefix: String,
    /// When `true` on sharded Cert 1, derive `<fn>_l1_wf` in `O(1)` from `<fn>_cert1_shards_ok`
    /// instead of running a monolithic `decide` over all blocks in `Top`.
    pub wf_from_shards: bool,
    /// When `true`, emit semantic AArch64 Cert 1 definitions (`<fn>_l0_instrs : MachCFG _root_.Arm64.Instr`,
    /// `<fn>_hints : Arm64BlockHints`, `<fn>_arm64Check : L1CheckData _root_.Arm64.Instr`) and,
    /// whenever all blocks lie in the decidable `checkArm64Block` fragment, kernel-checked
    /// `<fn>_cert1_arm64_ok` / sharded `<fn>_cert1_arm64_shards_ok` theorems.
    pub emit_arm64_cert1: bool,
}

impl Default for V4EmitConfig {
    fn default() -> Self {
        Self {
            namespace: "Generated.V4".to_string(),
            fn_ident: "fn0".to_string(),
            arch_module: "ProofLib.Arm64.V4".to_string(),
            arch_namespace: "ProofLib.Arm64.V4".to_string(),
            arch_instance: "arm64V4Arch".to_string(),
            prop_type: "AtomSep.SepProp".to_string(),
            loc_type: "Arm64Loc".to_string(),
            loc_prefix: "Arm64Loc.".to_string(),
            raw_table_expr: "arm64RawTable".to_string(),
            insn_type: "BitVec 32".to_string(),
            prologue_validator: Some("PrologueShape.isValidArm64".to_string()),
            cert1_shards: 1,
            leak_model: LeakModel::Erased,
            cert1_module_prefix: "Generated.V4Cert1".to_string(),
            wf_from_shards: false,
            emit_arm64_cert1: false,
        }
    }
}

/// Complete V4 emission artifact: at most 2 materialized certificates per function
/// (Cert 1 `L0+L1` optionally sharded + Cert 2 `L2` composed).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct V4EmittedCerts {
    /// Cert 1 (`L0+L1`): single module when `cert1_shards <= 1`, or `ShardedLeanBundle` when `> 1`.
    pub cert1_single: Option<String>,
    pub cert1_sharded: Option<ShardedLeanBundle>,
    /// Cert 2 (`L2` composed + `FnRefines` + legible `OriginMem` hints).
    pub cert2: String,
}

/// Emit both Cert 1 (`L0+L1` single or sharded) and Cert 2 (`L2` composed) from a [`V4LiftOutput`].
pub fn emit_v4_certs<Insn, Loc>(
    out: &V4LiftOutput<Insn, Loc>,
    cfg: &V4EmitConfig,
) -> V4EmittedCerts {
    let (cert1_single, cert1_sharded) = if cfg.cert1_shards > 1 && out.l1_fn.blocks.len() > 1 {
        (None, Some(emit_cert1_sharded(out, cfg)))
    } else {
        (Some(emit_cert1_single(out, cfg)), None)
    };
    let cert2 = emit_cert2_composed(
        &out.l1_fn,
        &out.l2_fn,
        &out.l2_plan,
        &out.origin_hints,
        cfg,
    );
    V4EmittedCerts {
        cert1_single,
        cert1_sharded,
        cert2,
    }
}

fn max_block_ops(fn_ir: &V4Fn) -> usize {
    fn_ir
        .blocks
        .iter()
        .map(|b| b.stmts.len())
        .max()
        .unwrap_or(0)
}

/// Emit single-file Cert 1 (`L0 + L1` data + `V4Fn.wf` + `L1CheckData` structural check).
pub fn emit_cert1_single<Insn, Loc>(out: &V4LiftOutput<Insn, Loc>, cfg: &V4EmitConfig) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "{APACHE_LEAN_HEADER}\nmodule\n");
    let _ = writeln!(s, "public import ProofLib.Core.V4.Core.IR");
    let _ = writeln!(s, "public import ProofLib.Core.V4.Core.CallConv");
    let _ = writeln!(s, "public import ProofLib.Core.V4.L1.Cert1");
    let _ = writeln!(s, "public import {}", cfg.arch_module);
    let _ = writeln!(
        s,
        "\n/-!\n# ProofLib V4 Cert 1 (`L0 -> L1`) for `{}`\n\
         \n\
         Auto-generated deterministically by `tools/vdec`.\n\
         - `L0` decoded `MachCFG`: {} block(s), {} multi-SP prologue step(s) (frame {}B).\n\
         - `LeakModel`: `{}` (CT-admissible: {}).\n\
         - Automatic cutpoints: {:?}.\n\
         -/\n",
        out.l1_fn.name,
        out.mach_cfg.blocks.len(),
        out.mach_cfg.prologue.sp_adjusts.len(),
        out.mach_cfg.prologue.total_frame_size,
        cfg.leak_model.to_lean(),
        analyze_leak_events(&out.l1_fn).ct_admissible(),
        out.cutpoints.cutpoints,
    );
    let _ = writeln!(s, "set_option autoImplicit false");
    let _ = writeln!(s, "set_option linter.unusedVariables false");
    let rec = auto_max_rec_depth_for_fn(out.l1_fn.blocks.len(), max_block_ops(&out.l1_fn));
    if !rec.is_empty() {
        let _ = write!(s, "{rec}");
    }
    let _ = writeln!(s, "\nnamespace {}\n", cfg.namespace);
    let _ = writeln!(s, "open ProofLib.V4 ProofLib.V4.L1 {}\n", cfg.arch_namespace);

    emit_cert1_meta_defs(&mut s, out, cfg);

    let _ = writeln!(
        s,
        concat!(
            "/-- Static well-formedness check (`V4Fn.wf`) for `{}_l1`. -/\n",
            "public theorem {}_l1_wf :\n",
            "    {}_l1.wf {} {}_callConvs.sigOf = true := by\n",
            "  decide\n"
        ),
        cfg.fn_ident, cfg.fn_ident, cfg.fn_ident, cfg.raw_table_expr, cfg.fn_ident,
    );
    let _ = writeln!(
        s,
        concat!(
            "/-- Single-file Cert 1 structural check (`checkL0L1`) for `{}` under `LeakModel {}`. -/\n",
            "public theorem {}_cert1_structural_ok :\n",
            "    checkL0L1 {}_structuralCheck {}_l0 {}_l1 = true := by\n",
            "  decide\n"
        ),
        out.l1_fn.name,
        cfg.leak_model.to_lean(),
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
    );
    let _ = writeln!(
        s,
        concat!(
            "/-- Lifted `L0L1BlocksOk` witness for `{}` (plugs into `l0ToL1_sound_of_blocks_*`). -/\n",
            "public theorem {}_cert1_blocks_ok :\n",
            "    L0L1BlocksOk {}_structuralCheck {}_l0 {}_l1 :=\n",
            "  l0L1BlocksOk_of_check {}_structuralCheck {}_l0 {}_l1 {}_cert1_structural_ok\n"
        ),
        out.l1_fn.name,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
    );
    if cfg.emit_arm64_cert1 && out.semantic_cert1_checkable {
        let _ = writeln!(
            s,
            concat!(
                "/-- Semantic AArch64 Cert 1 check (`arm64CheckData`) for `{}` under `LeakModel {}`. -/\n",
                "public theorem {}_cert1_arm64_ok :\n",
                "    checkL0L1 {}_arm64Check {}_l0_instrs {}_l1 = true := by\n",
                "  decide\n"
            ),
            out.l1_fn.name,
            cfg.leak_model.to_lean(),
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
        );
        let _ = writeln!(
            s,
            concat!(
                "/-- Lifted semantic `L0L1BlocksOk` witness for `{}` (plugs into `arm64_l0ToL1_sound_of_blocks_*`). -/\n",
                "public theorem {}_cert1_arm64_blocks_ok :\n",
                "    L0L1BlocksOk {}_arm64Check {}_l0_instrs {}_l1 :=\n",
                "  l0L1BlocksOk_of_check {}_arm64Check {}_l0_instrs {}_l1 {}_cert1_arm64_ok\n"
            ),
            out.l1_fn.name,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
        );
    }
    let _ = writeln!(s, "end {}", cfg.namespace);
    s
}

/// Emit sharded Cert 1 (`Meta` + `Shard0..Shard(k-1)` + `Top`) using instruction-weighted
/// balanced block partitioning and a balanced `ListForall2.append_zipIdx` proof tree.
pub fn emit_cert1_sharded<Insn, Loc>(
    out: &V4LiftOutput<Insn, Loc>,
    cfg: &V4EmitConfig,
) -> ShardedLeanBundle {
    let weights: Vec<usize> = out
        .mach_cfg
        .blocks
        .iter()
        .map(|b| b.insns.len() + 1)
        .collect();
    let shard_blocks = partition_blocks_balanced(&weights, cfg.cert1_shards);

    let use_narrow_arm64 =
        cfg.wf_from_shards && !cfg.emit_arm64_cert1 && cfg.arch_module == "ProofLib.Arm64.V4";
    // 1. Meta module: shared L0 MachCFG + PrologueShape + CallConvTable + L1 V4Fn.
    let mut meta = String::new();
    let _ = writeln!(meta, "{APACHE_LEAN_HEADER}\nmodule\n");
    let _ = writeln!(meta, "public import ProofLib.Core.V4.Core.IR");
    let _ = writeln!(meta, "public import ProofLib.Core.V4.Core.CallConv");
    let _ = writeln!(meta, "public import ProofLib.Core.V4.L1.Cert1");
    if use_narrow_arm64 {
        let _ = writeln!(meta, "public import ProofLib.Arm64.V4.Arm64Loc");
        let _ = writeln!(meta, "public import ProofLib.Arm64.V4.Arm64Raw");
        let _ = writeln!(meta, "public import ProofLib.Arm64.V4.Arm64CallConv");
    } else {
        let _ = writeln!(meta, "public import {}", cfg.arch_module);
    }
    let _ = writeln!(
        meta,
        "\n/-!\n# ProofLib V4 Cert 1 Meta (`L0 + L1` Data) for `{}` ({} shards)\n-/\n",
        out.l1_fn.name,
        shard_blocks.len()
    );
    let _ = writeln!(meta, "set_option autoImplicit false");
    let _ = writeln!(meta, "set_option linter.unusedVariables false");
    let rec = if cfg.wf_from_shards {
        let total_ops: usize = out.l1_fn.blocks.iter().map(|b| b.stmts.len()).sum();
        let depth = (out.l1_fn.blocks.len() * 16)
            .max(max_block_ops(&out.l1_fn) * 32)
            .max(total_ops * 8)
            .max(4096);
        format!("set_option maxRecDepth {depth}\n")
    } else {
        auto_max_rec_depth_for_fn(out.l1_fn.blocks.len(), max_block_ops(&out.l1_fn))
    };
    if !rec.is_empty() {
        let _ = write!(meta, "{rec}");
    }
    let _ = writeln!(meta, "\nnamespace {}\n", cfg.namespace);
    let _ = writeln!(
        meta,
        "open ProofLib.V4 ProofLib.V4.L1 {}\n",
        cfg.arch_namespace
    );
    emit_cert1_meta_defs(&mut meta, out, cfg);
    let _ = writeln!(meta, "end {}", cfg.namespace);

    // 2. Per-shard verification modules (`checkL0L1Slice` + `l0L1Slice_ok` over contiguous slice).
    let mut shards = Vec::with_capacity(shard_blocks.len());
    let mut shard_entries: Vec<(usize, String)> = Vec::with_capacity(shard_blocks.len());
    let mut arm64_shard_entries: Vec<(usize, String)> = Vec::with_capacity(shard_blocks.len());
    let emit_arm64_shards = cfg.emit_arm64_cert1 && out.semantic_cert1_checkable;

    for (si, idxs) in shard_blocks.iter().enumerate() {
        let start = *idxs.first().unwrap_or(&0);
        let count = idxs.len();
        let ok_name = format!("{}_cert1_shard{}_ok", cfg.fn_ident, si);
        let thm_name = format!("{}_cert1_shard{}", cfg.fn_ident, si);
        shard_entries.push((start, thm_name.clone()));
        let arm64_ok_name = format!("{}_cert1_arm64_shard{}_ok", cfg.fn_ident, si);
        let arm64_thm_name = format!("{}_cert1_arm64_shard{}", cfg.fn_ident, si);
        if emit_arm64_shards {
            arm64_shard_entries.push((start, arm64_thm_name.clone()));
        }

        let mut shard = String::new();
        let _ = writeln!(shard, "{APACHE_LEAN_HEADER}\nmodule\n");
        let _ = writeln!(shard, "public import ProofLib.Core.V4.L1.Cert1");
        let _ = writeln!(shard, "public import {}.Meta", cfg.cert1_module_prefix);
        let _ = writeln!(
            shard,
            "\n/-!\n# ProofLib V4 Cert 1 Shard {} (blocks {}..{}) for `{}`\n-/\n",
            si,
            start,
            start + count,
            out.l1_fn.name
        );
        let _ = writeln!(shard, "set_option autoImplicit false");
        let _ = writeln!(shard, "set_option linter.unusedVariables false");
        let rec = auto_max_rec_depth_for_fn(out.l1_fn.blocks.len(), max_block_ops(&out.l1_fn));
        if !rec.is_empty() {
            let _ = write!(shard, "{rec}");
        }
        let _ = writeln!(shard);
        let _ = writeln!(shard, "namespace {}\n", cfg.namespace);
        let _ = writeln!(shard, "open ProofLib.V4 ProofLib.V4.L1\n");
        let decide_tac = if cfg.wf_from_shards {
            "decide +kernel"
        } else {
            "decide"
        };
        let _ = writeln!(
            shard,
            concat!(
                "public theorem {} :\n",
                "    checkL0L1Slice {}_structuralCheck {}_l0 {}_l1 {} {} = true := by\n",
                "  {}\n"
            ),
            ok_name, cfg.fn_ident, cfg.fn_ident, cfg.fn_ident, start, count, decide_tac,
        );
        let _ = writeln!(
            shard,
            concat!(
                "public theorem {} :\n",
                "    ListForall2\n",
                "      (fun p blk => {}_structuralCheck.checkBlock {}_l0 {}_l1 p.2 p.1 blk = true)\n",
                "      ((({}_l0.blocks.drop {}).take {}).zipIdx {})\n",
                "      (({}_l1.blocks.drop {}).take {}) :=\n",
                "  l0L1Slice_ok {}_structuralCheck {}_l0 {}_l1 {} {} {}\n"
            ),
            thm_name,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            start,
            count,
            start,
            cfg.fn_ident,
            start,
            count,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            start,
            count,
            ok_name,
        );
        if emit_arm64_shards {
            let _ = writeln!(
                shard,
                concat!(
                    "public theorem {} :\n",
                    "    checkL0L1Slice {}_arm64Check {}_l0_instrs {}_l1 {} {} = true := by\n",
                    "  {}\n"
                ),
                arm64_ok_name,
                cfg.fn_ident,
                cfg.fn_ident,
                cfg.fn_ident,
                start,
                count,
                decide_tac,
            );
            let _ = writeln!(
                shard,
                concat!(
                    "public theorem {} :\n",
                    "    ListForall2\n",
                    "      (fun p blk => {}_arm64Check.checkBlock {}_l0_instrs {}_l1 p.2 p.1 blk = true)\n",
                    "      ((({}_l0_instrs.blocks.drop {}).take {}).zipIdx {})\n",
                    "      (({}_l1.blocks.drop {}).take {}) :=\n",
                    "  l0L1Slice_ok {}_arm64Check {}_l0_instrs {}_l1 {} {} {}\n"
                ),
                arm64_thm_name,
                cfg.fn_ident,
                cfg.fn_ident,
                cfg.fn_ident,
                cfg.fn_ident,
                start,
                count,
                start,
                cfg.fn_ident,
                start,
                count,
                cfg.fn_ident,
                cfg.fn_ident,
                cfg.fn_ident,
                start,
                count,
                arm64_ok_name,
            );
        }
        let _ = writeln!(shard, "end {}", cfg.namespace);
        shards.push(shard);
    }

    // 3. Top module combining private shard imports in a balanced `ListForall2.append_zipIdx` tree.
    let mut top = String::new();
    let _ = writeln!(top, "{APACHE_LEAN_HEADER}\nmodule\n");
    let _ = writeln!(top, "public import ProofLib.Core.V4.Core.IR");
    let _ = writeln!(top, "public import ProofLib.Core.V4.L1.Cert1");
    if use_narrow_arm64 {
        let _ = writeln!(top, "public import ProofLib.Arm64.V4.Arm64Loc");
        let _ = writeln!(top, "public import ProofLib.Arm64.V4.Arm64Raw");
        let _ = writeln!(top, "public import ProofLib.Arm64.V4.Arm64CallConv");
    } else {
        let _ = writeln!(top, "public import {}", cfg.arch_module);
    }
    let _ = writeln!(top, "public import {}.Meta", cfg.cert1_module_prefix);
    for si in 0..shard_blocks.len() {
        let _ = writeln!(top, "import {}.Shard{}", cfg.cert1_module_prefix, si);
    }
    let _ = writeln!(
        top,
        "\n/-!\n# ProofLib V4 Cert 1 Top (`L0 -> L1` Composed Shards) for `{}`\n-/\n",
        out.l1_fn.name
    );
    let _ = writeln!(top, "set_option autoImplicit false");
    let _ = writeln!(top, "set_option linter.unusedVariables false");
    let rec = auto_max_rec_depth_for_fn(out.l1_fn.blocks.len(), max_block_ops(&out.l1_fn));
    if !rec.is_empty() {
        let _ = write!(top, "{rec}");
    }
    let _ = writeln!(top);
    let _ = writeln!(top, "namespace {}\n", cfg.namespace);
    let _ = writeln!(
        top,
        "open ProofLib.V4 ProofLib.V4.L1 {}\n",
        cfg.arch_namespace
    );
    let tree = fold_forall2_zipidx_shards(&shard_entries);
    let _ = writeln!(
        top,
        concat!(
            "/-- Balanced `ListForall2.append_zipIdx` shard composition for `{}`. -/\n",
            "public theorem {}_cert1_shards_ok :\n",
            "    L0L1BlocksOk {}_structuralCheck {}_l0 {}_l1 :=\n",
            "  {}\n"
        ),
        out.l1_fn.name, cfg.fn_ident, cfg.fn_ident, cfg.fn_ident, cfg.fn_ident, tree,
    );
    if emit_arm64_shards {
        let arm64_tree = fold_forall2_zipidx_shards(&arm64_shard_entries);
        let _ = writeln!(
            top,
            concat!(
                "/-- Balanced semantic `Arm64Cert1` `ListForall2.append_zipIdx` shard composition for `{}`. -/\n",
                "public theorem {}_cert1_arm64_shards_ok :\n",
                "    L0L1BlocksOk {}_arm64Check {}_l0_instrs {}_l1 :=\n",
                "  {}\n"
            ),
            out.l1_fn.name, cfg.fn_ident, cfg.fn_ident, cfg.fn_ident, cfg.fn_ident, arm64_tree,
        );
    }
    if cfg.wf_from_shards {
        let _ = writeln!(
            top,
            concat!(
                "private theorem {}_all_of_forall2_right {{α β : Type _}} {{R : α → β → Prop}} {{p : β → Bool}}\n",
                "    {{xs : List α}} {{ys : List β}} (h : ListForall2 R xs ys)\n",
                "    (hp : ∀ a b, R a b → p b = true) : ys.all p = true := by\n",
                "  induction h with\n",
                "  | nil => rfl\n",
                "  | cons hr _ ih => simp [hp _ _ hr, ih]\n\n",
                "/-- Static well-formedness check (`V4Fn.wf`) for `{}_l1`, derived in O(1) from shards. -/\n",
                "public theorem {}_l1_wf :\n",
                "    {}_l1.wf {} {}_callConvs.sigOf = true := by\n",
                "  have hHead : (match {}_callConvs.sigOf {}_l1.cc, {}_l1.blocks[{}_l1.entry]? with\n",
                "    | some (entryArgTys, _), some entryBlk =>\n",
                "        entryBlk.params == entryArgTys && {}_l1.allocas.all (fun a => decide (0 < a.align))\n",
                "    | _, _ => false) = true := by decide\n",
                "  unfold V4Fn.wf\n",
                "  split at hHead\n",
                "  · rename_i entryArgTys fnRetTys entryBlk heq1 heq2\n",
                "    simp only [heq1, heq2, Bool.and_eq_true] at hHead ⊢\n",
                "    refine ⟨hHead, {}_all_of_forall2_right {}_cert1_shards_ok (fun p blk h => ?_)⟩\n",
                "    have h2 := (Bool.and_eq_true _ _ |>.mp h).2\n",
                "    simpa [heq1] using h2\n",
                "  · cases hHead\n"
            ),
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.raw_table_expr,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident,
        );
    } else {
        let _ = writeln!(
            top,
            concat!(
                "/-- Static well-formedness check (`V4Fn.wf`) for `{}_l1`. -/\n",
                "public theorem {}_l1_wf :\n",
                "    {}_l1.wf {} {}_callConvs.sigOf = true := by\n",
                "  decide\n"
            ),
            cfg.fn_ident, cfg.fn_ident, cfg.fn_ident, cfg.raw_table_expr, cfg.fn_ident,
        );
    }
    let _ = writeln!(top, "end {}", cfg.namespace);

    ShardedLeanBundle { meta, shards, top }
}

/// Emit Cert 2 (`L2` canonical `V4Fn` + `V4Fn.wf` + `FnRefines` scaffolding + legible `OriginMem` hints).
pub fn emit_cert2_composed(
    l1_fn: &V4Fn,
    l2_fn: &V4Fn,
    plan: &L2HintPlan,
    origins: &OriginHints,
    cfg: &V4EmitConfig,
) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "{APACHE_LEAN_HEADER}\nmodule\n");
    let _ = writeln!(s, "public import ProofLib.Core.V4.Core.IR");
    let _ = writeln!(s, "public import ProofLib.Core.V4.Core.CallConv");
    let _ = writeln!(s, "public import ProofLib.Core.V4.WP.Refinement");
    let _ = writeln!(s, "public import ProofLib.Core.V4.Shallow.Origins");
    let _ = writeln!(s, "public import {}", cfg.arch_module);
    let _ = writeln!(s, "public import {}", cfg.cert1_module_prefix);
    let _ = writeln!(
        s,
        "\n/-!\n# ProofLib V4 Cert 2 (`L1 -> L2` Composed Raising) for `{}`\n\
         \n\
         Auto-generated deterministically by `tools/vdec`.\n\
         - `LeakModel`: `{}` (store-coalesce enabled: {}, total rewrites: {}).\n\
         - Shallow `OriginMem` hints: {} origin(s), {} access(es), flat-fallback={}.\n\
         -/\n",
        l2_fn.name,
        plan.leak_model.to_lean(),
        plan.store_coalesce_enabled,
        plan.total_rewrites,
        origins.origins.len(),
        origins.accesses.len(),
        origins.needs_flat_fallback,
    );
    let _ = writeln!(s, "set_option autoImplicit false");
    let _ = writeln!(s, "set_option linter.unusedVariables false");
    let rec = auto_max_rec_depth_for_fn(l2_fn.blocks.len(), max_block_ops(l2_fn));
    if !rec.is_empty() {
        let _ = write!(s, "{rec}");
    }
    let _ = writeln!(s);
    let _ = writeln!(s, "namespace {}\n", cfg.namespace);
    let _ = writeln!(
        s,
        "open ProofLib.V4 ProofLib.V4.Shallow {}\n",
        cfg.arch_namespace
    );

    emit_v4_fn(&mut s, l2_fn, &format!("{}_l2", cfg.fn_ident));
    emit_l2_plan_metadata(&mut s, plan, &cfg.fn_ident);
    emit_origin_hints_doc(&mut s, origins, &cfg.fn_ident);

    let _ = writeln!(
        s,
        concat!(
            "/-- Static well-formedness check (`V4Fn.wf`) for `{}_l2`. -/\n",
            "public theorem {}_l2_wf :\n",
            "    {}_l2.wf {} {}_callConvs.sigOf = true := by\n",
            "  decide\n"
        ),
        cfg.fn_ident, cfg.fn_ident, cfg.fn_ident, cfg.raw_table_expr, cfg.fn_ident,
    );
    let _ = writeln!(
        s,
        concat!(
            "/-- Leakage- and context-preserving `L1 -> L2` refinement target (`FnRefines`). -/\n",
            "@[expose] public def {}_L1ToL2Refines (ctx : {})\n",
            "    (hPers : {}.logic.Persistent ctx) : Prop :=\n",
            "  FnRefines {} {} ctx hPers {}_l2 {}_l1\n"
        ),
        cfg.fn_ident,
        cfg.prop_type,
        cfg.arch_instance,
        cfg.arch_instance,
        plan.leak_model.to_lean(),
        cfg.fn_ident,
        cfg.fn_ident,
    );
    if l1_fn == l2_fn {
        let _ = writeln!(
            s,
            concat!(
                "/-- Reflexive `L1 -> L2` refinement witness (no L2 rewrites needed). -/\n",
                "public theorem {}_l1ToL2_refines (ctx : {})\n",
                "    (hPers : {}.logic.Persistent ctx) :\n",
                "    {}_L1ToL2Refines ctx hPers :=\n",
                "  FnRefines.refl {} {} ctx hPers {}_l1\n"
            ),
            cfg.fn_ident,
            cfg.prop_type,
            cfg.arch_instance,
            cfg.fn_ident,
            cfg.arch_instance,
            plan.leak_model.to_lean(),
            cfg.fn_ident,
        );
    }
    let _ = writeln!(s, "end {}", cfg.namespace);
    s
}

fn emit_cert1_meta_defs<Insn, Loc>(
    out: &mut String,
    lift: &V4LiftOutput<Insn, Loc>,
    cfg: &V4EmitConfig,
) {
    let fn_ident = &cfg.fn_ident;
    let _ = writeln!(
        out,
        "/-- Certificate schema metadata (`v4ContractVersion`, 2-certificate budget, `LeakModel`). -/"
    );
    let _ = writeln!(
        out,
        "@[expose] public def {}_certSchema : CertSchema := {{\n  leakModel := {}\n}}\n",
        fn_ident,
        cfg.leak_model.to_lean()
    );

    emit_l0_mach_cfg(out, lift, cfg);
    emit_prologue_shape(out, lift, cfg);
    emit_call_conv_table(out, &lift.l1_fn.call_convs, cfg);
    emit_v4_fn(out, &lift.l1_fn, &format!("{}_l1", fn_ident));
    emit_structural_check_data(out, cfg);
    if cfg.emit_arm64_cert1 {
        emit_arm64_cert1_defs(out, lift, cfg);
    }
}

fn emit_l0_mach_cfg<Insn, Loc>(
    out: &mut String,
    lift: &V4LiftOutput<Insn, Loc>,
    cfg: &V4EmitConfig,
) {
    let blk_idx: BTreeMap<BlockId, usize> = lift
        .mach_cfg
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let entry = blk_idx.get(&lift.mach_cfg.entry).copied().unwrap_or(0);

    let _ = writeln!(out, "/-- Plain decoded `L0` `MachCFG` (total decode). -/");
    let _ = writeln!(
        out,
        "@[expose] public def {}_l0 : MachCFG ({}) := {{",
        cfg.fn_ident, cfg.insn_type
    );
    let _ = writeln!(out, "  entry := {},", entry);
    let _ = writeln!(out, "  blocks := [");
    for (bi, blk) in lift.mach_cfg.blocks.iter().enumerate() {
        let insns_str = lift
            .mach_block_insns_lean
            .get(bi)
            .map(|xs| xs.join(", "))
            .unwrap_or_default();
        let pcs: Vec<String> = blk
            .static_pcs
            .iter()
            .map(|p| format!("0x{:x}#64", p))
            .collect();
        let _ = writeln!(
            out,
            "    {{ addr := 0x{:x}#64,\n      insns := [{}],\n      staticPcs := [{}] }},",
            blk.start_off,
            insns_str,
            pcs.join(", "),
        );
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "}}\n");
}

fn emit_prologue_shape<Insn, Loc>(
    out: &mut String,
    lift: &V4LiftOutput<Insn, Loc>,
    cfg: &V4EmitConfig,
) {
    let p = &lift.mach_cfg.prologue;
    let _ = writeln!(
        out,
        "/-- Multi-SP-adjust prologue shape (`ProofLib.V4.PrologueShape`). -/"
    );
    let _ = writeln!(
        out,
        "@[expose] public def {}_prologue : PrologueShape := {{",
        cfg.fn_ident
    );
    let steps: Vec<String> = p
        .sp_adjusts
        .iter()
        .map(|s| format!("{{ insnOffset := {}, delta := ({}) }}", s.insn_offset, s.delta))
        .collect();
    let _ = writeln!(out, "  spAdjusts := [{}],", steps.join(", "));
    let _ = writeln!(out, "  totalFrameBytes := {}", p.total_frame_size);
    let _ = writeln!(out, "}}\n");

    let all_neg = p.sp_adjusts.iter().all(|s| s.delta < 0);
    let strictly_inc = p
        .sp_adjusts
        .windows(2)
        .all(|w| w[0].insn_offset < w[1].insn_offset);
    if let Some(validator) = &cfg.prologue_validator
        && all_neg
        && strictly_inc
        && p.total_frame_size.is_multiple_of(16)
    {
        let _ = writeln!(
            out,
            concat!(
                "/-- Kernel-checked prologue alignment and negative-delta validation. -/\n",
                "public theorem {}_prologue_valid :\n",
                "    {} {}_prologue = true := by\n",
                "  decide\n"
            ),
            cfg.fn_ident, validator, cfg.fn_ident,
        );
    }
}

fn emit_call_conv_table(out: &mut String, ccs: &[CallConvSpec], cfg: &V4EmitConfig) {
    let fn_ident = &cfg.fn_ident;
    let _ = writeln!(
        out,
        "/-- Data-driven `CallConv` entries for `{}` (`ProofLib.V4.CallConv`). -/",
        fn_ident
    );
    let _ = writeln!(
        out,
        "@[expose] public def {}_callConvEntries : List (CallConvId × CallConv {}) := [",
        fn_ident, cfg.loc_type
    );
    for cc in ccs {
        let args: Vec<String> = cc
            .arg_locs
            .iter()
            .map(|l| format!("{}{}", cfg.loc_prefix, l))
            .collect();
        let rets: Vec<String> = cc
            .ret_locs
            .iter()
            .map(|l| format!("{}{}", cfg.loc_prefix, l))
            .collect();
        let pres: Vec<String> = cc
            .preserved_locs
            .iter()
            .map(|l| format!("{}{}", cfg.loc_prefix, l))
            .collect();
        let arg_tys: Vec<String> = cc.arg_tys.iter().map(|t| t.to_lean()).collect();
        let ret_tys: Vec<String> = cc.ret_tys.iter().map(|t| t.to_lean()).collect();
        let _ = writeln!(
            out,
            concat!(
                "  ({}, {{\n",
                "    argLocs := [{}],\n",
                "    retLocs := [{}],\n",
                "    preservedLocs := [{}],\n",
                "    argTys := [{}],\n",
                "    retTys := [{}],\n",
                "    stackAlign := {},\n",
                "    callerReturnSlot := {}\n",
                "  }}),"
            ),
            cc.id,
            args.join(", "),
            rets.join(", "),
            pres.join(", "),
            arg_tys.join(", "),
            ret_tys.join(", "),
            cc.stack_align,
            cc.caller_return_slot,
        );
    }
    let _ = writeln!(out, "]\n");
    let _ = writeln!(
        out,
        "/-- Data-driven `CallConvTable` for `{}` (`CallConvTable.sigOf` feeds `V4Fn.wf`). -/",
        fn_ident
    );
    let _ = writeln!(
        out,
        concat!(
            "@[expose] public def {}_callConvs : CallConvTable {} :=\n",
            "  {{ lookup := fun id => ({}_callConvEntries.find? fun p => p.1 == id).map Prod.snd }}\n"
        ),
        fn_ident, cfg.loc_type, fn_ident,
    );
}

fn emit_structural_check_data(out: &mut String, cfg: &V4EmitConfig) {
    let fn_ident = &cfg.fn_ident;
    let _ = writeln!(
        out,
        concat!(
            "/-- Computable `L1CheckData` checking L0/L1 block alignment and per-block `V4Fn.wf`. -/\n",
            "@[expose] public def {}_structuralCheck : L1CheckData ({}) := {{\n",
            "  checkEntry := fun mcfg fn =>\n",
            "    mcfg.entry == fn.entry &&\n",
            "      mcfg.blocks.length == fn.blocks.length &&\n",
            "      fn.wf {} {}_callConvs.sigOf,\n",
            "  checkBlock := fun _ fn _ mb blk =>\n",
            "    mb.staticPcs.length == mb.insns.length &&\n",
            "      (({}_callConvs.sigOf fn.cc).map fun sig =>\n",
            "        checkBlockWf {} {}_callConvs.sigOf fn.allocas.length fn.blocks sig.2 blk).getD false\n",
            "}}\n"
        ),
        fn_ident,
        cfg.insn_type,
        cfg.raw_table_expr,
        fn_ident,
        fn_ident,
        cfg.raw_table_expr,
        fn_ident,
    );
}

fn format_saved_map_list(preserved_non_sp: &[String], spills: &[(String, i64)], loc_prefix: &str) -> String {
    format_saved_map_list_excluding(preserved_non_sp, spills, &[], loc_prefix)
}

fn format_saved_map_list_excluding(
    preserved_non_sp: &[String],
    spills: &[(String, i64)],
    excluded: &[(String, i64)],
    loc_prefix: &str,
) -> String {
    let entries: Vec<String> = preserved_non_sp
        .iter()
        .filter(|loc| !excluded.iter().any(|(l, _)| l == *loc))
        .map(|loc| {
            if let Some((_, off)) = spills.iter().find(|(l, _)| l == loc) {
                format!("({loc_prefix}{loc}, .spilled ({off}) .w64)")
            } else {
                format!("({loc_prefix}{loc}, .inReg)")
            }
        })
        .collect();
    format!("[{}]", entries.join(", "))
}

fn format_spill_slot_list(spills: &[SpillSlotDesc]) -> String {
    let entries: Vec<String> = spills
        .iter()
        .map(|s| {
            format!(
                "{{ slot := {}, offsetFromEntrySp := ({}), size := {} }}",
                s.slot, s.offset_from_entry_sp, s.size
            )
        })
        .collect();
    format!("[{}]", entries.join(", "))
}

fn emit_arm64_cert1_defs<Insn, Loc>(
    out: &mut String,
    lift: &V4LiftOutput<Insn, Loc>,
    cfg: &V4EmitConfig,
) {
    let fn_ident = &cfg.fn_ident;
    let _ = writeln!(
        out,
        concat!(
            "/-- Decoded `L0` `MachCFG _root_.Arm64.Instr` for semantic `Arm64Cert1` checking. -/\n",
            "@[expose] public def {}_l0_instrs : MachCFG _root_.Arm64.Instr := {{\n",
            "  entry := {}_l0.entry,\n",
            "  blocks := {}_l0.blocks.map fun mb =>\n",
            "    {{ addr := mb.addr,\n",
            "      insns := mb.insns.map fun w => (_root_.Arm64.decode w).getD .nop,\n",
            "      staticPcs := mb.staticPcs }}\n",
            "}}\n"
        ),
        fn_ident, fn_ident, fn_ident,
    );

    let preserved_non_sp: Vec<String> = lift
        .l1_fn
        .call_convs
        .first()
        .map(|cc| {
            cc.preserved_locs
                .iter()
                .filter(|l| l.as_str() != "sp")
                .cloned()
                .collect()
        })
        .unwrap_or_default();

    let all_sp_zero = lift.block_cert1_hints.iter().all(|h| h.sp_offset == 0);
    let all_saved_in_reg = lift
        .block_cert1_hints
        .iter()
        .all(|h| h.saved_spills.is_empty());
    let all_ret_in_reg = lift
        .block_cert1_hints
        .iter()
        .all(|h| h.ret_spilled.is_none());

    let _ = writeln!(
        out,
        "/-- Per-block `Arm64BlockHints` (`entryLocs`, `blkSpOff`, `blkSaved`, `blkRetState`) for `{}`. -/",
        fn_ident
    );
    let _ = writeln!(
        out,
        "@[expose] public def {}_hints : Arm64BlockHints := {{",
        fn_ident
    );
    let _ = writeln!(out, "  entryLocs := fun bid =>");
    let _ = writeln!(out, "    match bid with");
    for (bi, hint) in lift.block_cert1_hints.iter().enumerate() {
        let locs: Vec<String> = hint
            .entry_locs
            .iter()
            .map(|l| format!("{}{}", cfg.loc_prefix, l))
            .collect();
        let _ = writeln!(
            out,
            "    | {} => @LocMap.ofParams {} arm64LocDecEq [{}]",
            bi,
            cfg.loc_type,
            locs.join(", ")
        );
    }
    let _ = writeln!(out, "    | _ => [],");

    if all_sp_zero {
        let _ = writeln!(out, "  blkSpOff := fun _ => 0,");
    } else {
        let _ = writeln!(out, "  blkSpOff := fun bid =>");
        let _ = writeln!(out, "    match bid with");
        for (bi, hint) in lift.block_cert1_hints.iter().enumerate() {
            let _ = writeln!(out, "    | {} => ({})", bi, hint.sp_offset);
        }
        let _ = writeln!(out, "    | _ => 0,");
    }

    if all_saved_in_reg {
        let map_str = format_saved_map_list(&preserved_non_sp, &[], &cfg.loc_prefix);
        let _ = writeln!(out, "  blkSaved := fun _ => {},", map_str);
    } else {
        let _ = writeln!(out, "  blkSaved := fun bid =>");
        let _ = writeln!(out, "    match bid with");
        for (bi, hint) in lift.block_cert1_hints.iter().enumerate() {
            let map_str =
                format_saved_map_list(&preserved_non_sp, &hint.saved_spills, &cfg.loc_prefix);
            let _ = writeln!(out, "    | {} => {}", bi, map_str);
        }
        let default_map = format_saved_map_list(&preserved_non_sp, &[], &cfg.loc_prefix);
        let _ = writeln!(out, "    | _ => {},", default_map);
    }

    if all_ret_in_reg {
        let _ = writeln!(out, "  blkRetState := fun _ => .inReg,");
    } else {
        let _ = writeln!(out, "  blkRetState := fun bid =>");
        let _ = writeln!(out, "    match bid with");
        for (bi, hint) in lift.block_cert1_hints.iter().enumerate() {
            match hint.ret_spilled {
                None => {
                    let _ = writeln!(out, "    | {} => .inReg", bi);
                }
                Some(off) => {
                    let _ = writeln!(out, "    | {} => .spilled ({}) .w64", bi, off);
                }
            }
        }
        let _ = writeln!(out, "    | _ => .inReg,");
    }

    let all_spills_empty = lift.block_cert1_hints.iter().all(|h| h.spills.is_empty());
    let uniform_spills = lift
        .block_cert1_hints
        .first()
        .filter(|first| lift.block_cert1_hints.iter().all(|h| h.spills == first.spills));
    if all_spills_empty {
        let _ = writeln!(out, "  blkSpills := fun _ => []");
    } else if let Some(first) = uniform_spills {
        let _ = writeln!(
            out,
            "  blkSpills := fun _ => {}",
            format_spill_slot_list(&first.spills)
        );
    } else {
        let _ = writeln!(out, "  blkSpills := fun bid =>");
        let _ = writeln!(out, "    match bid with");
        for (bi, hint) in lift.block_cert1_hints.iter().enumerate() {
            let _ = writeln!(
                out,
                "    | {} => {}",
                bi,
                format_spill_slot_list(&hint.spills)
            );
        }
        let _ = writeln!(out, "    | _ => []");
    }
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(
        out,
        concat!(
            "/-- Semantic AArch64 `Arm64Cert1` block checker (`arm64CheckData`) for `{}`. -/\n",
            "@[expose] public def {}_arm64Check : L1CheckData _root_.Arm64.Instr :=\n",
            "  arm64CheckData {} {}_callConvs {}_hints {}_l0_instrs\n"
        ),
        fn_ident,
        fn_ident,
        cfg.leak_model.to_lean(),
        fn_ident,
        fn_ident,
        fn_ident,
    );
}

/// Format a [`V4Fn`] as a standalone Lean 4 `V4Fn` definition string using De Bruijn indices
/// matching `ProofLib/Core/V4/Core/IR.lean`.
pub fn format_v4_fn(fn_ir: &V4Fn, def_name: &str) -> String {
    let mut s = String::new();
    emit_v4_fn(&mut s, fn_ir, def_name);
    s
}

/// Format a [`V4Fn`] as a Lean 4 `V4Fn` literal matching `ProofLib/Core/V4/Core/IR.lean`
/// (De Bruijn `VarId` indexing, positional `BlockId`/`AllocaId`, `AllocaSlot` records).
pub fn emit_v4_fn(out: &mut String, fn_ir: &V4Fn, def_name: &str) {
    let blk_idx: BTreeMap<BlockId, usize> = fn_ir
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let alloca_idx: BTreeMap<AllocaId, usize> = fn_ir
        .allocas
        .iter()
        .enumerate()
        .map(|(i, a)| (a.id, i))
        .collect();
    let entry = blk_idx.get(&fn_ir.entry).copied().unwrap_or(0);

    let _ = writeln!(out, "@[expose] public def {} : V4Fn := {{", def_name);
    let _ = writeln!(out, "  cc := {},", fn_ir.cc);
    let _ = writeln!(out, "  entry := {},", entry);
    let allocas: Vec<String> = fn_ir
        .allocas
        .iter()
        .map(|a| format!("{{ size := {}, align := {} }}", a.size, a.align.max(1)))
        .collect();
    let _ = writeln!(out, "  allocas := [{}],", allocas.join(", "));
    let _ = writeln!(out, "  blocks := [");
    for blk in &fn_ir.blocks {
        emit_v4_block(out, blk, &blk_idx, &alloca_idx);
    }
    let _ = writeln!(out, "  ]");
    let _ = writeln!(out, "}}\n");
}

fn debruijn(stack: &[VarId], v: VarId) -> usize {
    let pos = stack
        .iter()
        .rposition(|&x| x == v)
        .unwrap_or_else(|| panic!("SSA variable v{} not in scope during V4 emission", v));
    stack.len() - 1 - pos
}

fn emit_v4_block(
    out: &mut String,
    blk: &V4Block,
    blk_idx: &BTreeMap<BlockId, usize>,
    alloca_idx: &BTreeMap<AllocaId, usize>,
) {
    let param_tys: Vec<String> = blk.params.iter().map(|(_, ty)| ty.to_lean()).collect();
    // Bottom-to-top SSA value stack matching Lean's `tenv := blk.params.reverse`
    // and `tenv' := resTys.reverse ++ tenv`: newest variable sits at `stack.last()` (De Bruijn 0).
    let mut stack: Vec<VarId> = blk.params.iter().map(|&(v, _)| v).collect();

    let _ = writeln!(out, "    {{ params := [{}],", param_tys.join(", "));
    let _ = writeln!(out, "      ops := [");
    for stmt in &blk.stmts {
        let _ = writeln!(out, "        {},", fmt_op(&stmt.op, &stack, alloca_idx));
        for &(dv, _) in &stmt.dsts {
            stack.push(dv);
        }
    }
    let _ = writeln!(out, "      ],");
    let _ = writeln!(
        out,
        "      term := {} }},",
        fmt_term(&blk.term, &stack, blk_idx)
    );
}

fn fmt_db_vars(vars: &[VarId], stack: &[VarId]) -> String {
    vars.iter()
        .map(|&v| debruijn(stack, v).to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

fn fmt_pure_op(op: &CorePureOp, alloca_idx: &BTreeMap<AllocaId, usize>) -> String {
    match *op {
        CorePureOp::AllocaAddr { slot, off } => {
            let mapped = alloca_idx.get(&slot).copied().unwrap_or(slot as usize);
            format!("(.allocaAddr {} ({}))", mapped, off)
        }
        _ => op.to_lean(),
    }
}

fn fmt_op(op: &Op, stack: &[VarId], alloca_idx: &BTreeMap<AllocaId, usize>) -> String {
    let db = |v: VarId| debruijn(stack, v);
    match op {
        Op::Pure { op, args } => format!(
            "Op.pure {} [{}]",
            fmt_pure_op(op, alloca_idx),
            fmt_db_vars(args, stack)
        ),
        Op::Undef(ty) => format!("Op.undef {}", ty.to_lean()),
        Op::Assert { cond } => format!("Op.assert {}", db(*cond)),
        Op::Load { w, addr } => format!("Op.load {} {}", w.to_lean(), db(*addr)),
        Op::Store { w, addr, val } => {
            format!("Op.store {} {} {}", w.to_lean(), db(*addr), db(*val))
        }
        Op::LoadAtm { w, order, addr } => {
            format!("Op.loadAtm {} {} {}", w.to_lean(), order.to_lean(), db(*addr))
        }
        Op::StoreAtm {
            w,
            order,
            addr,
            val,
        } => format!(
            "Op.storeAtm {} {} {} {}",
            w.to_lean(),
            order.to_lean(),
            db(*addr),
            db(*val)
        ),
        Op::RmwAtm {
            op,
            w,
            order,
            addr,
            val,
        } => format!(
            "Op.rmwAtm {} {} {} {} {}",
            op.to_lean(),
            w.to_lean(),
            order.to_lean(),
            db(*addr),
            db(*val)
        ),
        Op::CasAtm {
            w,
            order,
            fail_order,
            addr,
            expected,
            desired,
        } => format!(
            "Op.casAtm {} {} {} {} {} {}",
            w.to_lean(),
            order.to_lean(),
            fail_order.to_lean(),
            db(*addr),
            db(*expected),
            db(*desired)
        ),
        Op::StoreExcl {
            w,
            order,
            addr,
            val,
        } => format!(
            "Op.storeExcl {} {} {} {}",
            w.to_lean(),
            order.to_lean(),
            db(*addr),
            db(*val)
        ),
        Op::Call { sym, cc, args } => {
            format!("Op.call {} {} [{}]", sym, cc, fmt_db_vars(args, stack))
        }
        Op::CallInd { target, cc, args } => {
            format!(
                "Op.callInd {} {} [{}]",
                db(*target),
                cc,
                fmt_db_vars(args, stack)
            )
        }
        Op::Syscall { nr, args } => {
            format!("Op.syscall {} [{}]", db(*nr), fmt_db_vars(args, stack))
        }
        Op::IsaRaw { id, args } => {
            format!("Op.isaRaw {} [{}]", id, fmt_db_vars(args, stack))
        }
    }
}

fn fmt_term(term: &Term, stack: &[VarId], blk_idx: &BTreeMap<BlockId, usize>) -> String {
    let db = |v: VarId| debruijn(stack, v);
    let b = |id: BlockId| blk_idx.get(&id).copied().unwrap_or(id as usize);
    match term {
        Term::Br { target, args } => format!("Term.br {} [{}]", b(*target), fmt_db_vars(args, stack)),
        Term::CondBr {
            cond,
            then_blk,
            then_args,
            else_blk,
            else_args,
        } => format!(
            "Term.condBr {} {} [{}] {} [{}]",
            db(*cond),
            b(*then_blk),
            fmt_db_vars(then_args, stack),
            b(*else_blk),
            fmt_db_vars(else_args, stack)
        ),
        Term::Switch { idx, arms } => {
            let arm_strs: Vec<String> = arms
                .iter()
                .map(|(t, a)| format!("({}, [{}])", b(*t), fmt_db_vars(a, stack)))
                .collect();
            format!("Term.switch {} [{}] none", db(*idx), arm_strs.join(", "))
        }
        Term::Ret { vals } => format!("Term.ret [{}]", fmt_db_vars(vals, stack)),
        Term::TailCall { sym, cc, args } => {
            format!("Term.tailCall {} {} [{}]", sym, cc, fmt_db_vars(args, stack))
        }
        Term::TailCallInd { target, cc, args } => {
            format!(
                "Term.tailCallInd {} {} [{}]",
                db(*target),
                cc,
                fmt_db_vars(args, stack)
            )
        }
        Term::Unreachable => "Term.unreachable".to_string(),
    }
}

fn emit_l2_plan_metadata(out: &mut String, plan: &L2HintPlan, fn_ident: &str) {
    let _ = writeln!(
        out,
        concat!(
            "/-- Cert 2 raising schema (`LeakModel`, 2-certificate budget). -/\n",
            "@[expose] public def {}_l2Schema : CertSchema := {{\n",
            "  leakModel := {}\n",
            "}}\n"
        ),
        fn_ident,
        plan.leak_model.to_lean(),
    );
    let steps: Vec<String> = plan
        .passes
        .iter()
        .map(|p| format!("(\"{}\", {})", p.pass.to_lean().trim_start_matches('.'), p.rewrites))
        .collect();
    let _ = writeln!(
        out,
        concat!(
            "/-- Recorded L2 raising pass rewrite counts (storeCoalesceEnabled = {}). -/\n",
            "@[expose] public def {}_l2Passes : List (String × Nat) := [{}]\n"
        ),
        plan.store_coalesce_enabled,
        fn_ident,
        steps.join(", "),
    );
}

fn emit_origin_hints_doc(out: &mut String, hints: &OriginHints, fn_ident: &str) {
    let _ = writeln!(
        out,
        "/-- Legible `OriginMem` hints for `{}` (untrusted; checked against `Resolves`/`InstOk`).\n\
         Origins ({}):",
        fn_ident,
        hints.origins.len()
    );
    for o in &hints.origins {
        let len_str = o
            .known_len
            .map(|l| format!("len={}B", l))
            .unwrap_or_else(|| "len=symbolic".to_string());
        let _ = writeln!(
            out,
            "  - origin #{} `{}` ({}, {}, publicBase={})",
            o.id,
            o.name,
            o.kind.to_lean(),
            len_str,
            o.is_public_base
        );
    }
    if !hints.accesses.is_empty() {
        let _ = writeln!(out, "Memory accesses ({}):", hints.accesses.len());
        for a in &hints.accesses {
            let rw = if a.is_write { "store" } else { "load" };
            let target = a
                .slice
                .as_ref()
                .map(|s| s.legible_expr.as_str())
                .unwrap_or("<flat-fallback>");
            let _ = writeln!(
                out,
                "  - b{}.s{} {} {} via v{} -> {}{}",
                a.blk,
                a.stmt_idx,
                rw,
                a.width.to_lean(),
                a.addr_var,
                target,
                if a.fallback_flat { " [flat]" } else { "" }
            );
        }
    }
    if !hints.call_sites.is_empty() {
        let _ = writeln!(out, "Call-site origin slices ({}):", hints.call_sites.len());
        for c in &hints.call_sites {
            let callee = c.callee.as_deref().unwrap_or("<indirect>");
            let slices: Vec<String> = c
                .arg_slices
                .iter()
                .map(|(ai, s)| format!("arg{}={}", ai, s.legible_expr))
                .collect();
            let _ = writeln!(
                out,
                "  - b{}.s{} call `{}` ({}){}",
                c.blk,
                c.stmt_idx,
                callee,
                slices.join(", "),
                if c.has_same_origin_args {
                    " [same-origin-args]"
                } else {
                    ""
                }
            );
        }
    }
    let _ = writeln!(out, "-/");
    let _ = writeln!(
        out,
        "@[expose] public def {}_originHints : List (OriginId × String × Kind × Option Nat × Bool) := [",
        fn_ident
    );
    for o in &hints.origins {
        let kind_lean = match o.kind {
            OriginKind::Mut => "Kind.mut",
            OriginKind::Immut => "Kind.immut .discarded",
        };
        let len_lean = match o.known_len {
            Some(n) => format!("some {}", n),
            None => "none".to_string(),
        };
        let _ = writeln!(
            out,
            "  ({}, \"{}\", {}, {}, {}),",
            o.id, o.name, kind_lean, len_lean, o.is_public_base
        );
    }
    let _ = writeln!(out, "]\n");
}

/// Configuration for placement-generic AArch64 `Arm64AtomBridge` Lean 4 emission
/// (`checkArm64Atom` + `arm64AtomBridge_abiLowerSoundTermTpidr[_syms]` + optional L2 `raiseFn`).
#[derive(Debug, Clone)]
pub struct AtomBridgeEmitConfig {
    /// Lean namespace wrapping emitted declarations (e.g. `CaseStudies.UbpfJit.Generated.SzV4`).
    pub namespace: String,
    /// Lean identifier prefix for emitted declarations (e.g. `sz`).
    pub fn_ident: String,
    /// Lean module exporting the target `CodeAtom` (e.g. `MyPkg.Generated.WidgetAtoms`).
    pub atom_import: String,
    /// Lean expression denoting the target `CodeAtom` (e.g. `widgetAtom`).
    pub atom_expr: String,
    /// Additional Lean `public import` modules.
    pub extra_imports: Vec<String>,
    /// Additional Lean `open` namespaces (e.g. the atoms module namespace).
    pub extra_opens: Vec<String>,
    /// Number of block shards (`<= 1` emits a single `.lean` module; `> 1` emits `Meta` + `Shard*` + `Top`).
    pub shards: usize,
    /// Base Lean module path used when `shards > 1` (e.g. `MyPkg.Generated.WidgetV4`).
    pub module_prefix: String,
    /// When `true`, also define `<fn>_l2 := raiseFn .erased <fn>_l1 L2Hints.default` and prove
    /// `<fn>_lowerSound` for `<fn>_l2` via `Arm64AbiLowerSoundTerm{Tpidr,NoTpidr}.of_refines`.
    pub emit_l2: bool,
    /// Value of `L2Hints.storeCoalesceEnabled` when `emit_l2 = true` (default: `true`).
    pub l2_store_coalesce: bool,
    /// When `Some(blocks)` (one Lean `V4Block` expression per block) and `emit_l2 = true`, emit
    /// materialized `<fn>_l2_blk0..N` literals and kernel-checked `L2.checkRaise` certificates
    /// (sharded across `Shard*` when `shards > 1`) instead of an unreduced `raiseFn` definition.
    pub materialized_l2_blocks: Option<Vec<String>>,
    /// When `true`, emit `checkAtomNoTpidr` / `checkArm64AtomNoTpidr` certificates and target
    /// `Arm64AbiLowerSoundTermNoTpidr` (plus `Arm64AbiLowerSoundTermNoTpidrWith` when
    /// `emit_with = true`) for `MRS TPIDR_EL0`-free and `SVC #0`-free atoms.
    pub no_tpidr: bool,
    /// When `true`, also emit `<fn>_lowerSoundWith` (`Arm64AbiLowerSoundTerm{Tpidr,NoTpidr}With`,
    /// exposing `FrameChunksAbLayout` 16-byte SP alignment and polymorphic callee stack bounds).
    pub emit_with: bool,
    /// Whether the underlying `CodeAtom.relocs` contains any `.jump26` relocation (including inside
    /// elided dead blocks), used to discharge `hTailTop` on `With` theorems with local allocas.
    pub has_jump26_reloc: bool,
    /// Minimum `maxCalleeStack` budget in `Arm64AtomHints` (bytes).
    pub max_callee_stack: u64,
    /// Per-callee `stackNeed` overrides keyed by symbol name, stripped `AtomId` name, or Lean `TargetRef`.
    pub callee_stacks: BTreeMap<String, u64>,
    /// Exact Lean `TargetRef` expressions indexed by relocation byte offset in the `CodeAtom`.
    pub target_ref_by_off: BTreeMap<u64, String>,
}

impl Default for AtomBridgeEmitConfig {
    fn default() -> Self {
        Self {
            namespace: "Generated.V4".to_string(),
            fn_ident: "fn0".to_string(),
            atom_import: "Generated.Atoms".to_string(),
            atom_expr: "fn0Atom".to_string(),
            extra_imports: Vec::new(),
            extra_opens: Vec::new(),
            shards: 1,
            module_prefix: "Generated.V4".to_string(),
            emit_l2: true,
            l2_store_coalesce: true,
            materialized_l2_blocks: None,
            no_tpidr: false,
            emit_with: false,
            has_jump26_reloc: false,
            max_callee_stack: 0,
            callee_stacks: BTreeMap::new(),
            target_ref_by_off: BTreeMap::new(),
        }
    }
}

/// Emitted placement-generic `Arm64AtomBridge` Lean 4 artifact (single-file or sharded).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomBridgeEmitted {
    pub single: Option<String>,
    pub sharded: Option<ShardedLeanBundle>,
}

#[derive(Debug, Clone)]
struct ResolvedAtomCallee {
    sym: SymId,
    target_lean: String,
    addend: i64,
    cc_id: CallConvId,
    stack_need: u64,
    is_tail: bool,
    preserve_d_regs: Vec<usize>,
}

#[derive(Debug, Clone)]
struct ResolvedAtomSym {
    sym: SymId,
    target_lean: String,
    addend: i64,
}

#[derive(Debug, Clone)]
struct ResolvedAtomDataRef {
    sym: SymId,
    target_lean: String,
    addend: i64,
    sym_addend: i64,
}

fn is_standard_aapcs64_preserved(preserved: &[String]) -> bool {
    const STD: [&str; 20] = [
        "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29",
        "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "sp",
    ];
    preserved.len() == STD.len() && preserved.iter().zip(STD.iter()).all(|(a, b)| a == b)
}

fn format_arm64_call_conv_record(cc: &CallConvSpec, indent: &str) -> String {
    let args: Vec<String> = cc
        .arg_locs
        .iter()
        .map(|l| format!("Arm64Loc.{l}"))
        .collect();
    let rets: Vec<String> = cc
        .ret_locs
        .iter()
        .map(|l| format!("Arm64Loc.{l}"))
        .collect();
    let pres_expr = if is_standard_aapcs64_preserved(&cc.preserved_locs) {
        "Arm64Loc.aapcs64Preserved".to_string()
    } else {
        let ps: Vec<String> = cc
            .preserved_locs
            .iter()
            .map(|l| format!("Arm64Loc.{l}"))
            .collect();
        format!("[{}]", ps.join(", "))
    };
    let arg_tys: Vec<String> = cc.arg_tys.iter().map(|t| t.to_lean()).collect();
    let ret_tys: Vec<String> = cc.ret_tys.iter().map(|t| t.to_lean()).collect();
    format!(
        "{{\n\
         {indent}  argLocs := [{}],\n\
         {indent}  retLocs := [{}],\n\
         {indent}  preservedLocs := {},\n\
         {indent}  argTys := [{}],\n\
         {indent}  retTys := [{}],\n\
         {indent}  stackAlign := {},\n\
         {indent}  callerReturnSlot := {}\n\
         {indent}}}",
        args.join(", "),
        rets.join(", "),
        pres_expr,
        arg_tys.join(", "),
        ret_tys.join(", "),
        cc.stack_align,
        cc.caller_return_slot,
    )
}

fn resolve_atom_bridge_relocs<Insn, Loc>(
    out: &V4LiftOutput<Insn, Loc>,
    cfg: &AtomBridgeEmitConfig,
) -> (
    Vec<ResolvedAtomCallee>,
    Vec<ResolvedAtomSym>,
    Vec<ResolvedAtomDataRef>,
    Vec<AtomIndCallSite>,
    u64,
) {
    let mut callees: Vec<ResolvedAtomCallee> = Vec::new();
    for site in &out.callee_sites {
        let target_lean = cfg
            .target_ref_by_off
            .get(&site.reloc_offset)
            .cloned()
            .unwrap_or_else(|| {
                if out
                    .mach_cfg
                    .relocs
                    .iter()
                    .any(|r| r.offset == site.reloc_offset && r.is_local_atom)
                {
                    format!(".atom {} 0", site.sym_name)
                } else {
                    format!(".sym \"{}\" false", site.sym_name)
                }
            });
        let stack_need = cfg
            .callee_stacks
            .get(&site.sym_name)
            .or_else(|| {
                cfg.callee_stacks
                    .get(site.sym_name.trim_end_matches("AtomId"))
            })
            .or_else(|| cfg.callee_stacks.get(&target_lean))
            .copied()
            .unwrap_or(cfg.max_callee_stack);
        if let Some(existing) = callees.iter_mut().find(|c| {
            c.sym == site.sym
                && c.cc_id == site.cc_id
                && c.target_lean == target_lean
                && c.addend == site.addend
        }) {
            existing.is_tail = existing.is_tail && site.is_tail;
            existing.stack_need = existing.stack_need.max(stack_need);
            for &r in &site.preserve_d_regs {
                if !existing.preserve_d_regs.contains(&r) {
                    existing.preserve_d_regs.push(r);
                }
            }
            existing.preserve_d_regs.sort_unstable();
        } else {
            let mut preserve_d_regs = site.preserve_d_regs.clone();
            preserve_d_regs.sort_unstable();
            preserve_d_regs.dedup();
            callees.push(ResolvedAtomCallee {
                sym: site.sym,
                target_lean,
                addend: site.addend,
                cc_id: site.cc_id,
                stack_need,
                is_tail: site.is_tail,
                preserve_d_regs,
            });
        }
    }

    let mut syms: Vec<ResolvedAtomSym> = Vec::new();
    for site in &out.sym_sites {
        let target_lean = cfg
            .target_ref_by_off
            .get(&site.reloc_offset)
            .cloned()
            .unwrap_or_else(|| {
                if out
                    .mach_cfg
                    .relocs
                    .iter()
                    .any(|r| r.offset == site.reloc_offset && r.is_local_atom)
                {
                    format!(".atom {} 0", site.sym_name)
                } else {
                    format!(".sym \"{}\" false", site.sym_name)
                }
            });
        if !syms
            .iter()
            .any(|s| s.sym == site.sym && s.target_lean == target_lean && s.addend == site.addend)
        {
            syms.push(ResolvedAtomSym {
                sym: site.sym,
                target_lean,
                addend: site.addend,
            });
        }
    }

    let mut data_refs: Vec<ResolvedAtomDataRef> = Vec::new();
    for site in &out.data_ref_sites {
        let target_lean = cfg
            .target_ref_by_off
            .get(&site.reloc_offset)
            .cloned()
            .unwrap_or_else(|| {
                if out
                    .mach_cfg
                    .relocs
                    .iter()
                    .any(|r| r.offset == site.reloc_offset && r.is_local_atom)
                {
                    format!(".atom {} 0", site.sym_name)
                } else {
                    format!(".sym \"{}\" false", site.sym_name)
                }
            });
        if !data_refs.iter().any(|d| {
            d.sym == site.sym
                && d.target_lean == target_lean
                && d.addend == site.addend
                && d.sym_addend == site.sym_addend
        }) {
            data_refs.push(ResolvedAtomDataRef {
                sym: site.sym,
                target_lean,
                addend: site.addend,
                sym_addend: site.sym_addend,
            });
        }
    }

    let mut ind_calls: Vec<AtomIndCallSite> = Vec::new();
    for site in &out.ind_call_sites {
        if !ind_calls.contains(site) {
            ind_calls.push(site.clone());
        }
    }

    let mut eff_max_callee_stack = cfg.max_callee_stack;
    for c in &callees {
        let req = if c.is_tail {
            c.stack_need.saturating_sub(out.frame_size)
        } else {
            c.stack_need
        };
        eff_max_callee_stack = eff_max_callee_stack.max(req);
    }

    (callees, syms, data_refs, ind_calls, eff_max_callee_stack)
}

fn emit_atom_bridge_meta_defs<Insn, Loc>(
    out_str: &mut String,
    lift: &V4LiftOutput<Insn, Loc>,
    cfg: &AtomBridgeEmitConfig,
    callees: &[ResolvedAtomCallee],
    syms: &[ResolvedAtomSym],
    data_refs: &[ResolvedAtomDataRef],
    ind_calls: &[AtomIndCallSite],
    eff_max_callee_stack: u64,
) {
    let fn_ident = &cfg.fn_ident;
    let entry_cc = lift
        .l1_fn
        .call_convs
        .first()
        .expect("V4Fn must have at least one CallConv (entry cc 0)");

    let _ = writeln!(
        out_str,
        "/-- Entry AAPCS64 calling convention for `{}` (`CallConv Arm64Loc`). -/",
        fn_ident
    );
    let _ = writeln!(
        out_str,
        "@[expose] public def {}_cc : CallConv Arm64Loc := {}\n",
        fn_ident,
        format_arm64_call_conv_record(entry_cc, "")
    );

    let _ = writeln!(
        out_str,
        "/-- Data-driven `CallConv` entries for `{}`. -/",
        fn_ident
    );
    let _ = writeln!(
        out_str,
        "@[expose] public def {}_ccEntries : List (CallConvId × CallConv Arm64Loc) := [",
        fn_ident
    );
    let _ = writeln!(out_str, "  (0, {}_cc),", fn_ident);
    for cc in lift.l1_fn.call_convs.iter().skip(1) {
        let _ = writeln!(
            out_str,
            "  ({}, {}),",
            cc.id,
            format_arm64_call_conv_record(cc, "  ")
        );
    }
    let _ = writeln!(out_str, "]\n");

    let _ = writeln!(
        out_str,
        "/-- Data-driven `CallConvTable` for `{}`. -/",
        fn_ident
    );
    let _ = writeln!(
        out_str,
        "@[expose] public def {}_ccTable : CallConvTable Arm64Loc :=\n  {{ lookup := fun id => ({}_ccEntries.find? fun p => p.1 == id).map Prod.snd }}\n",
        fn_ident, fn_ident
    );

    // Omit a leading 0-byte anchor `.localAlloca 0 0` (created only for `mov x29, sp` / `V4Fn.wf`):
    // `Arm64AtomBridge.frameChunksLocalBaseOff` and `frameChunksAb` default to `-frameSize` when
    // slot 0 is absent, so omitting it yields `allocas := []` (`allocaRes = emp`) and keeps
    // `frameChunksNoLocalAllocas = true` for tail calls with `stackNeed > 0`.
    let drop_zero_anchor = lift.l1_fn.allocas.len() == 1
        && lift.l1_fn.allocas[0].size == 0
        && matches!(
            lift.frame_chunks.first(),
            Some(FrameChunkSpec::LocalAlloca { slot: 0, size: 0 })
        );
    let eff_chunks: &[FrameChunkSpec] = if drop_zero_anchor {
        &lift.frame_chunks[1..]
    } else {
        &lift.frame_chunks
    };
    let chunks_strs: Vec<String> = eff_chunks
        .iter()
        .map(|c| match c {
            FrameChunkSpec::Saved => ".saved".to_string(),
            FrameChunkSpec::LocalAlloca { slot, size } => {
                format!(".localAlloca {} {}", slot, size)
            }
            FrameChunkSpec::Pad(sz) => format!(".pad {}", sz),
        })
        .collect();
    let spills = lift
        .block_cert1_hints
        .first()
        .map(|h| h.spills.as_slice())
        .unwrap_or(&[]);

    let preserved_non_sp: Vec<String> = entry_cc
        .preserved_locs
        .iter()
        .filter(|l| l.as_str() != "sp")
        .cloned()
        .collect();

    let _ = writeln!(
        out_str,
        "/-- Placement-generic `Arm64AtomHints` for `{}` (`checkArm64Atom`). -/",
        fn_ident
    );
    let _ = writeln!(
        out_str,
        "@[expose] public def {}_hints : Arm64AtomHints := {{",
        fn_ident
    );
    let _ = writeln!(out_str, "  frameSize := {},", lift.frame_size);
    let _ = writeln!(out_str, "  maxCalleeStack := {},", eff_max_callee_stack);
    let _ = writeln!(out_str, "  chunks := [{}],", chunks_strs.join(", "));
    let _ = writeln!(out_str, "  spills := {},", format_spill_slot_list(spills));
    if callees.is_empty() {
        let _ = writeln!(out_str, "  callees := [],");
    } else {
        let _ = writeln!(out_str, "  callees := [");
        for c in callees {
            let preserve_suffix = if c.preserve_d_regs.is_empty() {
                String::new()
            } else {
                let regs: Vec<String> = c.preserve_d_regs.iter().map(|r| r.to_string()).collect();
                format!(", preserveDRegs := [{}]", regs.join(", "))
            };
            let _ = writeln!(
                out_str,
                "    {{ sym := {}, target := {}, addend := ({}), ccId := {}, stackNeed := {}, flavor := .sysv{} }},",
                c.sym, c.target_lean, c.addend, c.cc_id, c.stack_need, preserve_suffix
            );
        }
        let _ = writeln!(out_str, "  ],");
    }
    let _ = writeln!(out_str, "  blocks := [");
    for (blk, hint) in lift
        .mach_cfg
        .blocks
        .iter()
        .zip(lift.block_cert1_hints.iter())
    {
        let insns_len = if hint.dead { 0 } else { blk.insns.len() };
        let entry_locs_expr = if hint.dead || hint.entry_locs.is_empty() {
            "[]".to_string()
        } else {
            let locs: Vec<String> = hint
                .entry_locs
                .iter()
                .map(|l| format!("Arm64Loc.{l}"))
                .collect();
            format!("@LocMap.ofParams Arm64Loc arm64LocDecEq [{}]", locs.join(", "))
        };
        let saved_expr = if hint.saved_spills.is_empty() && hint.d64_spills.is_empty() {
            format!("@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp {}_cc", fn_ident)
        } else {
            format_saved_map_list_excluding(
                &preserved_non_sp,
                &hint.saved_spills,
                &hint.d64_spills,
                "Arm64Loc.",
            )
        };
        let ret_expr = match hint.ret_spilled {
            None => ".inReg".to_string(),
            Some(off) => format!(".spilled ({off}) .w64"),
        };
        let free_slots_str: Vec<String> = hint
            .free_slots
            .iter()
            .map(|off| format!("({off})"))
            .collect();
        let mut extra_fields = String::new();
        if !hint.undef_locs.is_empty() {
            let ulocs: Vec<String> = hint
                .undef_locs
                .iter()
                .map(|l| format!("Arm64Loc.{l}"))
                .collect();
            let _ = write!(extra_fields, ", undefLocs := [{}]", ulocs.join(", "));
        }
        if !hint.d64_spills.is_empty() {
            let dspills: Vec<String> = hint
                .d64_spills
                .iter()
                .map(|(l, off)| format!("(Arm64Loc.{l}, ({off}))"))
                .collect();
            let _ = write!(extra_fields, ", d64Spills := [{}]", dspills.join(", "));
        }
        let _ = writeln!(
            out_str,
            "    {{ off := 0x{:x}, insnsLen := {}, entryLocs := {}, spOff := ({}), saved := {}, retState := {}, freeSlots := [{}], dead := {}{} }},",
            blk.start_off,
            insns_len,
            entry_locs_expr,
            hint.sp_offset,
            saved_expr,
            ret_expr,
            free_slots_str.join(", "),
            hint.dead,
            extra_fields,
        );
    }
    let mut opt_fields: Vec<String> = Vec::new();
    if !data_refs.is_empty() {
        let mut field = String::from("  dataRefs := [\n");
        for dr in data_refs {
            let _ = writeln!(
                field,
                "    {{ sym := {}, target := {}, addend := ({}), symAddend := ({}) }},",
                dr.sym, dr.target_lean, dr.addend, dr.sym_addend
            );
        }
        field.push_str("  ]");
        opt_fields.push(field);
    }
    if !ind_calls.is_empty() {
        let mut field = String::from("  indCalls := [\n");
        for ic in ind_calls {
            let _ = writeln!(
                field,
                "    {{ offset := 0x{:x}, ccId := {}, flavor := .sysv, isTail := {} }},",
                ic.offset, ic.cc_id, ic.is_tail
            );
        }
        field.push_str("  ]");
        opt_fields.push(field);
    }
    if !syms.is_empty() {
        let mut field = String::from("  syms := [\n");
        for sym in syms {
            let _ = writeln!(
                field,
                "    {{ sym := {}, target := {}, addend := ({}) }},",
                sym.sym, sym.target_lean, sym.addend
            );
        }
        field.push_str("  ]");
        opt_fields.push(field);
    }
    let entry_off = lift
        .mach_cfg
        .blocks
        .iter()
        .find(|b| b.id == lift.mach_cfg.entry)
        .map(|b| b.start_off)
        .unwrap_or(0);
    if entry_off != 0 {
        opt_fields.push(format!("  entryOff := 0x{entry_off:x}"));
    }
    if opt_fields.is_empty() {
        let _ = writeln!(out_str, "  ]");
    } else {
        let _ = writeln!(out_str, "  ],");
        for (idx, field) in opt_fields.iter().enumerate() {
            if idx + 1 < opt_fields.len() {
                let _ = writeln!(out_str, "{field},");
            } else {
                let _ = writeln!(out_str, "{field}");
            }
        }
    }
    let _ = writeln!(out_str, "}}\n");

    let _ = writeln!(
        out_str,
        "/-- Lowered De Bruijn L1 `V4Fn` for `{}`. -/",
        fn_ident
    );
    if drop_zero_anchor {
        let mut trimmed = lift.l1_fn.clone();
        trimmed.allocas.clear();
        emit_v4_fn(out_str, &trimmed, &format!("{}_l1", fn_ident));
    } else {
        emit_v4_fn(out_str, &lift.l1_fn, &format!("{}_l1", fn_ident));
    }
}

fn emit_atom_bridge_no_tpidr_theorems(
    out_str: &mut String,
    fn_name: &str,
    fn_ident: &str,
    atom_expr: &str,
    entry_off: u64,
) {
    let comb_check = if entry_off == 0 {
        "checkArm64AtomNoTpidr"
    } else {
        "checkArm64AtomNoTpidrAt"
    };
    let _ = writeln!(
        out_str,
        concat!(
            "/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `{}`. -/\n",
            "public theorem {}_no_tpidr :\n",
            "    checkAtomNoTpidr ({}) {}_hints = true := by\n",
            "  decide +kernel\n\n",
            "/-- Combined `{}` certificate for `{}`. -/\n",
            "public theorem {}_atom_no_tpidr_ok :\n",
            "    {} ({}) {}_ccTable {}_hints {}_l1 = true :=\n",
            "  Bool.and_eq_true_iff.mpr ⟨{}_atom_ok, {}_no_tpidr⟩\n"
        ),
        fn_name,
        fn_ident,
        atom_expr,
        fn_ident,
        comb_check,
        fn_name,
        fn_ident,
        comb_check,
        atom_expr,
        fn_ident,
        fn_ident,
        fn_ident,
        fn_ident,
        fn_ident,
    );
}

fn fold_no_tpidr_slices(fn_ident: &str, slices: &[(usize, usize, String)]) -> String {
    assert!(!slices.is_empty(), "need at least one NoTpidr shard");
    if slices.len() == 1 {
        return slices[0].2.clone();
    }
    let mid = slices.len() / 2;
    let left_start = slices[0].0;
    let left_count: usize = slices[..mid].iter().map(|s| s.1).sum();
    let right_count: usize = slices[mid..].iter().map(|s| s.1).sum();
    let left_expr = fold_no_tpidr_slices(fn_ident, &slices[..mid]);
    let right_expr = fold_no_tpidr_slices(fn_ident, &slices[mid..]);
    format!(
        "{fn_ident}_no_tpidr_slice_append {left_start} {left_count} {right_count} ({left_expr}) ({right_expr})"
    )
}

fn emit_atom_bridge_no_tpidr_sharded_theorems(
    out_str: &mut String,
    fn_name: &str,
    fn_ident: &str,
    atom_expr: &str,
    slices: &[(usize, usize, String)],
    entry_off: u64,
) {
    let comb_check = if entry_off == 0 {
        "checkArm64AtomNoTpidr"
    } else {
        "checkArm64AtomNoTpidrAt"
    };
    let total: usize = slices.iter().map(|s| s.1).sum();
    if slices.len() > 1 {
        let _ = writeln!(
            out_str,
            concat!(
                "private theorem {}_no_tpidr_slice_append (i n m : Nat)\n",
                "    (h1 : (({}_hints.blocks.drop i).take n).all\n",
                "      (fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns ({}) bh.insnsLen bh.off) = true)\n",
                "    (h2 : (({}_hints.blocks.drop (i + n)).take m).all\n",
                "      (fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns ({}) bh.insnsLen bh.off) = true) :\n",
                "    (({}_hints.blocks.drop i).take (n + m)).all\n",
                "      (fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns ({}) bh.insnsLen bh.off) = true := by\n",
                "  have hsplit : ({}_hints.blocks.drop i).take (n + m) =\n",
                "      ({}_hints.blocks.drop i).take n ++ ({}_hints.blocks.drop (i + n)).take m := by\n",
                "    rw [List.take_add, List.drop_drop, Nat.add_comm]\n",
                "  rw [hsplit, List.all_append, h1, h2]\n",
                "  rfl\n"
            ),
            fn_ident,
            fn_ident,
            atom_expr,
            fn_ident,
            atom_expr,
            fn_ident,
            atom_expr,
            fn_ident,
            fn_ident,
            fn_ident,
        );
    }
    let slice_tree = fold_no_tpidr_slices(fn_ident, slices);
    let _ = writeln!(
        out_str,
        concat!(
            "/-- Sharded `NoTpidr` certificate (`checkAtomNoTpidr`) for `{}`. -/\n",
            "public theorem {}_no_tpidr :\n",
            "    checkAtomNoTpidr ({}) {}_hints = true := by\n",
            "  unfold checkAtomNoTpidr\n",
            "  have hLen : {}_hints.blocks.length = {} := rfl\n",
            "  have hAll : (({}_hints.blocks.drop 0).take {}).all\n",
            "      (fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns ({}) bh.insnsLen bh.off) = true :=\n",
            "    {}\n",
            "  rw [← hLen, List.drop_zero, List.take_length] at hAll\n",
            "  exact hAll\n\n",
            "/-- Combined `{}` certificate for `{}`. -/\n",
            "public theorem {}_atom_no_tpidr_ok :\n",
            "    {} ({}) {}_ccTable {}_hints {}_l1 = true :=\n",
            "  Bool.and_eq_true_iff.mpr ⟨{}_atom_ok, {}_no_tpidr⟩\n"
        ),
        fn_name,
        fn_ident,
        atom_expr,
        fn_ident,
        fn_ident,
        total,
        fn_ident,
        total,
        atom_expr,
        slice_tree,
        comb_check,
        fn_name,
        fn_ident,
        comb_check,
        atom_expr,
        fn_ident,
        fn_ident,
        fn_ident,
        fn_ident,
        fn_ident,
    );
}

fn l2_hints_lean_expr(store_coalesce: bool) -> &'static str {
    if store_coalesce {
        "ProofLib.V4.L2.L2Hints.default"
    } else {
        "{ ProofLib.V4.L2.L2Hints.default with storeCoalesceEnabled := false }"
    }
}

fn emit_l2_hints_def(out_str: &mut String, fn_ident: &str, store_coalesce: bool) {
    let _ = writeln!(out_str, "/-- L2 raising pass hints for `{}`. -/", fn_ident);
    let _ = writeln!(
        out_str,
        "@[expose] public def {}_l2Hints : ProofLib.V4.L2.L2Hints :=\n  {}\n",
        fn_ident,
        l2_hints_lean_expr(store_coalesce)
    );
}

fn fold_l2_slice_merge(fn_ident: &str, entries: &[(usize, usize, String)]) -> String {
    assert!(!entries.is_empty());
    if entries.len() == 1 {
        return entries[0].2.clone();
    }
    let mid = entries.len() / 2;
    let lhs = fold_l2_slice_merge(fn_ident, &entries[..mid]);
    let rhs = fold_l2_slice_merge(fn_ident, &entries[mid..]);
    format!("({fn_ident}_l2_slice_merge {lhs} {rhs})")
}

#[allow(clippy::too_many_arguments)]
fn emit_atom_bridge_l2_and_sound(
    out_str: &mut String,
    cfg: &AtomBridgeEmitConfig,
    callees: &[ResolvedAtomCallee],
    syms: &[ResolvedAtomSym],
    data_refs: &[ResolvedAtomDataRef],
    ind_calls: &[AtomIndCallSite],
    entry_is_std_preserved: bool,
    has_local_allocas: bool,
    has_tail_call: bool,
    entry_off: u64,
    l2_sharded_entries: Option<&[(usize, usize, String)]>,
) {
    let fn_ident = &cfg.fn_ident;
    let atom_expr = &cfg.atom_expr;
    let materialized = cfg.emit_l2 && cfg.materialized_l2_blocks.is_some();
    let target_fn = if cfg.emit_l2 {
        if let Some(ref l2_blocks) = cfg.materialized_l2_blocks {
            if l2_sharded_entries.is_none() {
                emit_l2_hints_def(out_str, fn_ident, cfg.l2_store_coalesce);
                for (bi, blk_lean) in l2_blocks.iter().enumerate() {
                    let _ = writeln!(
                        out_str,
                        "@[expose] public def {}_l2_blk{} : V4Block :=\n  {}\n",
                        fn_ident, bi, blk_lean
                    );
                }
            }
            let blk_names: Vec<String> = (0..l2_blocks.len())
                .map(|bi| format!("{fn_ident}_l2_blk{bi}"))
                .collect();
            let _ = writeln!(out_str, "/-- Materialized L2 `V4Fn` for `{}`. -/", fn_ident);
            let _ = writeln!(
                out_str,
                "@[expose] public def {}_l2 : V4Fn :=\n  {{ {}_l1 with blocks := [{}] }}\n",
                fn_ident,
                fn_ident,
                blk_names.join(", ")
            );
            if let Some(entries) = l2_sharded_entries {
                let proof_tree = fold_l2_slice_merge(fn_ident, entries);
                let total_blocks = l2_blocks.len();
                let _ = writeln!(
                    out_str,
                    concat!(
                        "private theorem {}_l2_slice_merge {{s c1 c2 : Nat}} {{ys1 ys2 : List V4Block}}\n",
                        "    (h1 : ProofLib.V4.L2.beqList ProofLib.V4.L2.beqV4Block\n",
                        "      ((({}_l1.blocks.drop s).take c1).map (ProofLib.V4.L2.raiseBlock .erased {}_l2Hints)) ys1 = true)\n",
                        "    (h2 : ProofLib.V4.L2.beqList ProofLib.V4.L2.beqV4Block\n",
                        "      ((({}_l1.blocks.drop (s + c1)).take c2).map (ProofLib.V4.L2.raiseBlock .erased {}_l2Hints)) ys2 = true) :\n",
                        "    ProofLib.V4.L2.beqList ProofLib.V4.L2.beqV4Block\n",
                        "      ((({}_l1.blocks.drop s).take (c1 + c2)).map (ProofLib.V4.L2.raiseBlock .erased {}_l2Hints))\n",
                        "      (ys1 ++ ys2) = true := by\n",
                        "  have hEq : ({}_l1.blocks.drop s).take (c1 + c2) =\n",
                        "      ({}_l1.blocks.drop s).take c1 ++ ({}_l1.blocks.drop (s + c1)).take c2 := by\n",
                        "    rw [List.take_add, List.drop_drop]\n",
                        "  rw [hEq, List.map_append]\n",
                        "  exact ProofLib.V4.L2.beqList_append_of_eq_true h1 h2\n\n",
                        "/-- Sharded Cert 2 certificate (`checkRaise .erased {}_l1 {}_l2Hints {}_l2 = true`). -/\n",
                        "public theorem {}_l2_checkRaise :\n",
                        "    ProofLib.V4.L2.checkRaise .erased {}_l1 {}_l2Hints {}_l2 = true := by\n",
                        "  refine ProofLib.V4.L2.checkRaise_of_block_eq .erased {}_l1 {}_l2Hints {}_l2\n",
                        "    (Or.inl rfl) (by decide +kernel) ?_\n",
                        "  have hAll := {}\n",
                        "  have hLen : {}_l1.blocks.length = {} := by decide +kernel\n",
                        "  have hFull : ({}_l1.blocks.drop 0).take {} = {}_l1.blocks := by\n",
                        "    rw [List.drop_zero, ← hLen, List.take_length]\n",
                        "  rw [hFull] at hAll\n",
                        "  exact hAll\n"
                    ),
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    fn_ident,
                    proof_tree,
                    fn_ident,
                    total_blocks,
                    fn_ident,
                    total_blocks,
                    fn_ident
                );
            } else {
                let _ = writeln!(
                    out_str,
                    concat!(
                        "/-- Kernel-checked Cert 2 certificate (`checkRaise .erased {}_l1 {}_l2Hints {}_l2 = true`). -/\n",
                        "public theorem {}_l2_checkRaise :\n",
                        "    ProofLib.V4.L2.checkRaise .erased {}_l1 {}_l2Hints {}_l2 = true := by\n",
                        "  decide +kernel\n"
                    ),
                    fn_ident, fn_ident, fn_ident, fn_ident, fn_ident, fn_ident, fn_ident
                );
            }
        } else {
            let hints_expr = l2_hints_lean_expr(cfg.l2_store_coalesce);
            let _ = writeln!(
                out_str,
                "/-- Raised L2 `V4Fn` for `{}` (`raiseFn .erased {}_l1 L2Hints.default`). -/",
                fn_ident, fn_ident
            );
            let _ = writeln!(
                out_str,
                "@[expose] public def {}_l2 : V4Fn :=\n  ProofLib.V4.L2.raiseFn .erased {}_l1 {}\n",
                fn_ident, fn_ident, hints_expr
            );
        }
        format!("{fn_ident}_l2")
    } else {
        format!("{fn_ident}_l1")
    };

    let h_pres = if entry_is_std_preserved {
        "(fun _ h => h)"
    } else {
        "(by decide)"
    };
    let h_calls_arg = if callees.is_empty() {
        "(fun _ _ _ _ h => nomatch h)"
    } else {
        "hCalls"
    };

    let emit_l2_wrap = |out_str: &mut String, carrier: &str, l1_proof: &str| {
        if materialized {
            let _ = writeln!(
                out_str,
                concat!(
                    "  {}.of_refines (fnHi := {}_l2) (fnLo := {}_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)\n",
                    "    (ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hPers {}_l1 {}_l2 {}_l2Hints\n",
                    "      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)\n",
                    "      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)\n",
                    "      {}_l2_checkRaise)\n",
                    "    ({})\n"
                ),
                carrier, fn_ident, fn_ident, fn_ident, fn_ident, fn_ident, fn_ident, l1_proof
            );
        } else if cfg.emit_l2 {
            let hints_expr = l2_hints_lean_expr(cfg.l2_store_coalesce);
            let _ = writeln!(
                out_str,
                concat!(
                    "  {}.of_refines (fnHi := {}_l2) (fnLo := {}_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)\n",
                    "    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers {}_l1\n",
                    "      {}\n",
                    "      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)\n",
                    "      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))\n",
                    "    ({})\n"
                ),
                carrier, fn_ident, fn_ident, fn_ident, hints_expr, l1_proof
            );
        } else {
            let _ = writeln!(out_str, "  {}\n", l1_proof);
        }
    };

    let emit_common_hyps = |out_str: &mut String, symbolic_stack: bool| {
        let _ = writeln!(out_str, "    (onExit : AsmCore.Process.ProcessOutcome → Prop)");
        let _ = writeln!(out_str, "    (pl : AtomSep.ObjLink.LinkPlacement)");
        let _ = writeln!(
            out_str,
            "    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]"
        );
        let _ = writeln!(out_str, "    (envCtx : Arm64EnvCtx)");
        if symbolic_stack && !callees.is_empty() {
            let _ = writeln!(out_str, "    (maxCalleeStack : Nat)");
            let _ = writeln!(out_str, "    (calleeStack : Arm64AtomCalleeDesc → Nat)");
        }
        let _ = writeln!(
            out_str,
            "    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded ({}) pl))",
            atom_expr
        );
        let _ = writeln!(
            out_str,
            "    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded ({}) pl))",
            atom_expr
        );
        if symbolic_stack && !callees.is_empty() {
            let _ = writeln!(
                out_str,
                "    (hStackLe : ∀ d ∈ {}_hints.callees, calleeStack d ≤ maxCalleeStack)",
                fn_ident
            );
        }
        if !callees.is_empty() {
            let stack_expr = if symbolic_stack {
                "(calleeStack desc)"
            } else {
                "desc.stackNeed"
            };
            let _ = writeln!(
                out_str,
                concat!(
                    "    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)\n",
                    "        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),\n",
                    "      desc ∈ {}_hints.callees →\n",
                    "      {}_ccTable.lookup desc.ccId = some calleeCc →\n",
                    "      callConvToCallSig? calleeCc {} desc.flavor = some sig →\n",
                    "      envCtx.calls desc.sym desc.ccId spec →\n",
                    "      pl.isUndefWeakTarget desc.target = false ∧\n",
                    "      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit\n",
                    "        (pl.resolveTarget desc.target desc.addend)\n",
                    "        (V4CallSpec.toCallSpec sig spec)))"
                ),
                fn_ident, fn_ident, stack_expr
            );
        }
        if !syms.is_empty() {
            let _ = writeln!(
                out_str,
                concat!(
                    "    (hSyms : ∀ desc ∈ {}_hints.syms,\n",
                    "      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)"
                ),
                fn_ident
            );
        }
        if !data_refs.is_empty() {
            let _ = writeln!(
                out_str,
                concat!(
                    "    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ {}_hints.dataRefs →\n",
                    "      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =\n",
                    "        pl.resolveTarget desc.target desc.addend)"
                ),
                fn_ident
            );
        }
        if !ind_calls.is_empty() {
            let ind_max_stack = if symbolic_stack && !callees.is_empty() {
                "maxCalleeStack".to_string()
            } else {
                format!("{fn_ident}_hints.maxCalleeStack")
            };
            let _ = writeln!(
                out_str,
                concat!(
                    "    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)\n",
                    "        (targetPc : BitVec 64) (spec : V4CallSpec AtomSep.SepProp),\n",
                    "      desc ∈ {}_hints.indCalls →\n",
                    "      {}_ccTable.lookup desc.ccId = some calleeCc →\n",
                    "      envCtx.callsInd targetPc desc.ccId spec →\n",
                    "      ∃ (indStack : Nat) (sig : AtomSep.ABI.V2.CallSig),\n",
                    "        indStack ≤ (if desc.isTail then {}_hints.frameSize + {} else {}) ∧\n",
                    "        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧\n",
                    "        AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit targetPc\n",
                    "          (V4CallSpec.toCallSpec sig spec)))"
                ),
                fn_ident, fn_ident, fn_ident, ind_max_stack, ind_max_stack
            );
        }
        if symbolic_stack && !callees.is_empty() && has_local_allocas && has_tail_call {
            let _ = writeln!(
                out_str,
                concat!(
                    "    (hTailTop : ∀ d ∈ {}_hints.callees,\n",
                    "      d.stackNeed ≤ frameChunksTopNonAllocaBytes {}_hints.chunks →\n",
                    "      calleeStack d ≤ frameChunksTopNonAllocaBytes {}_hints.chunks)"
                ),
                fn_ident, fn_ident, fn_ident
            );
        }
    };

    let data_refs_arg = if data_refs.is_empty() {
        ""
    } else {
        " (hDataRefs := hDataRefs)"
    };
    let ind_calls_arg = if ind_calls.is_empty() {
        ""
    } else {
        " (hIndCalls := hIndCalls)"
    };
    let syms_named = if syms.is_empty() {
        ""
    } else {
        " (hSyms := hSyms)"
    };

    // 1. Primary lowering theorem (`<fn>_lowerSound`: `NoTpidr` when `cfg.no_tpidr`, else `Tpidr`).
    let lower_ty = if cfg.no_tpidr {
        "Arm64AbiLowerSoundTermNoTpidr"
    } else {
        "Arm64AbiLowerSoundTermTpidr"
    };
    let _ = writeln!(
        out_str,
        "/-- Placement-generic cyclic V4 lowering soundness for `{}` (`{}`). -/",
        fn_ident, target_fn
    );
    let _ = writeln!(out_str, "public theorem {}_lowerSound", fn_ident);
    emit_common_hyps(out_str, false);
    let entry_addr_expr = if entry_off == 0 {
        format!("(pl.atomAddr ({atom_expr}).id)")
    } else {
        format!("(pl.atomAddr ({atom_expr}).id + BitVec.ofNat 64 0x{entry_off:x})")
    };
    let at_suffix = if entry_off == 0 { "" } else { "At" };
    let _ = writeln!(
        out_str,
        concat!(
            "    : {} onExit {} ctx envCtx\n",
            "        {}_cc ({}_hints.frameSize + {}_hints.maxCalleeStack) .sysv {} :="
        ),
        lower_ty, entry_addr_expr, fn_ident, fn_ident, fn_ident, target_fn
    );
    let l1_proof = if cfg.no_tpidr {
        format!(
            "arm64AtomBridge_abiLowerSoundTermNoTpidr{} onExit ({}) pl ctx\n    {}_ccTable {}_cc {}_hints {}_l1 envCtx\n    rfl {} hCode hVen {}_atom_ok {}_no_tpidr {}{}{}{}",
            at_suffix,
            atom_expr,
            fn_ident,
            fn_ident,
            fn_ident,
            fn_ident,
            h_pres,
            fn_ident,
            fn_ident,
            h_calls_arg,
            data_refs_arg,
            ind_calls_arg,
            syms_named
        )
    } else if syms.is_empty() {
        format!(
            "arm64AtomBridge_abiLowerSoundTermTpidr{} onExit ({}) pl ctx\n    {}_ccTable {}_cc {}_hints {}_l1 envCtx\n    rfl {} hCode hVen {}_atom_ok {}{}{}",
            at_suffix,
            atom_expr,
            fn_ident,
            fn_ident,
            fn_ident,
            fn_ident,
            h_pres,
            fn_ident,
            h_calls_arg,
            data_refs_arg,
            ind_calls_arg
        )
    } else {
        format!(
            "arm64AtomBridge_abiLowerSoundTermTpidr_syms{} onExit ({}) pl ctx\n    {}_ccTable {}_cc {}_hints {}_l1 envCtx\n    rfl {} hCode hVen {}_atom_ok {} hSyms{}{}",
            at_suffix,
            atom_expr,
            fn_ident,
            fn_ident,
            fn_ident,
            fn_ident,
            h_pres,
            fn_ident,
            h_calls_arg,
            data_refs_arg,
            ind_calls_arg
        )
    };
    emit_l2_wrap(out_str, lower_ty, &l1_proof);

    // 2. Optional `With` (`FrameChunksAbLayout` + polymorphic callee stack bounds) theorem.
    if cfg.emit_with {
        let with_ty = if cfg.no_tpidr {
            "Arm64AbiLowerSoundTermNoTpidrWith"
        } else {
            "Arm64AbiLowerSoundTermTpidrWith"
        };
        let _ = writeln!(
            out_str,
            "/-- Placement-generic cyclic V4 lowering soundness exposing `FrameChunksAbLayout` and symbolic callee stacks for `{}` (`{}`). -/",
            fn_ident, target_fn
        );
        let _ = writeln!(out_str, "public theorem {}_lowerSoundWith", fn_ident);
        emit_common_hyps(out_str, true);
        let max_stack_expr = if callees.is_empty() {
            format!("{fn_ident}_hints.maxCalleeStack")
        } else {
            "maxCalleeStack".to_string()
        };
        let _ = writeln!(
            out_str,
            concat!(
                "    : {} onExit {} ctx envCtx\n",
                "        {}_cc ({}_hints.frameSize + {}) .sysv\n",
                "        (FrameChunksAbLayout {}_hints.frameSize {}_hints.chunks) {} :="
            ),
            with_ty, entry_addr_expr, fn_ident, fn_ident, max_stack_expr, fn_ident, fn_ident, target_fn
        );
        let (max_arg, stack_fn_arg, h_stack_le_arg) = if callees.is_empty() {
            (
                format!("{fn_ident}_hints.maxCalleeStack"),
                "(fun _ => 0)".to_string(),
                "(fun _ h => nomatch h)".to_string(),
            )
        } else {
            (
                "maxCalleeStack".to_string(),
                "calleeStack".to_string(),
                "hStackLe".to_string(),
            )
        };
        let tail_top_named = if has_local_allocas && callees.is_empty() {
            " (hTailTop := Or.inr (Or.inr (fun _ h => nomatch h)))"
        } else if !callees.is_empty() && has_local_allocas && has_tail_call {
            " (hTailTop := Or.inr (Or.inr hTailTop))"
        } else {
            ""
        };
        let l1_with_proof = if cfg.no_tpidr {
            format!(
                "arm64AtomBridge_abiLowerSoundTermNoTpidrWith{} onExit ({}) pl ctx\n    {}_ccTable {}_cc {}_hints {}_l1 envCtx {} {}\n    rfl {} hCode hVen {}_atom_ok {}_no_tpidr {} {}{}{}{}{}",
                at_suffix,
                atom_expr,
                fn_ident,
                fn_ident,
                fn_ident,
                fn_ident,
                max_arg,
                stack_fn_arg,
                h_pres,
                fn_ident,
                fn_ident,
                h_stack_le_arg,
                h_calls_arg,
                data_refs_arg,
                ind_calls_arg,
                syms_named,
                tail_top_named,
            )
        } else {
            format!(
                "arm64AtomBridge_abiLowerSoundTermTpidrWith{} onExit ({}) pl ctx\n    {}_ccTable {}_cc {}_hints {}_l1 envCtx {} {}\n    rfl {} hCode hVen {}_atom_ok {} {}{}{}{}{}",
                at_suffix,
                atom_expr,
                fn_ident,
                fn_ident,
                fn_ident,
                fn_ident,
                max_arg,
                stack_fn_arg,
                h_pres,
                fn_ident,
                h_stack_le_arg,
                h_calls_arg,
                data_refs_arg,
                ind_calls_arg,
                syms_named,
                tail_top_named,
            )
        };
        emit_l2_wrap(out_str, with_ty, &l1_with_proof);
    }
}

fn fold_atom_bridge_slices(
    atom_expr: &str,
    fn_ident: &str,
    slices: &[(usize, usize, String)],
) -> String {
    assert!(!slices.is_empty(), "need at least one AtomBridge shard");
    if slices.len() == 1 {
        return slices[0].2.clone();
    }
    let mid = slices.len() / 2;
    let left_start = slices[0].0;
    let left_count: usize = slices[..mid].iter().map(|s| s.1).sum();
    let right_count: usize = slices[mid..].iter().map(|s| s.1).sum();
    let left_expr = fold_atom_bridge_slices(atom_expr, fn_ident, &slices[..mid]);
    let right_expr = fold_atom_bridge_slices(atom_expr, fn_ident, &slices[mid..]);
    format!(
        "checkArm64AtomBlocksSlice_append ({atom_expr}) {fn_ident}_ccTable {fn_ident}_cc {fn_ident}_hints {fn_ident}_l1 {left_start} {left_count} {right_count} ({left_expr}) ({right_expr})"
    )
}

/// Per-block kernel-reduction cost estimate for sharded `Arm64AtomBridge` emission.
///
/// `checkArm64AtomBlockInsnsFast` (and `checkAtomNoTpidrBlockInsnsFast`) drops `atom.bytes`
/// to `start_off` once per block and steps in `O(1)` per instruction, so kernel time and
/// peak RSS scale linearly with instruction count, L1 op count, and fixed per-block overhead.
/// Dead blocks short-circuit immediately in `O(1)` and receive unit weight (`1`); only a
/// small additive offset term (`start_off / 2048`, never multiplied by instruction count)
/// accounts for the one-time `atom.bytes.drop start_off` per live block.
pub fn arm64_atom_bridge_block_weights<Insn, Loc>(out: &V4LiftOutput<Insn, Loc>) -> Vec<usize> {
    out.mach_cfg
        .blocks
        .iter()
        .enumerate()
        .map(|(bi, b)| {
            if out.block_cert1_hints.get(bi).is_some_and(|h| h.dead) {
                return 1;
            }
            let insns = b.insns.len();
            let l1_ops = out.l1_fn.blocks.get(bi).map_or(0, |blk| blk.stmts.len());
            let drop_tie_breaker = (b.start_off as usize) / 2048;
            insns
                .saturating_mul(2)
                .saturating_add(l1_ops)
                .saturating_add(4)
                .saturating_add(drop_tie_breaker)
        })
        .collect()
}

/// Emit a placement-generic `ProofLib.Arm64.V4.Arm64AtomBridge` Lean 4.35 `module`
/// (single file or sharded `Meta` + `Shard0..Shard(k-1)` + `Top`).
pub fn emit_arm64_atom_bridge<Insn, Loc>(
    out: &V4LiftOutput<Insn, Loc>,
    cfg: &AtomBridgeEmitConfig,
) -> AtomBridgeEmitted {
    let (callees, syms, data_refs, ind_calls, eff_max_callee_stack) =
        resolve_atom_bridge_relocs(out, cfg);
    let entry_is_std_preserved = out
        .l1_fn
        .call_convs
        .first()
        .is_some_and(|cc| is_standard_aapcs64_preserved(&cc.preserved_locs));
    let drop_zero_anchor = out.l1_fn.allocas.len() == 1
        && out.l1_fn.allocas[0].size == 0
        && matches!(
            out.frame_chunks.first(),
            Some(FrameChunkSpec::LocalAlloca { slot: 0, size: 0 })
        );
    let eff_chunks: &[FrameChunkSpec] = if drop_zero_anchor {
        &out.frame_chunks[1..]
    } else {
        &out.frame_chunks
    };
    let has_local_allocas = eff_chunks
        .iter()
        .any(|c| matches!(c, FrameChunkSpec::LocalAlloca { .. }));
    let has_tail_call = cfg.has_jump26_reloc || out.callee_sites.iter().any(|s| s.is_tail);

    let emit_opens = |s: &mut String| {
        let _ = writeln!(s, "open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4");
        for op in &cfg.extra_opens {
            let _ = writeln!(s, "open {}", op);
        }
        let _ = writeln!(s);
    };

    if cfg.shards <= 1 || out.l1_fn.blocks.len() <= 1 {
        let mut s = String::new();
        let _ = writeln!(s, "{APACHE_LEAN_HEADER}\nmodule\n");
        let _ = writeln!(s, "public import ProofLib.Core.V4.Core.IR");
        let _ = writeln!(s, "public import ProofLib.Core.V4.Core.CallConv");
        let _ = writeln!(s, "public import ProofLib.Arm64.V4.Arm64AtomBridge");
        if cfg.emit_l2 {
            let _ = writeln!(s, "public import ProofLib.Core.V4.L2.Raise");
        }
        let _ = writeln!(s, "public import {}", cfg.atom_import);
        for imp in &cfg.extra_imports {
            let _ = writeln!(s, "public import {}", imp);
        }
        let _ = writeln!(
            s,
            "\n/-!\n# Placement-Generic ProofLib V4 AtomBridge Certificate for `{}`\n\
             \n\
             Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).\n\
             - Blocks: {}, frame: {}B, maxCalleeStack: {}B, callees: {}, syms: {}.\n\
             -/\n",
            out.l1_fn.name,
            out.mach_cfg.blocks.len(),
            out.frame_size,
            eff_max_callee_stack,
            callees.len(),
            syms.len(),
        );
        let _ = writeln!(s, "set_option autoImplicit false");
        let _ = writeln!(s, "set_option linter.unusedVariables false");
        let rec = auto_max_rec_depth_for_fn(out.l1_fn.blocks.len(), max_block_ops(&out.l1_fn));
        if !rec.is_empty() {
            let _ = write!(s, "{rec}");
        }
        let _ = writeln!(s, "\nnamespace {}\n", cfg.namespace);
        emit_opens(&mut s);

        emit_atom_bridge_meta_defs(
            &mut s,
            out,
            cfg,
            &callees,
            &syms,
            &data_refs,
            &ind_calls,
            eff_max_callee_stack,
        );

        let entry_off = out
            .mach_cfg
            .blocks
            .iter()
            .find(|b| b.id == out.mach_cfg.entry)
            .map(|b| b.start_off)
            .unwrap_or(0);
        let check_atom_fn = if entry_off == 0 {
            "checkArm64Atom"
        } else {
            "checkArm64AtomAt"
        };
        let _ = writeln!(
            s,
            concat!(
                "/-- Kernel-checked placement-generic Cert 1 certificate (`{}`) for `{}`. -/\n",
                "public theorem {}_atom_ok :\n",
                "    {} ({}) {}_ccTable {}_hints {}_l1 = true := by\n",
                "  decide +kernel\n"
            ),
            check_atom_fn,
            out.l1_fn.name,
            cfg.fn_ident,
            check_atom_fn,
            cfg.atom_expr,
            cfg.fn_ident,
            cfg.fn_ident,
            cfg.fn_ident
        );

        if cfg.no_tpidr {
            emit_atom_bridge_no_tpidr_theorems(
                &mut s,
                &out.l1_fn.name,
                &cfg.fn_ident,
                &cfg.atom_expr,
                entry_off,
            );
        }

        emit_atom_bridge_l2_and_sound(
            &mut s,
            cfg,
            &callees,
            &syms,
            &data_refs,
            &ind_calls,
            entry_is_std_preserved,
            has_local_allocas,
            has_tail_call,
            entry_off,
            None,
        );

        let _ = writeln!(s, "end {}", cfg.namespace);
        return AtomBridgeEmitted {
            single: Some(s),
            sharded: None,
        };
    }

    // Sharded emission (`Meta.lean` + `Shard0..Shard(k-1).lean` + `Top.lean`).
    // Partition blocks using the linear per-block kernel-reduction cost model matching
    // `checkArm64AtomBlockInsnsFast` (`O(1)` per instruction after a single per-block byte drop).
    let weights = arm64_atom_bridge_block_weights(out);
    let shard_blocks = partition_blocks_balanced(&weights, cfg.shards);

    // 1. Meta.lean
    let materialized_l2 = cfg
        .materialized_l2_blocks
        .as_deref()
        .filter(|_| cfg.emit_l2);
    let mut meta = String::new();
    let _ = writeln!(meta, "{APACHE_LEAN_HEADER}\nmodule\n");
    let _ = writeln!(meta, "public import ProofLib.Core.V4.Core.IR");
    let _ = writeln!(meta, "public import ProofLib.Core.V4.Core.CallConv");
    let _ = writeln!(meta, "public import ProofLib.Arm64.V4.Arm64AtomBridge");
    if materialized_l2.is_some() {
        let _ = writeln!(meta, "public import ProofLib.Core.V4.L2.Raise");
    }
    let _ = writeln!(meta, "public import {}", cfg.atom_import);
    for imp in &cfg.extra_imports {
        let _ = writeln!(meta, "public import {}", imp);
    }
    let _ = writeln!(
        meta,
        "\n/-!\n# Placement-Generic ProofLib V4 AtomBridge Meta for `{}` ({} shards)\n-/\n",
        out.l1_fn.name,
        shard_blocks.len()
    );
    let _ = writeln!(meta, "set_option autoImplicit false");
    let _ = writeln!(meta, "set_option linter.unusedVariables false");
    let total_ops: usize = out.l1_fn.blocks.iter().map(|b| b.stmts.len()).sum();
    let meta_rec_depth = (out.l1_fn.blocks.len() * 16)
        .max(max_block_ops(&out.l1_fn) * 32)
        .max(total_ops * 8)
        .max(4096);
    let _ = writeln!(meta, "set_option maxRecDepth {meta_rec_depth}");
    let _ = writeln!(meta, "\nnamespace {}\n", cfg.namespace);
    emit_opens(&mut meta);
    emit_atom_bridge_meta_defs(
        &mut meta,
        out,
        cfg,
        &callees,
        &syms,
        &data_refs,
        &ind_calls,
        eff_max_callee_stack,
    );
    if materialized_l2.is_some() {
        emit_l2_hints_def(&mut meta, &cfg.fn_ident, cfg.l2_store_coalesce);
    }
    let _ = writeln!(meta, "end {}", cfg.namespace);

    // 2. Shard0..Shard(k-1).lean
    let mut shards = Vec::with_capacity(shard_blocks.len());
    let mut slice_entries: Vec<(usize, usize, String)> = Vec::with_capacity(shard_blocks.len());
    let mut no_tpidr_entries: Vec<(usize, usize, String)> = Vec::with_capacity(shard_blocks.len());
    let mut l2_shard_entries: Vec<(usize, usize, String)> = Vec::with_capacity(shard_blocks.len());
    for (si, idxs) in shard_blocks.iter().enumerate() {
        let start = *idxs.first().unwrap_or(&0);
        let count = idxs.len();
        let thm_name = format!("{}_atom_shard{}_ok", cfg.fn_ident, si);
        slice_entries.push((start, count, thm_name.clone()));

        let mut shard = String::new();
        let _ = writeln!(shard, "{APACHE_LEAN_HEADER}\nmodule\n");
        let _ = writeln!(shard, "public import ProofLib.Arm64.V4.Arm64AtomBridge");
        if materialized_l2.is_some() {
            let _ = writeln!(shard, "public import ProofLib.Core.V4.L2.Raise");
        }
        let _ = writeln!(shard, "public import {}.Meta", cfg.module_prefix);
        let _ = writeln!(
            shard,
            "\n/-!\n# ProofLib V4 AtomBridge Shard {} (blocks {}..{}) for `{}`\n-/\n",
            si,
            start,
            start + count,
            out.l1_fn.name
        );
        let _ = writeln!(shard, "set_option autoImplicit false");
        let _ = writeln!(shard, "set_option linter.unusedVariables false");
        if materialized_l2.is_some() {
            let _ = writeln!(shard, "set_option maxRecDepth 200000");
        } else {
            let rec = auto_max_rec_depth_for_fn(out.l1_fn.blocks.len(), max_block_ops(&out.l1_fn));
            if !rec.is_empty() {
                let _ = write!(shard, "{rec}");
            }
        }
        let _ = writeln!(shard, "\nnamespace {}\n", cfg.namespace);
        emit_opens(&mut shard);
        let _ = writeln!(
            shard,
            concat!(
                "public theorem {} :\n",
                "    checkArm64AtomBlocksSlice ({}) {}_ccTable {}_cc {}_hints {}_l1 {} {} = true := by\n",
                "  decide +kernel\n"
            ),
            thm_name, cfg.atom_expr, cfg.fn_ident, cfg.fn_ident, cfg.fn_ident, cfg.fn_ident, start, count
        );
        if cfg.no_tpidr {
            let nt_thm = format!("{}_no_tpidr_shard{}", cfg.fn_ident, si);
            no_tpidr_entries.push((start, count, nt_thm.clone()));
            let _ = writeln!(
                shard,
                concat!(
                    "/-- Sharded `NoTpidr` certificate (`checkAtomNoTpidr` slice `[{}, {})`) for `{}`. -/\n",
                    "public theorem {} :\n",
                    "    (({}_hints.blocks.drop {}).take {}).all\n",
                    "      (fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns ({}) bh.insnsLen bh.off) = true := by\n",
                    "  decide +kernel\n"
                ),
                start,
                start + count,
                out.l1_fn.name,
                nt_thm,
                cfg.fn_ident,
                start,
                count,
                cfg.atom_expr,
            );
        }
        if let Some(l2_blocks) = materialized_l2 {
            let mut blk_names = Vec::with_capacity(count);
            for bi in start..(start + count) {
                let bname = format!("{}_l2_blk{}", cfg.fn_ident, bi);
                let _ = writeln!(
                    shard,
                    "@[expose] public def {} : V4Block :=\n  {}\n",
                    bname, l2_blocks[bi]
                );
                blk_names.push(bname);
            }
            let l2_thm = format!("{}_l2_shard{}_ok", cfg.fn_ident, si);
            l2_shard_entries.push((start, count, l2_thm.clone()));
            let _ = writeln!(
                shard,
                concat!(
                    "/-- Sharded Cert 2 L2 raising certificate (`beqList beqV4Block` slice `[{}, {})`) for `{}`. -/\n",
                    "public theorem {} :\n",
                    "    ProofLib.V4.L2.beqList ProofLib.V4.L2.beqV4Block\n",
                    "      ((({}_l1.blocks.drop {}).take {}).map (ProofLib.V4.L2.raiseBlock .erased {}_l2Hints))\n",
                    "      [{}] = true := by\n",
                    "  decide +kernel\n"
                ),
                start,
                start + count,
                out.l1_fn.name,
                l2_thm,
                cfg.fn_ident,
                start,
                count,
                cfg.fn_ident,
                blk_names.join(", "),
            );
        }
        let _ = writeln!(shard, "end {}", cfg.namespace);
        shards.push(shard);
    }

    // 3. Top.lean
    let mut top = String::new();
    let _ = writeln!(top, "{APACHE_LEAN_HEADER}\nmodule\n");
    let _ = writeln!(top, "public import ProofLib.Core.V4.Core.IR");
    let _ = writeln!(top, "public import ProofLib.Core.V4.Core.CallConv");
    let _ = writeln!(top, "public import ProofLib.Arm64.V4.Arm64AtomBridge");
    if cfg.emit_l2 {
        let _ = writeln!(top, "public import ProofLib.Core.V4.L2.Raise");
    }
    let _ = writeln!(top, "public import {}", cfg.atom_import);
    for imp in &cfg.extra_imports {
        let _ = writeln!(top, "public import {}", imp);
    }
    let _ = writeln!(top, "public import {}.Meta", cfg.module_prefix);
    let shard_imp_kw = if materialized_l2.is_some() {
        "public import"
    } else {
        "import"
    };
    for si in 0..shard_blocks.len() {
        let _ = writeln!(top, "{shard_imp_kw} {}.Shard{}", cfg.module_prefix, si);
    }
    let _ = writeln!(
        top,
        "\n/-!\n# Placement-Generic ProofLib V4 AtomBridge Top for `{}` ({} shards)\n-/\n",
        out.l1_fn.name,
        shard_blocks.len()
    );
    let _ = writeln!(top, "set_option autoImplicit false");
    let _ = writeln!(top, "set_option linter.unusedVariables false");
    let rec = auto_max_rec_depth_for_fn(out.l1_fn.blocks.len(), max_block_ops(&out.l1_fn));
    if !rec.is_empty() {
        let _ = write!(top, "{rec}");
    }
    let _ = writeln!(top, "\nnamespace {}\n", cfg.namespace);
    emit_opens(&mut top);
    let entry_off = out
        .mach_cfg
        .blocks
        .iter()
        .find(|b| b.id == out.mach_cfg.entry)
        .map(|b| b.start_off)
        .unwrap_or(0);
    let header_fn = if entry_off == 0 {
        "checkArm64AtomHeader"
    } else {
        "checkArm64AtomHeaderAt"
    };
    let check_atom_fn = if entry_off == 0 {
        "checkArm64Atom"
    } else {
        "checkArm64AtomAt"
    };
    let of_hdr_fn = if entry_off == 0 {
        "checkArm64Atom_of_header_and_blocks"
    } else {
        "checkArm64AtomAt_of_header_and_blocks"
    };
    let _ = writeln!(
        top,
        concat!(
            "private theorem {}_atom_header_ok :\n",
            "    {} ({}) {}_ccTable {}_hints {}_l1 = true := by\n",
            "  decide +kernel\n"
        ),
        cfg.fn_ident, header_fn, cfg.atom_expr, cfg.fn_ident, cfg.fn_ident, cfg.fn_ident
    );
    let slice_tree = fold_atom_bridge_slices(&cfg.atom_expr, &cfg.fn_ident, &slice_entries);
    let _ = writeln!(
        top,
        concat!(
            "/-- Sharded placement-generic Cert 1 certificate (`{}`) for `{}`. -/\n",
            "public theorem {}_atom_ok :\n",
            "    {} ({}) {}_ccTable {}_hints {}_l1 = true :=\n",
            "  {} ({}) {}_ccTable {}_cc {}_hints {}_l1\n",
            "    rfl {}_atom_header_ok ({})\n"
        ),
        check_atom_fn,
        out.l1_fn.name,
        cfg.fn_ident,
        check_atom_fn,
        cfg.atom_expr,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
        of_hdr_fn,
        cfg.atom_expr,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
        cfg.fn_ident,
        slice_tree
    );
    if cfg.no_tpidr {
        emit_atom_bridge_no_tpidr_sharded_theorems(
            &mut top,
            &out.l1_fn.name,
            &cfg.fn_ident,
            &cfg.atom_expr,
            &no_tpidr_entries,
            entry_off,
        );
    }
    emit_atom_bridge_l2_and_sound(
        &mut top,
        cfg,
        &callees,
        &syms,
        &data_refs,
        &ind_calls,
        entry_is_std_preserved,
        has_local_allocas,
        has_tail_call,
        entry_off,
        materialized_l2.map(|_| l2_shard_entries.as_slice()),
    );
    let _ = writeln!(top, "end {}", cfg.namespace);

    AtomBridgeEmitted {
        single: None,
        sharded: Some(ShardedLeanBundle { meta, shards, top }),
    }
}
