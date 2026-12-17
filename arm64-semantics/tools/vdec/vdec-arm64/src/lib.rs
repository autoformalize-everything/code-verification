// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Thin ARM64 (AArch64) frontend crate (`vdec-arm64`) built on [`vdec_core`].
//!
//! Owns the bit-exact AArch64 decoder ([`decode`]), exploded-flag location model ([`loc`]),
//! data-driven AAPCS64 / outline-atomic / `.S` calling conventions ([`call_conv`]),
//! `FEAT_DIT`-tagged pure `Arm64Raw` island table ([`raw_islands`]), and the
//! [`frontend::Arm64Frontend`] implementation of [`vdec_core::isa::IsaFrontend`].

pub mod call_conv;
pub mod decode;
pub mod frontend;
pub mod loc;
pub mod raw_islands;

pub use call_conv::{
    aapcs64_call_conv, aapcs64_default, aapcs64_from_locs, outline_atomic_call_conv,
    scan_multi_sp_prologue,
};
pub use frontend::{
    Arm64Frontend, Arm64IndirectSigs, Arm64SwitchTable, Arm64V4Insn, decode_v4_word,
};
pub use loc::Arm64Loc;
pub use raw_islands::{Arm64RawId, arm64_raw_island_table, classify_arm64_raw_word};

use anyhow::Result;
use std::collections::{BTreeMap, BTreeSet};
use vdec_core::call_conv::{CallConv, CallConvRegistry};
use vdec_core::emit_v4::{
    AtomBridgeEmitConfig, AtomBridgeEmitted, V4EmitConfig, V4EmittedCerts, emit_arm64_atom_bridge,
    emit_v4_certs,
};
use vdec_core::isa::{RelocInfo, V4LiftConfig, V4LiftOutput, lift_with_frontend};
use vdec_core::leak::LeakModel;
use vdec_core::passes::RodataLookup;

/// Construct a [`V4EmitConfig`] pre-populated for the landed `ProofLib.Arm64.V4` backend
/// (`arm64V4Arch`, `Arm64Loc`, `arm64RawTable`, `BitVec 32`, `PrologueShape.isValidArm64`).
pub fn arm64_v4_emit_config(
    namespace: impl Into<String>,
    fn_ident: impl Into<String>,
    leak_model: LeakModel,
    cert1_shards: usize,
    cert1_module_prefix: impl Into<String>,
) -> V4EmitConfig {
    V4EmitConfig {
        namespace: namespace.into(),
        fn_ident: fn_ident.into(),
        arch_module: "ProofLib.Arm64.V4".to_string(),
        arch_namespace: "ProofLib.Arm64.V4".to_string(),
        arch_instance: "arm64V4Arch".to_string(),
        prop_type: "AtomSep.SepProp".to_string(),
        loc_type: "Arm64Loc".to_string(),
        loc_prefix: "Arm64Loc.".to_string(),
        raw_table_expr: "arm64RawTable".to_string(),
        insn_type: "BitVec 32".to_string(),
        prologue_validator: Some("PrologueShape.isValidArm64".to_string()),
        cert1_shards,
        leak_model,
        cert1_module_prefix: cert1_module_prefix.into(),
        wf_from_shards: false,
        emit_arm64_cert1: true,
    }
}

/// Lift raw little-endian AArch64 machine bytes through the full V4 pipeline (`L0 -> L1 -> L2 + Origins`),
/// with optional recovered dense jump-table metadata and synthetic straight-line block splitting.
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4_with_options(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    max_block_insns: usize,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    let frontend = Arm64Frontend::with_jump_tables(jump_tables)
        .with_max_block_insns(max_block_insns);
    lift_with_frontend(
        &frontend,
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        config,
    )
}

/// Lift raw little-endian AArch64 machine bytes through the full V4 pipeline (`L0 -> L1 -> L2 + Origins`),
/// with optional recovered dense jump-table metadata for `Term::Switch` dispatch.
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4_with_jump_tables(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    lift_arm64_v4_with_options(
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        jump_tables,
        0,
        config,
    )
}

/// Lift raw little-endian AArch64 machine bytes through the full V4 pipeline (`L0 -> L1 -> L2 + Origins`).
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    lift_arm64_v4_with_jump_tables(
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        BTreeMap::new(),
        config,
    )
}

/// Lift raw little-endian AArch64 machine bytes in placement-generic `Arm64AtomBridge` mode
/// with optional per-offset/default indirect call (`BLR`/`BR`) arity overrides.
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4_atom_bridge_with_indirect_sigs(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    max_block_insns: usize,
    dead_offsets: BTreeSet<u64>,
    indirect_sigs: Arm64IndirectSigs,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    let frontend = Arm64Frontend::with_jump_tables(jump_tables)
        .with_max_block_insns(max_block_insns)
        .with_atom_bridge(true)
        .with_dead_offsets(dead_offsets)
        .with_indirect_sigs(indirect_sigs);
    lift_with_frontend(
        &frontend,
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        config,
    )
}

/// Lift raw little-endian AArch64 machine bytes in placement-generic `Arm64AtomBridge` mode
/// (reachability-only CFG discovery, dead-block elision, single-slot `allocaAddr 0` normalization,
/// `ADRP+ADD` zero-addend `SymAddr`, and AAPCS64 `FnSpecAt` call-surviving register kills).
#[allow(clippy::too_many_arguments)]
pub fn lift_arm64_v4_atom_bridge(
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc: Option<CallConv<Arm64Loc>>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    rodata: Option<&dyn RodataLookup>,
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    max_block_insns: usize,
    dead_offsets: BTreeSet<u64>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<Arm64V4Insn, Arm64Loc>> {
    lift_arm64_v4_atom_bridge_with_indirect_sigs(
        fn_name,
        bytes,
        entry_off,
        relocs,
        entry_cc,
        cc_registry,
        rodata,
        jump_tables,
        max_block_insns,
        dead_offsets,
        Arm64IndirectSigs::default(),
        config,
    )
}

/// Emit frozen-contract V4 Cert 1 (`L0+L1` sharded) and Cert 2 (`L2` composed + origin hints)
/// Lean 4 modules for an AArch64 function.
pub fn emit_arm64_v4_certs(
    out: &V4LiftOutput<Arm64V4Insn, Arm64Loc>,
    emit_cfg: &V4EmitConfig,
) -> V4EmittedCerts {
    emit_v4_certs(out, emit_cfg)
}

/// Construct an [`AtomBridgeEmitConfig`] pre-populated for placement-generic
/// `ProofLib.Arm64.V4.Arm64AtomBridge` emission (`checkArm64Atom` + optional L2 `raiseFn`,
/// `NoTpidr`, and `With` / `FrameChunksAbLayout` theorems).
pub fn arm64_v4_atom_bridge_emit_config(
    namespace: impl Into<String>,
    fn_ident: impl Into<String>,
    atom_import: impl Into<String>,
    atom_expr: impl Into<String>,
    shards: usize,
    module_prefix: impl Into<String>,
) -> AtomBridgeEmitConfig {
    AtomBridgeEmitConfig {
        namespace: namespace.into(),
        fn_ident: fn_ident.into(),
        atom_import: atom_import.into(),
        atom_expr: atom_expr.into(),
        shards: shards.max(1),
        module_prefix: module_prefix.into(),
        ..AtomBridgeEmitConfig::default()
    }
}

/// Emit placement-generic `ProofLib.Arm64.V4.Arm64AtomBridge` Lean 4 module(s) for an AArch64 atom.
pub fn emit_arm64_v4_atom_bridge(
    out: &V4LiftOutput<Arm64V4Insn, Arm64Loc>,
    emit_cfg: &AtomBridgeEmitConfig,
) -> AtomBridgeEmitted {
    emit_arm64_atom_bridge(out, emit_cfg)
}
