// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Target-ISA frontend traits and generic `L0 -> L1 -> L2` lifting driver.
//!
//! Designed so thin per-ISA frontends (`vdec-arm64`, future `vdec-x86`, and CISC fixture
//! tests) share 100% of CFG dominance, cutpoint selection, backward liveness, SSA block-arg
//! construction, `CallConv` registration, `L2` raising, origin-hint analysis, and Cert 1/2
//! Lean emission.
//!
//! Explicitly supports all CISC and RISC lifting shapes:
//! - Multi-effect single instructions (e.g. `add [rdi], eax` -> load + compute + store + flags;
//!   `stp`/`ldp` writeback; `aesenc xmm, [rdi]` -> load + pure `IsaRaw`).
//! - Exploded `bool` flags and flag tri-state (preserved / defined / undefined-killed).
//! - Self-looping string instructions (`rep movs/stos/cmps/scas` -> 1-block self-loop).
//! - Faulting instructions lowered via `Op::Assert` (div0, 128/64 overflow, align16 SSE).
//! - Syscall register kills and 6-arg -> 1 `w64` result lowering.

use crate::call_conv::{CallConv, CallConvRegistry, CallConvSpec, PrologueAdjust};
use crate::cfg::{CfgDomInfo, CfgGraph, CutpointPlan, CutpointPolicy, compute_cfg_dom, select_cutpoints};
use crate::ir::{
    AllocaId, AllocaSlot, BlockId, CallConvId, CorePureOp, Op, RawOpSpec, RawTiming, Stmt, SymId,
    SymSpec, Term, Ty, V4Block, V4Fn, VarId, W,
};
use crate::leak::LeakModel;
use crate::liveness::{
    BlockLivenessSummary, SsaParamOrder, compute_backward_liveness, compute_canonical_block_params,
};
use crate::origins::{OriginHints, analyze_origin_hints};
use crate::passes::{L2HintPlan, RodataLookup, run_l2_raising};
use anyhow::{Result, bail};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Debug;
use std::hash::Hash;

/// Supported target architectures.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum IsaKind {
    Arm64,
    X86_64,
    FixtureCisc,
}

impl IsaKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            IsaKind::Arm64 => "arm64",
            IsaKind::X86_64 => "x86_64",
            IsaKind::FixtureCisc => "fixture_cisc",
        }
    }
}

/// Classification of an instruction relocation needed by ISA frontends.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum RelocKind {
    /// Unspecified relocation kind (inferred from the instruction opcode by the ISA frontend).
    #[default]
    Generic,
    /// Direct call or tail-call branch relocation (e.g. AArch64 `.call26` / `.jump26`).
    CallOrJump,
    /// PC-relative page-base relocation (e.g. AArch64 `.adrpHi21`).
    PageHi,
    /// Low-12-bit add-immediate relocation (e.g. AArch64 `.addLo12`).
    PageLoAdd,
    /// Low-12-bit memory-offset relocation (e.g. AArch64 `.ldst{8,16,32,64}Lo12`).
    PageLoMem,
    /// GOT page-base relocation (e.g. AArch64 `.adrGotPage`).
    GotPage,
    /// GOT load low-12-bit relocation (e.g. AArch64 `.ld64GotLo12Nc`).
    GotLoLoad,
}

/// Relocation attached to an instruction byte offset in an extracted atom.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RelocInfo {
    pub offset: u64,
    pub sym_name: String,
    pub addend: i64,
    pub is_local_atom: bool,
    #[serde(default)]
    pub kind: RelocKind,
}

/// Machine fault precondition emitted as `Op::Assert`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FaultKind {
    DivByZero,
    DivOverflow128By64,
    Align16,
    Align8,
}

/// Per-instruction effect summary reported by an [`IsaFrontend`] for liveness and CT analysis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InsnEffect<Loc> {
    pub reads: Vec<Loc>,
    pub writes: Vec<Loc>,
    /// Locations made undefined/clobbered (e.g. undefined flags on `imul`/`bsf`, x86 `syscall` `rcx`/`r11`).
    pub kills: Vec<Loc>,
    /// True if this instruction expands into a 1-block self-loop (e.g. x86 `rep movsq`/`stosq`/`repe cmpsb`).
    pub is_self_loop: bool,
    /// Number of micro-ops emitted when splitting multi-effect instructions (`>= 1`).
    pub split_micro_ops: usize,
    /// Fault preconditions lowered to `Op::Assert`.
    pub fault_asserts: Vec<FaultKind>,
    /// Optional CT timing classification if this instruction lowers to `Op::IsaRaw`.
    pub raw_timing: Option<RawTiming>,
}

impl<Loc> Default for InsnEffect<Loc> {
    fn default() -> Self {
        Self {
            reads: Vec::new(),
            writes: Vec::new(),
            kills: Vec::new(),
            is_self_loop: false,
            split_micro_ops: 1,
            fault_asserts: Vec::new(),
            raw_timing: None,
        }
    }
}

/// Decoded L0 machine basic block (`MachCFG` data).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachBlock<Insn> {
    pub id: BlockId,
    pub start_off: u64,
    pub insns: Vec<Insn>,
    pub succs: Vec<BlockId>,
    pub is_exit: bool,
    pub is_cold: bool,
    /// Static instruction PCs inside this block (used for `LeakModel::Traced` block skeletons).
    pub static_pcs: Vec<u64>,
}

/// Decoded L0 machine CFG (`MachCFG` plain data; total decode).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachCfg<Insn, Loc> {
    pub name: String,
    pub entry: BlockId,
    pub blocks: Vec<MachBlock<Insn>>,
    pub prologue: PrologueAdjust<Loc>,
    pub allocas: Vec<AllocaSlot>,
    pub relocs: Vec<RelocInfo>,
}

impl<Insn, Loc> MachCfg<Insn, Loc> {
    /// Project this L0 `MachCfg` onto an ISA-neutral [`CfgGraph`].
    pub fn to_cfg_graph(&self) -> CfgGraph {
        let id_to_idx: BTreeMap<BlockId, usize> = self
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();
        let mut block_insns = Vec::with_capacity(self.blocks.len());
        let mut succs = Vec::with_capacity(self.blocks.len());
        let mut is_exit = Vec::with_capacity(self.blocks.len());
        let mut is_cold = Vec::with_capacity(self.blocks.len());

        for b in &self.blocks {
            block_insns.push(b.insns.len());
            let mapped: Vec<usize> = b
                .succs
                .iter()
                .filter_map(|sid| id_to_idx.get(sid).copied())
                .collect();
            succs.push(mapped);
            is_exit.push(b.is_exit);
            is_cold.push(b.is_cold);
        }

        CfgGraph {
            entry: id_to_idx.get(&self.entry).copied().unwrap_or(0),
            block_insns,
            succs,
            is_exit,
            is_cold,
        }
    }
}

/// Active SSA construction context passed to [`IsaFrontend::lower_block`].
///
/// Tracks the live `Loc -> VarId` map within the current block, emits demonic `Op::Undef`
/// on untracked reads, handles first-class `kill_loc`, and interns symbols and `CallConv`s.
pub struct LowerCtx<Loc: Ord + Copy> {
    next_var: VarId,
    env: BTreeMap<Loc, VarId>,
    var_tys: BTreeMap<VarId, Ty>,
    stmts: Vec<Stmt>,
    block_params_by_id: BTreeMap<BlockId, Vec<Loc>>,
    loc_tys: BTreeMap<Loc, Ty>,
    syms: Vec<SymSpec>,
    sym_idx: BTreeMap<String, SymId>,
    call_convs: Vec<CallConvSpec>,
    cc_idx: BTreeMap<String, CallConvId>,
    raw_table: Vec<RawOpSpec>,
    callee_sites: Vec<AtomCalleeSite>,
    sym_sites: Vec<AtomSymSite>,
    data_ref_sites: Vec<AtomDataRefSite>,
    ind_call_sites: Vec<AtomIndCallSite>,
    leak_model: LeakModel,
}

impl<Loc: Ord + Copy + Debug> LowerCtx<Loc> {
    pub fn new(
        block_params_by_id: BTreeMap<BlockId, Vec<Loc>>,
        loc_tys: BTreeMap<Loc, Ty>,
        entry_cc: CallConvSpec,
        raw_table: Vec<RawOpSpec>,
    ) -> Self {
        let mut cc_idx = BTreeMap::new();
        cc_idx.insert(entry_cc.name.clone(), entry_cc.id);
        Self {
            next_var: 0,
            env: BTreeMap::new(),
            var_tys: BTreeMap::new(),
            stmts: Vec::new(),
            block_params_by_id,
            loc_tys,
            syms: Vec::new(),
            sym_idx: BTreeMap::new(),
            call_convs: vec![entry_cc],
            cc_idx,
            raw_table,
            callee_sites: Vec::new(),
            sym_sites: Vec::new(),
            data_ref_sites: Vec::new(),
            ind_call_sites: Vec::new(),
            leak_model: LeakModel::Erased,
        }
    }

    /// Set the active [`LeakModel`] for this lowering pass.
    pub fn with_leak_model(mut self, leak_model: LeakModel) -> Self {
        self.leak_model = leak_model;
        self
    }

    /// Active [`LeakModel`] governing fail-closed CT lowering decisions.
    pub const fn leak_model(&self) -> LeakModel {
        self.leak_model
    }

    /// Begin lowering a block by binding its canonical SSA parameters.
    pub fn begin_block(&mut self, blk_id: BlockId) -> Vec<(VarId, Ty)> {
        self.env.clear();
        self.stmts.clear();
        let locs = self
            .block_params_by_id
            .get(&blk_id)
            .cloned()
            .unwrap_or_default();
        let mut params = Vec::with_capacity(locs.len());
        for loc in locs {
            let ty = self.ty_of(loc);
            let v = self.fresh_var(ty);
            self.env.insert(loc, v);
            params.push((v, ty));
        }
        params
    }

    pub fn ty_of(&self, loc: Loc) -> Ty {
        self.loc_tys.get(&loc).copied().unwrap_or(Ty::Int(W::W64))
    }

    pub fn fresh_var(&mut self, ty: Ty) -> VarId {
        let v = self.next_var;
        self.next_var += 1;
        self.var_tys.insert(v, ty);
        v
    }

    /// Look up a location's current SSA binding without emitting `Op::Undef`.
    pub fn lookup_loc(&self, loc: Loc) -> Option<VarId> {
        self.env.get(&loc).copied()
    }

    /// Seed block-entry demonic `Op::Undef` values for `locs`, binding each in `self.env`.
    pub fn seed_undef_locs(&mut self, locs: &[Loc]) {
        for &loc in locs {
            let ty = self.ty_of(loc);
            let v = self.emit_op(vec![ty], Op::Undef(ty))[0];
            self.env.insert(loc, v);
        }
    }

    /// Read a location's current SSA value, emitting demonic `Op::Undef` if untracked/killed.
    pub fn read_loc(&mut self, loc: Loc) -> VarId {
        if let Some(&v) = self.env.get(&loc) {
            return v;
        }
        let ty = self.ty_of(loc);
        let v = self.emit_op(vec![ty], Op::Undef(ty))[0];
        self.env.insert(loc, v);
        v
    }

    /// Update a location's SSA binding.
    pub fn write_loc(&mut self, loc: Loc, val: VarId) {
        self.env.insert(loc, val);
    }

    /// First-class location-kill move: marks `loc` undefined so any subsequent read emits `Op::Undef`.
    pub fn kill_loc(&mut self, loc: Loc) {
        self.env.remove(&loc);
    }

    /// Emit a single [`Op`] producing `ret_tys`, returning its freshly allocated destination [`VarId`]s.
    pub fn emit_op(&mut self, ret_tys: Vec<Ty>, op: Op) -> Vec<VarId> {
        let mut dsts = Vec::with_capacity(ret_tys.len());
        let mut vars = Vec::with_capacity(ret_tys.len());
        for ty in ret_tys {
            let v = self.fresh_var(ty);
            dsts.push((v, ty));
            vars.push(v);
        }
        self.stmts.push(Stmt { dsts, op });
        vars
    }

    /// Convenience helper for single-result `Op::Pure`.
    pub fn emit_pure(&mut self, op: CorePureOp, args: Vec<VarId>) -> VarId {
        let (_, ret_ty) = op.signature();
        self.emit_op(vec![ret_ty], Op::Pure { op, args })[0]
    }

    /// Convenience helper for `Op::Assert`.
    pub fn emit_assert(&mut self, cond: VarId) {
        self.emit_op(vec![], Op::Assert { cond });
    }

    /// Intern a symbol into the function's symbol table.
    pub fn intern_sym(&mut self, name: impl Into<String>, is_local_atom: bool) -> SymId {
        let name = name.into();
        if let Some(&id) = self.sym_idx.get(&name) {
            return id;
        }
        let id = self.syms.len() as SymId;
        self.syms.push(SymSpec {
            id,
            name: name.clone(),
            is_local_atom,
        });
        self.sym_idx.insert(name, id);
        id
    }

    /// Intern a [`CallConvSpec`] into the function's calling-convention table.
    pub fn intern_call_conv(&mut self, mut spec: CallConvSpec) -> CallConvId {
        if let Some(&id) = self.cc_idx.get(&spec.name) {
            return id;
        }
        let id = self.call_convs.len() as CallConvId;
        spec.id = id;
        self.cc_idx.insert(spec.name.clone(), id);
        self.call_convs.push(spec);
        id
    }

    /// Gather outgoing block-argument values for an edge to `target`.
    pub fn edge_args(&mut self, target: BlockId) -> Vec<VarId> {
        let locs = self
            .block_params_by_id
            .get(&target)
            .cloned()
            .unwrap_or_default();
        locs.into_iter().map(|loc| self.read_loc(loc)).collect()
    }

    /// Return `true` if `loc` appears in `target`'s canonical block-parameter list.
    pub fn block_params_contains(&self, target: BlockId, loc: Loc) -> bool {
        self.block_params_by_id
            .get(&target)
            .is_some_and(|locs| locs.contains(&loc))
    }

    /// Finish lowering the current block and return its [`V4Block`].
    pub fn finish_block(
        &mut self,
        id: BlockId,
        params: Vec<(VarId, Ty)>,
        term: Term,
    ) -> V4Block {
        let stmts = std::mem::take(&mut self.stmts);
        V4Block {
            id,
            params,
            stmts,
            term,
        }
    }

    pub fn raw_table(&self) -> &[RawOpSpec] {
        &self.raw_table
    }

    /// Register a dynamic `RawOpSpec` into the function's `raw_table` if no entry with the same
    /// `RawId` is already present.
    pub fn register_raw_op(&mut self, spec: RawOpSpec) {
        if !self.raw_table.iter().any(|r| r.id == spec.id) {
            self.raw_table.push(spec);
        }
    }

    /// Record a live direct call or tail-call relocation site for placement-generic AtomBridge hints.
    pub fn record_callee_site(
        &mut self,
        sym: SymId,
        sym_name: String,
        reloc_offset: u64,
        addend: i64,
        cc_id: CallConvId,
        is_tail: bool,
    ) {
        self.record_callee_site_with_preserve_d_regs(
            sym,
            sym_name,
            reloc_offset,
            addend,
            cc_id,
            is_tail,
            Vec::new(),
        );
    }

    /// Record a live direct call or tail-call relocation site along with any caller-live `d8..d15`
    /// register indices preserved across the call via trailing `Op::IsaRaw(0x118)` ops.
    #[allow(clippy::too_many_arguments)]
    pub fn record_callee_site_with_preserve_d_regs(
        &mut self,
        sym: SymId,
        sym_name: String,
        reloc_offset: u64,
        addend: i64,
        cc_id: CallConvId,
        is_tail: bool,
        preserve_d_regs: Vec<usize>,
    ) {
        self.callee_sites.push(AtomCalleeSite {
            sym,
            sym_name,
            reloc_offset,
            addend,
            cc_id,
            is_tail,
            preserve_d_regs,
        });
    }

    /// Record a relocated symbol-address (`ADRP+ADD`) site for placement-generic AtomBridge hints.
    pub fn record_sym_site(
        &mut self,
        sym: SymId,
        sym_name: String,
        reloc_offset: u64,
        addend: i64,
    ) {
        self.sym_sites.push(AtomSymSite {
            sym,
            sym_name,
            reloc_offset,
            addend,
        });
    }

    /// Record a standalone static data-address relocation site (`.adrpHi21`, `.addLo12`, or
    /// `.ldst*Lo12`) for placement-generic AtomBridge `dataRefs` hints.
    pub fn record_data_ref_site(
        &mut self,
        sym: SymId,
        sym_name: String,
        reloc_offset: u64,
        addend: i64,
        sym_addend: i64,
    ) {
        self.data_ref_sites.push(AtomDataRefSite {
            sym,
            sym_name,
            reloc_offset,
            addend,
            sym_addend,
        });
    }

    /// Record an indirect call (`BLR`) or indirect tail-call (`BR`) site for placement-generic
    /// AtomBridge hints.
    pub fn record_ind_call_site(&mut self, offset: u64, cc_id: CallConvId, is_tail: bool) {
        self.ind_call_sites.push(AtomIndCallSite {
            offset,
            cc_id,
            is_tail,
        });
    }

    pub fn into_tables(self) -> (Vec<CallConvSpec>, Vec<SymSpec>, Vec<RawOpSpec>) {
        (self.call_convs, self.syms, self.raw_table)
    }

    pub fn into_tables_with_sites(
        self,
    ) -> (
        Vec<CallConvSpec>,
        Vec<SymSpec>,
        Vec<RawOpSpec>,
        Vec<AtomCalleeSite>,
        Vec<AtomSymSite>,
        Vec<AtomDataRefSite>,
        Vec<AtomIndCallSite>,
    ) {
        (
            self.call_convs,
            self.syms,
            self.raw_table,
            self.callee_sites,
            self.sym_sites,
            self.data_ref_sites,
            self.ind_call_sites,
        )
    }
}

/// Target-ISA frontend trait implemented by `vdec-arm64`, future `vdec-x86`, and CISC fixture tests.
pub trait IsaFrontend {
    type Loc: Ord + Copy + Hash + Debug;
    type Insn: Debug + Clone;

    fn isa_kind(&self) -> IsaKind;
    /// Lean module providing the ISA's `V4Arch` instance (e.g. `ProofLib.Arm64.V4`).
    fn lean_arch_module(&self) -> &'static str;
    /// Lean expression naming the `V4Arch` instance (e.g. `arm64V4Arch`).
    fn lean_arch_instance(&self) -> &'static str;
    /// Lean type name for decoded L0 instructions in `MachCFG` (e.g. `BitVec 32`).
    fn lean_insn_type(&self) -> &'static str {
        "Nat"
    }
    /// Render one decoded L0 machine instruction into a Lean term of type `lean_insn_type()`.
    fn insn_to_lean(&self, _insn: &Self::Insn) -> String {
        "0".to_string()
    }
    fn loc_ty(&self, loc: Self::Loc) -> Ty;
    fn loc_lean_name(&self, loc: Self::Loc) -> String;
    fn all_tracked_locs(&self) -> Vec<Self::Loc>;
    fn default_call_conv(&self) -> CallConv<Self::Loc>;
    fn raw_island_table(&self) -> Vec<RawOpSpec>;

    /// Total decode of raw machine bytes into L0 `MachCfg` plain data.
    fn decode_cfg(
        &self,
        fn_name: &str,
        bytes: &[u8],
        entry_off: u64,
        relocs: &[RelocInfo],
    ) -> Result<MachCfg<Self::Insn, Self::Loc>>;

    /// Context-aware variant of [`Self::decode_cfg`] with access to `cc_registry` so
    /// noreturn call overrides terminate `MachBlock`s identically to `lower_block`.
    /// Defaults to [`Self::decode_cfg`].
    fn decode_cfg_with_cc(
        &self,
        fn_name: &str,
        bytes: &[u8],
        entry_off: u64,
        relocs: &[RelocInfo],
        _cc_registry: &CallConvRegistry<Self::Loc>,
    ) -> Result<MachCfg<Self::Insn, Self::Loc>> {
        self.decode_cfg(fn_name, bytes, entry_off, relocs)
    }

    /// Report per-instruction reads, writes, kills, self-loop expansion, and fault asserts.
    fn insn_effect(&self, insn: &Self::Insn) -> InsnEffect<Self::Loc>;

    /// Context-aware per-instruction effect query with access to `cfg` relocations, `entry_cc`,
    /// and `cc_registry` for exact callee, tail-call, and switch-table liveness.
    /// Defaults to [`Self::insn_effect`].
    fn insn_effect_in_cfg(
        &self,
        insn: &Self::Insn,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
        _cc_registry: &CallConvRegistry<Self::Loc>,
    ) -> InsnEffect<Self::Loc> {
        self.insn_effect(insn)
    }

    /// Extra live-out locations required at an exit block. Defaults to `entry_cc.ret_locs`
    /// for non-cold exit blocks; frontends can override for tail-call exits whose argument
    /// reads are already reported by [`Self::insn_effect_in_cfg`].
    fn exit_live_out(
        &self,
        blk: &MachBlock<Self::Insn>,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<Self::Loc> {
        if blk.is_exit && !blk.is_cold {
            entry_cc.ret_locs.clone()
        } else {
            Vec::new()
        }
    }

    /// Lower one L0 machine block into V4 SSA statements + terminator.
    ///
    /// Frontends expand multi-effect instructions into multiple V4 ops, emit exploded `bool`
    /// flag updates/kills, emit `Op::Assert` for fault preconditions, and expand self-looping
    /// instructions (such as x86 `rep movsq`) into a 1-block self-loop targeting `blk.id`.
    fn lower_block(
        &self,
        blk: &MachBlock<Self::Insn>,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        cc_registry: &CallConvRegistry<Self::Loc>,
        ctx: &mut LowerCtx<Self::Loc>,
    ) -> Result<Term>;

    /// Compute local stack `AllocaSlot`s for `cfg` under `entry_cc`.
    /// Defaults to `cfg.allocas.clone()`.
    fn compute_allocas(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<AllocaSlot> {
        cfg.allocas.clone()
    }

    /// Compute per-block Cert 1 frame annotations (`sp_offset`, `saved_spills`, `ret_spilled`,
    /// `spills`, `free_slots`, `dead`), aligned with `cfg.blocks`. Defaults to uniform zero-offset, all-in-reg hints.
    fn compute_block_frame_hints(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<BlockCert1Hint> {
        vec![BlockCert1Hint::default(); cfg.blocks.len()]
    }

    /// Compute `(frame_size, frame_chunks)` for placement-generic AtomBridge hints.
    fn compute_frame_layout(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
    ) -> (u64, Vec<FrameChunkSpec>) {
        (cfg.prologue.total_frame_size, Vec::new())
    }

    /// Report whether all blocks of `(cfg, l1_fn)` lie within the ISA backend's decidable
    /// semantic Cert 1 block checker fragment (`arm64CheckData` / `checkArm64Block`) under
    /// `leak_model`.
    fn is_semantic_cert1_checkable(
        &self,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
        _l1_fn: &V4Fn,
        _leak_model: LeakModel,
    ) -> bool {
        false
    }

    /// True when the backend supports block-entry `undefLocs` annotations (e.g. AtomBridge),
    /// allowing untracked or call-clobbered live-in locations to be seeded at block entry rather
    /// than emitting trailing `Op::Undef` ops before terminators.
    fn supports_block_entry_undef_locs(&self) -> bool {
        false
    }

    /// Per-block filter for seeding `undefLocs` at block entry: returns one entry per block in
    /// `cfg.blocks`, where `None` forbids seeding any `undefLocs` on that block (e.g. dead/cold
    /// empty blocks or unreachable blocks) and `Some(forbidden)` lists the specific locations
    /// forbidden at that block's entry (e.g. currently `.inReg` in `savedMap` or live `retState`).
    /// Computed once per split round before the seeding loop.
    fn block_unseedable_undef_locs(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<Option<BTreeSet<Self::Loc>>> {
        vec![None; cfg.blocks.len()]
    }

    /// Return the byte offset at which `insn` starts in the atom, if available.
    fn insn_start_off(&self, _insn: &Self::Insn) -> Option<u64> {
        None
    }

    /// True iff `insn` is a standalone call/kill boundary after which a basic block may safely be
    /// split to host block-entry `undefLocs` for locations killed by `insn`.
    fn is_post_kill_split_insn(&self, _insn: &Self::Insn) -> bool {
        false
    }

    /// True iff `insn` handles an untracked read of `loc` inline (e.g., `MOVK` via
    /// `checkArm64AtomMovkUndef`), so splitting after a preceding kill is unnecessary for `loc`.
    fn handles_inline_undef_read(&self, _insn: &Self::Insn, _loc: Self::Loc) -> bool {
        false
    }

    /// True iff `cfg.blocks[blk_idx]` may safely be split right before `insns[split_idx]`
    /// (i.e. not inside a fused multi-instruction relocation pair or jump-table sequence).
    fn can_split_block_at(
        &self,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        _blk_idx: usize,
        _split_idx: usize,
    ) -> bool {
        false
    }
}

/// One contiguous slice of a carved stack frame, mirroring `ProofLib.Arm64.V4.FrameChunk`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FrameChunkSpec {
    Saved,
    LocalAlloca { slot: AllocaId, size: u64 },
    Pad(u64),
}

/// Live direct `.call26` or tail-call `.jump26` relocation site recorded during lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomCalleeSite {
    pub sym: SymId,
    pub sym_name: String,
    pub reloc_offset: u64,
    pub addend: i64,
    pub cc_id: CallConvId,
    pub is_tail: bool,
    pub preserve_d_regs: Vec<usize>,
}

/// Relocated symbol-address (`ADRP+ADD`) site recorded during lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomSymSite {
    pub sym: SymId,
    pub sym_name: String,
    pub reloc_offset: u64,
    pub addend: i64,
}

/// Standalone relocated static data-address site (`.adrpHi21`, `.addLo12`, or `.ldst*Lo12`)
/// recorded during lowering, mirroring `ProofLib.Arm64.V4.Arm64DataRefDesc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomDataRefSite {
    pub sym: SymId,
    pub sym_name: String,
    pub reloc_offset: u64,
    pub addend: i64,
    pub sym_addend: i64,
}

/// Indirect call (`BLR`, `is_tail = false`) or indirect tail-call (`BR`, `is_tail = true`)
/// site recorded during lowering, mirroring `ProofLib.Arm64.V4.Arm64IndCallDesc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomIndCallSite {
    pub offset: u64,
    pub cc_id: CallConvId,
    pub is_tail: bool,
}

/// Symbolic descriptor tying a stack `AllocaId` to its signed offset from `entrySp`,
/// mirroring `ProofLib.V4.L1.SpillSlotDesc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpillSlotDesc {
    pub slot: AllocaId,
    pub offset_from_entry_sp: i64,
    pub size: u64,
}

/// Per-block Cert 1 location and frame-state annotations aligned with `MachCfg.blocks`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BlockCert1Hint {
    /// Ordered block-entry parameter location names (`LocMap.ofParams`).
    pub entry_locs: Vec<String>,
    /// Stack-pointer offset relative to `entrySp` at block entry.
    pub sp_offset: i64,
    /// Spilled callee-saved register `(loc_name, offset_from_entry_sp)` pairs at block entry.
    pub saved_spills: Vec<(String, i64)>,
    /// Return-address spill offset relative to `entrySp` (`None` = `.inReg`).
    pub ret_spilled: Option<i64>,
    /// Stack spill-slot / local-alloca descriptors (`blkSpills`) available in this block.
    pub spills: Vec<SpillSlotDesc>,
    /// Currently-free 8-byte callee-saved stack slots (relative to `entrySp`) at block entry.
    pub free_slots: Vec<i64>,
    /// Leading demonic untracked locations seeded via `Op.undef` at block entry (`undefLocs`).
    pub undef_locs: Vec<String>,
    /// Spilled callee-saved 64-bit FP register `(loc_name, offset_from_entry_sp)` pairs (`d64Spills`).
    pub d64_spills: Vec<(String, i64)>,
    /// True iff this block is an unreachable cold block (`insnsLen = 0`, `ops = []`, `term = .unreachable`).
    pub dead: bool,
}

/// Configuration for the ISA-neutral V4 lifting pipeline.
#[derive(Debug, Clone)]
pub struct V4LiftConfig {
    pub leak_model: LeakModel,
    pub cutpoint_policy: CutpointPolicy,
    pub ssa_order: SsaParamOrder,
    pub param_names: Vec<Option<String>>,
}

impl Default for V4LiftConfig {
    fn default() -> Self {
        Self {
            leak_model: LeakModel::Erased,
            cutpoint_policy: CutpointPolicy::LoopHeadersAndMultiPred,
            ssa_order: SsaParamOrder::BfsFirstUse,
            param_names: Vec::new(),
        }
    }
}

/// Complete output of the ISA-neutral V4 lifting pipeline (`L0 -> L1 -> L2 + Origins + Cutpoints`).
#[derive(Debug, Clone)]
pub struct V4LiftOutput<Insn, Loc> {
    pub mach_cfg: MachCfg<Insn, Loc>,
    /// Lean term renderings of each `MachBlock`'s decoded instructions (aligned with `mach_cfg.blocks`).
    pub mach_block_insns_lean: Vec<Vec<String>>,
    /// Per-block Cert 1 location and frame-state annotations aligned with `mach_cfg.blocks`.
    pub block_cert1_hints: Vec<BlockCert1Hint>,
    /// True when all blocks lie within the ISA's decidable semantic Cert 1 block checker fragment.
    pub semantic_cert1_checkable: bool,
    /// Total carved stack frame size in bytes (16-byte aligned) for placement-generic AtomBridge hints.
    pub frame_size: u64,
    /// Contiguous stack-frame partition (`FrameChunk`s summing to `frame_size`) for AtomBridge hints.
    pub frame_chunks: Vec<FrameChunkSpec>,
    /// Live `.call26` / `.jump26` callee sites recorded during lowering.
    pub callee_sites: Vec<AtomCalleeSite>,
    /// Relocated `ADRP+ADD` symbol-address sites recorded during lowering.
    pub sym_sites: Vec<AtomSymSite>,
    /// Standalone relocated static data-address sites recorded during lowering.
    pub data_ref_sites: Vec<AtomDataRefSite>,
    /// Indirect call (`BLR`) and indirect tail-call (`BR`) sites recorded during lowering.
    pub ind_call_sites: Vec<AtomIndCallSite>,
    pub cfg_graph: CfgGraph,
    pub dom_info: CfgDomInfo,
    pub cutpoints: CutpointPlan,
    pub l1_fn: V4Fn,
    pub l2_fn: V4Fn,
    pub l2_plan: L2HintPlan,
    pub origin_hints: OriginHints,
}

/// Generic ISA-neutral V4 lifting driver:
/// 1. `frontend.decode_cfg` (`L0` plain `MachCfg`)
/// 2. `compute_cfg_dom` + `select_cutpoints`
/// 3. `compute_backward_liveness` + `compute_canonical_block_params`
/// 4. Per-block `frontend.lower_block` (`L1` `V4Fn`) + `check_wf()`
/// 5. `run_l2_raising` (`L2` canonical `V4Fn` + `L2HintPlan`) + `check_wf()`
/// 6. `analyze_origin_hints` (legible `OriginMem` hints)
pub fn lift_with_frontend<F: IsaFrontend>(
    frontend: &F,
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc_override: Option<CallConv<F::Loc>>,
    cc_registry: &CallConvRegistry<F::Loc>,
    rodata: Option<&dyn RodataLookup>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<F::Insn, F::Loc>> {
    let mach_cfg =
        frontend.decode_cfg_with_cc(fn_name, bytes, entry_off, relocs, cc_registry)?;
    lift_mach_cfg(
        frontend,
        mach_cfg,
        entry_cc_override,
        cc_registry,
        rodata,
        config,
    )
}

/// Lift an already-decoded [`MachCfg`] through the ISA-neutral `L1 -> L2` pipeline.
pub fn lift_mach_cfg<F: IsaFrontend>(
    frontend: &F,
    mut mach_cfg: MachCfg<F::Insn, F::Loc>,
    entry_cc_override: Option<CallConv<F::Loc>>,
    cc_registry: &CallConvRegistry<F::Loc>,
    rodata: Option<&dyn RodataLookup>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<F::Insn, F::Loc>> {
    if mach_cfg.blocks.is_empty() {
        bail!("MachCfg `{}` has zero blocks", mach_cfg.name);
    }
    let entry_cc = entry_cc_override.unwrap_or_else(|| frontend.default_call_conv());
    if mach_cfg.allocas.is_empty() {
        mach_cfg.allocas = frontend.compute_allocas(&mach_cfg, &entry_cc);
    }

    let (cfg_graph, dom_info, cutpoints, canonical_params, block_undef_locs) =
        compute_cfg_params_and_undef_locs(frontend, &mut mach_cfg, &entry_cc, cc_registry, config);

    let n = mach_cfg.blocks.len();
    let mut block_params_by_id = BTreeMap::new();
    for (i, blk) in mach_cfg.blocks.iter().enumerate() {
        block_params_by_id.insert(blk.id, canonical_params[i].clone());
    }

    let mut loc_tys = BTreeMap::new();
    for loc in frontend.all_tracked_locs() {
        loc_tys.insert(loc, frontend.loc_ty(loc));
    }
    for &loc in entry_cc
        .arg_locs
        .iter()
        .chain(entry_cc.ret_locs.iter())
        .chain(entry_cc.preserved_locs.iter())
    {
        loc_tys.entry(loc).or_insert_with(|| frontend.loc_ty(loc));
    }

    let entry_cc_spec = entry_cc.to_spec(
        0,
        |l| frontend.loc_lean_name(*l),
        |l| frontend.loc_ty(*l),
    );
    let raw_table = frontend.raw_island_table();

    let mut ctx = LowerCtx::new(block_params_by_id, loc_tys, entry_cc_spec, raw_table)
        .with_leak_model(config.leak_model);
    let mut v4_blocks = Vec::with_capacity(n);
    let mut fn_entry_params = Vec::new();

    for (bi, blk) in mach_cfg.blocks.iter().enumerate() {
        let params = ctx.begin_block(blk.id);
        if !block_undef_locs[bi].is_empty() {
            ctx.seed_undef_locs(&block_undef_locs[bi]);
        }
        if blk.id == mach_cfg.entry {
            fn_entry_params = params.clone();
        }
        let term = frontend.lower_block(blk, &mach_cfg, &entry_cc, cc_registry, &mut ctx)?;
        v4_blocks.push(ctx.finish_block(blk.id, params, term));
    }

    let (
        call_convs,
        sym_table,
        raw_table,
        callee_sites,
        sym_sites,
        data_ref_sites,
        ind_call_sites,
    ) = ctx.into_tables_with_sites();
    let ret_tys: Vec<Ty> = entry_cc
        .ret_locs
        .iter()
        .map(|l| frontend.loc_ty(*l))
        .collect();

    let l1_fn = V4Fn {
        name: mach_cfg.name.clone(),
        entry: mach_cfg.entry,
        cc: 0,
        params: fn_entry_params,
        ret_tys,
        allocas: mach_cfg.allocas.clone(),
        blocks: v4_blocks,
        call_convs,
        sym_table,
        raw_table,
    };
    l1_fn.check_wf()?;

    let (l2_fn, l2_plan) = run_l2_raising(&l1_fn, config.leak_model, rodata);
    l2_fn.check_wf()?;

    let origin_hints = analyze_origin_hints(&l2_fn, &config.param_names);
    let mach_block_insns_lean: Vec<Vec<String>> = mach_cfg
        .blocks
        .iter()
        .map(|b| b.insns.iter().map(|i| frontend.insn_to_lean(i)).collect())
        .collect();
    let mut block_cert1_hints = frontend.compute_block_frame_hints(&mach_cfg, &entry_cc);
    if block_cert1_hints.len() != mach_cfg.blocks.len() {
        block_cert1_hints.resize(mach_cfg.blocks.len(), BlockCert1Hint::default());
    }
    for (i, hint) in block_cert1_hints.iter_mut().enumerate() {
        hint.entry_locs = canonical_params[i]
            .iter()
            .map(|l| frontend.loc_lean_name(*l))
            .collect();
        hint.undef_locs = block_undef_locs[i]
            .iter()
            .map(|l| frontend.loc_lean_name(*l))
            .collect();
    }
    let semantic_cert1_checkable =
        frontend.is_semantic_cert1_checkable(&mach_cfg, &entry_cc, &l1_fn, config.leak_model);
    let (frame_size, frame_chunks) = frontend.compute_frame_layout(&mach_cfg, &entry_cc);

    Ok(V4LiftOutput {
        mach_cfg,
        mach_block_insns_lean,
        block_cert1_hints,
        semantic_cert1_checkable,
        frame_size,
        frame_chunks,
        callee_sites,
        sym_sites,
        data_ref_sites,
        ind_call_sites,
        cfg_graph,
        dom_info,
        cutpoints,
        l1_fn,
        l2_fn,
        l2_plan,
        origin_hints,
    })
}

fn split_mach_block_at<F: IsaFrontend>(
    frontend: &F,
    mach_cfg: &mut MachCfg<F::Insn, F::Loc>,
    blk_idx: usize,
    split_idx: usize,
) -> bool {
    if !frontend.can_split_block_at(mach_cfg, blk_idx, split_idx) {
        return false;
    }
    let Some(tail_start_off) = mach_cfg
        .blocks
        .get(blk_idx)
        .and_then(|b| b.insns.get(split_idx))
        .and_then(|i| frontend.insn_start_off(i))
    else {
        return false;
    };
    let new_id = mach_cfg.blocks.len() as BlockId;
    let tail_insns = mach_cfg.blocks[blk_idx].insns.split_off(split_idx);
    let tail_static_pcs = if mach_cfg.blocks[blk_idx].static_pcs.len() > split_idx {
        mach_cfg.blocks[blk_idx].static_pcs.split_off(split_idx)
    } else {
        Vec::new()
    };
    let orig_is_exit = std::mem::replace(&mut mach_cfg.blocks[blk_idx].is_exit, false);
    let orig_is_cold = std::mem::replace(&mut mach_cfg.blocks[blk_idx].is_cold, false);
    let orig_succs = std::mem::replace(&mut mach_cfg.blocks[blk_idx].succs, vec![new_id]);
    mach_cfg.blocks.push(MachBlock {
        id: new_id,
        start_off: tail_start_off,
        insns: tail_insns,
        succs: orig_succs,
        is_exit: orig_is_exit,
        is_cold: orig_is_cold,
        static_pcs: tail_static_pcs,
    });
    true
}

#[allow(clippy::type_complexity)]
fn compute_cfg_params_and_undef_locs<F: IsaFrontend>(
    frontend: &F,
    mach_cfg: &mut MachCfg<F::Insn, F::Loc>,
    entry_cc: &CallConv<F::Loc>,
    cc_registry: &CallConvRegistry<F::Loc>,
    config: &V4LiftConfig,
) -> (
    CfgGraph,
    CfgDomInfo,
    CutpointPlan,
    Vec<Vec<F::Loc>>,
    Vec<Vec<F::Loc>>,
) {
    let max_split_rounds = mach_cfg
        .blocks
        .iter()
        .map(|b| b.insns.len())
        .sum::<usize>()
        .max(16);

    for round in 0..=max_split_rounds {
        let cfg_graph = mach_cfg.to_cfg_graph();
        let n = mach_cfg.blocks.len();
        let mut blk_effs: Vec<Vec<InsnEffect<F::Loc>>> = Vec::with_capacity(n);
        let mut summaries = Vec::with_capacity(n);
        let mut exit_live_out = Vec::with_capacity(n);
        for blk in &mach_cfg.blocks {
            let mut summary = BlockLivenessSummary::default();
            let mut effs = Vec::with_capacity(blk.insns.len());
            for insn in &blk.insns {
                let eff = frontend.insn_effect_in_cfg(insn, mach_cfg, entry_cc, cc_registry);
                summary.record_step(&eff.reads, &eff.writes, &eff.kills);
                effs.push(eff);
            }
            blk_effs.push(effs);
            summaries.push(summary);
            let live_out: BTreeSet<F::Loc> = frontend
                .exit_live_out(blk, mach_cfg, entry_cc)
                .into_iter()
                .collect();
            exit_live_out.push(live_out);
        }

        let liveness = compute_backward_liveness(n, &cfg_graph.succs, &summaries, &exit_live_out);
        let mut canonical_params = compute_canonical_block_params(
            cfg_graph.entry,
            &cfg_graph.succs,
            &liveness,
            &entry_cc.arg_locs,
            config.ssa_order,
        );

        if !frontend.supports_block_entry_undef_locs() {
            let dom_info = compute_cfg_dom(&cfg_graph);
            let cutpoints = select_cutpoints(&dom_info, config.cutpoint_policy.clone());
            return (
                cfg_graph,
                dom_info,
                cutpoints,
                canonical_params,
                vec![Vec::new(); n],
            );
        }

        let dead_blk: Vec<bool> = mach_cfg
            .blocks
            .iter()
            .map(|b| b.is_cold && b.insns.is_empty())
            .collect();
        let mut reachable = vec![false; n];
        let mut bfs_order = Vec::with_capacity(n);
        if cfg_graph.entry < n && !dead_blk[cfg_graph.entry] {
            let mut q = VecDeque::new();
            reachable[cfg_graph.entry] = true;
            q.push_back(cfg_graph.entry);
            while let Some(u) = q.pop_front() {
                bfs_order.push(u);
                for &s in &cfg_graph.succs[u] {
                    if s < n && !dead_blk[s] && !reachable[s] {
                        reachable[s] = true;
                        q.push_back(s);
                    }
                }
            }
        }
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
        for u in 0..n {
            if !reachable[u] {
                continue;
            }
            for &s in &cfg_graph.succs[u] {
                if s < n && reachable[s] && !preds[s].contains(&u) {
                    preds[s].push(u);
                }
            }
        }

        // First, split any reachable block right after a call/kill instruction if a killed
        // location is read later in the same block (other than via inline-undef `MOVK`) or flows
        // un-redefined into a multi-predecessor successor that expects it live-in.
        if round < max_split_rounds {
            let mut split_target: Option<(usize, usize)> = None;
            'find_kill_split: for bi in 0..n {
                if !reachable[bi] || mach_cfg.blocks[bi].insns.len() < 2 {
                    continue;
                }
                let insns = &mach_cfg.blocks[bi].insns;
                let effs = &blk_effs[bi];
                for i in 0..insns.len() - 1 {
                    if !frontend.is_post_kill_split_insn(&insns[i]) {
                        continue;
                    }
                    let mut killed_still_dead: BTreeSet<F::Loc> =
                        effs[i].kills.iter().copied().collect();
                    for &w in &effs[i].writes {
                        killed_still_dead.remove(&w);
                    }
                    if killed_still_dead.is_empty() {
                        continue;
                    }
                    let mut needs_split = false;
                    for j in (i + 1)..insns.len() {
                        for &r in &effs[j].reads {
                            if killed_still_dead.contains(&r)
                                && !frontend.handles_inline_undef_read(&insns[j], r)
                            {
                                needs_split = true;
                                break;
                            }
                        }
                        if needs_split {
                            break;
                        }
                        for &w in &effs[j].writes {
                            killed_still_dead.remove(&w);
                        }
                        if killed_still_dead.is_empty() {
                            break;
                        }
                    }
                    if !needs_split && !killed_still_dead.is_empty() {
                        for &s in &cfg_graph.succs[bi] {
                            if s < n
                                && reachable[s]
                                && preds[s].len() > 1
                                && killed_still_dead
                                    .iter()
                                    .any(|loc| liveness.live_in[s].contains(loc))
                            {
                                needs_split = true;
                                break;
                            }
                        }
                    }
                    if needs_split && frontend.can_split_block_at(mach_cfg, bi, i + 1) {
                        split_target = Some((bi, i + 1));
                        break 'find_kill_split;
                    }
                }
            }
            if let Some((bi, split_idx)) = split_target
                && split_mach_block_at(frontend, mach_cfg, bi, split_idx)
            {
                continue;
            }
        }

        // Fixed-point forward must-defined analysis seeding block-entry `undef_locs` on non-entry
        // blocks whose incoming predecessors all leave a live-in location undefined.
        let mut block_undef_locs: Vec<Vec<F::Loc>> = vec![Vec::new(); n];
        let entry_arg_set: BTreeSet<F::Loc> = entry_cc.arg_locs.iter().copied().collect();

        let step_block_def = |bi: usize, mut cur: BTreeSet<F::Loc>| -> BTreeSet<F::Loc> {
            for eff in &blk_effs[bi] {
                for &k in &eff.kills {
                    cur.remove(&k);
                }
                for &w in &eff.writes {
                    cur.insert(w);
                }
            }
            cur
        };

        let compute_must_def = |params: &[Vec<F::Loc>],
                                undefs: &[Vec<F::Loc>]|
         -> (Vec<Option<BTreeSet<F::Loc>>>, Vec<Option<BTreeSet<F::Loc>>>) {
            let mut avail_in: Vec<Option<BTreeSet<F::Loc>>> = vec![None; n];
            let mut def_out: Vec<Option<BTreeSet<F::Loc>>> = vec![None; n];
            if cfg_graph.entry < n && reachable[cfg_graph.entry] {
                let mut init = entry_arg_set.clone();
                for &l in &undefs[cfg_graph.entry] {
                    init.insert(l);
                }
                avail_in[cfg_graph.entry] = Some(entry_arg_set.clone());
                def_out[cfg_graph.entry] = Some(step_block_def(cfg_graph.entry, init));
            }
            let mut changed = true;
            while changed {
                changed = false;
                for bi in 0..n {
                    if !reachable[bi] || bi == cfg_graph.entry {
                        continue;
                    }
                    let mut inter: Option<BTreeSet<F::Loc>> = None;
                    for &p in &preds[bi] {
                        if let Some(p_out) = &def_out[p] {
                            inter = Some(match inter {
                                None => p_out.clone(),
                                Some(cur) => cur.intersection(p_out).copied().collect(),
                            });
                        }
                    }
                    let Some(new_avail) = inter else {
                        continue;
                    };
                    let mut entry_def: BTreeSet<F::Loc> = params[bi]
                        .iter()
                        .copied()
                        .filter(|l| new_avail.contains(l))
                        .collect();
                    for &l in &undefs[bi] {
                        entry_def.insert(l);
                    }
                    let new_out = step_block_def(bi, entry_def);
                    if avail_in[bi].as_ref() != Some(&new_avail)
                        || def_out[bi].as_ref() != Some(&new_out)
                    {
                        avail_in[bi] = Some(new_avail);
                        def_out[bi] = Some(new_out);
                        changed = true;
                    }
                }
            }
            (avail_in, def_out)
        };

        let unseedable_undef_locs = frontend.block_unseedable_undef_locs(mach_cfg, entry_cc);
        let mut avail_in;
        let mut def_out;
        loop {
            // Recompute backward liveness treating block-entry `undef_locs` as definitions at
            // block entry so seeding at the deepest frontier prunes dead upstream parameters.
            let mut eff_summaries = summaries.clone();
            for bi in 0..n {
                for &loc in &block_undef_locs[bi] {
                    eff_summaries[bi].use_before_def.remove(&loc);
                    eff_summaries[bi].def_or_kill.insert(loc);
                }
            }
            let cur_liveness =
                compute_backward_liveness(n, &cfg_graph.succs, &eff_summaries, &exit_live_out);
            canonical_params = compute_canonical_block_params(
                cfg_graph.entry,
                &cfg_graph.succs,
                &cur_liveness,
                &entry_cc.arg_locs,
                config.ssa_order,
            );
            for bi in 0..n {
                if bi != cfg_graph.entry && !block_undef_locs[bi].is_empty() {
                    canonical_params[bi].retain(|loc| !block_undef_locs[bi].contains(loc));
                }
            }

            let res = compute_must_def(&canonical_params, &block_undef_locs);
            avail_in = res.0;
            def_out = res.1;
            let mut seeded_any = false;
            // Walk deepest-first (reverse BFS from entry) and seed one frontier block at a time
            // before recomputing liveness + must-def, avoiding redundant upstream seeding.
            for &bi in bfs_order.iter().rev() {
                if bi == cfg_graph.entry {
                    continue;
                }
                let Some(avail) = avail_in[bi].as_ref() else {
                    continue;
                };
                let Some(forbidden) = unseedable_undef_locs.get(bi).and_then(|o| o.as_ref()) else {
                    continue;
                };
                let to_seed: Vec<F::Loc> = canonical_params[bi]
                    .iter()
                    .copied()
                    .filter(|&loc| {
                        !avail.contains(&loc)
                            && preds[bi].iter().all(|&p| {
                                def_out[p].as_ref().is_none_or(|s| !s.contains(&loc))
                            })
                            && !forbidden.contains(&loc)
                    })
                    .collect();
                if !to_seed.is_empty() {
                    for loc in to_seed {
                        if !block_undef_locs[bi].contains(&loc) {
                            block_undef_locs[bi].push(loc);
                        }
                    }
                    seeded_any = true;
                    break;
                }
            }
            if !seeded_any {
                break;
            }
        }

        // If any join block still has a live-in parameter undefined on a predecessor that could
        // not seed it at block entry (e.g., callee-saved register spilled mid-prologue), split
        // that predecessor right before its terminator so the single-pred tail can seed it.
        if round < max_split_rounds {
            let mut fallback_split: Option<(usize, usize)> = None;
            'find_join_split: for bi in 0..n {
                if !reachable[bi] || bi == cfg_graph.entry {
                    continue;
                }
                let Some(avail) = avail_in[bi].as_ref() else {
                    continue;
                };
                for &loc in &canonical_params[bi] {
                    if avail.contains(&loc) {
                        continue;
                    }
                    for &p in &preds[bi] {
                        let missing_in_p = def_out[p].as_ref().is_some_and(|s| !s.contains(&loc));
                        let len = mach_cfg.blocks[p].insns.len();
                        if missing_in_p
                            && len >= 2
                            && frontend.can_split_block_at(mach_cfg, p, len - 1)
                        {
                            fallback_split = Some((p, len - 1));
                            break 'find_join_split;
                        }
                    }
                }
            }
            if let Some((p, split_idx)) = fallback_split
                && split_mach_block_at(frontend, mach_cfg, p, split_idx)
            {
                continue;
            }
        }

        let dom_info = compute_cfg_dom(&cfg_graph);
        let cutpoints = select_cutpoints(&dom_info, config.cutpoint_policy.clone());
        return (
            cfg_graph,
            dom_info,
            cutpoints,
            canonical_params,
            block_undef_locs,
        );
    }

    unreachable!("compute_cfg_params_and_undef_locs always returns by round == max_split_rounds")
}
