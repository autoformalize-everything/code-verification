/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse5

/-!
# `libsignal-cli` `Stores::commit` Entry Borrowing, Cleanup, & Empty-Prefix Loop (`Cli.MainExecCommit1`)

Defines `CommitEnv` over `CliAllocIface` (unifying worst-case `MallocngIface` and pooled `.gib2`
`DeserHeap0` commit runs), and proves `DirEntryRest` slice borrowing, post-`Dir` deallocation
(`+0xa70 .. +0xad8`), and the `dirBytes = []` (`pathLen = 0`) entry loop (`+0x9ec .. +0xa70`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecCommit1

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk CodeAtomLoaded MachineRegs StackBelow
  Reaches ReachesAt emp ptsTo ptsToU64 ptsToUninit regsOwn fdCredit fsEntries cStringOfBytes
  updateFsEntries sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_right pers_dup
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpy_uninit_sym_ok memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rawVecGrowCapGen
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (DirEntrySliceOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx DirChanges cliAllLoadedCtx_to_mainCore
)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx writeFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP file_cap_le_max_malloc_req mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
  reallocPhysCost_le_io_step reallocSlotsCost_le_io_step writeFileOkSpec
  reaches_inspect_regs reaches_bupd_focus bv_sub_of_le64 readSlice_zero_leBytes64_pair
  readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.Io (
  write_file_ok_sym_ok writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirEffectivePath)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  reaches_bind_framed reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24
  reaches_forget_vec_data ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitEntryValid CommitDirValid commitDirChanges COMMIT_ENTRY_PHYS COMMIT_ENTRY_SLOTS
  DirHeapOwn MainCalleeDeps MainSimdPreserved mainStackNeed
)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  VecHeapOwn rustVecU8Own_to_vecHeapOwn rustVecU8Own_of_vecHeapOwn
)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  writeFileOkSpec_frameX16 writeFileOkSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 0. Unified `CommitEnv` over `CliAllocIface` -/

/-- Allocator-parametric environment for `Stores::commit` (`+0x8ac .. +0xf74`), covering both
stateless worst-case `MallocngIface` (`MainExecMain1`) and amortized `.gib2` `DeserHeap0`
(`MainExecCommitPool`). -/
structure CommitEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) where
  alloc : CliAllocIface onExit pl ctx
  hpl : CliAllPlacement pl
  hctx : ctx ⊢ CliAllLoadedCtx pl
  hmain : ctx ⊢ CodeAtomLoaded mainAtom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  entryPhys : Nat
  entrySlots : Nat
  remCap : Nat
  KeyOk : Nat → List (BitVec 8) → Prop
  hrem_alloc : alloc.allocStackNeed ≤ remCap
  hrem_realloc : 112 + alloc.reallocStackNeed ≤ remCap
  hrem_free : alloc.freeStackNeed ≤ remCap
  hrem_wf : 4304 ≤ remCap
  hmax_req : 8192 ≤ alloc.maxReq
  hwrite : ∀ pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes,
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx
      (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes)
  hempty_budget : ∀ k : List (BitVec 8), 1 ≤ k.length → k.length ≤ 4096 → KeyOk 0 k →
    alloc.allocPhys k.length ≤ entryPhys ∧ alloc.allocSlots k.length ≤ entrySlots
  hnonempty_budget : ∀ (d : Nat) (k : List (BitVec 8)), 1 ≤ d → d ≤ 32 → d + 1 + k.length < 4096 → KeyOk d k →
    let cap1 := rawVecGrowCapGen 1 d (d + 1)
    let cap2 := rawVecGrowCapGen 1 cap1 ((d + 1) + k.length)
    alloc.allocPhys d + alloc.reallocPhys cap1 +
      (if d + 1 + k.length ≤ cap1 then 0 else alloc.reallocPhys cap2) ≤ entryPhys ∧
    alloc.allocSlots d + alloc.reallocSlots cap1 +
      (if d + 1 + k.length ≤ cap1 then 0 else alloc.reallocSlots cap2) ≤ entrySlots

@[expose] def CommitDirKeyOk (KeyOk : Nat → List (BitVec 8) → Prop) (dirLen : Nat) (ch : DirChanges) : Prop :=
  ∀ kv ∈ ch, KeyOk dirLen kv.1

theorem rawVecGrowCapGen_le_bound {oldCap reqCap bound : Nat}
    (h8 : 8 ≤ bound) (hreq : reqCap ≤ bound) (hdbl : 2 * oldCap ≤ bound) :
    rawVecGrowCapGen 1 oldCap reqCap ≤ bound := by
  unfold rawVecGrowCapGen VerifiedLibraries.RustStd.rawVecMinNonZeroCap
  simp only [↓reduceIte, Nat.max_le]; exact ⟨⟨hreq, hdbl⟩, h8⟩

def CommitEnv.ofMainCalleeDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    CommitEnv onExit pl ctx where
  alloc := CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa deps.placement.hrm.runtime deps.runtimeCtx deps.mallocCtx)
    (fun ptr bs oldReq pa sa => rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa deps.placement.hrm.runtime deps.runtimeCtx deps.mallocCtx)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa deps.placement.hrm.runtime deps.runtimeCtx deps.mallocCtx)
  hpl := deps.placement
  hctx := deps.loadedCtx
  hmain := deps.mainCode
  hrt := deps.runtimeCtx
  entryPhys := COMMIT_ENTRY_PHYS
  entrySlots := COMMIT_ENTRY_SLOTS
  remCap := mainStackRem m rstk
  KeyOk := fun _ _ => True
  hrem_alloc := by dsimp only [CliAllocIface.ofMallocng, mainStackRem]; omega
  hrem_realloc := by
    dsimp only [CliAllocIface.ofMallocng, mainStackRem]
    change 112 + max 64 m.reallocStackNeed ≤ _; omega
  hrem_free := by dsimp only [CliAllocIface.ofMallocng, mainStackRem]; omega
  hrem_wf := by dsimp only [mainStackRem]; omega
  hmax_req := by dsimp only [CliAllocIface.ofMallocng]; decide
  hwrite pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes :=
    AbiCallOk.mono_ctx
      (Entails.trans (cliAllLoadedCtx_to_mainCore deps.loadedCtx) (by unfold CliMainCoreLoadedCtx; sep_cancel))
      (write_file_ok_sym_ok pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes deps.placement.io Entails.rfl)
  hempty_budget k _ hk4096 _ := by
    dsimp only [CliAllocIface.ofMallocng, COMMIT_ENTRY_PHYS, COMMIT_ENTRY_SLOTS]
    have hfc : k.length ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
    have hp := mallocPhysCost_le_io_step hfc
    have hs := mallocSlotsCost_le_io_step k.length
    omega
  hnonempty_budget d k _ hd32 htot _ := by
    dsimp only [CliAllocIface.ofMallocng, COMMIT_ENTRY_PHYS, COMMIT_ENTRY_SLOTS]
    have hfc_d : d ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
    have hcap1_le : rawVecGrowCapGen 1 d (d + 1) ≤ 64 := rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
    have hfc_c1 : rawVecGrowCapGen 1 d (d + 1) ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
    have hcap2_le : rawVecGrowCapGen 1 (rawVecGrowCapGen 1 d (d + 1)) (d + 1 + k.length) ≤ 8192 :=
      rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
    have hfc_c2 : rawVecGrowCapGen 1 (rawVecGrowCapGen 1 d (d + 1)) (d + 1 + k.length) ≤ FILE_CAP := by
      dsimp [FILE_CAP]; omega
    have hp_d := mallocPhysCost_le_io_step hfc_d
    have hp_c1 := reallocPhysCost_le_io_step hfc_c1
    have hp_c2 := reallocPhysCost_le_io_step hfc_c2
    have hs_d := mallocSlotsCost_le_io_step d
    have hs_c1 := reallocSlotsCost_le_io_step (rawVecGrowCapGen 1 d (d + 1))
    have hs_c2 := reallocSlotsCost_le_io_step (rawVecGrowCapGen 1 (rawVecGrowCapGen 1 d (d + 1)) (d + 1 + k.length))
    constructor <;> split_ifs <;> omega

theorem CommitEnv.ofMainCalleeDeps_Heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).alloc.Heap = m.Heap := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

theorem CommitEnv.ofMainCalleeDeps_Block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).alloc.Block = m.Block := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

theorem CommitEnv.ofMainCalleeDeps_remCap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).remCap = mainStackRem m rstk := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

theorem CommitEnv.ofMainCalleeDeps_entryPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).entryPhys = COMMIT_ENTRY_PHYS := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

theorem CommitEnv.ofMainCalleeDeps_entrySlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).entrySlots = COMMIT_ENTRY_SLOTS := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

theorem CommitEnv.ofMainCalleeDeps_KeyOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).KeyOk = fun _ _ => True := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

/-! ## 1. `DirEntryRest` Borrowing & Framing Helpers -/

theorem reaches_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} (h : P ⊢ Q) : Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ Q) :=
  Reaches.mono_pre (pure_sepConj_intro_left (rfl : pc = pc) h)
    (Reaches.refl_post onExit pc (fun pc' => ⌜pc' = pc⌝ ∗ Q))

private theorem reaches_inspect_regs3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {U ctx : SepProp} {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ r : MachineRegs, r = rb → Reaches onExit pc (U ∗ ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (U ∗ ctx ∗ regsOwn rb ∗ rest) post := hk rb rfl

private theorem spF_aligned {sp : BitVec 64} (hal : sp.toNat % 16 = 0) (_hbnd : 1248 ≤ sp.toNat) :
    (sp - 1248#64).toNat % 16 = 0 := by bv_omega

private def VecHeapRest (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp
   else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)

private theorem vecHeapOwn_split (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    VecHeapOwn block cap bufPtr bs ⊢
      ⌜bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo bufPtr .full bs ∗ VecHeapRest block cap bufPtr bs := by
  unfold VecHeapOwn VecHeapRest; apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hbnd⟩
  refine pure_sepConj_intro_left (by omega) ?_
  by_cases hc : cap = 0
  · have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc; subst hbs; simp only [↓reduceIte, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
    exact pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ Entails.rfl
  · simp only [hc, ↓reduceIte]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ Entails.rfl))

private theorem vecHeapOwn_unsplit (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo bufPtr .full bs ∗ VecHeapRest block cap bufPtr bs) ⊢ VecHeapOwn block cap bufPtr bs := by
  unfold VecHeapRest VecHeapOwn
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsTo bufPtr .full bs ∗
      if cap = 0 then emp else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) ?_
  apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hbnd⟩
  refine pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ ?_
  by_cases hc : cap = 0
  · have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc; subst hbs; simp only [↓reduceIte, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

/-- Unmodified capacity headers and heap-block remainders of a 48-byte `(k, v)` `Dir` entry. -/
def DirEntryRest (block : BitVec 64 → Nat → SepProp)
    (elemPtr kPtr vPtr : BitVec 64) (k v : List (BitVec 8)) : SepProp :=
  ∃ₛ (kCap vCap : Nat),
    ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ (elemPtr + 24#64).toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
    VecHeapRest block kCap kPtr k ∗ VecHeapRest block vCap vPtr v

theorem dirEntry_borrow (block : BitVec 64 → Nat → SepProp)
    (elemPtr : BitVec 64) (k v : List (BitVec 8)) :
    (RustVecU8Own block elemPtr .full k ∗ RustVecU8Own block (elemPtr + 24#64) .full v) ⊢
      ∃ₛ (kPtr vPtr : BitVec 64),
        ⌜kPtr.toNat + k.length ≤ 2 ^ 64 ∧ vPtr.toNat + v.length ≤ 2 ^ 64⌝ ∗
        ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
        ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
        ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
        ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest block elemPtr kPtr vPtr k v := by
  refine Entails.trans (sepConj_mono (rustVecU8Own_to_vecHeapOwn block elemPtr k)
    (rustVecU8Own_to_vecHeapOwn block (elemPtr + 24#64) v)) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro kCap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro kPtr
  rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro vCap
  rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro vPtr
  simp only [AtomSep.sepConj_assoc]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ kCap < 2 ^ 63⌝ ∗ ⌜(elemPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ vCap < 2 ^ 63⌝ ∗
    VecHeapOwn block kCap kPtr k ∗ VecHeapOwn block vCap vPtr v ∗
    ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) .full kPtr ∗
    ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
    ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
    (ptsToU64 ((elemPtr + 24#64) + 8#64) .full vPtr ∗
      ptsToU64 ((elemPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 v.length))) ?_
  apply pure_sepConj_elim_left; intro ⟨hk24, _⟩; apply pure_sepConj_elim_left; intro ⟨hv24, _⟩
  refine Entails.trans (sepConj_mono (vecHeapOwn_split block kCap kPtr k)
    (sepConj_mono_left _ (vecHeapOwn_split block vCap vPtr v))) ?_
  simp only [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro hkb
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜vPtr.toNat + v.length ≤ 2 ^ 64⌝ ∗ ptsTo kPtr .full k ∗ VecHeapRest block kCap kPtr k ∗
    ptsTo vPtr .full v ∗ VecHeapRest block vCap vPtr v ∗
    ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) .full kPtr ∗
    ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
    ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
    (ptsToU64 ((elemPtr + 24#64) + 8#64) .full vPtr ∗
      ptsToU64 ((elemPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 v.length))) ?_
  apply pure_sepConj_elim_left; intro hvb
  have hvpair : (ptsToU64 ((elemPtr + 24#64) + 8#64) .full vPtr ∗
      ptsToU64 ((elemPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 v.length)) =
      ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) := by
    have a1 : (elemPtr + 24#64) + 8#64 = elemPtr + 32#64 := by bv_omega
    have a2 : (elemPtr + 24#64) + 16#64 = (elemPtr + 32#64) + 8#64 := by bv_omega
    rw [a1, a2, ← ptsToU64_pair_eq]
  rw [hvpair]
  refine Entails.trans ?_ (sepExists_intro _ kPtr); refine Entails.trans ?_ (sepExists_intro _ vPtr)
  refine pure_sepConj_intro_left ⟨hkb, hvb⟩ ?_; unfold DirEntryRest ptsToU64
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗ ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
    ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
    ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗
    (ptsTo elemPtr .full (leBytes64 (BitVec.ofNat 64 kCap)) ∗ ptsTo (elemPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 vCap)) ∗
      VecHeapRest block kCap kPtr k ∗ VecHeapRest block vCap vPtr v)) ?_
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))
  refine Entails.trans ?_ (sepExists_intro _ kCap); refine Entails.trans ?_ (sepExists_intro _ vCap)
  exact pure_sepConj_intro_left ⟨hk24, hv24⟩ Entails.rfl

theorem dirEntry_restore (block : BitVec 64 → Nat → SepProp)
    (elemPtr kPtr vPtr : BitVec 64) (k v : List (BitVec 8)) :
    (ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
      ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
      ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
      ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest block elemPtr kPtr vPtr k v) ⊢
      (RustVecU8Own block elemPtr .full k ∗ RustVecU8Own block (elemPtr + 24#64) .full v) := by
  unfold DirEntryRest; simp only [AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro kCap; apply sepExists_elim; intro vCap
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ (elemPtr + 24#64).toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗ ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
    ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
    ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗
    ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
    VecHeapRest block kCap kPtr k ∗ VecHeapRest block vCap vPtr v) ?_
  apply pure_sepConj_elim_left; intro ⟨hk24, hv24⟩
  have hvpair : ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) =
      (ptsToU64 ((elemPtr + 24#64) + 8#64) .full vPtr ∗
        ptsToU64 ((elemPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 v.length)) := by
    have a1 : (elemPtr + 24#64) + 8#64 = elemPtr + 32#64 := by bv_omega
    have a2 : (elemPtr + 24#64) + 16#64 = (elemPtr + 32#64) + 8#64 := by bv_omega
    rw [a1, a2, ptsToU64_pair_eq]
  rw [hvpair]; unfold ptsToU64
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo elemPtr .full (leBytes64 (BitVec.ofNat 64 kCap)) ∗ ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
      ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
      (ptsTo kPtr .full k ∗ VecHeapRest block kCap kPtr k)) ∗
    (ptsTo (elemPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 vCap)) ∗
      ptsTo ((elemPtr + 24#64) + 8#64) .full (leBytes64 vPtr) ∗
      ptsTo ((elemPtr + 24#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 v.length)) ∗
      (ptsTo vPtr .full v ∗ VecHeapRest block vCap vPtr v))) ?_
  exact sepConj_mono
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (vecHeapOwn_unsplit block kCap kPtr k)))) (rustVecU8Own_of_vecHeapOwn block hk24))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (vecHeapOwn_unsplit block vCap vPtr v)))) (rustVecU8Own_of_vecHeapOwn block hv24))

theorem reaches_bind_ctx {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {ctx Rest A Q Frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hstep : ReachesAt onExit pc nextPc A Q) (hperm : (ctx ∗ (ctx ∗ Rest)) ⊢ A ∗ Frame)
    (hcont : Reaches onExit nextPc (Q ∗ Frame) post) : Reaches onExit pc (ctx ∗ Rest) post := by
  have hdup : (ctx ∗ Rest) ⊢ (ctx ∗ (ctx ∗ Rest)) := by
    conv => lhs; rw [pers_dup (P := ctx)]
    rw [AtomSep.sepConj_assoc]; exact Entails.rfl
  exact reaches_bind_framed (Entails.trans hdup hperm) hstep hcont

theorem getLsbD_63_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]; exact Nat.testBit_lt_two_pow hn

/-! ## 2. Post-`Dir` Cleanup (`+0xa94 .. +0xad8`) -/

/-- Preserved callee-saved/loop-outer registers across `+0xa94 .. +0xac0`. -/
@[expose] def FreeLoopRegs (rb0 : MachineRegs) (spF cstrBufPtr bufPtr : BitVec 64)
    (nextIdx pairsLen dirCap : Nat) (storesBase : BitVec 64) (r : MachineRegs) : Prop :=
  r.sp = spF ∧ r.x19 = cstrBufPtr ∧ r.x22 = bufPtr ∧ r.x23 = BitVec.ofNat 64 nextIdx ∧
  r.x24 = BitVec.ofNat 64 pairsLen ∧ r.x25 = storesBase ∧ r.x26 = 40#64 ∧
  r.x27 = BitVec.ofNat 64 dirCap ∧ r.x29 = rb0.sp - 96#64 ∧ MainSimdPreserved rb0 r

private theorem main_commit_free_entry_one_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 rb : MachineRegs} {cstrBufPtr bufPtr storesBase elemPtr x20v : BitVec 64}
    {nextIdx pairsLen dirCap pa sa : Nat} {k v : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat)
    (hregs : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb)
    (hx20 : rb.x20 = x20v) (hx21 : rb.x21 = elemPtr + 32#64) :
    ReachesAt onExit (pl.atomAddr mainAtom.id + 0xa94#64) (pl.atomAddr mainAtom.id + 0xa88#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
        RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v ∗
        E.alloc.Heap pa sa)
      (∃ₛ rb' : MachineRegs,
        ⌜FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb' ∧
          rb'.x20 = x20v ∧ rb'.x21 = elemPtr + 32#64⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
        ptsToUninit elemPtr 48 ∗ E.alloc.Heap pa sa) := by
  unfold ReachesAt
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  have hven_aa4 := E.hpl.hrm.no_veneers mainAtom.id 0xaa4
  have hven_ab8 := E.hpl.hrm.no_veneers mainAtom.id 0xab8
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  have hfree_stk : E.alloc.freeStackNeed ≤ E.remCap := E.hrem_free
  have hsp0_cur := hregs.1
  let rb_in : MachineRegs := { rb with sp := rb0.sp - 1248#64, x20 := x20v, x21 := elemPtr + 32#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp0_cur hx20 hx21 ⊢; subst hsp0_cur hx20 hx21; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  refine reaches_bind_ctx (nextPc := pl.atomAddr mainAtom.id + 0xaa8#64)
    (A := ctx ∗ regsOwn rb_in ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
      RustVecU8Own E.alloc.Block elemPtr .full k ∗ E.alloc.Heap pa sa)
    (Q := ∃ₛ r1 : MachineRegs,
      ⌜FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase r1 ∧
        r1.x20 = x20v ∧ r1.x21 = elemPtr + 32#64⌝ ∗
      regsOwn r1 ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ ptsToUninit elemPtr 24 ∗ E.alloc.Heap pa sa)
    (by
      unfold ReachesAt; sym_open_inv [RustVecU8Own] as ⟨cap, kBufPtr, _, _, _, _, _⟩
      sym_steps; sym_branch hcbz
      · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
        subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_inspect_regs3 fun rCur hrCur => reaches_here (Entails.trans ?_ (sepExists_intro _ rCur))
        have hp : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rCur ∧
            rCur.x20 = x20v ∧ rCur.x21 = elemPtr + 32#64 := by
          rw [hrCur]; exact ⟨⟨rfl, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1, hregs.2.2.2.2.2.1,
            hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2⟩, rfl, rfl⟩
        exact pure_sepConj_intro_left hp (Entails.trans (by sep_perm) (sepConj_elim_right ctx _))
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data kBufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps
        sym_call (E.alloc.dealloc_ok kBufPtr cap pa sa)
        have hsimd_k := mainSimdPreserved_step hregs.2.2.2.2.2.2.2.2.2 hcs
        refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_inspect_regs3 fun rCur hrCur => reaches_here (Entails.trans ?_ (sepExists_intro _ rCur))
        have hp : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rCur ∧
            rCur.x20 = x20v ∧ rCur.x21 = elemPtr + 32#64 := by
          rw [hrCur]; exact ⟨⟨rfl, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1, hregs.2.2.2.2.2.1,
            hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.1, hsimd_k⟩, rfl, rfl⟩
        exact pure_sepConj_intro_left hp (Entails.trans (by sep_perm) (sepConj_elim_right ctx _)))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rb1, hregs1, hx20_1, hx21_1⟩
  have hsp1 := hregs1.1
  let rb1_in : MachineRegs := { rb1 with sp := rb0.sp - 1248#64, x20 := x20v, x21 := elemPtr + 32#64 }
  have hrb1 : rb1 = rb1_in := by
    cases rb1; dsimp only [rb1_in] at hsp1 hx20_1 hx21_1 ⊢; subst hsp1 hx20_1 hx21_1; rfl
  rw [show regsOwn rb1 = regsOwn rb1_in from congrArg regsOwn hrb1]; clear hrb1
  refine reaches_bind_framed (nextPc := pl.atomAddr mainAtom.id + 0xa88#64)
    (A := ctx ∗ regsOwn rb1_in ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
      RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v ∗ E.alloc.Heap pa sa)
    (Q := ∃ₛ r2 : MachineRegs,
      ⌜FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase r2 ∧
        r2.x20 = x20v ∧ r2.x21 = elemPtr + 32#64⌝ ∗
      regsOwn r2 ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
      ptsToUninit (elemPtr + 24#64) 24 ∗ E.alloc.Heap pa sa)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_open_inv [RustVecU8Own] as ⟨cap, vBufPtr, _, _, _, _, _⟩
      sym_steps; sym_branch hcbz
      · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
        subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 (elemPtr + 24#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_inspect_regs3 fun rCur hrCur => reaches_here (Entails.trans ?_ (sepExists_intro _ rCur))
        have hp : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rCur ∧
            rCur.x20 = x20v ∧ rCur.x21 = elemPtr + 32#64 := by
          rw [hrCur]; exact ⟨⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1, hregs1.2.2.2.2.2.1,
            hregs1.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.2.2⟩, rfl, rfl⟩
        exact pure_sepConj_intro_left hp (Entails.trans (by sep_perm) (sepConj_elim_right ctx _))
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data vBufPtr cap _ (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps
        sym_call (E.alloc.dealloc_ok vBufPtr cap pa sa)
        have hsimd_v := mainSimdPreserved_step hregs1.2.2.2.2.2.2.2.2.2 hcs
        sym_steps 1
        refine reaches_forget_vecHdr24 (elemPtr + 24#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_inspect_regs3 fun rCur hrCur => reaches_here (Entails.trans ?_ (sepExists_intro _ rCur))
        have hp : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rCur ∧
            rCur.x20 = x20v ∧ rCur.x21 = elemPtr + 32#64 := by
          rw [hrCur]; exact ⟨⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1, hregs1.2.2.2.2.2.1,
            hregs1.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.2.1, hsimd_v⟩, rfl, rfl⟩
        exact pure_sepConj_intro_left hp (Entails.trans (by sep_perm) (sepConj_elim_right ctx _))) ?_
  sym_open_inv as ⟨rb2, hregs2, hx20_2, hx21_2⟩
  refine reaches_merge_uninit elemPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_here (Entails.trans ?_ (sepExists_intro _ rb2))
  exact pure_sepConj_intro_left ⟨hregs2, hx20_2, hx21_2⟩ (by sep_perm)

private theorem cons2_ne_one {n : Nat} (hn : n + 1 + 1 < 2 ^ 63) :
    BitVec.ofNat 64 (n + 1 + 1) ≠ 1#64 := by
  intro heq
  have htn : (BitVec.ofNat 64 (n + 1 + 1)).toNat = 1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; omega

theorem main_commit_free_entries_loop_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 : MachineRegs} {cstrBufPtr bufPtr storesBase : BitVec 64}
    {nextIdx pairsLen dirCap pa sa : Nat}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : DirChanges) (elemPtr : BitVec 64) (rb : MachineRegs),
      (kv :: rest).length < 2 ^ 63 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb →
      rb.x20 = BitVec.ofNat 64 (kv :: rest).length → rb.x21 = elemPtr + 32#64 →
      ReachesAt onExit (pl.atomAddr mainAtom.id + 0xa94#64) (pl.atomAddr mainAtom.id + 0xac0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
          DirEntrySliceOwn E.alloc.Block elemPtr .full (kv :: rest) ∗ E.alloc.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
          ptsToUninit elemPtr (48 * (kv :: rest).length) ∗ E.alloc.Heap pa sa) := by
  intro kv rest
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  induction rest generalizing kv with
  | nil =>
    rcases kv with ⟨k, v⟩; intro elemPtr rb hlen hbnd hregs hx20 hx21
    unfold ReachesAt; dsimp only [DirEntrySliceOwn]
    refine reaches_bind_ctx (main_commit_free_entry_one_gen (pa := pa) (sa := sa) E hsp0_al hsp0_bnd hregs hx20 hx21)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx20_1, hx21_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 = { rb1 with sp := rb0.sp - 1248#64, x20 := 1#64, x21 := elemPtr + 32#64 } := by
      cases rb1; dsimp only [List.length_singleton] at hsp1 hx20_1 hx21_1 ⊢; subst hsp1 hx20_1 hx21_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    simp only [List.length_singleton, Nat.mul_one]; sym_steps 2; sym_branch hbr_eq
    refine reaches_inspect_regs fun rbE hrbE => reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
    have hregsE : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rbE := by
      rw [hrbE]; exact ⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1,
        hregs1.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.1,
        hregs1.2.2.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.2.2⟩
    exact pure_sepConj_intro_left hregsE (Entails.trans (by sep_perm) (sepConj_elim_right ctx _))
  | cons kv2 rest2 ih =>
    rcases kv with ⟨k, v⟩; intro elemPtr rb hlen hbnd hregs hx20 hx21
    unfold ReachesAt
    rw [show DirEntrySliceOwn E.alloc.Block elemPtr .full ((k, v) :: kv2 :: rest2) =
      (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v ∗
        DirEntrySliceOwn E.alloc.Block (elemPtr + 48#64) .full (kv2 :: rest2)) from rfl]
    refine reaches_bind_ctx (main_commit_free_entry_one_gen (pa := pa) (sa := sa) E hsp0_al hsp0_bnd hregs hx20 hx21)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx20_1, hx21_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 =
        { rb1 with sp := rb0.sp - 1248#64, x20 := BitVec.ofNat 64 (((k, v) :: kv2 :: rest2).length),
                   x21 := elemPtr + 32#64 } := by
      cases rb1; dsimp only at hsp1 hx20_1 hx21_1 ⊢; subst hsp1 hx20_1 hx21_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    sym_steps 2; sym_branch hbr_eq
    · exact absurd (beq_iff_eq.mp hbr_eq) (cons2_ne_one (by simp only [List.length_cons] at hlen; exact hlen))
    · refine reaches_inspect_regs fun rbNext hrbNext => ?_
      have hregsN : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rbNext := by
        rw [hrbNext]; exact ⟨rfl, hregs1.2.1, hregs1.2.2.1, hregs1.2.2.2.1, hregs1.2.2.2.2.1,
          hregs1.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.1,
          hregs1.2.2.2.2.2.2.2.2.1, hregs1.2.2.2.2.2.2.2.2.2⟩
      have hx20N : rbNext.x20 = BitVec.ofNat 64 ((kv2 :: rest2).length) := by
        rw [hrbNext]; dsimp only [List.length_cons]
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
            bv_sub_of_le64 (by simp only [List.length_cons] at hlen; omega) (by omega)]; congr 1
      have hx21N : rbNext.x21 = (elemPtr + 48#64) + 32#64 := by
        rw [hrbNext]; dsimp only; rw [BitVec.add_assoc]; rfl
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih kv2 (elemPtr + 48#64) rbNext (by simp only [List.length_cons] at hlen ⊢; omega)
          (by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
                Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
              simp only [List.length_cons] at hbnd ⊢; omega)
          hregsN hx20N hx21N) ?_
      sym_open_inv as ⟨rbE, hregsE⟩
      have hu : ptsToUninit elemPtr (48 * ((k, v) :: kv2 :: rest2).length) =
          (ptsToUninit elemPtr 48 ∗ ptsToUninit (elemPtr + 48#64) (48 * (kv2 :: rest2).length)) := by
        simp only [List.length_cons]
        rw [show 48 * (rest2.length + 1 + 1) = 48 + 48 * (rest2.length + 1) by omega]
        exact AtomSep.ptsToUninit_add (addr := elemPtr) (m := 48) (n := 48 * (rest2.length + 1))
          (by simp only [List.length_cons] at hbnd; omega)
      refine reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
      exact pure_sepConj_intro_left hregsE (by rw [hu]; sep_perm)

theorem main_commit_free_entries_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {cstrBufPtr bufPtr storesBase : BitVec 64}
    {nextIdx pairsLen dirCap pa sa : Nat}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : DirChanges) (elemPtr : BitVec 64) (rb : MachineRegs),
      (kv :: rest).length < 2 ^ 63 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb →
      rb.x20 = BitVec.ofNat 64 (kv :: rest).length → rb.x21 = elemPtr + 32#64 →
      ReachesAt onExit (pl.atomAddr mainAtom.id + 0xa94#64) (pl.atomAddr mainAtom.id + 0xac0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          DirEntrySliceOwn m.Block elemPtr .full (kv :: rest) ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit elemPtr (48 * (kv :: rest).length) ∗ m.Heap pa sa) :=
  main_commit_free_entries_loop_gen (CommitEnv.ofMainCalleeDeps deps) hsp0_al
    (by dsimp [mainStackNeed] at hsp0_bnd; omega)

/-- Frees `dir.bufPtr` (`48 * dirCap` B when `dirCap ≠ 0`) from `+0xac0` to `+0xad8` over `CommitEnv`. -/
theorem main_commit_free_dir_at_ac0_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 rb : MachineRegs} {cstrBufPtr bufPtr storesBase : BitVec 64}
    {nextIdx pairsLen dirCap pa sa : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat)
    (hcap63 : dirCap < 2 ^ 63) (hbuf_nz : bufPtr ≠ 0#64)
    (hregs : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb0.sp - 1248#64 → rb'.x19 = cstrBufPtr →
      rb'.x23 = BitVec.ofNat 64 nextIdx → rb'.x24 = BitVec.ofNat 64 pairsLen →
      rb'.x25 = storesBase → rb'.x26 = 40#64 → rb'.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xad8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ E.alloc.Heap pa sa ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xac0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
        (if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ E.alloc.Block bufPtr (48 * dirCap)) ∗
        E.alloc.Heap pa sa ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  have hven_ad4 := E.hpl.hrm.no_veneers mainAtom.id 0xad4
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  have hfree_stk : E.alloc.freeStackNeed ≤ E.remCap := E.hrem_free
  rcases hregs with ⟨hsp, h19, h22, h23, h24, h25, h26, h27, h29, hsimd⟩
  let rb_in : MachineRegs := { rb with sp := rb0.sp - 1248#64, x22 := bufPtr, x27 := BitVec.ofNat 64 dirCap }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h22 h27 ⊢; subst hsp h22 h27; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_branch hbr_z
  · have hc0 : dirCap = 0 := by
      have hb := beq_iff_eq.mp hbr_z; have htn : (BitVec.ofNat 64 dirCap).toNat = 0 := by rw [hb]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; exact htn
    subst hc0; simp only [↓reduceIte, AtomSep.emp_sepConj]
    refine reaches_inspect_regs fun rbE hrbE => hk rbE (by rw [hrbE]) (by rw [hrbE]; exact h19)
      (by rw [hrbE]; exact h23) (by rw [hrbE]; exact h24) (by rw [hrbE]; exact h25)
      (by rw [hrbE]; exact h26) (by rw [hrbE]; exact h29) (by rw [hrbE]; exact hsimd)
  · have hc_ne : dirCap ≠ 0 := fun h0 => by subst h0; simp at hbr_z
    simp only [hc_ne, ↓reduceIte]; sym_steps 4
    sym_call (E.alloc.dealloc_ok bufPtr (48 * dirCap) pa sa)
    have hsimd_ret := mainSimdPreserved_step hsimd hcs
    refine reaches_inspect_regs fun rbE hrbE => Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ E.alloc.Heap pa sa ∗ rest)
      (by sep_perm) (hk rbE (by rw [hrbE]) (by rw [hrbE]; exact h19) (by rw [hrbE]; exact h23)
        (by rw [hrbE]; exact h24) (by rw [hrbE]; exact h25) (by rw [hrbE]; exact h26)
        (by rw [hrbE]; exact h29) (by rw [hrbE]; exact hsimd_ret))

/-- Frees `dir.bufPtr` (`48 * dirCap` B when `dirCap ≠ 0`) from `+0xac0` to `+0xad8`. -/
theorem main_commit_free_dir_at_ac0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr bufPtr storesBase : BitVec 64}
    {nextIdx pairsLen dirCap pa sa : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hcap63 : dirCap < 2 ^ 63) (hbuf_nz : bufPtr ≠ 0#64)
    (hregs : FreeLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr bufPtr nextIdx pairsLen dirCap storesBase rb)
    (hk : ∀ rb' : MachineRegs, rb'.sp = rb0.sp - 1248#64 → rb'.x19 = cstrBufPtr →
      rb'.x23 = BitVec.ofNat 64 nextIdx → rb'.x24 = BitVec.ofNat 64 pairsLen →
      rb'.x25 = storesBase → rb'.x26 = 40#64 → rb'.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb' →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xad8#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ m.Heap pa sa ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xac0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        (if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ m.Block bufPtr (48 * dirCap)) ∗
        m.Heap pa sa ∗ rest) post :=
  main_commit_free_dir_at_ac0_gen (CommitEnv.ofMainCalleeDeps deps) hsp0_al
    (by dsimp [mainStackNeed] at hsp0_bnd; omega) hcap63 hbuf_nz hregs hk

/-! ## 3. `pathLen = 0` (`dirBytes = []`) Entry Commit Loop (`+0x9ec .. +0xa70`) -/

private def EmptyLoopRegs (rb0 : MachineRegs) (spF cstrBufPtr : BitVec 64)
    (totalLen pairsLen : Nat) (r : MachineRegs) : Prop :=
  r.sp = spF ∧ r.x19 = cstrBufPtr ∧ r.x20 = BitVec.ofNat 64 totalLen ∧
  r.x24 = BitVec.ofNat 64 pairsLen ∧ r.x29 = rb0.sp - 96#64 ∧ MainSimdPreserved rb0 r

set_option maxHeartbeats 400000 in
private theorem main_commit_empty_one_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 rb : MachineRegs} {cstrBufPtr elemPtr x26v : BitVec 64} {totalLen pairsLen pa sa : Nat}
    {entries : FsPath → Option FsEntry} {k v : List (BitVec 8)}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat)
    (hval : CommitEntryValid entries [] k v) (hkey : E.KeyOk 0 k)
    (hphys : E.entryPhys ≤ pa) (hslots : E.entrySlots ≤ sa)
    (hregs : EmptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen rb)
    (hx25 : rb.x25 = elemPtr + 40#64) (hx26 : rb.x26 = x26v) :
    ReachesAt onExit (pl.atomAddr mainAtom.id + 0x9ec#64) (pl.atomAddr mainAtom.id + 0xa64#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
        fsEntries .full entries ∗
        (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v) ∗
        E.alloc.Heap pa sa)
      (∃ₛ rb' : MachineRegs,
        ⌜EmptyLoopRegs rb0 (rb0.sp - 1248#64) cstrBufPtr totalLen pairsLen rb' ∧
          rb'.x25 = elemPtr + 40#64 ∧ rb'.x26 = x26v⌝ ∗
        regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗ openatCap ∗
        fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath [] k))) (some (.file v))) ∗
        (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v) ∗
        E.alloc.Heap (pa - E.entryPhys) (sa - E.entrySlots)) := by
  unfold ReachesAt
  have hrm_ctx := cliAllLoadedCtx_to_mainCore E.hctx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl := Entails.trans hrm_ctx (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hven_9fc := E.hpl.hrm.no_veneers mainAtom.id 0x9fc
  have hven_a08 := E.hpl.hrm.no_veneers mainAtom.id 0xa08
  have hven_a24 := E.hpl.hrm.no_veneers mainAtom.id 0xa24
  have hven_a34 := E.hpl.hrm.no_veneers mainAtom.id 0xa34
  have hven_a48 := E.hpl.hrm.no_veneers mainAtom.id 0xa48
  have hspF_al := spF_aligned hsp0_al hsp0_bnd
  rcases hval with ⟨hk_pos, hk_le4096, _, hk_lt4096, hk_nnul, hv_max, hk_rel, hk_ndir, hk_anc⟩
  simp only [dirEffectivePath, List.isEmpty_nil, ↓reduceIte] at hk_lt4096 hk_nnul hk_rel hk_ndir hk_anc ⊢
  obtain ⟨hbud_p, hbud_s⟩ := E.hempty_budget k hk_pos hk_le4096 hkey
  refine Reaches.mono_pre
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono_left _ (dirEntry_borrow E.alloc.Block elemPtr k v))))))) ?_
  sym_open_inv as ⟨kPtr, vPtr, hk_bnd, hv_bnd⟩
  rcases hregs with ⟨hsp_cur, h19, h20, h24, h29, hsimd0⟩
  let rb_in : MachineRegs :=
    { rb with sp := rb0.sp - 1248#64, x19 := cstrBufPtr, x20 := BitVec.ofNat 64 totalLen,
              x24 := BitVec.ofNat 64 pairsLen, x25 := elemPtr + 40#64, x26 := x26v, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp_cur h19 h20 h24 hx25 hx26 h29 ⊢
    subst hsp_cur h19 h20 h24 hx25 hx26 h29; rfl
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 1; sym_branch hbr_tbnz
  · exfalso; rw [getLsbD_63_false_of_lt (by omega)] at hbr_tbnz; simp at hbr_tbnz
  · sym_branch hbr_cbz
    · exfalso
      have hb := beq_iff_eq.mp hbr_cbz
      have htn : (BitVec.ofNat 64 k.length).toNat = 0 := by rw [hb]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; omega
    · sym_steps 1; sym_call (rust_no_alloc_shim_in_runtime_ctx E.hpl.hrm.runtime E.hrt)
      have hsimd_sh := mainSimdPreserved_step hsimd0 hcs
      sym_steps 2
      have halloc_stk : E.alloc.allocStackNeed ≤ E.remCap := E.hrem_alloc
      have hk_tn : (BitVec.ofNat 64 k.length).toNat = k.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hal_1 : 1 ≤ (BitVec.ofNat 64 k.length).toNat := by rw [hk_tn]; exact hk_pos
      have hal_max : (BitVec.ofNat 64 k.length).toNat ≤ E.alloc.maxReq := by
        rw [hk_tn]; have := E.hmax_req; omega
      have hal_al : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 k.length).toNat := by
        rw [hk_tn]; change 1 ≤ k.length; exact hk_pos
      have hal_p : E.alloc.allocPhys (BitVec.ofNat 64 k.length).toNat ≤ pa := by rw [hk_tn]; omega
      have hal_s : E.alloc.allocSlots (BitVec.ofNat 64 k.length).toNat ≤ sa := by rw [hk_tn]; omega
      sym_call (E.alloc.alloc_ok pa sa)
      have hsimd_al := mainSimdPreserved_step hsimd_sh hcs
      obtain ⟨tmpPtr, htmp_eq⟩ : ∃ p, rb_ret.x0 = p := ⟨rb_ret.x0, rfl⟩
      sym_open_inv as ⟨htmp_nz, _, _, htmp_bnd⟩
      rw [htmp_eq] at htmp_nz htmp_bnd ⊢
      rw [hk_tn] at htmp_bnd ⊢
      let pa1 := pa - E.alloc.allocPhys k.length
      let sa1 := sa - E.alloc.allocSlots k.length
      sym_steps 2; sym_branch hbr_oom
      · exact absurd (beq_iff_eq.mp hbr_oom) htmp_nz
      · sym_steps 3
        have hmc_dst : tmpPtr.toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by rw [hk_tn]; exact htmp_bnd
        have hmc_src : kPtr.toNat + (BitVec.ofNat 64 k.length).toNat ≤ 2 ^ 64 := by rw [hk_tn]; exact hk_bnd
        rw [← hk_tn]
        sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full k E.hpl.hrm.sym_memcpy))
        have hsimd_mc := mainSimdPreserved_step hsimd_al hcs
        sym_open_inv as ⟨_⟩; rw [hk_tn]; sym_steps 3
        have hwf_stk : 4304 ≤ E.remCap := E.hrem_wf
        sym_call (E.hwrite tmpPtr vPtr .full .full entries k v)
        have hsimd_wf := mainSimdPreserved_step hsimd_mc hcs
        sym_open_inv as ⟨hx0_wf⟩; rw [hx0_wf]; sym_branch hbr_err
        refine reaches_forget_ptsTo tmpPtr k.length (by sep_frame; exact Entails.rfl) rfl ?_
        sym_steps 3
        have hfree_stk : E.alloc.freeStackNeed ≤ E.remCap := E.hrem_free
        sym_call (E.alloc.dealloc_ok tmpPtr k.length pa1 sa1)
        have hsimd_fr := mainSimdPreserved_step hsimd_wf hcs
        sym_steps 1
        refine reaches_inspect_regs fun rbE hrbE => ?_
        have hpa_le : pa - E.entryPhys ≤ pa1 := by dsimp [pa1]; omega
        have hsa_le : sa - E.entrySlots ≤ sa1 := by dsimp [sa1]; omega
        refine reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
        refine pure_sepConj_intro_left
          ⟨⟨by rw [hrbE], by rw [hrbE], by rw [hrbE], by rw [hrbE], by rw [hrbE],
            by rw [hrbE]; exact hsimd_fr⟩, by rw [hrbE], by rw [hrbE]⟩ ?_
        refine Entails.trans (by dsimp only [pa1, sa1]; sep_perm : _ ⊢
          ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
          openatCap ∗ fsEntries .full (updateFsEntries entries (normalizePath (cStringOfBytes k)) (some (.file v))) ∗
          (ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗ ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
            ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
            ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest E.alloc.Block elemPtr kPtr vPtr k v) ∗
          E.alloc.Heap (pa - E.alloc.allocPhys k.length) (sa - E.alloc.allocSlots k.length)) ?_
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono (dirEntry_restore E.alloc.Block elemPtr kPtr vPtr k v)
            (E.alloc.Heap_mono hpa_le hsa_le)))))

theorem mul48_cons2_ne_256 {α : Type} {a b : α} {xs : List α} (h : (a :: b :: xs).length ≤ 256) :
    BitVec.ofNat 64 (48 * (a :: b :: xs).length) ≠ 48#64 := by
  intro heq
  simp only [List.length_cons] at h heq
  have htn : (BitVec.ofNat 64 (48 * (xs.length + 1 + 1))).toNat = 48 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; omega

theorem mul48_cons2_ne {α : Type} {a b : α} {xs : List α} (h : (a :: b :: xs).length ≤ 16) :
    BitVec.ofNat 64 (48 * (a :: b :: xs).length) ≠ 48#64 :=
  mul48_cons2_ne_256 (by omega)

/-- Commits all `(k, v)` entries in `kv :: rest` when `dirBytes = []` (`+0x9ec .. +0xa70`) over `CommitEnv`. -/
theorem main_commit_dir_empty_loop_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : CommitEnv onExit pl ctx)
    {rb0 : MachineRegs} {cstrBufPtr : BitVec 64} {totalLen pairsLen : Nat}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 1248 ≤ rb0.sp.toNat) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : DirChanges)
      (elemPtr : BitVec 64) (entries : FsPath → Option FsEntry) (pa sa : Nat) (rb : MachineRegs),
      (kv :: rest).length ≤ 256 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      CommitDirValid [] entries (kv :: rest) → CommitDirKeyOk E.KeyOk 0 (kv :: rest) →
      (kv :: rest).length * E.entryPhys ≤ pa → (kv :: rest).length * E.entrySlots ≤ sa →
      rb.sp = rb0.sp - 1248#64 → rb.x19 = cstrBufPtr → rb.x20 = BitVec.ofNat 64 totalLen →
      rb.x24 = BitVec.ofNat 64 pairsLen → rb.x25 = elemPtr + 40#64 →
      rb.x26 = BitVec.ofNat 64 (48 * (kv :: rest).length) →
      rb.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb →
      ReachesAt onExit (pl.atomAddr mainAtom.id + 0x9ec#64) (pl.atomAddr mainAtom.id + 0xa70#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
          openatCap ∗ fsEntries .full entries ∗
          DirEntrySliceOwn E.alloc.Block elemPtr .full (kv :: rest) ∗ E.alloc.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = rb0.sp - 1248#64 ∧ rb'.x19 = cstrBufPtr ∧ rb'.x20 = BitVec.ofNat 64 totalLen ∧
            rb'.x24 = BitVec.ofNat 64 pairsLen ∧ rb'.x29 = rb0.sp - 96#64 ∧ MainSimdPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) E.remCap ∗
          openatCap ∗ fsEntries .full (commitDirChanges [] entries (kv :: rest)) ∗
          DirEntrySliceOwn E.alloc.Block elemPtr .full (kv :: rest) ∗
          E.alloc.Heap (pa - (kv :: rest).length * E.entryPhys) (sa - (kv :: rest).length * E.entrySlots)) := by
  intro kv rest
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := E.hmain
  induction rest generalizing kv with
  | nil =>
    rcases kv with ⟨k, v⟩; intro elemPtr entries pa sa rb hlen hbnd hval hkeys hphys hslots hsp h19 h20 h24 h25 h26 h29 hsimd
    unfold ReachesAt; dsimp only [DirEntrySliceOwn, CommitDirValid, commitDirChanges] at hval ⊢
    rcases hval with ⟨hval1, _⟩
    have hkey1 : E.KeyOk 0 k := hkeys (k, v) (List.mem_cons_self ..)
    refine reaches_bind_ctx (main_commit_empty_one_gen (pa := pa) (sa := sa) E hsp0_al hsp0_bnd hval1 hkey1
      (by simp at hphys; omega) (by simp at hslots; omega) ⟨hsp, h19, h20, h24, h29, hsimd⟩ h25 h26)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx25_1, hx26_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 = { rb1 with sp := rb0.sp - 1248#64, x25 := elemPtr + 40#64, x26 := 48#64 } := by
      cases rb1; dsimp only [List.length_singleton, Nat.mul_one] at hsp1 hx25_1 hx26_1 ⊢
      subst hsp1 hx25_1 hx26_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    simp only [List.length_singleton, Nat.one_mul]; sym_steps 2; sym_branch hbr_ne
    refine reaches_inspect_regs fun rbE hrbE => reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
    refine pure_sepConj_intro_left ⟨by rw [hrbE], by rw [hrbE]; exact hregs1.2.1, by rw [hrbE]; exact hregs1.2.2.1,
      by rw [hrbE]; exact hregs1.2.2.2.1, by rw [hrbE]; exact hregs1.2.2.2.2.1, by rw [hrbE]; exact hregs1.2.2.2.2.2⟩ ?_
    exact Entails.trans (by sep_perm) (sepConj_elim_right ctx _)
  | cons kv2 rest2 ih =>
    rcases kv with ⟨k, v⟩; intro elemPtr entries pa sa rb hlen hbnd hval hkeys hphys hslots hsp h19 h20 h24 h25 h26 h29 hsimd
    unfold ReachesAt
    rw [show DirEntrySliceOwn E.alloc.Block elemPtr .full ((k, v) :: kv2 :: rest2) =
      (RustVecU8Own E.alloc.Block elemPtr .full k ∗ RustVecU8Own E.alloc.Block (elemPtr + 24#64) .full v ∗
        DirEntrySliceOwn E.alloc.Block (elemPtr + 48#64) .full (kv2 :: rest2)) from rfl]
    rcases hval with ⟨hval1, hval_rest⟩
    have hkey1 : E.KeyOk 0 k := hkeys (k, v) (List.mem_cons_self ..)
    have hkeys_rest : CommitDirKeyOk E.KeyOk 0 (kv2 :: rest2) := fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
    refine reaches_bind_ctx (main_commit_empty_one_gen (pa := pa) (sa := sa) E hsp0_al hsp0_bnd hval1 hkey1
      (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hphys; omega)
      (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hslots; omega)
      ⟨hsp, h19, h20, h24, h29, hsimd⟩ h25 h26)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, hregs1, hx25_1, hx26_1⟩
    have hsp1 := hregs1.1
    have hrb1_eq : rb1 =
        { rb1 with sp := rb0.sp - 1248#64, x25 := elemPtr + 40#64,
                   x26 := BitVec.ofNat 64 (48 * (((k, v) :: kv2 :: rest2).length)) } := by
      cases rb1; dsimp only at hsp1 hx25_1 hx26_1 ⊢; subst hsp1 hx25_1 hx26_1; rfl
    rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hrb1_eq]; clear hrb1_eq
    sym_steps 2; sym_branch hbr_ne
    · refine reaches_inspect_regs fun rbNext hrbNext => ?_
      obtain ⟨entries1, hent1⟩ :
          ∃ e, e = updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath [] k))) (some (.file v)) :=
        ⟨_, rfl⟩
      rw [show commitDirChanges [] entries ((k, v) :: kv2 :: rest2) =
        commitDirChanges [] (updateFsEntries entries (normalizePath (cStringOfBytes (dirEffectivePath [] k))) (some (.file v)))
          (kv2 :: rest2) from rfl]
      rw [← hent1] at hval_rest ⊢
      have hx25N : rbNext.x25 = (elemPtr + 48#64) + 40#64 := by
        rw [hrbNext]; dsimp only; rw [BitVec.add_assoc]; rfl
      have hx26N : rbNext.x26 = BitVec.ofNat 64 (48 * ((kv2 :: rest2).length)) := by
        rw [hrbNext]; dsimp only [List.length_cons]
        rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
            bv_sub_of_le64 (by simp only [List.length_cons] at hlen; omega) (by omega)]; congr 1
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih kv2 (elemPtr + 48#64) entries1 (pa - E.entryPhys) (sa - E.entrySlots) rbNext
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (by rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl,
                Nat.mod_eq_of_lt (by simp only [List.length_cons] at hbnd; omega)]
              simp only [List.length_cons] at hbnd ⊢; omega)
          hval_rest hkeys_rest
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hphys ⊢; omega)
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hslots ⊢; omega)
          (by rw [hrbNext]) (by rw [hrbNext]; exact hregs1.2.1) (by rw [hrbNext]; exact hregs1.2.2.1)
          (by rw [hrbNext]; exact hregs1.2.2.2.1) hx25N hx26N
          (by rw [hrbNext]; exact hregs1.2.2.2.2.1) (by rw [hrbNext]; exact hregs1.2.2.2.2.2)) ?_
      sym_open_inv as ⟨rbE, hspE, h19E, h20E, h24E, h29E, hsimdE⟩
      have hpa_eq : (pa - E.entryPhys) - (kv2 :: rest2).length * E.entryPhys =
          pa - ((k, v) :: kv2 :: rest2).length * E.entryPhys := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      have hsa_eq : (sa - E.entrySlots) - (kv2 :: rest2).length * E.entrySlots =
          sa - ((k, v) :: kv2 :: rest2).length * E.entrySlots := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      rw [hpa_eq, hsa_eq]
      refine reaches_here (Entails.trans ?_ (sepExists_intro _ rbE))
      exact pure_sepConj_intro_left ⟨hspE, h19E, h20E, h24E, h29E, hsimdE⟩ (by sep_perm)
    · exact absurd (by simpa [Bool.not_eq_true, bne_eq_false_iff_eq] using hbr_ne) (mul48_cons2_ne_256 hlen)

/-- Commits all `(k, v)` entries in `kv :: rest` when `dirBytes = []` (`+0x9ec .. +0xa70`). -/
theorem main_commit_dir_empty_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {cstrBufPtr : BitVec 64} {totalLen pairsLen : Nat}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : DirChanges)
      (elemPtr : BitVec 64) (entries : FsPath → Option FsEntry) (pa sa : Nat) (rb : MachineRegs),
      (kv :: rest).length ≤ 16 → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 →
      CommitDirValid [] entries (kv :: rest) →
      (kv :: rest).length * COMMIT_ENTRY_PHYS ≤ pa → (kv :: rest).length * COMMIT_ENTRY_SLOTS ≤ sa →
      rb.sp = rb0.sp - 1248#64 → rb.x19 = cstrBufPtr → rb.x20 = BitVec.ofNat 64 totalLen →
      rb.x24 = BitVec.ofNat 64 pairsLen → rb.x25 = elemPtr + 40#64 →
      rb.x26 = BitVec.ofNat 64 (48 * (kv :: rest).length) →
      rb.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb →
      ReachesAt onExit (pl.atomAddr mainAtom.id + 0x9ec#64) (pl.atomAddr mainAtom.id + 0xa70#64)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          openatCap ∗ fsEntries .full entries ∗
          DirEntrySliceOwn m.Block elemPtr .full (kv :: rest) ∗ m.Heap pa sa)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = rb0.sp - 1248#64 ∧ rb'.x19 = cstrBufPtr ∧ rb'.x20 = BitVec.ofNat 64 totalLen ∧
            rb'.x24 = BitVec.ofNat 64 pairsLen ∧ rb'.x29 = rb0.sp - 96#64 ∧ MainSimdPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          openatCap ∗ fsEntries .full (commitDirChanges [] entries (kv :: rest)) ∗
          DirEntrySliceOwn m.Block elemPtr .full (kv :: rest) ∗
          m.Heap (pa - (kv :: rest).length * COMMIT_ENTRY_PHYS) (sa - (kv :: rest).length * COMMIT_ENTRY_SLOTS)) :=
  fun kv rest elemPtr entries pa sa rb hlen hbnd hval =>
    main_commit_dir_empty_loop_gen (CommitEnv.ofMainCalleeDeps deps) hsp0_al
      (by dsimp [mainStackNeed] at hsp0_bnd; omega) kv rest elemPtr entries pa sa rb
      (by omega) hbnd hval (fun _ _ => trivial)

end LibsignalBinary.Proofs.Cli.MainExecCommit1
