/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import AsmCore
public import ProofLib.Core.GroundDefs
public import ProofLib.Logic.Core
public import ProofLib.Logic.ABI
public import ProofLib.Process.FastElf
public import ProofLib.Arm64.V4.Arm64Abi

/-!
# Masked-Substate Non-Syscall Frame Theorem, Hoare Hook Bridges, & Compact ELF Carving

Provides a zero-TCB bridge for lifting verified `AtomSep` (`Reaches`, `AbiCallOk`) and `ProofLib.V4`
(`Arm64CcCallOk`, `wpFn`, `wpFnTerm`) subroutine proofs onto full `Arm64.State` process execution
under hook-free `Program.pureMem`:

1. **`maskMem`, `NoSvcInMem`, `MaskedPostRel`, & `stepReaches_lift_masked_nosvc`**:
   Restricts `s0.mem` to a computable domain `keep : BitVec 64 → Bool` (setting all outside cells
   to `none`) and lifts any non-faulting `StepReaches Program.pureMem` derivation on the masked
   substate back to the full unmasked state `s0`, preserving all Linux OS state (`os`: `fs`,
   `trace`, `brk`, `brkStart`, `physMemAvail`, `sigActions`, `sigAltStack`, `sigMask`,
   `sigPending`), all memory bytes outside `writableDom`, all permissions and `isAnon` flags
   everywhere, `vmMeta` on non-`lazyFree` bytes, `UserVaMappedMem`, `SigStateInvState`,
   `Memory.KeepsFrozen`, and `.Running` status.
2. **General `Reaches`, `AbiCallOk`, & V4 Hoare-Bypass Adequacy Bridges**:
   - `reaches_stepReaches_nosvc_bupd`, `reaches_stepReaches_nosvc`,
     `reaches_stepReaches_nosvc_exact`, `reaches_stepReaches_nosvc_ground`: arbitrary continuation
     `nextPc : BitVec 64` and register postcondition `P_reg : MachineRegs → Prop`, with automatic
     persistent `tpidrOwn .discarded` framing.
   - `abiCallOk_stepReaches_nosvc_bupd`, `abiCallOk_stepReaches_nosvc`,
     `abiCallOk_stepReaches_nosvc_exact`, `abiCallOk_stepReaches_nosvc_ground`: lifts any
     `AbiCallOk (fun _ => False) entryPc ctx spec .sysv` contract, returning to `s0.readReg64 .x30`
     while preserving callee-saved registers and frame memory.
   - `arm64CcCallOk_stepReaches_nosvc_exact`, `wpFn_stepReaches_nosvc_exact`,
     `wpFnTerm_stepReaches_nosvc_exact`: V4 adapters via `abiCallOk_of_arm64CcCallOk`,
     `abiCallOk_of_wpFn`, and `arm64CcCallOk_of_wpFnTerm`.
   - `stepReaches_mono`, `stepReaches_bind`, `stepReachesTrace_of_ignore_trace`,
     `stepReachesTrace_bind_stepReaches`, `processRunsTo_bind_stepReaches`,
     `processRunsTo_of_stepReaches_terminated`, `elfRunsTo_of_stepReaches`: sequential composition
     chaining `StepReaches` chunks into `ProcessRunsTo` and `ElfRunsTo`.
3. **Compact ELF Carve & `NoSvcInMem` Kernel Checkers + `GroundHeap` Construction Helpers**:
   - `FrozenRange`, `inFrozenRange`, `inFrozenRanges`, `rangeDisjointFromFrozen`.
   - `sliceNoSvc`, `rawSliceTreeNoSvc`, `sliceTreeNoSvc`, `decode_eq_svc0_imp`, `decode_eq_svc0_iff`.
   - `CarveEntry` / `CarveTree` (using `FastElf`'s `fastPhdrMapsFileSlice`,
     `fastCodeAtomRealizesSlice`, and `fastDataAtomRealizesSlice`) with master soundness theorem
     `carveTree_sound`, `carveTree_masked_carve`, `carveTree_ctx_mono`, `dup_entails`, `proj_l`,
     `proj_r`, `roDataAtomLoaded_of_eq_addr`, and fast byte-trie `LinkPlacement` lookup helpers
     (`plD4`, `plD16`, `plHcode`, `plWithNat`, `plWithU8`, `plEqBytes`, `plMatchPfx`).
   - Ergonomic `GroundHeap` slice constructors (`ghPtsToRw`, `ghPtsToRo`, `ghPtsToRwFromMem`,
     `ghStackBelow`), `GroundHoldsExactBupd` combinators for `ptsTo` / `ptsToUninit` / `StackBelow`,
     disjointness and `Matches` lemmas, and postcondition byte-extraction lemmas.
-/

public section

set_option autoImplicit false

namespace ProofLib.Arm64.FastExec

open _root_.Arm64
open _root_.AsmCore
open _root_.Arm64.Process (ElfImage ElfRunsTo ProcessInputs ProcessOutcome ProcessRunsTo
  ProcessTerminatedOutcome)
open AtomSep (
  AbiCallOk AbiFlavor AbiSpec CalleeSavedPreserved Dfrac Entails GroundCell GroundHeap
  GroundHoldsAt GroundHoldsExact MachineRegs Reaches SepNoStop SepPersistent SepProp
  SigStateInvState StackBelow UserVaMappedMem addrRangeDom bupd_frame_l bupd_frame_r bupd_intro
  bupd_mono bupd_sepConj bupd_trans codeAt emp memPool memPool_false memPool_frozen_dup
  memPool_range_ro memPool_range_rx memPool_sub pers_dup ptsTo ptsToUninit ptsTo_uninit_of_full
  pure_elim pure_intro pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_pure regsOwn
  sepConj_assoc sepConj_elim_left sepConj_elim_right sepConj_mono sepExists_elim sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right sepNoStop_sepConj sepNoStop_stackBelow
  sepNoStop_tpidrOwn sepOr_intro_left sepOr_intro_right tpidrOwn tpidrOwn_persist
)
open AtomSep.ObjLink (
  CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded
  codeAtomRealizesSlice dataAtomRealizesSlice fastCodeAtomRealizesSlice
  fastCodeAtomRealizesSlice_sound fastDataAtomRealizesSlice fastDataAtomRealizesSlice_sound
  fastPhdrMapsFileSlice fastPhdrMapsFileSlice_sound phdrMapsFileSlice
  phdrMapsFileSlice_ro_strict_sound phdrMapsFileSlice_rx_sound
)
open AtomSep.Process (
  AllSlicesMatch SliceTree checkSliceTree checkSliceTree_sound fastLenBytes fastLenBytes_eq_length
)
open ProofLib.Arm64.V4 (
  Arm64CallCfg Arm64CcCallOk Arm64EnvCtx Arm64FnLowerSound Arm64FnLowerSoundTerm Arm64Loc
  CallConvPreserved V4CallSpec.toAbiSpec abiCallOk_of_arm64CcCallOk abiCallOk_of_wpFn
  allocaRes arm64CcCallOk_of_wpFnTerm arm64V4Arch
)

/-! ## 1. Masked Memory, `NoSvcInMem`, `decode` Soundness, & `writableIn` -/

/-- Restrict `m : AsmCore.Memory` to addresses where `keep a = true`, setting all outside cells
    to `none` (unmapped). -/
@[expose] def maskMem (m : AsmCore.Memory) (keep : BitVec 64 → Bool) : AsmCore.Memory :=
  ⟨fun a => if keep a then m.cells a else none⟩

/-- Executable memory in `m` contains no raw `SVC #0` (`0xd4000001#32`) supervisor-call word and
    no SVE/SVE2 instruction word (`op0 = 0b0010`, `(w &&& 0x1e000000#32) = 0x04000000#32`) at any
    4-byte aligned address, so `Step Program.pureMem` can never dispatch to `Step.exec_svc` or
    non-monotonic fault-suppressing SVE loads (`LDFF1*`/`LDNF1*`). -/
@[expose] def NoSvcInMem (m : AsmCore.Memory) : Prop :=
  ∀ pc : BitVec 64,
    pc &&& 3#64 = 0#64 →
    m.canExec pc 4 = true →
    m.read32 pc ≠ 0xd4000001#32 ∧ (m.read32 pc &&& 0x1e000000#32) ≠ 0x04000000#32

/-- Computable predicate selecting addresses in `dom` that are writable and non-executable
    (`canWrite`-eligible) in `m`. -/
@[expose] def writableIn (m : AsmCore.Memory) (dom : BitVec 64 → Bool) (a : BitVec 64) : Bool :=
  dom a && (m.perm a).w && !(m.perm a).x

/-- 4-byte alignment bitmask test `pc &&& 3#64 = 0#64` is equivalent to `pc.toNat % 4 = 0`. -/
theorem bv64_and3_eq_zero_iff (pc : BitVec 64) :
    (pc &&& 3#64 = 0#64) ↔ pc.toNat % 4 = 0 := by
  constructor
  · intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hto
    have hmod : pc.toNat &&& (2 ^ 2 - 1) = pc.toNat % 2 ^ 2 :=
      Nat.and_two_pow_sub_one_eq_mod pc.toNat 2
    simpa using hmod.symm.trans hto
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hmod : pc.toNat &&& (2 ^ 2 - 1) = pc.toNat % 2 ^ 2 :=
      Nat.and_two_pow_sub_one_eq_mod pc.toNat 2
    simpa using hmod.trans h

private theorem svc0_of_mask_and_extract {w : BitVec 32}
    (hmask : (w &&& 0xffe0001f#32) = 0xd4000001#32)
    (hext : w.extractLsb' 5 16 = 0#16) :
    w = 0xd4000001#32 := by
  have hmid_zero : ∀ j : Nat, j < 32 → 5 ≤ j → j < 21 →
      (0xd4000001#32 : BitVec 32).getLsbD j = false := by
    decide
  have hmask_one : ∀ j : Nat, j < 32 → (j < 5 ∨ 21 ≤ j) →
      (0xffe0001f#32 : BitVec 32).getLsbD j = true := by
    decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hmid : 5 ≤ i ∧ i < 21
  · have hb := congrArg (fun x : BitVec 16 => x.getLsbD (i - 5)) hext
    simp only [BitVec.getLsbD_extractLsb', show i - 5 < 16 by omega, decide_true,
      Bool.true_and, show 5 + (i - 5) = i by omega, BitVec.getLsbD_zero] at hb
    rw [hb, hmid_zero i hi hmid.1 hmid.2]
  · have hm := congrArg (fun x : BitVec 32 => x.getLsbD i) hmask
    simp only [BitVec.getLsbD_and] at hm
    rw [hmask_one i hi (by omega), Bool.and_true] at hm
    exact hm

private theorem ite_ne {α : Type} {P : Prop} [Decidable P] {a b x : α}
    (ha : a ≠ x) (hb : b ≠ x) : (if P then a else b) ≠ x := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte]; exact ha
  · simp only [hp, ↓reduceIte]; exact hb

private theorem opt_match_ne {α β : Type} {o : Option α} {f : α → β} {d x : β}
    (hf : ∀ y, f y ≠ x) (hd : d ≠ x) :
    (match o with | some y => f y | none => d) ≠ x := by
  cases o with
  | none => exact hd
  | some y => exact hf y

private theorem mkLoadStoreInst_ne_svc0 (s o : Nat) (rt : Reg) (addr : AddrMode) :
    Arm64.mkLoadStoreInst s o rt addr ≠ some (Instr.system false 0#16) := by
  unfold Arm64.mkLoadStoreInst
  split <;> (intro h; cases h)

private theorem opt_map_simdScalar_ne_svc0 (o : Option SimdScalarInstr) :
    o.map Instr.simdScalar ≠ some (Instr.system false 0#16) := by
  cases o <;> (intro h; cases h)

private theorem opt_map_sve_ne_svc0 (o : Option SveInstr) :
    o.map Instr.sve ≠ some (Instr.system false 0#16) := by
  cases o <;> (intro h; cases h)

private theorem mkLoadStoreInst_ne_sve (s o : Nat) (rt : Reg) (addr : AddrMode) (op : SveInstr) :
    Arm64.mkLoadStoreInst s o rt addr ≠ some (Instr.sve op) := by
  unfold Arm64.mkLoadStoreInst
  split <;> (intro h; cases h)

private theorem opt_map_simdScalar_ne_sve (o : Option SimdScalarInstr) (op : SveInstr) :
    o.map Instr.simdScalar ≠ some (Instr.sve op) := by
  cases o <;> (intro h; cases h)

private theorem ite_eq_elim {α : Type} {P : Prop} [Decidable P] {a b x : α}
    (h : (if P then a else b) = x) (ha : a ≠ x) : b = x := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact False.elim (ha h)
  · simp only [hp, ↓reduceIte] at h; exact h

private theorem ite_eq_elim_pos {α : Type} {P Q : Prop} [Decidable P] {a b x : α}
    (h : (if P then a else b) = x) (ha : P → a = x → Q) (hb : b ≠ x) : Q := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact ha hp h
  · simp only [hp, ↓reduceIte] at h; exact False.elim (hb h)

local syntax "close_ne_svc0" : tactic
local macro_rules
  | `(tactic| close_ne_svc0) =>
    `(tactic|
      first
      | (intro hc; cases hc)
      | exact mkLoadStoreInst_ne_svc0 _ _ _ _
      | exact opt_map_simdScalar_ne_svc0 _
      | exact opt_map_sve_ne_svc0 _
      | (apply ite_ne <;> close_ne_svc0)
      | (apply opt_match_ne; · (intro _; close_ne_svc0); · close_ne_svc0)
      | (dsimp only; split <;> close_ne_svc0)
      | (split <;> close_ne_svc0))

local syntax "close_ne_sve" : tactic
local macro_rules
  | `(tactic| close_ne_sve) =>
    `(tactic|
      first
      | (intro hc; cases hc)
      | exact mkLoadStoreInst_ne_sve _ _ _ _ _
      | exact opt_map_simdScalar_ne_sve _ _
      | (apply ite_ne <;> close_ne_sve)
      | (apply opt_match_ne; · (intro _; close_ne_sve); · close_ne_sve)
      | (dsimp only; split <;> close_ne_sve)
      | (split <;> close_ne_sve))

/-- Only the raw machine word `0xd4000001#32` decodes to `SVC #0` (`Instr.system false 0#16`). -/
theorem decode_eq_svc0_imp (w : BitVec 32)
    (h : Arm64.decode w = some (.system false 0#16)) :
    w = 0xd4000001#32 := by
  delta Arm64.decode at h
  have h := ite_eq_elim h (fun hc => by cases hc)
  refine ite_eq_elim_pos h (fun h2 hEq => ?_) ?_
  · have hmask : (w &&& 0xffe0001f#32) = 0xd4000001#32 := beq_iff_eq.mp h2
    injection hEq with hi
    injection hi with _ hext
    exact svc0_of_mask_and_extract hmask hext
  · repeat (apply ite_ne; · close_ne_svc0)
    close_ne_svc0

/-- Exact characterization of `SVC #0` decoding: `Arm64.decode w = some (.system false 0#16)` iff
    `w = 0xd4000001#32`. -/
theorem decode_eq_svc0_iff (w : BitVec 32) :
    Arm64.decode w = some (.system false 0#16) ↔ w = 0xd4000001#32 :=
  ⟨decode_eq_svc0_imp w, fun h => by subst h; decide⟩

/-- Only machine words in the SVE encoding space (`op0 = 0b0010`, `(w &&& 0x1e000000#32) = 0x04000000#32`)
    decode to `Instr.sve`. -/
theorem decode_eq_sve_imp (w : BitVec 32) (op : SveInstr)
    (h : Arm64.decode w = some (.sve op)) :
    (w &&& 0x1e000000#32) = 0x04000000#32 := by
  delta Arm64.decode at h
  repeat (first
    | exact ite_eq_elim_pos h (fun h1 _ => beq_iff_eq.mp h1) (by close_ne_sve)
    | (have h := ite_eq_elim h (by close_ne_sve)))

/-- Derive decoder-level non-`SVC #0` from `NoSvcInMem`. -/
theorem noSvcInMem_decode_ne_svc0 {m : Memory} (hns : NoSvcInMem m)
    {pc : BitVec 64} (halign : pc.toNat % 4 = 0) (hce : m.canExec pc 4 = true) :
    Arm64.decode (m.read32 pc) ≠ some (.system false 0#16) := fun hdec =>
  (hns pc ((bv64_and3_eq_zero_iff pc).mpr halign) hce).1 (decode_eq_svc0_imp _ hdec)

/-- Derive decoder-level non-SVE from `NoSvcInMem`. -/
theorem noSvcInMem_decode_ne_sve {m : Memory} (hns : NoSvcInMem m)
    {pc : BitVec 64} (halign : pc.toNat % 4 = 0) (hce : m.canExec pc 4 = true) (op : SveInstr) :
    Arm64.decode (m.read32 pc) ≠ some (.sve op) := fun hdec =>
  (hns pc ((bv64_and3_eq_zero_iff pc).mpr halign) hce).2 (decode_eq_sve_imp _ op hdec)

/-- Build `NoSvcInMem` from a decoder-level non-`SVC #0` and non-SVE invariant. -/
theorem noSvcInMem_of_decode {m : Memory}
    (h : ∀ pc : BitVec 64,
      pc.toNat % 4 = 0 →
      m.canExec pc 4 = true →
      Arm64.decode (m.read32 pc) ≠ some (.system false 0#16) ∧
      (m.read32 pc &&& 0x1e000000#32) ≠ 0x04000000#32) :
    NoSvcInMem m := fun pc halign hce =>
  let ⟨hsvc, hsve⟩ := h pc ((bv64_and3_eq_zero_iff pc).mp halign) hce
  ⟨fun hword => hsvc ((decode_eq_svc0_iff _).mpr hword), hsve⟩

theorem maskMem_cells_of_mem {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : dom a = true) : (maskMem m dom).cells a = m.cells a := by
  simp [maskMem, h]

theorem maskMem_cells_of_not_mem {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : dom a = false) : (maskMem m dom).cells a = none := by
  simp [maskMem, h]

theorem maskMem_perm_of_mem {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : dom a = true) : (maskMem m dom).perm a = m.perm a := by
  simp only [Mem.perm, maskMem_cells_of_mem h]

theorem maskMem_perm_of_not_mem {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : dom a = false) : (maskMem m dom).perm a = none := by
  simp only [Mem.perm, maskMem_cells_of_not_mem h]

theorem maskMem_read8_of_mem {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : dom a = true) : (maskMem m dom).read8 a = m.read8 a := by
  simp only [Mem.read8, maskMem_cells_of_mem h]

theorem maskMem_vmMeta_of_mem {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : dom a = true) : (maskMem m dom).vmMeta a = m.vmMeta a := by
  simp only [Mem.vmMeta, maskMem_cells_of_mem h]

theorem maskMem_isLazyFree_of_mem {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : dom a = true) : (maskMem m dom).isLazyFree a = m.isLazyFree a := by
  simp only [Mem.isLazyFree, maskMem_cells_of_mem h]

theorem maskMem_isLazyFree_of_not_mem {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : dom a = false) : (maskMem m dom).isLazyFree a = false := by
  simp only [Mem.isLazyFree, maskMem_cells_of_not_mem h]

theorem maskMem_metaReadable_of_mem {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : dom a = true) : (maskMem m dom).metaReadable a = m.metaReadable a := by
  simp only [Mem.metaReadable, maskMem_cells_of_mem h]

theorem maskMem_isAnon_of_mem {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : dom a = true) : (maskMem m dom).isAnon a = m.isAnon a := by
  simp only [Mem.isAnon, maskMem_cells_of_mem h]

theorem dom_of_maskMem_perm_mapped {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : ((maskMem m dom).perm a).mapped = true) : dom a = true := by
  cases hd : dom a with
  | true => rfl
  | false => rw [maskMem_perm_of_not_mem hd] at h; cases h

theorem dom_of_maskMem_perm_r {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : ((maskMem m dom).perm a).r = true) : dom a = true := by
  cases hd : dom a with
  | true => rfl
  | false => rw [maskMem_perm_of_not_mem hd] at h; cases h

theorem dom_of_maskMem_perm_w {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : ((maskMem m dom).perm a).w = true) : dom a = true := by
  cases hd : dom a with
  | true => rfl
  | false => rw [maskMem_perm_of_not_mem hd] at h; cases h

theorem dom_of_maskMem_perm_x {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (h : ((maskMem m dom).perm a).x = true) : dom a = true := by
  cases hd : dom a with
  | true => rfl
  | false => rw [maskMem_perm_of_not_mem hd] at h; cases h

theorem userVaMappedMem_maskMem {m : Memory} {dom : BitVec 64 → Bool}
    (hva : UserVaMappedMem m) : UserVaMappedMem (maskMem m dom) := by
  intro a hmap
  have hdom : dom a = true := dom_of_maskMem_perm_mapped hmap
  rw [maskMem_perm_of_mem hdom] at hmap
  exact hva a hmap

/-- Lift `GroundHeap.Matches` from `m` to `maskMem m dom` whenever `dom` covers every physical
    cell in `h`. -/
theorem groundHeap_matches_maskMem_of_dom {h : GroundHeap} {m : Memory} {dom : BitVec 64 → Bool}
    (hm : h.Matches m) (hdom : ∀ a c, h.phys a = some c → dom a = true) :
    h.Matches (maskMem m dom) := by
  refine ⟨fun a c hc => ?_, hm.2⟩
  have hda : dom a = true := hdom a c hc
  have hcell := hm.1 a c hc
  cases c with
  | rw b =>
    simpa only [maskMem_read8_of_mem hda, maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda]
      using hcell
  | ro b =>
    simpa only [maskMem_read8_of_mem hda, maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda]
      using hcell
  | protNone =>
    simpa only [maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda] using hcell
  | lazy =>
    simpa only [maskMem_perm_of_mem hda] using hcell

/-- Any physical cell of a `GroundHeap` matching `maskMem m dom` lies in `dom`. -/
theorem groundHeap_phys_dom_of_matches_maskMem {h : GroundHeap} {m : Memory} {dom : BitVec 64 → Bool}
    (hm : h.Matches (maskMem m dom)) {a : BitVec 64} {c : GroundCell}
    (hc : h.phys a = some c) : dom a = true := by
  have hcell := hm.1 a c hc
  cases c with
  | rw b =>
    exact dom_of_maskMem_perm_mapped (by rw [hcell.2.1]; rfl)
  | ro b =>
    exact dom_of_maskMem_perm_r hcell.2.1
  | protNone =>
    exact dom_of_maskMem_perm_mapped (by rw [hcell.1]; rfl)
  | lazy =>
    exact dom_of_maskMem_perm_mapped (by rw [hcell]; rfl)

/-- Project `GroundHeap.Matches` from `maskMem m dom` back to the full memory `m`. -/
theorem groundHeap_matches_of_maskMem {h : GroundHeap} {m : Memory} {dom : BitVec 64 → Bool}
    (hm : h.Matches (maskMem m dom)) : h.Matches m := by
  refine ⟨fun a c hc => ?_, hm.2⟩
  have hda : dom a = true := groundHeap_phys_dom_of_matches_maskMem hm hc
  have hcell := hm.1 a c hc
  cases c with
  | rw b =>
    simpa only [maskMem_read8_of_mem hda, maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda]
      using hcell
  | ro b =>
    simpa only [maskMem_read8_of_mem hda, maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda]
      using hcell
  | protNone =>
    simpa only [maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda] using hcell
  | lazy =>
    simpa only [maskMem_perm_of_mem hda] using hcell

private theorem bv64_add_one_add_ofNat (ea : BitVec 64) (k : Nat) :
    (ea + 1#64) + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem allPerm_maskMem_imp {m : Memory} {dom : BitVec 64 → Bool}
    {p : Option Perm → Bool} (hp_none : p none = false) :
    ∀ (n : Nat) (ea : BitVec 64),
      (maskMem m dom).allPerm p ea n = true →
      (∀ k, k < n → dom (ea + BitVec.ofNat 64 k) = true ∧ p (m.perm (ea + BitVec.ofNat 64 k)) = true) ∧
      m.allPerm p ea n = true
  | 0, _, _ => ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  | n + 1, ea, h => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    have hdom0 : dom ea = true := by
      cases hd : dom ea with
      | true => rfl
      | false =>
        rw [maskMem_perm_of_not_mem hd, hp_none] at h
        exact Bool.noConfusion h.1
    have hp0 : p (m.perm ea) = true := by
      have h1 := h.1
      rwa [maskMem_perm_of_mem hdom0] at h1
    obtain ⟨hrec, hall⟩ := allPerm_maskMem_imp hp_none n (ea + 1#64) h.2
    refine ⟨fun k hk => ?_, by simp only [Mem.allPerm, hp0, hall, Bool.and_self]⟩
    cases k with
    | zero => simpa using And.intro hdom0 hp0
    | succ k' =>
      have hk' := hrec k' (Nat.lt_of_succ_lt_succ hk)
      rwa [bv64_add_one_add_ofNat] at hk'

private theorem allMetaReadable_of_maskMem_dom {m : Memory} {dom : BitVec 64 → Bool} :
    ∀ (n : Nat) (ea : BitVec 64),
      (∀ k, k < n → dom (ea + BitVec.ofNat 64 k) = true) →
      (maskMem m dom).allMetaReadable ea n = m.allMetaReadable ea n
  | 0, _, _ => rfl
  | n + 1, ea, hdom => by
    have h0 : dom ea = true := by simpa using hdom 0 (Nat.zero_lt_succ n)
    have hrest : ∀ k, k < n → dom ((ea + 1#64) + BitVec.ofNat 64 k) = true := by
      intro k hk
      rw [bv64_add_one_add_ofNat]
      exact hdom (k + 1) (Nat.succ_lt_succ hk)
    simp only [Mem.allMetaReadable, maskMem_metaReadable_of_mem h0,
      allMetaReadable_of_maskMem_dom n (ea + 1#64) hrest]

private theorem maskMem_canRead_elim {m : Memory} {dom : BitVec 64 → Bool}
    {ea : BitVec 64} {n : Nat}
    (hcr : (maskMem m dom).canRead ea n = true) :
    (∀ k, k < n → dom (ea + BitVec.ofNat 64 k) = true) ∧
    m.canRead ea n = true ∧
    (∀ k, k < n → (maskMem m dom).read8 (ea + BitVec.ofNat 64 k) = m.read8 (ea + BitVec.ofNat 64 k)) := by
  unfold Mem.canRead at hcr ⊢
  simp only [Bool.and_eq_true] at hcr ⊢
  obtain ⟨hdom_p, hall_p⟩ := allPerm_maskMem_imp (p := (·.r)) rfl n ea hcr.1
  have hdom : ∀ k, k < n → dom (ea + BitVec.ofNat 64 k) = true := fun k hk => (hdom_p k hk).1
  have hmr : m.allMetaReadable ea n = true := by
    rw [← allMetaReadable_of_maskMem_dom n ea hdom]
    exact hcr.2
  exact ⟨hdom, ⟨hall_p, hmr⟩, fun k hk => maskMem_read8_of_mem (hdom k hk)⟩

private theorem maskMem_canExec_elim {m : Memory} {dom : BitVec 64 → Bool}
    {ea : BitVec 64} {n : Nat}
    (hce : (maskMem m dom).canExec ea n = true) :
    (∀ k, k < n → dom (ea + BitVec.ofNat 64 k) = true ∧ (m.perm (ea + BitVec.ofNat 64 k)).x = true) ∧
    m.canExec ea n = true ∧
    (∀ k, k < n → (maskMem m dom).read8 (ea + BitVec.ofNat 64 k) = m.read8 (ea + BitVec.ofNat 64 k)) := by
  unfold Mem.canExec at hce ⊢
  obtain ⟨hdom_p, hall_p⟩ := allPerm_maskMem_imp (p := (·.x)) rfl n ea hce
  exact ⟨hdom_p, hall_p, fun k hk => maskMem_read8_of_mem (hdom_p k hk).1⟩

private theorem maskMem_canWrite_elim {m : Memory} {dom : BitVec 64 → Bool}
    {ea : BitVec 64} {n : Nat}
    (hcw : (maskMem m dom).canWrite ea n = true) :
    (∀ k, k < n → writableIn m dom (ea + BitVec.ofNat 64 k) = true) ∧
    m.canWrite ea n = true := by
  unfold Mem.canWrite at hcw ⊢
  obtain ⟨hdom_p, hall_p⟩ := allPerm_maskMem_imp (p := fun p => p.w && !p.x) rfl n ea hcw
  refine ⟨fun k hk => ?_, hall_p⟩
  obtain ⟨hd, hwx⟩ := hdom_p k hk
  simp only [writableIn, hd, hwx, Bool.true_and]

/-- Lift `NoSvcInMem` from `frozenDom` to `frozenDom || preDom` when `preDom` has no executable bytes. -/
theorem noSvcInMem_maskMem_union {m : Memory} {frozenDom preDom : BitVec 64 → Bool}
    (hns : NoSvcInMem (maskMem m frozenDom))
    (hpre_nx : ∀ a, preDom a = true → (m.perm a).x = false) :
    NoSvcInMem (maskMem m (fun a => frozenDom a || preDom a)) := by
  intro pc halign hce
  obtain ⟨hdom_x, _, hr8⟩ := maskMem_canExec_elim hce
  have hfrz : ∀ k, k < 4 → frozenDom (pc + BitVec.ofNat 64 k) = true := by
    intro k hk
    obtain ⟨hd, hx⟩ := hdom_x k hk
    simp only [Bool.or_eq_true] at hd
    rcases hd with hf | hp
    · exact hf
    · rw [hpre_nx _ hp] at hx; cases hx
  have hce_frz : (maskMem m frozenDom).canExec pc 4 = true := by
    have h0 := hdom_x 0 (by decide)
    have h1 := hdom_x 1 (by decide)
    have h2 := hdom_x 2 (by decide)
    have h3 := hdom_x 3 (by decide)
    have hf0 : frozenDom pc = true := by simpa using hfrz 0 (by decide)
    have hf1 : frozenDom (pc + 1#64) = true := hfrz 1 (by decide)
    have hf2 : frozenDom (pc + 1#64 + 1#64) = true := by
      simpa [BitVec.add_assoc] using hfrz 2 (by decide)
    have hf3 : frozenDom (pc + 1#64 + 1#64 + 1#64) = true := by
      simpa [BitVec.add_assoc] using hfrz 3 (by decide)
    have hx0 : (m.perm pc).x = true := by simpa using h0.2
    have hx1 : (m.perm (pc + 1#64)).x = true := h1.2
    have hx2 : (m.perm (pc + 1#64 + 1#64)).x = true := by simpa [BitVec.add_assoc] using h2.2
    have hx3 : (m.perm (pc + 1#64 + 1#64 + 1#64)).x = true := by simpa [BitVec.add_assoc] using h3.2
    simp only [Mem.canExec, Mem.allPerm, maskMem_perm_of_mem hf0, maskMem_perm_of_mem hf1,
      maskMem_perm_of_mem hf2, maskMem_perm_of_mem hf3, hx0, hx1, hx2, hx3, Bool.and_self]
  have hr32 : (maskMem m (fun a => frozenDom a || preDom a)).read32 pc =
      (maskMem m frozenDom).read32 pc := by
    simp only [Mem.read32,
      hr8 0 (by decide), hr8 1 (by decide), hr8 2 (by decide), hr8 3 (by decide),
      maskMem_read8_of_mem (hfrz 0 (by decide)), maskMem_read8_of_mem (hfrz 1 (by decide)),
      maskMem_read8_of_mem (hfrz 2 (by decide)), maskMem_read8_of_mem (hfrz 3 (by decide))]
  rw [hr32]
  exact hns pc halign hce_frz

/-- Convenience rule to prove `NoSvcInMem (maskMem m frozenDom)` directly from `m` on `frozenDom`. -/
theorem noSvcInMem_maskMem_of_frozen {m : Memory} {frozenDom : BitVec 64 → Bool}
    (h : ∀ pc : BitVec 64,
      pc &&& 3#64 = 0#64 →
      (∀ k, k < 4 → frozenDom (pc + BitVec.ofNat 64 k) = true) →
      m.canExec pc 4 = true →
      m.read32 pc ≠ 0xd4000001#32 ∧ (m.read32 pc &&& 0x1e000000#32) ≠ 0x04000000#32) :
    NoSvcInMem (maskMem m frozenDom) := by
  intro pc halign hce
  obtain ⟨hdom_x, hce_m, hr8⟩ := maskMem_canExec_elim hce
  have hr32 : (maskMem m frozenDom).read32 pc = m.read32 pc := by
    simp only [Mem.read32,
      hr8 0 (by decide), hr8 1 (by decide), hr8 2 (by decide), hr8 3 (by decide)]
  rw [hr32]
  exact h pc halign (fun k hk => (hdom_x k hk).1) hce_m

private theorem fetchMem_some_parts {prog : Program} {m : Memory} {pc : BitVec 64} {inst : Instr}
    (hfetch : prog.fetchMem m pc = some inst) :
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ Arm64.decode (m.read32 pc) = some inst := by
  unfold CpuProgram.fetchMem at hfetch
  by_cases ha : pc.toNat % 4 ≠ 0
  · simp [ha] at hfetch
  · have ha' : pc.toNat % 4 = 0 := Classical.not_not.mp ha
    simp only [ha', ne_eq, not_true_eq_false, ↓reduceIte] at hfetch
    cases hce : m.canExec pc 4 with
    | false => simp [hce] at hfetch
    | true =>
      simp only [hce, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfetch
      exact ⟨ha', rfl, hfetch⟩

private theorem fetchMem_of_maskMem {prog : Program} {m : Memory} {dom : BitVec 64 → Bool}
    {pc : BitVec 64} {inst : Instr}
    (hfetch : prog.fetchMem (maskMem m dom) pc = some inst) :
    prog.fetchMem m pc = some inst := by
  obtain ⟨halign, hce_sub, hdec_sub⟩ := fetchMem_some_parts hfetch
  obtain ⟨_, hce_real, hr8⟩ := maskMem_canExec_elim hce_sub
  have hr32 : (maskMem m dom).read32 pc = m.read32 pc := by
    simp only [Mem.read32,
      hr8 0 (by decide), hr8 1 (by decide), hr8 2 (by decide), hr8 3 (by decide)]
  unfold CpuProgram.fetchMem
  simp only [halign, ne_eq, not_true_eq_false, ↓reduceIte, hce_real, Bool.not_true,
    Bool.false_eq_true, ← hr32, hdec_sub]

/-! ## 2. Masked Read/Write Commutation & Frame Invariants (`MaskedPostRel`) -/

/-- Postcondition relation between initial full state `s0`, final full state `sf`, and final masked
    substate `sf_sub` across pure non-syscall execution over `keepDom` with writable subset
    `writableDom`. -/
structure MaskedPostRel (keepDom writableDom : BitVec 64 → Bool)
    (s0 sf sf_sub : State) : Prop where
  sub_eq : sf_sub = { sf with mem := maskMem sf.mem keepDom }
  os_eq : sf.os = s0.os
  excl_suffix : sf.exclFails <:+ s0.exclFails
  mem_outside : ∀ a, writableDom a = false → sf.mem.cells a = s0.mem.cells a
  keeps_frozen : s0.mem.KeepsFrozen sf.mem
  mem_perm : ∀ a, sf.mem.perm a = s0.mem.perm a
  mem_anon : ∀ a, sf.mem.isAnon a = s0.mem.isAnon a
  mem_nlf : ∀ a, s0.mem.isLazyFree a = false → sf.mem.isLazyFree a = false

namespace MaskedPostRel

theorem fs_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.fs = s0.fs :=
  congrArg LinuxOsState.fs h.os_eq

theorem trace_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.trace = s0.trace :=
  congrArg LinuxOsState.trace h.os_eq

theorem brk_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.brk = s0.brk :=
  congrArg LinuxOsState.brk h.os_eq

theorem brkStart_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.brkStart = s0.brkStart :=
  congrArg LinuxOsState.brkStart h.os_eq

theorem physMemAvail_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.physMemAvail = s0.physMemAvail :=
  congrArg LinuxOsState.physMemAvail h.os_eq

theorem sigActions_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.sigActions = s0.sigActions :=
  congrArg LinuxOsState.sigActions h.os_eq

theorem sigAltStack_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.sigAltStack = s0.sigAltStack :=
  congrArg LinuxOsState.sigAltStack h.os_eq

theorem sigMask_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.sigMask = s0.sigMask :=
  congrArg LinuxOsState.sigMask h.os_eq

theorem sigPending_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.sigPending = s0.sigPending :=
  congrArg LinuxOsState.sigPending h.os_eq

theorem regs_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.regs = sf_sub.regs := by
  rw [h.sub_eq]

theorem vregs_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.vregs = sf_sub.vregs := by
  rw [h.sub_eq]

theorem sp_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.sp = sf_sub.sp := by
  rw [h.sub_eq]

theorem pc_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.pc = sf_sub.pc := by
  rw [h.sub_eq]

theorem pstate_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.pstate = sf_sub.pstate := by
  rw [h.sub_eq]

theorem fpsr_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.fpsr = sf_sub.fpsr := by
  rw [h.sub_eq]

theorem dit_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.dit = sf_sub.dit := by
  rw [h.sub_eq]

theorem tpidrEl0_eq_sub {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.tpidrEl0 = sf_sub.tpidrEl0 := by
  rw [h.sub_eq]

theorem exclFails_eq_sub {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.exclFails = sf_sub.exclFails := by
  rw [h.sub_eq]

theorem exclFails_eq_of_nil {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    (hnil : s0.exclFails = []) : sf.exclFails = s0.exclFails := by
  have hsuf := h.excl_suffix
  rw [hnil] at hsuf ⊢
  rcases hsuf with ⟨pre, hpre⟩
  cases pre with
  | nil => exact hpre
  | cons _ _ => cases hpre

theorem status_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.status = sf_sub.status := by
  rw [h.sub_eq]

theorem machineRegs_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    MachineRegs.ofState sf = MachineRegs.ofState sf_sub := by
  rw [h.sub_eq]; rfl

theorem mem_cells_in {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    {a : BitVec 64} (ha : k a = true) : sf.mem.cells a = sf_sub.mem.cells a := by
  rw [h.sub_eq]
  exact (maskMem_cells_of_mem ha).symm

theorem mem_read8_in {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    {a : BitVec 64} (ha : k a = true) : sf.mem.read8 a = sf_sub.mem.read8 a := by
  rw [h.sub_eq]
  exact (maskMem_read8_of_mem ha).symm

theorem vmMeta_eq_of_not_lazyFree {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    {a : BitVec 64} (hnlf : s0.mem.isLazyFree a = false) :
    sf.mem.vmMeta a = s0.mem.vmMeta a := by
  have hperm := h.mem_perm a
  have hanon := h.mem_anon a
  have hnlf' := h.mem_nlf a hnlf
  simp only [Mem.vmMeta, Mem.perm, Mem.isAnon, Mem.isLazyFree] at hperm hanon hnlf hnlf' ⊢
  cases hc0 : s0.mem.cells a <;> cases hcf : sf.mem.cells a
  · rfl
  · rename_i cb; rcases cb with ⟨_ | ⟨_, _⟩, _⟩ <;> simp [hc0, hcf] at hperm ⊢
  · rename_i cb; rcases cb with ⟨_ | ⟨_, _⟩, _⟩ <;> simp [hc0, hcf] at hperm ⊢
  · rename_i cb0 cbf
    rcases cb0 with ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rcases cbf with ⟨_ | ⟨pf, vf⟩, bf⟩ <;>
      simp [hc0, hcf] at hperm hanon hnlf hnlf' ⊢
    rcases v0 with ⟨lf0, an0⟩
    rcases vf with ⟨lff, anf⟩
    simp at hanon hnlf hnlf'
    subst hanon; rw [hnlf, hnlf']

theorem userVaMapped {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    (hva : UserVaMappedMem s0.mem) : UserVaMappedMem sf.mem := by
  intro a hm
  rw [h.mem_perm a] at hm
  exact hva a hm

theorem sigStateInv {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    (hsig : SigStateInvState s0) : SigStateInvState sf := by
  unfold SigStateInvState at hsig ⊢
  rwa [h.sigPending_eq, h.sigMask_eq, h.os_eq]

theorem mono_writable {k w1 w2 s0 sf sf_sub}
    (hw : ∀ a, w1 a = true → w2 a = true) (h : MaskedPostRel k w1 s0 sf sf_sub) :
    MaskedPostRel k w2 s0 sf sf_sub where
  sub_eq := h.sub_eq
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside a hnw2 := by
    apply h.mem_outside a
    cases hw1 : w1 a with
    | false => rfl
    | true => rw [hw a hw1] at hnw2; cases hnw2
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

end MaskedPostRel

private theorem keepsFrozen_refl (m : Memory) : m.KeepsFrozen m :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

private theorem keepsFrozen_trans {m0 m1 m2 : Memory}
    (h1 : m0.KeepsFrozen m1) (h2 : m1.KeepsFrozen m2) : m0.KeepsFrozen m2 := by
  intro a hfrz0
  obtain ⟨hr1, hp1, hv1⟩ := h1 a hfrz0
  have hfrz1 : m1.Frozen a := by
    unfold Mem.Frozen at hfrz0 ⊢
    rwa [hp1]
  obtain ⟨hr2, hp2, hv2⟩ := h2 a hfrz1
  exact ⟨hr2.trans hr1, hp2.trans hp1, hv2.trans hv1⟩

private theorem not_writableIn_of_frozen {m : Memory} {dom : BitVec 64 → Bool} {a : BitVec 64}
    (hfrz : m.Frozen a) : writableIn m dom a = false := by
  unfold Mem.Frozen at hfrz
  cases hp : m.perm a with
  | none => rw [hp] at hfrz; cases hfrz
  | some p =>
    rw [hp] at hfrz
    simp only [Option.frozen, Perm.frozen, Bool.and_eq_true, Bool.not_eq_true'] at hfrz
    simp only [writableIn, hp, Option.w, hfrz.2, Bool.and_false, Bool.false_and]

private theorem maskedPostRel_refl (keepDom : BitVec 64 → Bool) (s : State) :
    MaskedPostRel keepDom (writableIn s.mem keepDom) s s { s with mem := maskMem s.mem keepDom } where
  sub_eq := rfl
  os_eq := rfl
  excl_suffix := List.suffix_refl _
  mem_outside _ _ := rfl
  keeps_frozen := keepsFrozen_refl s.mem
  mem_perm _ := rfl
  mem_anon _ := rfl
  mem_nlf _ h := h

private theorem maskedPostRel_trans {keepDom : BitVec 64 → Bool} {s0 s1 s1_sub s2 s2_sub : State}
    (h1 : MaskedPostRel keepDom (writableIn s0.mem keepDom) s0 s1 s1_sub)
    (h2 : MaskedPostRel keepDom (writableIn s1.mem keepDom) s1 s2 s2_sub) :
    MaskedPostRel keepDom (writableIn s0.mem keepDom) s0 s2 s2_sub where
  sub_eq := h2.sub_eq
  os_eq := h2.os_eq.trans h1.os_eq
  excl_suffix := h2.excl_suffix.trans h1.excl_suffix
  mem_outside a hnw0 := by
    have hnw1 : writableIn s1.mem keepDom a = false := by
      unfold writableIn at hnw0 ⊢
      rwa [h1.mem_perm a]
    exact (h2.mem_outside a hnw1).trans (h1.mem_outside a hnw0)
  keeps_frozen := keepsFrozen_trans h1.keeps_frozen h2.keeps_frozen
  mem_perm a := (h2.mem_perm a).trans (h1.mem_perm a)
  mem_anon a := (h2.mem_anon a).trans (h1.mem_anon a)
  mem_nlf a h := h2.mem_nlf a (h1.mem_nlf a h)

private theorem noSvcInMem_of_maskedPostRel {keepDom : BitVec 64 → Bool} {s0 s1 s1_sub : State}
    (hns0 : NoSvcInMem (maskMem s0.mem keepDom))
    (hrel : MaskedPostRel keepDom (writableIn s0.mem keepDom) s0 s1 s1_sub) :
    NoSvcInMem (maskMem s1.mem keepDom) := by
  intro pc halign hce1
  obtain ⟨hdom_x1, _, hr8_1⟩ := maskMem_canExec_elim hce1
  have hcell_eq : ∀ k, k < 4 →
      s1.mem.cells (pc + BitVec.ofNat 64 k) = s0.mem.cells (pc + BitVec.ofNat 64 k) := by
    intro k hk
    have hx1 : (s1.mem.perm (pc + BitVec.ofNat 64 k)).x = true := (hdom_x1 k hk).2
    have hx0 : (s0.mem.perm (pc + BitVec.ofNat 64 k)).x = true := by
      rwa [hrel.mem_perm] at hx1
    exact hrel.mem_outside _ (by simp only [writableIn, hx0, Bool.not_true, Bool.and_false])
  have hce0 : (maskMem s0.mem keepDom).canExec pc 4 = true := by
    have hd0 : keepDom pc = true := by simpa using (hdom_x1 0 (by decide)).1
    have hd1 : keepDom (pc + 1#64) = true := (hdom_x1 1 (by decide)).1
    have hd2 : keepDom (pc + 1#64 + 1#64) = true := by
      simpa [BitVec.add_assoc] using (hdom_x1 2 (by decide)).1
    have hd3 : keepDom (pc + 1#64 + 1#64 + 1#64) = true := by
      simpa [BitVec.add_assoc] using (hdom_x1 3 (by decide)).1
    have hx0 : (s0.mem.perm pc).x = true := by
      simpa [hrel.mem_perm] using (hdom_x1 0 (by decide)).2
    have hx1 : (s0.mem.perm (pc + 1#64)).x = true := by
      simpa [hrel.mem_perm] using (hdom_x1 1 (by decide)).2
    have hx2 : (s0.mem.perm (pc + 1#64 + 1#64)).x = true := by
      simpa [BitVec.add_assoc, hrel.mem_perm] using (hdom_x1 2 (by decide)).2
    have hx3 : (s0.mem.perm (pc + 1#64 + 1#64 + 1#64)).x = true := by
      simpa [BitVec.add_assoc, hrel.mem_perm] using (hdom_x1 3 (by decide)).2
    simp only [Mem.canExec, Mem.allPerm, maskMem_perm_of_mem hd0, maskMem_perm_of_mem hd1,
      maskMem_perm_of_mem hd2, maskMem_perm_of_mem hd3, hx0, hx1, hx2, hx3, Bool.and_self]
  have hr32 : (maskMem s1.mem keepDom).read32 pc = (maskMem s0.mem keepDom).read32 pc := by
    have hrk : ∀ k, k < 4 →
        (maskMem s1.mem keepDom).read8 (pc + BitVec.ofNat 64 k) =
        (maskMem s0.mem keepDom).read8 (pc + BitVec.ofNat 64 k) := by
      intro k hk
      rw [hr8_1 k hk, maskMem_read8_of_mem (hdom_x1 k hk).1]
      simp only [Mem.read8, hcell_eq k hk]
    simp only [Mem.read32, hrk 0 (by decide), hrk 1 (by decide), hrk 2 (by decide), hrk 3 (by decide)]
  rw [hr32]
  exact hns0 pc halign hce0

/-! ### Memory Write Preservation Lemmas -/

private structure MemWriteRel (keepDom : BitVec 64 → Bool) (m0 m m_sub : Memory) : Prop where
  sub_eq : m_sub = maskMem m keepDom
  outside : ∀ a, writableIn m0 keepDom a = false → m.cells a = m0.cells a
  keeps_frozen : m0.KeepsFrozen m
  perm : ∀ a, m.perm a = m0.perm a
  anon : ∀ a, m.isAnon a = m0.isAnon a
  nlf : ∀ a, m0.isLazyFree a = false → m.isLazyFree a = false

private theorem memWriteRel_refl (keepDom : BitVec 64 → Bool) (m : Memory) :
    MemWriteRel keepDom m m (maskMem m keepDom) where
  sub_eq := rfl
  outside _ _ := rfl
  keeps_frozen := keepsFrozen_refl m
  perm _ := rfl
  anon _ := rfl
  nlf _ h := h

private theorem memWriteRel_write8 {keepDom : BitVec 64 → Bool} {m0 m m_sub : Memory}
    {ea : BitVec 64} (val : BitVec 8)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hw : writableIn m0 keepDom ea = true) :
    MemWriteRel keepDom m0 (m.write8 ea val) (m_sub.write8 ea val) where
  sub_eq := by
    have hkd_ea : keepDom ea = true := by
      simp only [writableIn, Bool.and_eq_true] at hw
      exact hw.1.1
    rw [hm.sub_eq]
    apply Mem.ext; funext a
    by_cases ha : a = ea
    · subst ha
      simp only [Mem.write8, ↓reduceIte, maskMem_cells_of_mem hkd_ea]
    · cases hd : keepDom a with
      | true => simp only [Mem.write8, ha, ↓reduceIte, maskMem_cells_of_mem hd]
      | false => simp only [Mem.write8, ha, ↓reduceIte, maskMem_cells_of_not_mem hd]
  outside a hnw := by
    have hne : a ≠ ea := fun heq => by rw [heq, hw] at hnw; cases hnw
    simp only [Mem.write8, hne, ↓reduceIte]
    exact hm.outside a hnw
  keeps_frozen := by
    intro a hfrz
    have hnw : writableIn m0 keepDom a = false := not_writableIn_of_frozen hfrz
    have hne : a ≠ ea := fun heq => by rw [heq, hw] at hnw; cases hnw
    have hcell : (m.write8 ea val).cells a = m.cells a := by
      simp only [Mem.write8, hne, ↓reduceIte]
    obtain ⟨hr, hp, hv⟩ := hm.keeps_frozen a hfrz
    exact ⟨by simp only [Mem.read8, hcell]; exact hr,
           by simp only [Mem.perm, hcell]; exact hp,
           by simp only [Mem.vmMeta, hcell]; exact hv⟩
  perm a := by
    by_cases ha : a = ea
    · subst ha
      have hp0 := hm.perm a
      simp only [Mem.perm, Mem.write8, ↓reduceIte] at hp0 ⊢
      cases hc : m.cells a with
      | none => rw [hc] at hp0; exact hp0
      | some cb => rcases cb with ⟨_ | ⟨_, _⟩, _⟩ <;> rwa [hc] at hp0
    · simp only [Mem.perm, Mem.write8, ha, ↓reduceIte]
      exact hm.perm a
  anon a := by
    by_cases ha : a = ea
    · subst ha
      have ha0 := hm.anon a
      simp only [Mem.isAnon, Mem.write8, ↓reduceIte] at ha0 ⊢
      cases hc : m.cells a with
      | none => rw [hc] at ha0; exact ha0
      | some cb =>
        rcases cb with ⟨_ | ⟨_, v⟩, _⟩
        · rwa [hc] at ha0
        · rw [hc] at ha0; exact ha0
    · simp only [Mem.isAnon, Mem.write8, ha, ↓reduceIte]
      exact hm.anon a
  nlf a hnlf0 := by
    by_cases ha : a = ea
    · subst ha
      simp only [Mem.isLazyFree, Mem.write8, ↓reduceIte]
      cases m.cells a with
      | none => rfl
      | some cb => rcases cb with ⟨_ | ⟨_, _⟩, _⟩ <;> rfl
    · simp only [Mem.isLazyFree, Mem.write8, ha, ↓reduceIte]
      exact hm.nlf a hnlf0

private theorem memWriteRel_write16 {keepDom : BitVec 64 → Bool} {m0 m m_sub : Memory}
    {ea : BitVec 64} (val : BitVec 16)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea 2 = true) :
    MemWriteRel keepDom m0 (m.write16 ea val) (m_sub.write16 ea val) := by
  have hw := (maskMem_canWrite_elim hcw).1
  unfold Mem.write16
  exact memWriteRel_write8 _ (memWriteRel_write8 _ hm (hw 0 (by decide))) (hw 1 (by decide))

private theorem memWriteRel_write32 {keepDom : BitVec 64 → Bool} {m0 m m_sub : Memory}
    {ea : BitVec 64} (val : BitVec 32)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea 4 = true) :
    MemWriteRel keepDom m0 (m.write32 ea val) (m_sub.write32 ea val) := by
  have hw := (maskMem_canWrite_elim hcw).1
  unfold Mem.write32
  exact memWriteRel_write8 _
    (memWriteRel_write8 _
      (memWriteRel_write8 _
        (memWriteRel_write8 _ hm (hw 0 (by decide)))
        (hw 1 (by decide)))
      (hw 2 (by decide)))
    (hw 3 (by decide))

private theorem memWriteRel_write64 {keepDom : BitVec 64 → Bool} {m0 m m_sub : Memory}
    {ea : BitVec 64} (val : BitVec 64)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea 8 = true) :
    MemWriteRel keepDom m0 (m.write64 ea val) (m_sub.write64 ea val) := by
  have hw := (maskMem_canWrite_elim hcw).1
  unfold Mem.write64
  exact memWriteRel_write8 _ (memWriteRel_write8 _ (memWriteRel_write8 _
    (memWriteRel_write8 _ (memWriteRel_write8 _ (memWriteRel_write8 _
      (memWriteRel_write8 _ (memWriteRel_write8 _ hm (hw 0 (by decide)))
        (hw 1 (by decide))) (hw 2 (by decide))) (hw 3 (by decide)))
      (hw 4 (by decide))) (hw 5 (by decide))) (hw 6 (by decide))) (hw 7 (by decide))

private theorem allPerm_split {m : Memory} {p : Option Perm → Bool} :
    ∀ (a b : Nat) (ea : BitVec 64),
      m.allPerm p ea (a + b) = true →
      m.allPerm p ea a = true ∧ m.allPerm p (ea + BitVec.ofNat 64 a) b = true
  | 0, _, _, h => ⟨rfl, by simpa using h⟩
  | a + 1, b, ea, h => by
    rw [Nat.succ_add] at h
    simp only [Mem.allPerm, Bool.and_eq_true] at h ⊢
    obtain ⟨ha, hb⟩ := allPerm_split a b (ea + 1#64) h.2
    refine ⟨⟨h.1, ha⟩, ?_⟩
    rwa [bv64_add_one_add_ofNat] at hb

private theorem canWrite_split {m : Memory} {ea : BitVec 64} {a b : Nat}
    (hcw : m.canWrite ea (a + b) = true) :
    m.canWrite ea a = true ∧ m.canWrite (ea + BitVec.ofNat 64 a) b = true :=
  allPerm_split a b ea hcw

private theorem canWrite_two_mul {m : Memory} {ea : BitVec 64} {n : Nat}
    (hcw : m.canWrite ea (2 * n) = true) :
    m.canWrite ea n = true ∧ m.canWrite (ea + BitVec.ofNat 64 n) n = true := by
  rw [Nat.two_mul] at hcw
  exact canWrite_split hcw

private theorem allMetaReadable_split {m : Memory} :
    ∀ (a b : Nat) (ea : BitVec 64),
      m.allMetaReadable ea (a + b) = true →
      m.allMetaReadable ea a = true ∧ m.allMetaReadable (ea + BitVec.ofNat 64 a) b = true
  | 0, _, _, h => ⟨rfl, by simpa using h⟩
  | a + 1, b, ea, h => by
    rw [Nat.succ_add] at h
    simp only [Mem.allMetaReadable, Bool.and_eq_true] at h ⊢
    obtain ⟨ha, hb⟩ := allMetaReadable_split a b (ea + 1#64) h.2
    refine ⟨⟨h.1, ha⟩, ?_⟩
    rwa [bv64_add_one_add_ofNat] at hb

private theorem canRead_split {m : Memory} {ea : BitVec 64} {a b : Nat}
    (hcr : m.canRead ea (a + b) = true) :
    m.canRead ea a = true ∧ m.canRead (ea + BitVec.ofNat 64 a) b = true := by
  unfold Mem.canRead at hcr ⊢
  simp only [Bool.and_eq_true] at hcr ⊢
  obtain ⟨hp1, hp2⟩ := allPerm_split a b ea hcr.1
  obtain ⟨hm1, hm2⟩ := allMetaReadable_split a b ea hcr.2
  exact ⟨⟨hp1, hm1⟩, ⟨hp2, hm2⟩⟩

private theorem canRead_two_mul {m : Memory} {ea : BitVec 64} {n : Nat}
    (hcr : m.canRead ea (2 * n) = true) :
    m.canRead ea n = true ∧ m.canRead (ea + BitVec.ofNat 64 n) n = true := by
  rw [Nat.two_mul] at hcr
  exact canRead_split hcr

private theorem memWriteRel_write128 {keepDom : BitVec 64 → Bool} {m0 m m_sub : Memory}
    {ea : BitVec 64} (val : BitVec 128)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea 16 = true) :
    MemWriteRel keepDom m0 (m.write128 ea val) (m_sub.write128 ea val) := by
  obtain ⟨h1, h2⟩ := canWrite_split (a := 8) (b := 8) hcw
  unfold Mem.write128
  exact memWriteRel_write64 _ (memWriteRel_write64 _ hm h1) h2

private theorem memWriteRel_writeSized {keepDom : BitVec 64 → Bool} {m0 m m_sub : Memory}
    {sz : MemWidth} {ea : BitVec 64} (val : BitVec 64)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea sz.bytes = true) :
    MemWriteRel keepDom m0 (m.writeSized sz ea val) (m_sub.writeSized sz ea val) := by
  cases sz with
  | B8 => exact memWriteRel_write8 _ hm (by simpa using (maskMem_canWrite_elim hcw).1 0 (by decide))
  | H16 => exact memWriteRel_write16 _ hm hcw
  | W32 => exact memWriteRel_write32 _ hm hcw
  | X64 => exact memWriteRel_write64 _ hm hcw

private theorem memWriteRel_writeSimdSized {keepDom : BitVec 64 → Bool} {m0 m m_sub : Memory}
    {sz : SimdMemSize} {ea : BitVec 64} (val : BitVec 128)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea sz.bytes = true) :
    MemWriteRel keepDom m0 (m.writeSimdSized sz ea val) (m_sub.writeSimdSized sz ea val) := by
  cases sz with
  | B8 => exact memWriteRel_write8 _ hm (by simpa using (maskMem_canWrite_elim hcw).1 0 (by decide))
  | H16 => exact memWriteRel_write16 _ hm hcw
  | S32 => exact memWriteRel_write32 _ hm hcw
  | D64 => exact memWriteRel_write64 _ hm hcw
  | Q128 => exact memWriteRel_write128 _ hm hcw

private theorem memWriteRel_simdStoreRegs {keepDom : BitVec 64 → Bool} {m0 : Memory}
    (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {m m_sub : Memory},
      MemWriteRel keepDom m0 m m_sub →
      (maskMem m0 keepDom).canWrite ea (k * sz.bytes) = true →
      MemWriteRel keepDom m0 (simdStoreRegs sz rd k vt ea m) (simdStoreRegs sz rd k vt ea m_sub)
  | 0, _, _, _, _, hm, _ => hm
  | k + 1, vt, ea, _, _, hm, hcw => by
    rw [Nat.succ_mul, Nat.add_comm] at hcw
    obtain ⟨hcw1, hcw_rest⟩ := canWrite_split hcw
    exact memWriteRel_simdStoreRegs sz rd k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (memWriteRel_writeSimdSized _ hm hcw1) hcw_rest

/-! ### Masked Read Agreement Lemmas -/

private theorem read16_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Bool} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea 2 = true) :
    (maskMem m dom).read16 ea = m.read16 ea := by
  have hr := (maskMem_canRead_elim hcr).2.2
  simp only [Mem.read16, hr 0 (by decide), hr 1 (by decide)]

private theorem read32_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Bool} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea 4 = true) :
    (maskMem m dom).read32 ea = m.read32 ea := by
  have hr := (maskMem_canRead_elim hcr).2.2
  simp only [Mem.read32, hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]

private theorem read64_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Bool} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea 8 = true) :
    (maskMem m dom).read64 ea = m.read64 ea := by
  have hr := (maskMem_canRead_elim hcr).2.2
  simp only [Mem.read64,
    hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
    hr 4 (by decide), hr 5 (by decide), hr 6 (by decide), hr 7 (by decide)]

private theorem read128_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Bool} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea 16 = true) :
    (maskMem m dom).read128 ea = m.read128 ea := by
  obtain ⟨h1, h2⟩ := canRead_split (a := 8) (b := 8) hcr
  simp only [Mem.read128, read64_eq_of_maskMem_canRead h1, read64_eq_of_maskMem_canRead h2]

private theorem readSized_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Bool}
    {sz : MemWidth} {signed : Bool} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea sz.bytes = true) :
    (maskMem m dom).readSized sz signed ea = m.readSized sz signed ea := by
  cases sz with
  | B8 =>
    have hr := (maskMem_canRead_elim hcr).2.2 0 (by decide)
    simp only [Mem.readSized, show ea + BitVec.ofNat 64 0 = ea by simp] at hr ⊢
    rw [hr]
  | H16 => simp only [Mem.readSized, read16_eq_of_maskMem_canRead hcr]
  | W32 => simp only [Mem.readSized, read32_eq_of_maskMem_canRead hcr]
  | X64 => simp only [Mem.readSized, read64_eq_of_maskMem_canRead hcr]

private theorem readSimdSized_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Bool}
    {sz : SimdMemSize} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea sz.bytes = true) :
    (maskMem m dom).readSimdSized sz ea = m.readSimdSized sz ea := by
  cases sz with
  | B8 =>
    have hr := (maskMem_canRead_elim hcr).2.2 0 (by decide)
    simp only [Mem.readSimdSized, show ea + BitVec.ofNat 64 0 = ea by simp] at hr ⊢
    rw [hr]
  | H16 => simp only [Mem.readSimdSized, read16_eq_of_maskMem_canRead hcr]
  | S32 => simp only [Mem.readSimdSized, read32_eq_of_maskMem_canRead hcr]
  | D64 => simp only [Mem.readSimdSized, read64_eq_of_maskMem_canRead hcr]
  | Q128 => simp only [Mem.readSimdSized, read128_eq_of_maskMem_canRead hcr]

/-! ## 3. Single-Step Masked Execution Simulation (`execInstPure_masked_step`) -/

private abbrev StepRel (keepDom : BitVec 64 → Bool) (s s' s_sub' : State) : Prop :=
  MaskedPostRel keepDom (writableIn s.mem keepDom) s s' s_sub'

private theorem stepRel_refl (keepDom : BitVec 64 → Bool) (s : State) :
    StepRel keepDom s s { s with mem := maskMem s.mem keepDom } :=
  maskedPostRel_refl keepDom s

private theorem stepRel_ite {keepDom : BitVec 64 → Bool} {s : State}
    {c : Prop} [Decidable c] {a b a' b' : State}
    (ht : c → StepRel keepDom s a a') (hf : ¬ c → StepRel keepDom s b b') :
    StepRel keepDom s (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact hf hc

private theorem stepRel_writeReg64 {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (r : Reg) (v : BitVec 64) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeReg64 r v) (s_sub.writeReg64 r v) where
  sub_eq := by
    rw [h.sub_eq]
    cases r <;> rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_writeReg32 {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (r : Reg) (v : BitVec 32) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeReg32 r v) (s_sub.writeReg32 r v) :=
  stepRel_writeReg64 r _ h

private theorem stepRel_writeReg {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (w : Width) (r : Reg) (v : BitVec 64) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeReg w r v) (s_sub.writeReg w r v) := by
  cases w
  · exact stepRel_writeReg32 r _ h
  · exact stepRel_writeReg64 r v h

private theorem stepRel_writeVReg128 {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (i : BitVec 5) (v : BitVec 128) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeVReg128 i v) (s_sub.writeVReg128 i v) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_writeVReg64 {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (i : BitVec 5) (v : BitVec 64) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeVReg64 i v) (s_sub.writeVReg64 i v) :=
  stepRel_writeVReg128 i _ h

private theorem stepRel_writeVReg32 {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (i : BitVec 5) (v : BitVec 32) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeVReg32 i v) (s_sub.writeVReg32 i v) :=
  stepRel_writeVReg128 i _ h

private theorem stepRel_writeVReg16 {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (i : BitVec 5) (v : BitVec 16) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeVReg16 i v) (s_sub.writeVReg16 i v) :=
  stepRel_writeVReg128 i _ h

private theorem stepRel_advancePC {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 s.advancePC s_sub.advancePC where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setPC {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (pc : BitVec 64) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.setPC pc) (s_sub.setPC pc) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setPState {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (ps : PState) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.setPState ps) (s_sub.setPState ps) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setFpsr {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (f : BitVec 32) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.setFpsr f) (s_sub.setFpsr f) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_orFpsr {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (f : BitVec 32) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.orFpsr f) (s_sub.orFpsr f) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setDit {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (d : Bool) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.setDit d) (s_sub.setDit d) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setStatus {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (st : ExecStatus) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.setStatus st) (s_sub.setStatus st) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_withStatus {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (st : ExecStatus) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 { s with status := st } { s_sub with status := st } :=
  stepRel_setStatus st h

private theorem stepRel_withTpidrEl0 {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (tp : BitVec 64) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 { s with tpidrEl0 := tp } { s_sub with tpidrEl0 := tp } where
  sub_eq := by rw [h.sub_eq]
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_stepExclOracle {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 s.stepExclOracle s_sub.stepExclOracle where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := by
    have htail : s.exclFails.tail <:+ s.exclFails := by
      cases s.exclFails with
      | nil => exact List.suffix_refl []
      | cons x xs => exact ⟨[x], rfl⟩
    exact htail.trans h.excl_suffix
  mem_outside := h.mem_outside
  keeps_frozen := h.keeps_frozen
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setMem {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    {m' m_sub' : Memory}
    (hs : StepRel keepDom s0 s s_sub)
    (hm : MemWriteRel keepDom s0.mem m' m_sub') :
    StepRel keepDom s0 (s.setMem m') (s_sub.setMem m_sub') where
  sub_eq := by rw [hs.sub_eq, hm.sub_eq]; rfl
  os_eq := hs.os_eq
  excl_suffix := hs.excl_suffix
  mem_outside := hm.outside
  keeps_frozen := hm.keeps_frozen
  mem_perm := hm.perm
  mem_anon := hm.anon
  mem_nlf := hm.nlf

private theorem stepRel_applySimdResult {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (rd : BitVec 5) (r : Except String (BitVec 128)) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (applySimdResult s rd r) (applySimdResult s_sub rd r) := by
  cases r
  · exact stepRel_setStatus _ h
  · exact stepRel_advancePC (stepRel_writeVReg128 rd _ h)

private theorem stepRel_applySimdSatResult {keepDom : BitVec 64 → Bool} {s0 s s_sub : State}
    (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32))
    (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (applySimdSatResult s rd r f) (applySimdSatResult s_sub rd r f) := by
  cases r with
  | error _ => exact stepRel_setStatus _ h
  | ok _ =>
    cases f with
    | none => exact stepRel_advancePC (stepRel_writeVReg128 rd _ h)
    | some fl => exact stepRel_advancePC (stepRel_orFpsr fl (stepRel_writeVReg128 rd _ h))

private theorem stepRel_simdLoadRegs {keepDom : BitVec 64 → Bool} {s0 : State}
    (sz : SimdMemSize) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {s s_sub : State},
      StepRel keepDom s0 s s_sub →
      (maskMem s0.mem keepDom).canRead ea (k * sz.bytes) = true →
      StepRel keepDom s0
        (simdLoadRegs sz s0.mem k vt ea s)
        (simdLoadRegs sz (maskMem s0.mem keepDom) k vt ea s_sub)
  | 0, _, _, _, _, h, _ => h
  | k + 1, vt, ea, _, _, h, hcr => by
    rw [Nat.succ_mul, Nat.add_comm] at hcr
    obtain ⟨hcr1, hcr_rest⟩ := canRead_split hcr
    simp only [simdLoadRegs, readSimdSized_eq_of_maskMem_canRead hcr1]
    exact stepRel_simdLoadRegs sz k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (stepRel_writeVReg128 vt _ h) hcr_rest

/-! ### Fault-Eliminating Guard Combinators -/

private theorem stepRel_guard_cond {keepDom : BitVec 64 → Bool} {s : State}
    {c : Prop} [Decidable c] {st : ExecStatus} {body_real body_sub : State}
    (hne : st ≠ .Running)
    (hrun' : (if c then ({ s with mem := maskMem s.mem keepDom }).setStatus st else body_sub).status = .Running)
    (hcont : ¬ c → body_sub.status = .Running → StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if c then s.setStatus st else body_real)
      (if c then ({ s with mem := maskMem s.mem keepDom }).setStatus st else body_sub) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, CpuState.setStatus] at hrun'
    exact absurd hrun' hne
  · simp only [hc, ↓reduceIte] at hrun' ⊢
    exact hcont hc hrun'

private theorem stepRel_guard_canRead {keepDom : BitVec 64 → Bool} {s : State}
    {ea : BitVec 64} {n : Nat} {msg : String} {body_real body_sub : State}
    (hrun' : (if !(maskMem s.mem keepDom).canRead ea n then
                ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
              else body_sub).status = .Running)
    (hcont : (maskMem s.mem keepDom).canRead ea n = true →
             s.mem.canRead ea n = true →
             body_sub.status = .Running →
             StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if !s.mem.canRead ea n then s.setStatus (.Exception msg) else body_real)
      (if !(maskMem s.mem keepDom).canRead ea n then
        ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
      else body_sub) := by
  cases hcr : (maskMem s.mem keepDom).canRead ea n with
  | false => simp [hcr, CpuState.setStatus] at hrun'
  | true =>
    have hcr_real : s.mem.canRead ea n = true := (maskMem_canRead_elim hcr).2.1
    simp only [hcr, hcr_real, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
    exact hcont hcr hcr_real hrun'

private theorem stepRel_guard_canRead2 {keepDom : BitVec 64 → Bool} {s : State}
    {ea1 ea2 : BitVec 64} {n1 n2 : Nat} {msg : String} {body_real body_sub : State}
    (hrun' : (if !((maskMem s.mem keepDom).canRead ea1 n1 && (maskMem s.mem keepDom).canRead ea2 n2) then
                ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
              else body_sub).status = .Running)
    (hcont : (maskMem s.mem keepDom).canRead ea1 n1 = true →
             (maskMem s.mem keepDom).canRead ea2 n2 = true →
             s.mem.canRead ea1 n1 = true →
             s.mem.canRead ea2 n2 = true →
             body_sub.status = .Running →
             StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if !(s.mem.canRead ea1 n1 && s.mem.canRead ea2 n2) then s.setStatus (.Exception msg) else body_real)
      (if !((maskMem s.mem keepDom).canRead ea1 n1 && (maskMem s.mem keepDom).canRead ea2 n2) then
        ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
      else body_sub) := by
  cases h1 : (maskMem s.mem keepDom).canRead ea1 n1 with
  | false => simp [h1, CpuState.setStatus] at hrun'
  | true =>
    cases h2 : (maskMem s.mem keepDom).canRead ea2 n2 with
    | false => simp [h1, h2, CpuState.setStatus] at hrun'
    | true =>
      have h1r : s.mem.canRead ea1 n1 = true := (maskMem_canRead_elim h1).2.1
      have h2r : s.mem.canRead ea2 n2 = true := (maskMem_canRead_elim h2).2.1
      simp only [h1, h2, h1r, h2r, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      exact hcont h1 h2 h1r h2r hrun'

private theorem stepRel_guard_canWrite {keepDom : BitVec 64 → Bool} {s : State}
    {ea : BitVec 64} {n : Nat} {msg : String} {body_real body_sub : State}
    (hrun' : (if !(maskMem s.mem keepDom).canWrite ea n then
                ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
              else body_sub).status = .Running)
    (hcont : (maskMem s.mem keepDom).canWrite ea n = true →
             s.mem.canWrite ea n = true →
             body_sub.status = .Running →
             StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if !s.mem.canWrite ea n then s.setStatus (.Exception msg) else body_real)
      (if !(maskMem s.mem keepDom).canWrite ea n then
        ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
      else body_sub) := by
  cases hcw : (maskMem s.mem keepDom).canWrite ea n with
  | false => simp [hcw, CpuState.setStatus] at hrun'
  | true =>
    have hcw_real : s.mem.canWrite ea n = true := (maskMem_canWrite_elim hcw).2
    simp only [hcw, hcw_real, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
    exact hcont hcw hcw_real hrun'

private theorem stepRel_guard_canWrite2 {keepDom : BitVec 64 → Bool} {s : State}
    {ea1 ea2 : BitVec 64} {n1 n2 : Nat} {msg : String} {body_real body_sub : State}
    (hrun' : (if !((maskMem s.mem keepDom).canWrite ea1 n1 && (maskMem s.mem keepDom).canWrite ea2 n2) then
                ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
              else body_sub).status = .Running)
    (hcont : (maskMem s.mem keepDom).canWrite ea1 n1 = true →
             (maskMem s.mem keepDom).canWrite ea2 n2 = true →
             s.mem.canWrite ea1 n1 = true →
             s.mem.canWrite ea2 n2 = true →
             body_sub.status = .Running →
             StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if !(s.mem.canWrite ea1 n1 && s.mem.canWrite ea2 n2) then s.setStatus (.Exception msg) else body_real)
      (if !((maskMem s.mem keepDom).canWrite ea1 n1 && (maskMem s.mem keepDom).canWrite ea2 n2) then
        ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
      else body_sub) := by
  cases h1 : (maskMem s.mem keepDom).canWrite ea1 n1 with
  | false => simp [h1, CpuState.setStatus] at hrun'
  | true =>
    cases h2 : (maskMem s.mem keepDom).canWrite ea2 n2 with
    | false => simp [h1, h2, CpuState.setStatus] at hrun'
    | true =>
      have h1r : s.mem.canWrite ea1 n1 = true := (maskMem_canWrite_elim h1).2
      have h2r : s.mem.canWrite ea2 n2 = true := (maskMem_canWrite_elim h2).2
      simp only [h1, h2, h1r, h2r, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      exact hcont h1 h2 h1r h2r hrun'

private theorem stepRel_guard_canReadWrite {keepDom : BitVec 64 → Bool} {s : State}
    {ea : BitVec 64} {n : Nat} {msg : String} {body_real body_sub : State}
    (hrun' : (if !((maskMem s.mem keepDom).canRead ea n && (maskMem s.mem keepDom).canWrite ea n) then
                ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
              else body_sub).status = .Running)
    (hcont : (maskMem s.mem keepDom).canRead ea n = true →
             (maskMem s.mem keepDom).canWrite ea n = true →
             s.mem.canRead ea n = true →
             s.mem.canWrite ea n = true →
             body_sub.status = .Running →
             StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if !(s.mem.canRead ea n && s.mem.canWrite ea n) then s.setStatus (.Exception msg) else body_real)
      (if !((maskMem s.mem keepDom).canRead ea n && (maskMem s.mem keepDom).canWrite ea n) then
        ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
      else body_sub) := by
  cases hcr : (maskMem s.mem keepDom).canRead ea n with
  | false => simp [hcr, CpuState.setStatus] at hrun'
  | true =>
    cases hcw : (maskMem s.mem keepDom).canWrite ea n with
    | false => simp [hcr, hcw, CpuState.setStatus] at hrun'
    | true =>
      have hcr_r : s.mem.canRead ea n = true := (maskMem_canRead_elim hcr).2.1
      have hcw_r : s.mem.canWrite ea n = true := (maskMem_canWrite_elim hcw).2
      simp only [hcr, hcw, hcr_r, hcw_r, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      exact hcont hcr hcw hcr_r hcw_r hrun'

/-! ### Accessor Simplification on `{ s with mem := m }` -/

private theorem withMem_readReg64 (s : State) (m : Memory) (r : Reg) :
    ({ s with mem := m } : State).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private theorem withMem_readReg32 (s : State) (m : Memory) (r : Reg) :
    ({ s with mem := m } : State).readReg32 r = s.readReg32 r := by
  simp only [CpuState.readReg32, withMem_readReg64]

private theorem withMem_readReg (s : State) (m : Memory) (w : Width) (r : Reg) :
    ({ s with mem := m } : State).readReg w r = s.readReg w r := by
  cases w <;> simp only [CpuState.readReg, withMem_readReg32, withMem_readReg64]

private theorem withMem_readVReg128 (s : State) (m : Memory) (i : BitVec 5) :
    ({ s with mem := m } : State).readVReg128 i = s.readVReg128 i := rfl

private theorem withMem_readVReg64 (s : State) (m : Memory) (i : BitVec 5) :
    ({ s with mem := m } : State).readVReg64 i = s.readVReg64 i := rfl

private theorem withMem_readVReg32 (s : State) (m : Memory) (i : BitVec 5) :
    ({ s with mem := m } : State).readVReg32 i = s.readVReg32 i := rfl

private theorem withMem_readVReg16 (s : State) (m : Memory) (i : BitVec 5) :
    ({ s with mem := m } : State).readVReg16 i = s.readVReg16 i := rfl

private theorem withMem_checkRegSPAligned (s : State) (m : Memory) (r : Reg) :
    checkRegSPAligned ({ s with mem := m } : State) r = checkRegSPAligned s r := by
  cases r <;> rfl

private theorem withMem_checkAddrSPAligned (s : State) (m : Memory) (a : AddrMode) :
    checkAddrSPAligned ({ s with mem := m } : State) a = checkAddrSPAligned s a :=
  withMem_checkRegSPAligned s m a.baseReg

private theorem withMem_evalAddrMode (s : State) (m : Memory) (a : AddrMode) :
    evalAddrMode ({ s with mem := m } : State) a = evalAddrMode s a := by
  cases a <;> simp only [evalAddrMode, withMem_readReg64]

/-! ### Partition of `Instr`: Memory/Atomic vs Pure Register Instructions -/

private def isMemInst : Instr → Bool
  | .ldr .. | .ldrLit .. | .str .. | .ldp .. | .stp .. | .ldnp .. | .stnp ..
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .ldrSimdLit ..
  | .ldnpSimd .. | .stnpSimd .. | .st1SinglePost ..
  | .simdLdSt1Single .. | .simdLdStSingle .. | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r ..
  | .dcZva .. | .ldarStlr .. | .ldxr .. | .stxr .. | .ldxp .. | .stxp ..
  | .cas .. | .casp .. | .atomicRmw .. | .ldapr .. | .ldapurStlur .. => true
  | _ => false

private theorem execLdp_masked_step (keepDom : BitVec 64 → Bool)
    (w : Width) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode) (s : State)
    (hrun' : (execLdp w signed rt1 rt2 addr { s with mem := maskMem s.mem keepDom }).status = .Running) :
    StepRel keepDom s (execLdp w signed rt1 rt2 addr s)
      (execLdp w signed rt1 rt2 addr { s with mem := maskMem s.mem keepDom }) := by
  have hrefl := stepRel_refl keepDom s
  dsimp only [execLdp] at hrun' ⊢
  simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode] at hrun' ⊢
  refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
  refine stepRel_guard_canRead2 hrun' fun hcr1 hcr2 _ _ _ => ?_
  rw [readSized_eq_of_maskMem_canRead hcr1, readSized_eq_of_maskMem_canRead hcr2]
  cases (evalAddrMode s addr).2 with
  | none => exact stepRel_advancePC (stepRel_writeReg _ rt2 _ (stepRel_writeReg _ rt1 _ hrefl))
  | some p =>
    rcases p with ⟨base, newBase⟩
    exact stepRel_advancePC (stepRel_writeReg _ rt2 _
      (stepRel_writeReg _ rt1 _ (stepRel_writeReg64 base newBase hrefl)))

private theorem execStp_masked_step (keepDom : BitVec 64 → Bool)
    (w : Width) (rt1 rt2 : Reg) (addr : AddrMode) (s : State)
    (hrun' : (execStp w rt1 rt2 addr { s with mem := maskMem s.mem keepDom }).status = .Running) :
    StepRel keepDom s (execStp w rt1 rt2 addr s)
      (execStp w rt1 rt2 addr { s with mem := maskMem s.mem keepDom }) := by
  have hrefl := stepRel_refl keepDom s
  cases w <;> {
    dsimp only [execStp] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite2 hrun' fun hcw1 hcw2 _ _ _ => ?_
    have hmw := memWriteRel_writeSized (s.readReg64 rt2)
      (memWriteRel_writeSized (s.readReg64 rt1) (memWriteRel_refl keepDom s.mem) hcw1) hcw2
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_setMem hrefl hmw)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeReg64 base newBase (stepRel_setMem hrefl hmw))
  }

private theorem execInstPure_masked_mem (keepDom : BitVec 64 → Bool)
    (inst : Instr) (s : State) (hmem : isMemInst inst = true)
    (hrun' : (execInstPure inst { s with mem := maskMem s.mem keepDom }).status = .Running) :
    StepRel keepDom s (execInstPure inst s) (execInstPure inst { s with mem := maskMem s.mem keepDom }) := by
  have hrefl := stepRel_refl keepDom s
  have hmrefl := memWriteRel_refl keepDom s.mem
  cases inst with
  | ldr w sz signed rt addr =>
    dsimp only [execInstPure, execLdr] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rt _ hrefl)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeReg w rt _ (stepRel_writeReg64 base newBase hrefl))
  | ldrLit w signed rt offset =>
    dsimp only [execInstPure, execLdrLit] at hrun' ⊢
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    exact stepRel_advancePC (stepRel_writeReg w rt _ hrefl)
  | str sz rt addr =>
    dsimp only [execInstPure, execStr] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    have hmw := memWriteRel_writeSized (s.readReg64 rt) hmrefl hcw
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_setMem hrefl hmw)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeReg64 base newBase (stepRel_setMem hrefl hmw))
  | ldp w signed rt1 rt2 addr => exact execLdp_masked_step keepDom w signed rt1 rt2 addr s hrun'
  | stp w rt1 rt2 addr => exact execStp_masked_step keepDom w rt1 rt2 addr s hrun'
  | ldnp sz rn rt rt2 offset =>
    exact execLdp_masked_step keepDom _ false rt rt2 (.Offset rn offset) s hrun'
  | stnp sz rn rt rt2 offset =>
    exact execStp_masked_step keepDom _ rt rt2 (.Offset rn offset) s hrun'
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead2 hrun' fun hcr1 hcr2 _ _ _ => ?_
    rw [readSimdSized_eq_of_maskMem_canRead hcr1, readSimdSized_eq_of_maskMem_canRead hcr2]
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_writeVReg128 vt2 _ (stepRel_writeVReg128 vt1 _ hrefl))
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeVReg128 vt2 _
        (stepRel_writeVReg128 vt1 _ (stepRel_writeReg64 base newBase hrefl)))
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode, withMem_readVReg128] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite2 hrun' fun hcw1 hcw2 _ _ _ => ?_
    have hmw := memWriteRel_writeSimdSized (s.readVReg128 vt2)
      (memWriteRel_writeSimdSized (s.readVReg128 vt1) hmrefl hcw1) hcw2
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_setMem hrefl hmw)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeReg64 base newBase (stepRel_setMem hrefl hmw))
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSimdSized_eq_of_maskMem_canRead hcr]
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_writeVReg128 vt _ hrefl)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeVReg128 vt _ (stepRel_writeReg64 base newBase hrefl))
  | strSimd sz vt addr =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode, withMem_readVReg128] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    have hmw := memWriteRel_writeSimdSized (s.readVReg128 vt) hmrefl hcw
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_setMem hrefl hmw)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeReg64 base newBase (stepRel_setMem hrefl hmw))
  | ldrSimdLit sz vt offset =>
    dsimp only [execInstPure] at hrun' ⊢
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSimdSized_eq_of_maskMem_canRead hcr]
    exact stepRel_advancePC (stepRel_writeVReg128 vt _ hrefl)
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead2 hrun' fun hcr1 hcr2 _ _ _ => ?_
    rw [readSimdSized_eq_of_maskMem_canRead hcr1, readSimdSized_eq_of_maskMem_canRead hcr2]
    exact stepRel_advancePC (stepRel_writeVReg128 vt2 _ (stepRel_writeVReg128 vt1 _ hrefl))
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64, withMem_readVReg128] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite2 hrun' fun hcw1 hcw2 _ _ _ => ?_
    have hmw := memWriteRel_writeSimdSized (s.readVReg128 vt2)
      (memWriteRel_writeSimdSized (s.readVReg128 vt1) hmrefl hcw1) hcw2
    exact stepRel_advancePC (stepRel_setMem hrefl hmw)
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (fun h => by cases h) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    by_cases h0 : opcode.extractLsb' 1 2 == 0#2
    · simp only [h0, ↓reduceIte] at hcw ⊢
      have hw0 : writableIn s.mem keepDom (s.readReg64 rn) = true := by
        simpa using (maskMem_canWrite_elim hcw).1 0 (by decide)
      exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl (memWriteRel_write8 _ hmrefl hw0)))
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hcw ⊢
      by_cases h1 : opcode.extractLsb' 1 2 == 1#2
      · simp only [h1, ↓reduceIte] at hcw ⊢
        exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl (memWriteRel_write16 _ hmrefl hcw)))
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcw ⊢
        by_cases h2 : size.extractLsb' 0 1 == 0#1
        · simp only [h2, ↓reduceIte] at hcw ⊢
          exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl (memWriteRel_write32 _ hmrefl hcw)))
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcw ⊢
          exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl (memWriteRel_write64 _ hmrefl hcw)))
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (fun h => by cases h) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      cases postIdx
      · exact stepRel_advancePC (stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw))
      · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw)))
    · simp only [↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      rw [readSized_eq_of_maskMem_canRead hcr]
      cases postIdx
      · exact stepRel_advancePC (stepRel_writeVReg128 vt _ hrefl)
      · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_writeVReg128 vt _ hrefl))
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (fun h => by cases h) hrun' fun hbad hrun' => ?_
    have hselem : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      cases h2 : (selem == 2)
      · cases h3 : (selem == 3)
        · cases h4 : (selem == 4)
          · exfalso; apply hbad; simp [h2, h3, h4]
          · exact Or.inr (Or.inr (beq_iff_eq.mp h4))
        · exact Or.inr (Or.inl (beq_iff_eq.mp h3))
      · exact Or.inl (beq_iff_eq.mp h2)
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      let msz := simdLdStSingleWidth scale size
      change StepRel keepDom s _ _
      rcases hselem with rfl | rfl | rfl
      · simp only [(by decide : ¬(2 ≥ 3)), (by decide : ¬(2 ≥ 4)), ↓reduceIte]
        have h2 : 2 * msz.bytes = msz.bytes + msz.bytes := by omega
        rw [h2] at hcw
        obtain ⟨hcw0, hcw1⟩ := canWrite_split hcw
        cases postIdx
        · exact stepRel_advancePC (stepRel_setMem hrefl
            (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl
            (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1)))
      · simp only [(by decide : 3 ≥ 3), (by decide : ¬(3 ≥ 4)), ↓reduceIte]
        have h3 : 3 * msz.bytes = msz.bytes + (msz.bytes + msz.bytes) := by omega
        rw [h3] at hcw
        obtain ⟨hcw0, hcw12⟩ := canWrite_split hcw
        obtain ⟨hcw1, hcw2⟩ := canWrite_split hcw12
        have hcw2' : (maskMem s.mem keepDom).canWrite
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcw2
        cases postIdx
        · exact stepRel_advancePC (stepRel_setMem hrefl
            (memWriteRel_writeSized _
              (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1) hcw2'))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl
            (memWriteRel_writeSized _
              (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1) hcw2')))
      · simp only [(by decide : 4 ≥ 3), (by decide : 4 ≥ 4), ↓reduceIte]
        have h4 : 4 * msz.bytes = msz.bytes + (msz.bytes + (msz.bytes + msz.bytes)) := by omega
        rw [h4] at hcw
        obtain ⟨hcw0, hcw123⟩ := canWrite_split hcw
        obtain ⟨hcw1, hcw23⟩ := canWrite_split hcw123
        obtain ⟨hcw2, hcw3⟩ := canWrite_split hcw23
        have hcw2' : (maskMem s.mem keepDom).canWrite
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcw2
        have hcw3' : (maskMem s.mem keepDom).canWrite
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)
            msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcw3
        cases postIdx
        · exact stepRel_advancePC (stepRel_setMem hrefl
            (memWriteRel_writeSized _
              (memWriteRel_writeSized _
                (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1) hcw2') hcw3'))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl
            (memWriteRel_writeSized _
              (memWriteRel_writeSized _
                (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1) hcw2') hcw3')))
    · simp only [↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      let msz := simdLdStSingleWidth scale size
      change StepRel keepDom s _ _
      rcases hselem with rfl | rfl | rfl
      · simp only [(by decide : ¬(2 ≥ 3)), (by decide : ¬(2 ≥ 4)), ↓reduceIte]
        have h2 : 2 * msz.bytes = msz.bytes + msz.bytes := by omega
        rw [h2] at hcr
        obtain ⟨hcr0, hcr1⟩ := canRead_split hcr
        rw [readSized_eq_of_maskMem_canRead hcr0, readSized_eq_of_maskMem_canRead hcr1]
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
      · simp only [(by decide : 3 ≥ 3), (by decide : ¬(3 ≥ 4)), ↓reduceIte]
        have h3 : 3 * msz.bytes = msz.bytes + (msz.bytes + msz.bytes) := by omega
        rw [h3] at hcr
        obtain ⟨hcr0, hcr12⟩ := canRead_split hcr
        obtain ⟨hcr1, hcr2⟩ := canRead_split hcr12
        have hcr2' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr2
        rw [readSized_eq_of_maskMem_canRead hcr0, readSized_eq_of_maskMem_canRead hcr1,
          readSized_eq_of_maskMem_canRead hcr2']
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
      · simp only [(by decide : 4 ≥ 3), (by decide : 4 ≥ 4), ↓reduceIte]
        have h4 : 4 * msz.bytes = msz.bytes + (msz.bytes + (msz.bytes + msz.bytes)) := by omega
        rw [h4] at hcr
        obtain ⟨hcr0, hcr123⟩ := canRead_split hcr
        obtain ⟨hcr1, hcr23⟩ := canRead_split hcr123
        obtain ⟨hcr2, hcr3⟩ := canRead_split hcr23
        have hcr2' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr2
        have hcr3' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)
            msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr3
        rw [readSized_eq_of_maskMem_canRead hcr0, readSized_eq_of_maskMem_canRead hcr1,
          readSized_eq_of_maskMem_canRead hcr2', readSized_eq_of_maskMem_canRead hcr3']
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_writeVReg128 _ _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))))
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      have hr_eq : ({ s with mem := maskMem s.mem keepDom } : State).readVReg128 = s.readVReg128 := rfl
      rw [hr_eq]
      have hmw := memWriteRel_simdStoreRegs (SimdMemSize.ofQ q) s.readVReg128 nregs vt (s.readReg64 rn) hmrefl hcw
      cases postIdx
      · exact stepRel_advancePC (stepRel_setMem hrefl hmw)
      · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl hmw))
    · simp only [↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      have hld := stepRel_simdLoadRegs (SimdMemSize.ofQ q) nregs vt (s.readReg64 rn) hrefl hcr
      cases postIdx
      · exact stepRel_advancePC hld
      · exact stepRel_advancePC (stepRel_writeReg64 rn _ hld)
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (fun h => by cases h) hrun' fun hbad hrun' => ?_
    have hselem : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      cases h2 : (selem == 2)
      · cases h3 : (selem == 3)
        · cases h4 : (selem == 4)
          · exfalso; apply hbad; simp [h2, h3, h4]
          · exact Or.inr (Or.inr (beq_iff_eq.mp h4))
        · exact Or.inr (Or.inl (beq_iff_eq.mp h3))
      · exact Or.inl (beq_iff_eq.mp h2)
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      have hr_eq : ({ s with mem := maskMem s.mem keepDom } : State).readVReg128 = s.readVReg128 := rfl
      rw [hr_eq]
      have hmw := memWriteRel_simdStoreRegs (SimdMemSize.ofQ q)
        (simdInterleaveChunk q size selem vt s.readVReg128) selem vt (s.readReg64 rn) hmrefl hcw
      cases postIdx
      · exact stepRel_advancePC (stepRel_setMem hrefl hmw)
      · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl hmw))
    · simp only [↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      let sz := SimdMemSize.ofQ q
      change StepRel keepDom s _ _
      rcases hselem with rfl | rfl | rfl
      · simp only [(by decide : ¬(2 ≥ 3)), (by decide : ¬(2 ≥ 4)), ↓reduceIte]
        have h2 : 2 * sz.bytes = sz.bytes + sz.bytes := by omega
        rw [h2] at hcr
        obtain ⟨hcr0, hcr1⟩ := canRead_split hcr
        rw [readSimdSized_eq_of_maskMem_canRead hcr0, readSimdSized_eq_of_maskMem_canRead hcr1]
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
      · simp only [(by decide : 3 ≥ 3), (by decide : ¬(3 ≥ 4)), ↓reduceIte]
        have h3 : 3 * sz.bytes = sz.bytes + (sz.bytes + sz.bytes) := by omega
        rw [h3] at hcr
        obtain ⟨hcr0, hcr12⟩ := canRead_split hcr
        obtain ⟨hcr1, hcr2⟩ := canRead_split hcr12
        have hcr2' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr2
        rw [readSimdSized_eq_of_maskMem_canRead hcr0, readSimdSized_eq_of_maskMem_canRead hcr1,
          readSimdSized_eq_of_maskMem_canRead hcr2']
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
      · simp only [(by decide : 4 ≥ 3), (by decide : 4 ≥ 4), ↓reduceIte]
        have h4 : 4 * sz.bytes = sz.bytes + (sz.bytes + (sz.bytes + sz.bytes)) := by omega
        rw [h4] at hcr
        obtain ⟨hcr0, hcr123⟩ := canRead_split hcr
        obtain ⟨hcr1, hcr23⟩ := canRead_split hcr123
        obtain ⟨hcr2, hcr3⟩ := canRead_split hcr23
        have hcr2' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr2
        have hcr3' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes)
            sz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr3
        rw [readSimdSized_eq_of_maskMem_canRead hcr0, readSimdSized_eq_of_maskMem_canRead hcr1,
          readSimdSized_eq_of_maskMem_canRead hcr2', readSimdSized_eq_of_maskMem_canRead hcr3']
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_writeVReg128 _ _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))))
  | simdLd1r q size rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    cases postIdx
    · exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
    · exact stepRel_advancePC (stepRel_writeReg64 _ _ (stepRel_writeVReg128 _ _ hrefl))
  | simdLd2r q size rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    obtain ⟨hcr0, hcr1⟩ := canRead_two_mul hcr
    have hcr0' : (maskMem s.mem keepDom).canRead (s.readReg64 rn + 0#64) (MemWidth.ofBits size).bytes = true := by
      simpa using hcr0
    rw [readSized_eq_of_maskMem_canRead hcr0', readSized_eq_of_maskMem_canRead hcr1]
    cases postIdx
    · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))
    · exact stepRel_advancePC (stepRel_writeReg64 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
  | simdLd3r q size rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    let msz := MemWidth.ofBits size
    have h3 : 3 * msz.bytes = msz.bytes + (msz.bytes + msz.bytes) := by omega
    rw [h3] at hcr
    obtain ⟨hcr0, hcr12⟩ := canRead_split hcr
    obtain ⟨hcr1, hcr2⟩ := canRead_split hcr12
    have hcr0' : (maskMem s.mem keepDom).canRead (s.readReg64 rn + 0#64) msz.bytes = true := by simpa using hcr0
    have hcr2' : (maskMem s.mem keepDom).canRead
        (s.readReg64 rn + (BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)) msz.bytes = true := by
      simpa [BitVec.add_assoc] using hcr2
    rw [readSized_eq_of_maskMem_canRead hcr0', readSized_eq_of_maskMem_canRead hcr1,
      readSized_eq_of_maskMem_canRead hcr2']
    cases postIdx
    · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
    · exact stepRel_advancePC (stepRel_writeReg64 _ _
        (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
  | simdLd4r q size rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    let msz := MemWidth.ofBits size
    have h4 : 4 * msz.bytes = msz.bytes + (msz.bytes + (msz.bytes + msz.bytes)) := by omega
    rw [h4] at hcr
    obtain ⟨hcr0, hcr123⟩ := canRead_split hcr
    obtain ⟨hcr1, hcr23⟩ := canRead_split hcr123
    obtain ⟨hcr2, hcr3⟩ := canRead_split hcr23
    have hcr0' : (maskMem s.mem keepDom).canRead (s.readReg64 rn + 0#64) msz.bytes = true := by simpa using hcr0
    have hcr2' : (maskMem s.mem keepDom).canRead
        (s.readReg64 rn + (BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)) msz.bytes = true := by
      simpa [BitVec.add_assoc] using hcr2
    have hcr3' : (maskMem s.mem keepDom).canRead
        (s.readReg64 rn + (BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes))
        msz.bytes = true := by
      simpa [BitVec.add_assoc] using hcr3
    rw [readSized_eq_of_maskMem_canRead hcr0', readSized_eq_of_maskMem_canRead hcr1,
      readSized_eq_of_maskMem_canRead hcr2', readSized_eq_of_maskMem_canRead hcr3']
    cases postIdx
    · exact stepRel_advancePC (stepRel_writeVReg128 _ _
        (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
    · exact stepRel_advancePC (stepRel_writeReg64 _ _ (stepRel_writeVReg128 _ _
        (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))))
  | dcZva rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    have hmw := memWriteRel_simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 _ hmrefl hcw
    exact stepRel_advancePC (stepRel_setMem hrefl hmw)
  | ldarStlr sz isLoad rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      exact stepRel_advancePC (stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw))
    · simp only [↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      rw [readSized_eq_of_maskMem_canRead hcr]
      exact stepRel_advancePC (stepRel_writeReg _ rt _ hrefl)
  | ldxr sz _ rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    exact stepRel_advancePC (stepRel_writeReg _ rt _ hrefl)
  | stxr sz _ rs rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_writeReg .W32 rs 1#64 (stepRel_stepExclOracle hrefl))
    · intro _
      exact stepRel_advancePC (stepRel_writeReg .W32 rs 0#64
        (stepRel_setMem (stepRel_stepExclOracle hrefl) (memWriteRel_writeSized _ hmrefl hcw)))
  | ldxp sz _ rn rt rt2 =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    obtain ⟨hcr1, hcr2⟩ := canRead_two_mul hcr
    rw [readSized_eq_of_maskMem_canRead hcr1, readSized_eq_of_maskMem_canRead hcr2]
    exact stepRel_advancePC (stepRel_writeReg _ rt2 _ (stepRel_writeReg _ rt _ hrefl))
  | stxp sz _ rs rn rt rt2 =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    obtain ⟨hcw1, hcw2⟩ := canWrite_two_mul hcw
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_writeReg .W32 rs 1#64 (stepRel_stepExclOracle hrefl))
    · intro _
      have hmw := memWriteRel_writeSized (s.readReg64 rt2)
        (memWriteRel_writeSized (s.readReg64 rt) hmrefl hcw1) hcw2
      exact stepRel_advancePC (stepRel_writeReg .W32 rs 0#64 (stepRel_setMem (stepRel_stepExclOracle hrefl) hmw))
  | cas sz _ _ rs rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canReadWrite hrun' fun hcr hcw _ _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    refine stepRel_advancePC (stepRel_writeReg _ rs _ ?_)
    apply stepRel_ite
    · intro _; exact stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw)
    · intro _; exact hrefl
  | casp sz _ _ rs rs2 rn rt rt2 =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64, withMem_readReg] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canReadWrite hrun' fun hcr hcw _ _ _ => ?_
    obtain ⟨hcr1, hcr2⟩ := canRead_two_mul hcr
    obtain ⟨hcw1, hcw2⟩ := canWrite_two_mul hcw
    rw [readSized_eq_of_maskMem_canRead hcr1, readSized_eq_of_maskMem_canRead hcr2]
    refine stepRel_advancePC (stepRel_writeReg _ rs2 _ (stepRel_writeReg _ rs _ ?_))
    apply stepRel_ite
    · intro _
      exact stepRel_setMem hrefl (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw1) hcw2)
    · intro _; exact hrefl
  | atomicRmw op sz _ _ rs rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canReadWrite hrun' fun hcr hcw _ _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    exact stepRel_advancePC (stepRel_writeReg _ rt _ (stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw)))
  | ldapr sz rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    exact stepRel_advancePC (stepRel_writeReg _ rt _ hrefl)
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    by_cases h0 : opc == 0#2
    · simp only [h0, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      exact stepRel_advancePC (stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw))
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      by_cases h1 : opc == 1#2
      · simp only [h1, ↓reduceIte]
        rw [readSized_eq_of_maskMem_canRead hcr]
        exact stepRel_advancePC (stepRel_writeReg _ rt _ hrefl)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : opc == 2#2
        · simp only [h2, ↓reduceIte]
          rw [readSized_eq_of_maskMem_canRead hcr]
          exact stepRel_advancePC (stepRel_writeReg .W64 rt _ hrefl)
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          rw [readSized_eq_of_maskMem_canRead hcr]
          exact stepRel_advancePC (stepRel_writeReg .W32 rt _ hrefl)
  | _ => cases hmem

private theorem execInstPure_masked_pure (keepDom : BitVec 64 → Bool)
    (inst : Instr) (s : State) (hpure : isMemInst inst = false)
    (hnot_sve : ∀ op, inst ≠ .sve op) :
    StepRel keepDom s (execInstPure inst s) (execInstPure inst { s with mem := maskMem s.mem keepDom }) := by
  have hrefl := stepRel_refl keepDom s
  cases inst with
  | addSubImm w op rd rn imm12 shift12 =>
    dsimp only [execInstPure, execAddSubImm]
    simp only [withMem_readReg]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | addSubExt w op rd rn rm ext amount =>
    dsimp only [execInstPure, execAddSubExt]
    simp only [withMem_readReg, withMem_readReg64]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | addSubShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execAddSubShift]
    simp only [withMem_readReg]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | addSubCarry w op rd rn rm =>
    dsimp only [execInstPure, execAddSubCarry]
    simp only [withMem_readReg]
    cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | logicalImm w op rd rn mask =>
    dsimp only [execInstPure, execLogicalImm]
    simp only [withMem_readReg]
    cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | logicalShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execLogicalShift]
    simp only [withMem_readReg]
    cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | condCompareReg w isSub rn rm nzcv cond =>
    dsimp only [execInstPure, execCondCompare]
    simp only [withMem_readReg]
    apply stepRel_ite
    · intro _
      cases (evalAddSub w _ (s.readReg w rn) _ none).2 with
      | none => exact stepRel_advancePC hrefl
      | some ps => exact stepRel_advancePC (stepRel_setPState ps hrefl)
    · intro _; exact stepRel_advancePC (stepRel_setPState _ hrefl)
  | condCompareImm w isSub rn imm5 nzcv cond =>
    dsimp only [execInstPure, execCondCompare]
    simp only [withMem_readReg]
    apply stepRel_ite
    · intro _
      cases (evalAddSub w _ (s.readReg w rn) _ none).2 with
      | none => exact stepRel_advancePC hrefl
      | some ps => exact stepRel_advancePC (stepRel_setPState ps hrefl)
    · intro _; exact stepRel_advancePC (stepRel_setPState _ hrefl)
  | sysReg isRead sysreg rt =>
    dsimp only [execInstPure]
    simp only [withMem_readReg64]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | exact stepRel_advancePC (stepRel_writeReg64 _ _ hrefl)
      | exact stepRel_advancePC (stepRel_setPState _ hrefl)
      | exact stepRel_advancePC (stepRel_setFpsr _ hrefl)
      | exact stepRel_advancePC (stepRel_setDit _ hrefl)
      | exact stepRel_advancePC (stepRel_withTpidrEl0 _ hrefl)
      | exact stepRel_advancePC hrefl
      | exact stepRel_withStatus _ hrefl)
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _
      rcases u with _ | _ <;> rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩ <;>
        first
        | omega
        | exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
        | exact stepRel_applySimdSatResult rd _ _ hrefl
    · intro _
      repeat (first
        | (apply stepRel_ite <;> intro _)
        | exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg128 _ _ hrefl))
        | exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
        | exact stepRel_applySimdSatResult rd _ _ hrefl)
  | dataProc3 w op rd rn rm ra =>
    dsimp only [execInstPure, execDataProc3]
    cases op <;> (try cases w) <;>
      (try rw [withMem_readReg32]; try rw [withMem_readReg32]; try rw [withMem_readReg32];
       try rw [withMem_readReg64]; try rw [withMem_readReg64]; try rw [withMem_readReg64];
       exact stepRel_advancePC (stepRel_writeReg _ rd _ hrefl))
  | fmovGprVec sf ftype rmode opcode rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    simp only [withMem_readReg32, withMem_readReg64, withMem_readVReg32, withMem_readVReg64, withMem_readVReg128]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | (apply stepRel_advancePC
         try apply stepRel_orFpsr
         first
         | (with_reducible apply stepRel_writeReg32; exact hrefl)
         | (with_reducible apply stepRel_writeReg64; exact hrefl)
         | (with_reducible apply stepRel_writeVReg32; exact hrefl)
         | (with_reducible apply stepRel_writeVReg64; exact hrefl)
         | (with_reducible apply stepRel_writeVReg128; exact hrefl))
      | exact stepRel_withStatus _ hrefl)
  | simdImmShift q op immh immb opc rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _
      dsimp only
      repeat (first
        | (apply stepRel_ite <;> intro _)
        | (with_reducible apply stepRel_advancePC; with_reducible apply stepRel_writeVReg128; exact hrefl)
        | exact stepRel_applySimdResult rd _ hrefl)
    · intro _
      apply stepRel_ite; · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      intro _; apply stepRel_ite; · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      intro _; apply stepRel_ite; · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      · intro _; exact stepRel_applySimdSatResult rd _ _ hrefl
  | simdInsDup q op imm5 imm4 rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    simp only [withMem_readReg64, withMem_readVReg128]
    apply stepRel_ite; · intro _; exact stepRel_withStatus _ hrefl
    intro _
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | (apply stepRel_advancePC
         first
         | (with_reducible apply stepRel_writeVReg128; exact hrefl)
         | (apply stepRel_writeReg; exact hrefl))
      | exact stepRel_withStatus _ hrefl)
  | simdTwoRegMisc q u size opcode rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      | exact stepRel_applySimdSatResult rd _ _ hrefl)
  | simdAcrossLanes q u size opcode rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      | exact stepRel_withStatus _ hrefl)
  | simdPermute q size rm opcode rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      · intro _; exact stepRel_withStatus _ hrefl
  | simdTbl q rm len isTbx rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | cryptoSha2Reg opcode rn rd =>
    dsimp only [execInstPure]; exact stepRel_applySimdResult rd _ hrefl
  | cryptoSha3Reg opcode rm rn rd =>
    dsimp only [execInstPure]; exact stepRel_applySimdResult rd _ hrefl
  | simdElem op =>
    dsimp only [execInstPure]; rcases op.regs with ⟨rm, rn, rd⟩
    exact stepRel_applySimdSatResult rd _ _ hrefl
  | simdScalar op =>
    dsimp only [execInstPure]; rcases op.regs with ⟨rm, rn, rd⟩
    exact stepRel_applySimdSatResult rd _ _ hrefl
  | nop => dsimp only [execInstPure]; exact stepRel_advancePC hrefl
  | hint _ => dsimp only [execInstPure]; exact stepRel_advancePC hrefl
  | barrier _ _ => dsimp only [execInstPure]; exact stepRel_advancePC hrefl
  | prfm _ _ => dsimp only [execInstPure]; exact stepRel_advancePC hrefl
  | prfmLit _ _ => dsimp only [execInstPure]; exact stepRel_advancePC hrefl
  | msrDitImm _ => dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_setDit _ hrefl)
  | udf _ => dsimp only [execInstPure]; exact stepRel_setStatus _ hrefl
  | system _ _ =>
    dsimp only [execInstPure]
    apply stepRel_ite
    · intro _; apply stepRel_ite <;> (intro _; exact stepRel_setStatus _ hrefl)
    · intro _; exact stepRel_setStatus _ hrefl
  | b _ => dsimp only [execInstPure]; exact stepRel_setPC _ hrefl
  | bl _ => dsimp only [execInstPure]; exact stepRel_setPC _ (stepRel_writeReg64 _ _ hrefl)
  | br _ => dsimp only [execInstPure]; rw [withMem_readReg64]; exact stepRel_setPC _ hrefl
  | ret _ => dsimp only [execInstPure]; rw [withMem_readReg64]; exact stepRel_setPC _ hrefl
  | blr _ =>
    dsimp only [execInstPure]; rw [withMem_readReg64]
    exact stepRel_setPC _ (stepRel_writeReg64 _ _ hrefl)
  | adr _ _ _ => dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeReg64 _ _ hrefl)
  | moveWide _ _ _ _ _ =>
    dsimp only [execInstPure, execMoveWide]; try rw [withMem_readReg]
    exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | bitfield _ _ _ _ _ _ =>
    dsimp only [execInstPure, execBitfield]; rw [withMem_readReg, withMem_readReg]
    exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | extr w _ _ _ _ =>
    dsimp only [execInstPure]
    cases w
    · dsimp only; rw [withMem_readReg32, withMem_readReg32]
      exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
    · dsimp only; rw [withMem_readReg64, withMem_readReg64]
      exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | condSelect _ _ _ _ _ _ =>
    dsimp only [execInstPure, execCondSelect]
    rw [withMem_readReg, withMem_readReg]
    exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | dataProc1 _ _ _ _ =>
    dsimp only [execInstPure, execDataProc1]; rw [withMem_readReg]
    exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | dataProc2 _ _ _ _ _ =>
    dsimp only [execInstPure, execDataProc2]; rw [withMem_readReg, withMem_readReg]
    exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | crc32 _ _ _ _ _ =>
    dsimp only [execInstPure]; rw [withMem_readReg32, withMem_readReg64]
    exact stepRel_advancePC (stepRel_writeReg32 _ _ hrefl)
  | aes _ _ _ => dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | simdPmull _ _ _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | cryptoSha512Reg2 _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | cryptoXar _ _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | cryptoSha512Reg3 _ _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | cryptoSha3FourReg _ _ _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | simdAddpScalar _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg64 _ _ hrefl)
  | simdShlScalar _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg64 _ _ hrefl)
  | simdFmulElem2s _ _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
  | bCond _ _ =>
    dsimp only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_setPC _ hrefl
    · intro _; exact stepRel_advancePC hrefl
  | cbz _ _ _ _ =>
    dsimp only [execInstPure]; rw [withMem_readReg]
    apply stepRel_ite
    · intro _; exact stepRel_setPC _ hrefl
    · intro _; exact stepRel_advancePC hrefl
  | tbz _ _ _ _ _ =>
    dsimp only [execInstPure]; rw [withMem_readReg64]
    apply stepRel_ite
    · intro _; exact stepRel_setPC _ hrefl
    · intro _; exact stepRel_advancePC hrefl
  | fpImm _ _ _ =>
    dsimp only [execInstPure]
    apply stepRel_ite; · intro _; exact stepRel_advancePC (stepRel_writeVReg32 _ _ hrefl)
    intro _; apply stepRel_ite; · intro _; exact stepRel_advancePC (stepRel_writeVReg64 _ _ hrefl)
    intro _; exact stepRel_withStatus _ hrefl
  | fpCondSelect _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_writeVReg32 _ _ hrefl)
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_writeVReg64 _ _ hrefl)
      · intro _; exact stepRel_withStatus _ hrefl
  | fpCondCompare _ _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_setPState _ hrefl))
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_setPState _ hrefl))
      · intro _; exact stepRel_withStatus _ hrefl
  | fpCompare _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_setPState _ hrefl))
      · intro _; apply stepRel_ite
        · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_setPState _ hrefl))
        · intro _; exact stepRel_withStatus _ hrefl
    · intro _; exact stepRel_withStatus _ hrefl
  | fpDataProc2 _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
      · intro _; apply stepRel_ite
        · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
        · intro _; exact stepRel_withStatus _ hrefl
    · intro _; exact stepRel_withStatus _ hrefl
  | fpDataProc3 _ _ _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
      · intro _; exact stepRel_withStatus _ hrefl
  | fpDataProc1 _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    simp only [withMem_readVReg16, withMem_readVReg32, withMem_readVReg64]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | (apply stepRel_advancePC
         try apply stepRel_orFpsr
         first
         | (with_reducible apply stepRel_writeVReg16; exact hrefl)
         | (with_reducible apply stepRel_writeVReg32; exact hrefl)
         | (with_reducible apply stepRel_writeVReg64; exact hrefl))
      | exact stepRel_withStatus _ hrefl)
  | fpFixedConv _ _ _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    simp only [withMem_readReg32, withMem_readReg64, withMem_readVReg32, withMem_readVReg64]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | (apply stepRel_advancePC
         try apply stepRel_orFpsr
         first
         | (with_reducible apply stepRel_writeReg32; exact hrefl)
         | (with_reducible apply stepRel_writeReg64; exact hrefl)
         | (with_reducible apply stepRel_writeVReg32; exact hrefl)
         | (with_reducible apply stepRel_writeVReg64; exact hrefl))
      | exact stepRel_withStatus _ hrefl)
  | simdExt _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite; · intro _; exact stepRel_withStatus _ hrefl
    intro _; apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
    · intro _; exact stepRel_advancePC (stepRel_writeVReg64 _ _ hrefl)
  | simdDupScalar _ _ _ =>
    dsimp only [execInstPure]
    apply stepRel_ite; · intro _; exact stepRel_withStatus _ hrefl
    intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | simdThreeDiff _ _ _ _ _ _ _ =>
    dsimp only [execInstPure]
    apply stepRel_ite; · intro _; exact stepRel_withStatus _ hrefl
    intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | simdFabdScalar _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
  | simdIntToFpScalar _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
  | simdFpToIntScalar _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
  | simdFaddpScalar _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
  | sve op => exact absurd rfl (hnot_sve op)
  | _ => exact Bool.noConfusion hpure

private theorem execInstPure_masked_step (keepDom : BitVec 64 → Bool)
    (inst : Instr) (s : State)
    (hnot_sve : ∀ op, inst ≠ .sve op)
    (hrun' : (execInstPure inst { s with mem := maskMem s.mem keepDom }).status = .Running) :
    StepRel keepDom s (execInstPure inst s) (execInstPure inst { s with mem := maskMem s.mem keepDom }) := by
  cases hm : isMemInst inst with
  | true => exact execInstPure_masked_mem keepDom inst s hm hrun'
  | false => exact execInstPure_masked_pure keepDom inst s hm hnot_sve

/-! ## 4. Masked-Substate Non-Syscall Frame Theorem & `StepReaches` Composition -/

private theorem stepReaches_running_of_post_running {prog : Program} {Q : State → Prop} {s : State}
    (hQ : ∀ sf, Q sf → sf.status = .Running)
    (hr : StepReaches prog Q s) : s.status = .Running := by
  cases hr with
  | here h => exact hQ _ h
  | step hrun _ _ => exact hrun

/-- Weaken the postcondition of `StepReaches`. -/
theorem stepReaches_mono {prog : Program} {Q₁ Q₂ : State → Prop} {s : State}
    (himp : ∀ sf, Q₁ sf → Q₂ sf)
    (hr : StepReaches prog Q₁ s) :
    StepReaches prog Q₂ s := by
  induction hr with
  | here h => exact .here (himp _ h)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Monadic bind / sequential composition for `StepReaches`. -/
theorem stepReaches_bind {prog : Program} {Q₁ Q₂ : State → Prop} {s : State}
    (h1 : StepReaches prog Q₁ s)
    (h2 : ∀ sf, Q₁ sf → StepReaches prog Q₂ sf) :
    StepReaches prog Q₂ s := by
  induction h1 with
  | here h => exact h2 _ h
  | step hrun hprog _ ih => exact .step hrun hprog ih

private theorem stepReaches_lift_masked_nosvc_aux {keepDom : BitVec 64 → Bool} {Q_sub : State → Prop}
    (hQ_run : ∀ sf_sub, Q_sub sf_sub → sf_sub.status = .Running)
    {s_sub : State}
    (hreach : StepReaches Program.pureMem Q_sub s_sub) :
    ∀ s : State,
      s_sub = { s with mem := maskMem s.mem keepDom } →
      NoSvcInMem (maskMem s.mem keepDom) →
      StepReaches Program.pureMem
        (fun sf => ∃ sf_sub, Q_sub sf_sub ∧
          sf.status = .Running ∧
          MaskedPostRel keepDom (writableIn s.mem keepDom) s sf sf_sub)
        s := by
  induction hreach with
  | @here s_sub hdone =>
    intro s heq _
    subst heq
    exact .here ⟨_, hdone, hQ_run { s with mem := maskMem s.mem keepDom } hdone,
      maskedPostRel_refl keepDom s⟩
  | @step s_sub hrun_sub _ hnext_sub ih =>
    intro s heq hns
    subst heq
    have hrun_real : s.status = .Running := hrun_sub
    cases hfetch_sub : Program.pureMem.fetchMem (maskMem s.mem keepDom) s.pc with
    | none =>
      have hhalt : Step Program.pureMem { s with mem := maskMem s.mem keepDom }
          { ({ s with mem := maskMem s.mem keepDom } : State) with status := .Halted } :=
        Step.halt_unmapped hrun_sub hfetch_sub
      have hbad := stepReaches_running_of_post_running hQ_run (hnext_sub _ hhalt)
      cases hbad
    | some inst =>
      obtain ⟨halign, hce, hdec⟩ := fetchMem_some_parts hfetch_sub
      have hne_svc : inst ≠ .system false 0#16 := fun hsvc =>
        noSvcInMem_decode_ne_svc0 hns halign hce (hsvc ▸ hdec)
      have hnot_sve : ∀ op, inst ≠ .sve op := fun op hsve =>
        noSvcInMem_decode_ne_sve hns halign hce op (hsve ▸ hdec)
      have hstep_sub : Step Program.pureMem { s with mem := maskMem s.mem keepDom }
          (execInstPure inst { s with mem := maskMem s.mem keepDom }) :=
        Step.exec hrun_sub hfetch_sub hne_svc
      have hreach_sub' := hnext_sub _ hstep_sub
      have hrun_sub' : (execInstPure inst { s with mem := maskMem s.mem keepDom }).status = .Running :=
        stepReaches_running_of_post_running hQ_run hreach_sub'
      have hstep_rel := execInstPure_masked_step keepDom inst s hnot_sve hrun_sub'
      have hns' : NoSvcInMem (maskMem (execInstPure inst s).mem keepDom) :=
        noSvcInMem_of_maskedPostRel hns hstep_rel
      have hfetch_real : Program.pureMem.fetchMem s.mem s.pc = some inst :=
        fetchMem_of_maskMem hfetch_sub
      have hstep_real : Step Program.pureMem s (execInstPure inst s) :=
        Step.exec hrun_real hfetch_real hne_svc
      refine StepReaches.step hrun_real ⟨_, hstep_real⟩ ?_
      intro s1 hs1
      cases hs1 with
      | halt_unmapped _ hf => rw [hfetch_real] at hf; cases hf
      | exec_svc _ hf _ =>
        rw [hfetch_real] at hf
        injection hf with hinst
        exact absurd hinst hne_svc
      | @exec inst' _ hf _ =>
        rw [hfetch_real] at hf
        injection hf with hinst
        subst hinst
        have hih := ih _ hstep_sub (execInstPure inst s) hstep_rel.sub_eq hns'
        refine stepReaches_mono (fun sf ⟨sf_sub, hq, hrun_sf, hrel_rest⟩ =>
          ⟨sf_sub, hq, hrun_sf, maskedPostRel_trans hstep_rel hrel_rest⟩) hih

/-- Core Masked-Substate Non-Syscall Frame Theorem over a single domain `keepDom`: lifts any
    non-faulting `StepReaches Program.pureMem` derivation on `{ s0 with mem := maskMem s0.mem keepDom }`
    back to the full state `s0`, preserving all Linux OS state, `KeepsFrozen`, `.Running` status,
    and every memory cell outside `writableIn s0.mem keepDom`. -/
theorem stepReaches_lift_masked_nosvc_core
    {s0 : State} {keepDom : BitVec 64 → Bool} {Q_sub : State → Prop}
    (hQ_run : ∀ sf_sub, Q_sub sf_sub → sf_sub.status = .Running)
    (hns : NoSvcInMem (maskMem s0.mem keepDom))
    (hreach : StepReaches Program.pureMem Q_sub { s0 with mem := maskMem s0.mem keepDom }) :
    StepReaches Program.pureMem
      (fun sf => ∃ sf_sub, Q_sub sf_sub ∧
        sf.status = .Running ∧
        MaskedPostRel keepDom (writableIn s0.mem keepDom) s0 sf sf_sub)
      s0 :=
  stepReaches_lift_masked_nosvc_aux hQ_run hreach s0 rfl hns

/-- Masked-Substate Non-Syscall Frame Theorem over `keepDom = frozenDom || writableDom`: lifts any
    non-faulting `StepReaches Program.pureMem Q_sub` on `{ s0 with mem := maskMem s0.mem keepDom }`
    (where `NoSvcInMem` holds on `keepDom` and `frozenDom` is non-writable) back to full `s0`,
    preserving `sf.os = s0.os`, every cell outside `writableDom`, `s0.mem.KeepsFrozen sf.mem`,
    and `sf.status = .Running`. -/
theorem stepReaches_lift_masked_nosvc
    {s0 : State} {frozenDom writableDom : BitVec 64 → Bool} {Q_sub : State → Prop}
    (hQ_run : ∀ sf_sub, Q_sub sf_sub → sf_sub.status = .Running)
    (hfrozen_nw : ∀ a, frozenDom a = true → (s0.mem.perm a).w = false)
    (hns : NoSvcInMem (maskMem s0.mem (fun a => frozenDom a || writableDom a)))
    (hreach : StepReaches Program.pureMem Q_sub
      { s0 with mem := maskMem s0.mem (fun a => frozenDom a || writableDom a) }) :
    StepReaches Program.pureMem
      (fun sf => ∃ sf_sub, Q_sub sf_sub ∧
        sf.status = .Running ∧
        MaskedPostRel (fun a => frozenDom a || writableDom a) writableDom s0 sf sf_sub)
      s0 := by
  have hcore := stepReaches_lift_masked_nosvc_core hQ_run hns hreach
  refine stepReaches_mono (fun sf ⟨sf_sub, hq, hrun_sf, hrel⟩ =>
    ⟨sf_sub, hq, hrun_sf, hrel.mono_writable ?_⟩) hcore
  intro a hw
  simp only [writableIn, Bool.and_eq_true, Bool.or_eq_true] at hw
  rcases hw.1.1 with hf | hwd
  · rw [hfrozen_nw a hf] at hw
    cases hw.1.2
  · exact hwd

/-- Three-domain Masked-Substate Non-Syscall Frame Theorem splitting `keepDom = frozenDom || preDom`
    into a non-writable `NoSvcInMem` frozen domain, a non-executable precondition domain `preDom`
    (which may include read-only input buffers), and a writable subset `writableDom`. -/
theorem stepReaches_lift_masked_nosvc_split
    {s0 : State} {frozenDom preDom writableDom : BitVec 64 → Bool} {Q_sub : State → Prop}
    (hQ_run : ∀ sf_sub, Q_sub sf_sub → sf_sub.status = .Running)
    (hfrozen_nw : ∀ a, frozenDom a = true → (s0.mem.perm a).w = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns : NoSvcInMem (maskMem s0.mem frozenDom))
    (hreach : StepReaches Program.pureMem Q_sub
      { s0 with mem := maskMem s0.mem (fun a => frozenDom a || preDom a) }) :
    StepReaches Program.pureMem
      (fun sf => ∃ sf_sub, Q_sub sf_sub ∧
        sf.status = .Running ∧
        MaskedPostRel (fun a => frozenDom a || preDom a) writableDom s0 sf sf_sub)
      s0 := by
  have hns_union : NoSvcInMem (maskMem s0.mem (fun a => frozenDom a || preDom a)) :=
    noSvcInMem_maskMem_union hns hpre_nx
  have hcore := stepReaches_lift_masked_nosvc_core hQ_run hns_union hreach
  refine stepReaches_mono (fun sf ⟨sf_sub, hq, hrun_sf, hrel⟩ =>
    ⟨sf_sub, hq, hrun_sf, hrel.mono_writable ?_⟩) hcore
  intro a hw
  simp only [writableIn, Bool.and_eq_true, Bool.or_eq_true] at hw
  rcases hw.1.1 with hf | hp
  · rw [hfrozen_nw a hf] at hw
    cases hw.1.2
  · exact hwritable a hp hw.1.2

/-! ## 5. `GroundHeap` Construction, `GroundHoldsExactBupd`, & Extraction Helpers -/

/-- `GroundHeap` with exclusively owned read-write byte slice `bs` at `addr`. -/
@[expose] def ghPtsToRw (addr : BitVec 64) (bs : List (BitVec 8)) : GroundHeap where
  phys a := if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none

/-- `GroundHeap` with shared read-only byte slice `bs` at `addr`. -/
@[expose] def ghPtsToRo (addr : BitVec 64) (bs : List (BitVec 8)) : GroundHeap where
  phys a := if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none

/-- `GroundHeap` with exclusively owned read-write byte slice `[addr, addr + len)` populated from
    the current bytes of `m`. Used to construct exact ground heaps for `ptsToUninit` and
    `StackBelow`. -/
@[expose] def ghPtsToRwFromMem (m : Memory) (addr : BitVec 64) (len : Nat) : GroundHeap where
  phys a := if (a - addr).toNat < len then some (.rw (m.read8 a)) else none

/-- `GroundHeap` for a downward-growing stack region `[sp - cap, sp)` populated from `m`. -/
@[expose] def ghStackBelow (m : Memory) (sp : BitVec 64) (cap : Nat) : GroundHeap :=
  ghPtsToRwFromMem m (sp - BitVec.ofNat 64 cap) cap

/-- Two non-wrapping 64-bit byte intervals `[b1, b1 + n1)` and `[b2, b2 + n2)` are disjoint. -/
@[expose] def rangesDisjointNoWrap (b1 : BitVec 64) (n1 : Nat) (b2 : BitVec 64) (n2 : Nat) : Prop :=
  b1.toNat + n1 ≤ 2 ^ 64 ∧ b2.toNat + n2 ≤ 2 ^ 64 ∧
  (b1.toNat + n1 ≤ b2.toNat ∨ b2.toNat + n2 ≤ b1.toNat)

private theorem bv64_add_sub_toNat (base a : BitVec 64) :
    base + BitVec.ofNat 64 (a - base).toNat = a := by
  have h1 : BitVec.ofNat 64 (a - base).toNat = a - base := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [h1, BitVec.add_comm]
  exact BitVec.sub_add_cancel a base

private theorem mem_range_bounds_of_sub_lt {base a : BitVec 64} {len : Nat}
    (hnoWrap : base.toNat + len ≤ 2 ^ 64) (hlt : (a - base).toNat < len) :
    base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  have ha := a.isLt
  have hb := base.isLt
  by_cases hle : base.toNat ≤ a.toNat
  · have hsub : (a - base).toNat = a.toNat - base.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)
    omega
  · have hsub : (a - base).toNat = 2 ^ 64 - base.toNat + a.toNat := by
      rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega

theorem not_mem_both_of_rangesDisjointNoWrap {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (h : rangesDisjointNoWrap b1 n1 b2 n2) (a : BitVec 64) :
    ¬ ((a - b1).toNat < n1 ∧ (a - b2).toNat < n2) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hlo1, hhi1⟩ := mem_range_bounds_of_sub_lt h.1 h1
  obtain ⟨hlo2, hhi2⟩ := mem_range_bounds_of_sub_lt h.2.1 h2
  rcases h.2.2 with hle | hle <;> omega

theorem gh_disjoint_empty_right (h : GroundHeap) : h.Disjoint GroundHeap.empty :=
  ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
   fun _ _ _ _ hv => by rcases hv with ⟨_, h⟩ | ⟨h, _⟩ <;> nomatch h⟩

theorem gh_disjoint_empty_left (h : GroundHeap) : GroundHeap.empty.Disjoint h :=
  GroundHeap.disjoint_symm (gh_disjoint_empty_right h)

theorem gh_union_empty_right (h : GroundHeap) : h.union GroundHeap.empty = h := by
  apply GroundHeap.ext
  · funext a; dsimp only [GroundHeap.union, GroundHeap.empty]; cases h.phys a <;> rfl
  · funext γ; dsimp only [GroundHeap.union, GroundHeap.empty]; cases h.auth γ <;> rfl
  · funext γ k; dsimp only [GroundHeap.union, GroundHeap.empty]; cases h.frag γ k <;> rfl

theorem gh_union_empty_left (h : GroundHeap) : GroundHeap.empty.union h = h := by
  apply GroundHeap.ext <;> rfl

theorem gh_disjoint_union_left {h1 h2 h3 : GroundHeap}
    (h13 : h1.Disjoint h3) (h23 : h2.Disjoint h3) :
    (h1.union h2).Disjoint h3 := by
  refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ m k v hv => ?_⟩
  · dsimp only [GroundHeap.union]
    cases h1a : h1.phys a with
    | none => exact h23.1 a
    | some c1 =>
      rcases h13.1 a with h1n | h3n | ⟨b, h1b, h3b⟩
      · rw [h1a] at h1n; nomatch h1n
      · exact Or.inr (Or.inl h3n)
      · rw [h1a] at h1b; injection h1b with heq; subst heq
        exact Or.inr (Or.inr ⟨b, rfl, h3b⟩)
  · dsimp only [GroundHeap.union]
    cases h1a : h1.auth γ with
    | none => exact h23.2.1 γ
    | some _ =>
      rcases h13.2.1 γ with h1n | h3n
      · rw [h1a] at h1n; nomatch h1n
      · exact Or.inr h3n
  · dsimp only [GroundHeap.union]
    cases h1f : h1.frag γ k with
    | none => exact h23.2.2.1 γ k
    | some _ =>
      rcases h13.2.2.1 γ k with h1n | h3n
      · rw [h1f] at h1n; nomatch h1n
      · exact Or.inr h3n
  · dsimp only [GroundHeap.union] at hv
    rcases hv with ⟨ha, hf3⟩ | ⟨ha3, hf⟩
    · cases h1a : h1.auth γ with
      | none => rw [h1a] at ha; exact h23.2.2.2 γ m k v (Or.inl ⟨ha, hf3⟩)
      | some m1 =>
        rw [h1a] at ha; injection ha with heq; subst heq
        exact h13.2.2.2 γ m1 k v (Or.inl ⟨h1a, hf3⟩)
    · cases h1f : h1.frag γ k with
      | none => rw [h1f] at hf; exact h23.2.2.2 γ m k v (Or.inr ⟨ha3, hf⟩)
      | some v1 =>
        rw [h1f] at hf; injection hf with heq; subst heq
        exact h13.2.2.2 γ m k v1 (Or.inr ⟨ha3, h1f⟩)

theorem gh_disjoint_union_right {h1 h2 h3 : GroundHeap}
    (h12 : h1.Disjoint h2) (h13 : h1.Disjoint h3) :
    h1.Disjoint (h2.union h3) :=
  GroundHeap.disjoint_symm
    (gh_disjoint_union_left (GroundHeap.disjoint_symm h12) (GroundHeap.disjoint_symm h13))

/-- Purely physical `GroundHeap`s with disjoint domains are `GroundHeap.Disjoint`. -/
theorem gh_disjoint_of_phys_none {h1 h2 : GroundHeap}
    (ha1 : h1.auth = fun _ => none) (hf1 : h1.frag = fun _ _ => none)
    (ha2 : h2.auth = fun _ => none)
    (hphys : ∀ a, h1.phys a = none ∨ h2.phys a = none) :
    h1.Disjoint h2 :=
  ⟨fun a => by rcases hphys a with h | h; exact Or.inl h; exact Or.inr (Or.inl h),
   fun _ => Or.inl (by simp [ha1]),
   fun _ _ => Or.inl (by simp [hf1]),
   fun _ _ _ _ hv => by
     rcases hv with ⟨h, _⟩ | ⟨h, _⟩
     · simp [ha1] at h
     · simp [ha2] at h⟩

theorem ghPtsToRw_phys_dom {addr a : BitVec 64} {bs : List (BitVec 8)} {c : GroundCell}
    (hc : (ghPtsToRw addr bs).phys a = some c) : (a - addr).toNat < bs.length := by
  dsimp only [ghPtsToRw] at hc
  split at hc
  · assumption
  · cases hc

theorem ghPtsToRo_phys_dom {addr a : BitVec 64} {bs : List (BitVec 8)} {c : GroundCell}
    (hc : (ghPtsToRo addr bs).phys a = some c) : (a - addr).toNat < bs.length := by
  dsimp only [ghPtsToRo] at hc
  split at hc
  · assumption
  · cases hc

theorem ghPtsToRwFromMem_phys_dom {m : Memory} {addr a : BitVec 64} {len : Nat} {c : GroundCell}
    (hc : (ghPtsToRwFromMem m addr len).phys a = some c) : (a - addr).toNat < len := by
  dsimp only [ghPtsToRwFromMem] at hc
  split at hc
  · assumption
  · cases hc

theorem ghStackBelow_phys_dom {m : Memory} {sp a : BitVec 64} {cap : Nat} {c : GroundCell}
    (hc : (ghStackBelow m sp cap).phys a = some c) :
    (a - (sp - BitVec.ofNat 64 cap)).toNat < cap :=
  ghPtsToRwFromMem_phys_dom hc

theorem gh_union_phys_dom {h1 h2 : GroundHeap} {a : BitVec 64} {c : GroundCell}
    (hc : (h1.union h2).phys a = some c) :
    (∃ c1, h1.phys a = some c1) ∨ (∃ c2, h2.phys a = some c2) := by
  dsimp only [GroundHeap.union] at hc
  cases h1a : h1.phys a with
  | some c1 => exact Or.inl ⟨c1, rfl⟩
  | none => rw [h1a] at hc; exact Or.inr ⟨c, hc⟩

/-- Generic disjointness lemma for any two purely physical `GroundHeap`s supported on disjoint
    non-wrapping ranges `[b1, b1 + n1)` and `[b2, b2 + n2)`. -/
theorem gh_disjoint_of_ranges {h1 h2 : GroundHeap} {b1 b2 : BitVec 64} {n1 n2 : Nat}
    (ha1 : h1.auth = fun _ => none) (hf1 : h1.frag = fun _ _ => none)
    (ha2 : h2.auth = fun _ => none)
    (hd1 : ∀ a c, h1.phys a = some c → (a - b1).toNat < n1)
    (hd2 : ∀ a c, h2.phys a = some c → (a - b2).toNat < n2)
    (hr : rangesDisjointNoWrap b1 n1 b2 n2) :
    h1.Disjoint h2 := by
  refine gh_disjoint_of_phys_none ha1 hf1 ha2 fun a => ?_
  cases h1a : h1.phys a with
  | none => exact Or.inl rfl
  | some c1 =>
    cases h2a : h2.phys a with
    | none => exact Or.inr rfl
    | some c2 =>
      exact False.elim (not_mem_both_of_rangesDisjointNoWrap hr a ⟨hd1 a c1 h1a, hd2 a c2 h2a⟩)

theorem ghPtsToRw_matches {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hpt : ∀ (i : Nat) (hi : i < bs.length),
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi ∧
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    (ghPtsToRw addr bs).Matches m := by
  refine ⟨fun a c hc => ?_, GroundHeap.empty_ghostValid⟩
  dsimp only [ghPtsToRw] at hc
  split at hc
  · rename_i hlt
    injection hc with heq; subst heq
    have h := hpt (a - addr).toNat hlt
    rwa [bv64_add_sub_toNat] at h
  · cases hc

theorem ghPtsToRo_matches {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hpt : ∀ (i : Nat) (hi : i < bs.length),
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi ∧
      (m.perm (addr + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    (ghPtsToRo addr bs).Matches m := by
  refine ⟨fun a c hc => ?_, GroundHeap.empty_ghostValid⟩
  dsimp only [ghPtsToRo] at hc
  split at hc
  · rename_i hlt
    injection hc with heq; subst heq
    have h := hpt (a - addr).toNat hlt
    rwa [bv64_add_sub_toNat] at h
  · cases hc

theorem ghPtsToRwFromMem_matches {m : Memory} {addr : BitVec 64} {len : Nat}
    (hpt : ∀ i : Nat, i < len →
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    (ghPtsToRwFromMem m addr len).Matches m := by
  refine ⟨fun a c hc => ?_, GroundHeap.empty_ghostValid⟩
  dsimp only [ghPtsToRwFromMem] at hc
  split at hc
  · rename_i hlt
    injection hc with heq; subst heq
    have h := hpt (a - addr).toNat hlt
    rw [bv64_add_sub_toNat] at h
    exact ⟨rfl, h.1, h.2⟩
  · cases hc

theorem ghStackBelow_matches {m : Memory} {sp : BitVec 64} {cap : Nat}
    (hpt : ∀ i : Nat, i < cap →
      m.perm ((sp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree ((sp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 i) = false) :
    (ghStackBelow m sp cap).Matches m :=
  ghPtsToRwFromMem_matches hpt

/-- State-independent ground-heap satisfaction modulo a frame-preserving basic update (`|==>`),
    supporting initialized slices (`ptsTo`), uninitialized writable slices (`ptsToUninit`), and
    downward-growing stacks (`StackBelow`) uniformly. -/
@[expose] def GroundHoldsExactBupd (h : GroundHeap) (P : SepProp) : Prop :=
  ∃ P_exact : SepProp, (P_exact ⊢ |==> P) ∧ GroundHoldsExact h P_exact

namespace GroundHoldsExactBupd

theorem of_exact {h : GroundHeap} {P : SepProp} (hp : GroundHoldsExact h P) :
    GroundHoldsExactBupd h P :=
  ⟨P, bupd_intro P, hp⟩

theorem bupd_mono {h : GroundHeap} {P Q : SepProp}
    (hent : P ⊢ |==> Q) (hp : GroundHoldsExactBupd h P) : GroundHoldsExactBupd h Q := by
  obtain ⟨P', hP', hh⟩ := hp
  exact ⟨P', Entails.trans hP' (Entails.trans (AtomSep.bupd_mono hent) (Entails.of_eq (bupd_trans Q))), hh⟩

theorem entails {h : GroundHeap} {P Q : SepProp}
    (hent : P ⊢ Q) (hp : GroundHoldsExactBupd h P) : GroundHoldsExactBupd h Q :=
  hp.bupd_mono (Entails.trans hent (bupd_intro Q))

theorem emp : GroundHoldsExactBupd GroundHeap.empty AtomSep.emp :=
  of_exact GroundHoldsExact.emp

theorem pure {φ : Prop} (hφ : φ) : GroundHoldsExactBupd GroundHeap.empty ⌜φ⌝ :=
  of_exact (GroundHoldsExact.pure hφ)

theorem sep {h1 h2 : GroundHeap} {P1 P2 : SepProp}
    (hd : h1.Disjoint h2)
    (hp1 : GroundHoldsExactBupd h1 P1) (hp2 : GroundHoldsExactBupd h2 P2) :
    GroundHoldsExactBupd (h1.union h2) (P1 ∗ P2) := by
  obtain ⟨P1', h1', hh1⟩ := hp1
  obtain ⟨P2', h2', hh2⟩ := hp2
  refine ⟨P1' ∗ P2', ?_, GroundHoldsExact.sep hd hh1 hh2⟩
  exact Entails.trans (sepConj_mono h1' h2') (bupd_sepConj _ _)

theorem exists_intro {α : Sort _} {h : GroundHeap} {Φ : α → SepProp}
    (x : α) (hp : GroundHoldsExactBupd h (Φ x)) :
    GroundHoldsExactBupd h (∃ₛ y, Φ y) :=
  hp.entails (sepExists_intro Φ x)

theorem or_intro_left {h : GroundHeap} {P Q : SepProp}
    (hp : GroundHoldsExactBupd h P) : GroundHoldsExactBupd h (P ∨ₛ Q) :=
  hp.entails (sepOr_intro_left P Q)

theorem or_intro_right {h : GroundHeap} {P Q : SepProp}
    (hq : GroundHoldsExactBupd h Q) : GroundHoldsExactBupd h (P ∨ₛ Q) :=
  hq.entails (sepOr_intro_right P Q)

theorem ptsTo_full (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExactBupd (ghPtsToRw addr bs) (ptsTo addr .full bs) :=
  of_exact (GroundHoldsExact.ptsTo_full addr bs hlen)

theorem ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExactBupd (ghPtsToRo addr bs) (ptsTo addr .discarded bs) :=
  of_exact (GroundHoldsExact.ptsTo_discarded addr bs hlen)

theorem ptsToUninit (m : Memory) (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    GroundHoldsExactBupd (ghPtsToRwFromMem m addr len) (AtomSep.ptsToUninit addr len) := by
  let bs : List (BitVec 8) := List.ofFn (fun i : Fin len => m.read8 (addr + BitVec.ofNat 64 i.val))
  have hbs_len : bs.length = len := List.length_ofFn
  have hh_eq : ghPtsToRwFromMem m addr len = ghPtsToRw addr bs := by
    refine GroundHeap.ext (funext fun a => ?_) rfl rfl
    dsimp only [ghPtsToRwFromMem, ghPtsToRw]
    by_cases ha : (a - addr).toNat < len
    · have ha' : (a - addr).toNat < bs.length := hbs_len.symm ▸ ha
      simp only [ha, ha', ↓reduceIte, ↓reduceDIte]
      have hidx : bs[(a - addr).toNat]'ha' = m.read8 (addr + BitVec.ofNat 64 (a - addr).toNat) := by
        simp [bs]
      rw [hidx, bv64_add_sub_toNat]
    · have ha' : ¬ (a - addr).toNat < bs.length := by omega
      simp only [ha, ha', ↓reduceIte, ↓reduceDIte]
  rw [hh_eq]
  refine ⟨ptsTo addr .full bs, ?_, GroundHoldsExact.ptsTo_full addr bs (by omega)⟩
  simpa [hbs_len] using ptsTo_uninit_of_full addr bs

theorem stackBelow (m : Memory) (sp : BitVec 64) (cap : Nat) (hcap : cap ≤ sp.toNat) :
    GroundHoldsExactBupd (ghStackBelow m sp cap) (StackBelow sp cap) := by
  have hle64 : cap ≤ 2 ^ 64 := Nat.le_trans hcap (Nat.le_of_lt sp.isLt)
  have h1 := ptsToUninit m (sp - BitVec.ofNat 64 cap) cap hle64
  refine h1.bupd_mono ?_
  unfold StackBelow
  exact Entails.trans (pure_sepConj_intro_left hcap Entails.rfl) (bupd_intro _)

end GroundHoldsExactBupd

/-! ### Postcondition Extraction Helpers (`GroundHoldsAt` → Concrete `sf.mem`) -/

private theorem readBytes_eq_of_read8 {m : Memory} :
    ∀ (bs : List (BitVec 8)) (addr : BitVec 64),
      (∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
      m.readBytes addr bs.length = bs
  | [], _, _ => rfl
  | b :: rest, addr, h => by
    simp only [List.length_cons, Mem.readBytes]
    have h0 : m.read8 addr = b := by
      simpa using h 0 (Nat.zero_lt_succ rest.length)
    rw [h0]
    congr 1
    refine readBytes_eq_of_read8 rest (addr + 1#64) fun i hi => ?_
    rw [bv64_add_one_add_ofNat]
    exact h (i + 1) (Nat.succ_lt_succ hi)

/-- Extract byte values, `Perm.rw` permissions, and `isLazyFree = false` on the full unmasked
    post-state `sf.mem` from `GroundHoldsAt sf_sub h (ptsTo addr .full bs)`. -/
theorem groundHoldsAt_ptsTo_full_read8
    {keepDom writableDom : BitVec 64 → Bool} {s0 sf sf_sub : State} {h : GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hrel : MaskedPostRel keepDom writableDom s0 sf sf_sub)
    (hp : GroundHoldsAt sf_sub h (ptsTo addr .full bs)) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ (i : Nat) (hi : i < bs.length),
      sf.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi ∧
      sf.mem.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      sf.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false := by
  have hp' : GroundHoldsAt sf_sub h (ptsTo addr .full bs ∗ emp) := by
    rwa [AtomSep.sepConj_emp]
  obtain ⟨hlen, h2, hd, hsub, _⟩ := GroundHoldsAt.peel_ptsTo_full hp'
  have hm_sub : h.Matches (maskMem sf.mem keepDom) := by
    have hm := hp.matches_mem
    rwa [hrel.sub_eq] at hm
  have hm_full : h.Matches sf.mem := groundHeap_matches_of_maskMem hm_sub
  have hm_u : ((ghPtsToRw addr bs).union h2).Matches sf.mem := GroundHeap.sub_matches hsub hm_full
  have hm_1 : (ghPtsToRw addr bs).Matches sf.mem := GroundHeap.matches_union_left hd hm_u
  refine ⟨hlen, fun i hi => ?_⟩
  have hsub_i : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hphys : (ghPtsToRw addr bs).phys (addr + BitVec.ofNat 64 i) = some (.rw (bs[i]'hi)) := by
    dsimp only [ghPtsToRw]
    simp only [hsub_i, hi, ↓reduceDIte]
  exact hm_1.1 (addr + BitVec.ofNat 64 i) (.rw (bs[i]'hi)) hphys

/-- Extract `sf.mem.readBytes addr bs.length = bs` on the full unmasked post-state `sf.mem`
    from `GroundHoldsAt sf_sub h (ptsTo addr .full bs)`. -/
theorem groundHoldsAt_ptsTo_full_readBytes
    {keepDom writableDom : BitVec 64 → Bool} {s0 sf sf_sub : State} {h : GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hrel : MaskedPostRel keepDom writableDom s0 sf sf_sub)
    (hp : GroundHoldsAt sf_sub h (ptsTo addr .full bs)) :
    sf.mem.readBytes addr bs.length = bs :=
  readBytes_eq_of_read8 bs addr fun i hi => (groundHoldsAt_ptsTo_full_read8 hrel hp).2 i hi |>.1

/-- Extract byte values, readable permissions, and `isLazyFree = false` on the full unmasked
    post-state `sf.mem` from `GroundHoldsAt sf_sub h (ptsTo addr .discarded bs)`. -/
theorem groundHoldsAt_ptsTo_discarded_read8
    {keepDom writableDom : BitVec 64 → Bool} {s0 sf sf_sub : State} {h : GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hrel : MaskedPostRel keepDom writableDom s0 sf sf_sub)
    (hp : GroundHoldsAt sf_sub h (ptsTo addr .discarded bs)) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ (i : Nat) (hi : i < bs.length),
      sf.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi ∧
      (sf.mem.perm (addr + BitVec.ofNat 64 i)).r = true ∧
      sf.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false := by
  have hp' : GroundHoldsAt sf_sub h (ptsTo addr .discarded bs ∗ emp) := by
    rwa [AtomSep.sepConj_emp]
  obtain ⟨hlen, h2, hd, hsub, _⟩ := GroundHoldsAt.peel_ptsTo_discarded hp'
  have hm_sub : h.Matches (maskMem sf.mem keepDom) := by
    have hm := hp.matches_mem
    rwa [hrel.sub_eq] at hm
  have hm_full : h.Matches sf.mem := groundHeap_matches_of_maskMem hm_sub
  have hm_u : ((ghPtsToRo addr bs).union h2).Matches sf.mem := GroundHeap.sub_matches hsub hm_full
  have hm_1 : (ghPtsToRo addr bs).Matches sf.mem := GroundHeap.matches_union_left hd hm_u
  refine ⟨hlen, fun i hi => ?_⟩
  have hsub_i : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hphys : (ghPtsToRo addr bs).phys (addr + BitVec.ofNat 64 i) = some (.ro (bs[i]'hi)) := by
    dsimp only [ghPtsToRo]
    simp only [hsub_i, hi, ↓reduceDIte]
  exact hm_1.1 (addr + BitVec.ofNat 64 i) (.ro (bs[i]'hi)) hphys

/-- Extract `Perm.rw` permissions and `isLazyFree = false` on the full unmasked post-state
    `sf.mem` from `GroundHoldsAt sf_sub h (ptsToUninit addr len)`. -/
theorem groundHoldsAt_ptsToUninit_rw
    {keepDom writableDom : BitVec 64 → Bool} {s0 sf sf_sub : State} {h : GroundHeap}
    {addr : BitVec 64} {len : Nat}
    (hrel : MaskedPostRel keepDom writableDom s0 sf sf_sub)
    (hp : GroundHoldsAt sf_sub h (ptsToUninit addr len)) :
    len ≤ 2 ^ 64 ∧
    ∀ i : Nat, i < len →
      sf.mem.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      sf.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false := by
  have hp' : GroundHoldsAt sf_sub h (ptsToUninit addr len ∗ emp) := by
    rwa [AtomSep.sepConj_emp]
  obtain ⟨hlen, h2, hd, hsub, _⟩ := GroundHoldsAt.peel_ptsToUninit hp'
  have hm_sub : h.Matches (maskMem sf.mem keepDom) := by
    have hm := hp.matches_mem
    rwa [hrel.sub_eq] at hm
  have hm_full : h.Matches sf.mem := groundHeap_matches_of_maskMem hm_sub
  let h1 : GroundHeap :=
    { phys := fun a => if (a - addr).toNat < len then some (.rw (sf_sub.mem.read8 a)) else none }
  have hm_u : (h1.union h2).Matches sf.mem := GroundHeap.sub_matches hsub hm_full
  have hm_1 : h1.Matches sf.mem := GroundHeap.matches_union_left hd hm_u
  refine ⟨hlen, fun i hi => ?_⟩
  have hsub_i : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hphys : h1.phys (addr + BitVec.ofNat 64 i) = some (.rw (sf_sub.mem.read8 (addr + BitVec.ofNat 64 i))) := by
    dsimp only [h1]
    simp only [hsub_i, hi, ↓reduceIte]
  have hcell := hm_1.1 (addr + BitVec.ofNat 64 i) _ hphys
  exact ⟨hcell.2.1, hcell.2.2⟩

/-! ## 6. General `Reaches` Masked-Substate Hoare Hook Bridges -/

/-- General `Reaches` masked-substate bridge with an initial basic update `P_pre_in ⊢ |==> P_pre`,
    arbitrary continuation address `nextPc : BitVec 64`, and arbitrary register postcondition
    `P_reg : MachineRegs → Prop`. -/
theorem reaches_stepReaches_nosvc_bupd
    {s0 : State} {entryPc nextPc : BitVec 64}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_pre_in P_pre : SepProp}
    {P_reg : MachineRegs → Prop} {R_post : MachineRegs → SepProp}
    {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (R_post rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre : GroundHoldsAt
      { s0 with mem := maskMem s0.mem (fun a => frozenDom a || preDom a) }
      h_pre P_pre_in)
    (hbupd : P_pre_in ⊢ |==> P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre)
        (fun pc' => ∃ₛ rb',
          ⌜pc' = nextPc ∧ P_reg rb'⌝ ∗
          regsOwn rb' ∗ R_post rb')) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = nextPc ∧
        P_reg (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post (R_post (MachineRegs.ofState sf)))
      s0 := by
  let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
  let s0_sub : State := { s0 with mem := maskMem s0.mem keepDom }
  have hrb_eq : MachineRegs.ofState s0_sub = MachineRegs.ofState s0 := rfl
  have hva_sub : UserVaMappedMem s0_sub.mem := userVaMappedMem_maskMem hva
  have hsig_sub : SigStateInvState s0_sub := hsig
  have hfrozen_sub : ∀ a, frozenDom a = true →
      (s0_sub.mem.perm a = some Perm.rx ∨ s0_sub.mem.perm a = some Perm.ro) ∧
      s0_sub.mem.isLazyFree a = false := by
    intro a ha
    have hkd : keepDom a = true := by simp only [keepDom, ha, Bool.true_or]
    rw [maskMem_perm_of_mem hkd, maskMem_isLazyFree_of_mem hkd]
    exact hfrozen a ha
  have hfrozen_nw : ∀ a, frozenDom a = true → (s0.mem.perm a).w = false := by
    intro a ha
    rcases (hfrozen a ha).1 with h | h <;> rw [h] <;> rfl
  have hd_empty : h_pre.Disjoint GroundHeap.empty := gh_disjoint_empty_right h_pre
  have hm_union : (h_pre.union GroundHeap.empty).Matches s0_sub.mem := by
    rwa [gh_union_empty_right]
  have hpre_bupd :
      (ctx ∗ regsOwn (MachineRegs.ofState s0_sub) ∗ P_pre_in) ⊢
        |==> (ctx ∗ regsOwn (MachineRegs.ofState s0_sub) ∗ P_pre) := by
    refine Entails.trans
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hbupd)) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_l _ _)) ?_
    exact bupd_frame_l _ _
  haveI : ∀ (_pc' : BitVec 64) (rb' : MachineRegs), SepNoStop (R_post rb') :=
    fun _ rb' => hns_post rb'
  have hreaches' :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0_sub) ∗ P_pre_in)
        (fun pc' => ∃ₛ rb',
          ⌜pc' = nextPc ∧ P_reg rb'⌝ ∗
          regsOwn rb' ∗ R_post rb') :=
    Reaches.bupd_left hpre_bupd (hrb_eq ▸ hreaches)
  have hreach_sub :=
    Reaches.ground_adequacy_stepReaches
      (s0 := s0_sub) (h_pre := h_pre) (h_frame := GroundHeap.empty)
      (hrun := hrun) (hpc := hpc) (hva := hva_sub) (hsig := hsig_sub)
      (hd := hd_empty) (hm := hm_union)
      (hfrozen := hfrozen_sub) (hctx := hctx) (hpre := hpre)
      hreaches'
  have hlifted :=
    stepReaches_lift_masked_nosvc_split
      (s0 := s0) (frozenDom := frozenDom) (preDom := preDom) (writableDom := writableDom)
      (hQ_run := fun _ ⟨_, hst, _⟩ => hst)
      hfrozen_nw hpre_nx hwritable hns_svc hreach_sub
  refine stepReaches_mono ?_ hlifted
  intro sf ⟨sf_sub, ⟨h_post, _, ⟨hsf_sub_pc, hpreg_sub⟩, _, hm_post_u, hpost_at⟩, hsf_run, hrel⟩
  have hsf_sub_eq : sf_sub = { sf with mem := maskMem sf.mem keepDom } := hrel.sub_eq
  have hm_post : h_post.Matches sf_sub.mem := by rwa [gh_union_empty_right] at hm_post_u
  have hsf_pc : sf.pc = nextPc := hrel.pc_eq.trans hsf_sub_pc
  have hpreg : P_reg (MachineRegs.ofState sf) := by
    rwa [hrel.machineRegs_eq]
  have hpost_sf : GroundHoldsAt { sf with mem := maskMem sf.mem keepDom } h_post
      (R_post (MachineRegs.ofState sf)) := by
    rw [hrel.machineRegs_eq, ← hsf_sub_eq]
    exact hpost_at
  refine ⟨h_post, hsf_sub_eq ▸ hrel, hsf_run, hsf_pc, hpreg,
    hrel.userVaMapped hva, hrel.sigStateInv hsig, hsf_sub_eq ▸ hm_post, hpost_sf⟩

/-- Direct `Reaches` masked-substate bridge without an initial `|==>` update. -/
theorem reaches_stepReaches_nosvc
    {s0 : State} {entryPc nextPc : BitVec 64}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp}
    {P_reg : MachineRegs → Prop} {R_post : MachineRegs → SepProp}
    {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (R_post rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre : GroundHoldsAt
      { s0 with mem := maskMem s0.mem (fun a => frozenDom a || preDom a) }
      h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre)
        (fun pc' => ∃ₛ rb',
          ⌜pc' = nextPc ∧ P_reg rb'⌝ ∗
          regsOwn rb' ∗ R_post rb')) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = nextPc ∧
        P_reg (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post (R_post (MachineRegs.ofState sf)))
      s0 :=
  reaches_stepReaches_nosvc_bupd hrun hpc hva hsig hfrozen hpre_nx hwritable hns_svc hctx hm_pre
    hpre (bupd_intro _) hreaches

/-- Turnkey `GroundHoldsExact` + persistent `tpidrOwn .discarded` bridge for arbitrary `Reaches`
    transitions ending at `nextPc : BitVec 64`: automatically frames `tpidrOwn .discarded s0.tpidrEl0`
    around `hreaches` and unconditionally establishes `sf.tpidrEl0 = s0.tpidrEl0`. -/
theorem reaches_stepReaches_nosvc_exact
    {s0 : State} {entryPc nextPc : BitVec 64}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_exact P_pre : SepProp}
    {P_reg : MachineRegs → Prop} {R_post : MachineRegs → SepProp}
    {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (R_post rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre_exact : GroundHoldsExact h_pre P_exact)
    (hbupd : (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢ |==> P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre)
        (fun pc' => ∃ₛ rb',
          ⌜pc' = nextPc ∧ P_reg rb'⌝ ∗
          regsOwn rb' ∗ R_post rb')) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = nextPc ∧
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        P_reg (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post (R_post (MachineRegs.ofState sf)))
      s0 := by
  let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
  let s0_sub : State := { s0 with mem := maskMem s0.mem keepDom }
  have hva_sub : UserVaMappedMem s0_sub.mem := userVaMappedMem_maskMem hva
  have htpidr0 : GroundHoldsAt s0_sub GroundHeap.empty (tpidrOwn .full s0.tpidrEl0) :=
    GroundHoldsAt.tpidrOwn_full_holdsAt hva_sub hsig
  have hpre_at : GroundHoldsAt s0_sub h_pre (P_exact ∗ tpidrOwn .full s0.tpidrEl0) := by
    have hsep := GroundHoldsExact.sep_holdsAt (gh_disjoint_empty_right h_pre) hm_pre hpre_exact htpidr0
    rwa [gh_union_empty_right] at hsep
  let tpDisc : SepProp := tpidrOwn .discarded s0.tpidrEl0
  haveI : ∀ rb', SepNoStop (R_post rb' ∗ tpDisc) :=
    fun rb' => @sepNoStop_sepConj _ _ (hns_post rb') (sepNoStop_tpidrOwn _ _)
  have hbupd_framed :
      (P_exact ∗ tpidrOwn .full s0.tpidrEl0) ⊢ |==> (P_pre ∗ tpDisc) := by
    have hstep1 : (P_exact ∗ tpidrOwn .full s0.tpidrEl0) ⊢ |==> (P_exact ∗ tpDisc) :=
      Entails.trans (sepConj_mono (Entails.refl _) (tpidrOwn_persist .full s0.tpidrEl0))
        (bupd_frame_l _ _)
    have hdup : (P_exact ∗ tpDisc) ⊢ ((P_exact ∗ tpDisc) ∗ tpDisc) := by
      have hp := pers_dup tpDisc
      rw [sepConj_assoc]
      exact Entails.of_eq (congrArg (P_exact ∗ ·) hp)
    have hstep2 : ((P_exact ∗ tpDisc) ∗ tpDisc) ⊢ |==> (P_pre ∗ tpDisc) :=
      Entails.trans (sepConj_mono hbupd (Entails.refl _)) (bupd_frame_r _ _)
    exact Entails.trans hstep1
      (Entails.trans (bupd_mono (Entails.trans hdup hstep2)) (Entails.of_eq (bupd_trans _)))
  have hreaches_framed :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ (P_pre ∗ tpDisc))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = nextPc ∧ P_reg rb'⌝ ∗
          regsOwn rb' ∗ (R_post rb' ∗ tpDisc)) := by
    have hpre_eq :
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ (P_pre ∗ tpDisc)) =
          ((ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre) ∗ tpDisc) := by
      ac_rfl
    rw [hpre_eq]
    refine Reaches.mono_post (fun pc' => ?_) (Reaches.frame tpDisc hreaches)
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    have hpost_eq :
        ((⌜pc' = nextPc ∧ P_reg rb'⌝ ∗ regsOwn rb' ∗ R_post rb') ∗ tpDisc) =
        (⌜pc' = nextPc ∧ P_reg rb'⌝ ∗ regsOwn rb' ∗ (R_post rb' ∗ tpDisc)) := by
      ac_rfl
    exact Entails.of_eq hpost_eq
  have hreach :=
    reaches_stepReaches_nosvc_bupd
      (R_post := fun rb' => R_post rb' ∗ tpDisc)
      hrun hpc hva hsig hfrozen hpre_nx hwritable
      hns_svc hctx hm_pre hpre_at hbupd_framed hreaches_framed
  refine stepReaches_mono ?_ hreach
  intro sf ⟨h_post, hrel, hsf_run, hsf_pc, hpreg, hva_sf, hsig_sf, hm_post, hpost_at⟩
  have htpidr_at : GroundHoldsAt { sf with mem := maskMem sf.mem keepDom } h_post tpDisc :=
    hpost_at.entails (sepConj_elim_right _ _)
  have htpidr_eq : sf.tpidrEl0 = s0.tpidrEl0 :=
    show ({ sf with mem := maskMem sf.mem keepDom } : State).tpidrEl0 = s0.tpidrEl0 from
      GroundHoldsAt.tpidrOwn_sound htpidr_at
  have hpost_clean : GroundHoldsAt { sf with mem := maskMem sf.mem keepDom } h_post
      (R_post (MachineRegs.ofState sf)) :=
    hpost_at.entails (sepConj_elim_left _ _)
  exact ⟨h_post, hrel, hsf_run, hsf_pc, htpidr_eq, hpreg, hva_sf, hsig_sf, hm_post, hpost_clean⟩

/-- Convenience `GroundHoldsExactBupd` wrapper over `reaches_stepReaches_nosvc_exact` when the
    precondition `P_pre` is assembled directly via `GroundHoldsExactBupd` combinators. -/
theorem reaches_stepReaches_nosvc_ground
    {s0 : State} {entryPc nextPc : BitVec 64}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp}
    {P_reg : MachineRegs → Prop} {R_post : MachineRegs → SepProp}
    {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (R_post rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre_ground : GroundHoldsExactBupd h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre)
        (fun pc' => ∃ₛ rb',
          ⌜pc' = nextPc ∧ P_reg rb'⌝ ∗
          regsOwn rb' ∗ R_post rb')) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = nextPc ∧
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        P_reg (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post (R_post (MachineRegs.ofState sf)))
      s0 := by
  obtain ⟨P_exact, hbupd, hexact⟩ := hpre_ground
  exact reaches_stepReaches_nosvc_exact hrun hpc hva hsig hfrozen hpre_nx hwritable hns_svc hctx
    hm_pre hexact (Entails.trans (sepConj_elim_left _ _) hbupd) hreaches

/-! ## 7. `AbiCallOk` & `ProofLib.V4` Masked-Substate Hoare Hook Bridges -/

/-- General `AbiCallOk .sysv` masked-substate bridge with an initial basic update
    `P_pre ⊢ |==> StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)`. -/
theorem abiCallOk_stepReaches_nosvc_bupd
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {spec : AbiSpec} {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre : GroundHoldsAt
      { s0 with mem := maskMem s0.mem (fun a => frozenDom a || preDom a) }
      h_pre P_pre)
    (hbupd : P_pre ⊢ |==> (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hcall : AbiCallOk (fun _ => False) entryPc ctx spec .sysv) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      s0 := by
  haveI : ∀ rb', SepNoStop (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) rb') :=
    fun rb' => @sepNoStop_sepConj _ _ (sepNoStop_stackBelow _ _) (hns_post rb')
  have hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
          (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = s0.readReg64 Reg.x30 ∧
            CalleeSavedPreserved (MachineRegs.ofState s0) rb'⌝ ∗
          regsOwn rb' ∗
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) rb')) := by
    have hraw := hcall (MachineRegs.ofState s0) cap hsp16 hcap
    have hpre_eq :
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
          (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0))) =
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
          StackBelow (MachineRegs.ofState s0).sp cap ∗ spec.pre (MachineRegs.ofState s0)) := by
      rfl
    rw [hpre_eq]
    refine Reaches.mono_post (fun pc' => ?_) hraw
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    have hx30 : (MachineRegs.ofState s0).x30 = s0.readReg64 Reg.x30 := rfl
    rw [hx30, ← sepConj_assoc ⌜pc' = s0.readReg64 Reg.x30⌝, pure_sepConj_pure]
    exact sepConj_mono (pure_elim fun ⟨hpc', hcs⟩ => pure_intro ⟨hpc', hcs⟩) (Entails.refl _)
  exact reaches_stepReaches_nosvc_bupd hrun hpc hva hsig hfrozen hpre_nx hwritable hns_svc hctx
    hm_pre hpre hbupd hreaches

/-- Direct `AbiCallOk .sysv` masked-substate bridge without an initial `|==>` update. -/
theorem abiCallOk_stepReaches_nosvc
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx : SepProp} {spec : AbiSpec} {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre : GroundHoldsAt
      { s0 with mem := maskMem s0.mem (fun a => frozenDom a || preDom a) }
      h_pre (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hcall : AbiCallOk (fun _ => False) entryPc ctx spec .sysv) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      s0 :=
  abiCallOk_stepReaches_nosvc_bupd hrun hpc hsp16 hcap hva hsig hfrozen hpre_nx hwritable
    hns_svc hctx hm_pre hpre (bupd_intro _) hcall

/-- Turnkey `GroundHoldsExact` + persistent `tpidrOwn .discarded` bridge for `AbiCallOk .sysv`:
    automatically injects `tpidrOwn .discarded s0.tpidrEl0` into both the caller's precondition
    update (supporting TLS / errno consumers) and a persistent frame around `hcall`,
    unconditionally establishing `sf.tpidrEl0 = s0.tpidrEl0`, `sf.pc = s0.readReg64 .x30`,
    callee-saved register preservation, and frame-memory preservation. -/
theorem abiCallOk_stepReaches_nosvc_exact
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_exact : SepProp} {spec : AbiSpec} {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre_exact : GroundHoldsExact h_pre P_exact)
    (hbupd : (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
      |==> (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hcall : AbiCallOk (fun _ => False) entryPc ctx spec .sysv) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      s0 := by
  haveI : ∀ rb', SepNoStop (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) rb') :=
    fun rb' => @sepNoStop_sepConj _ _ (sepNoStop_stackBelow _ _) (hns_post rb')
  have hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
          (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = s0.readReg64 Reg.x30 ∧
            CalleeSavedPreserved (MachineRegs.ofState s0) rb'⌝ ∗
          regsOwn rb' ∗
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) rb')) := by
    have hraw := hcall (MachineRegs.ofState s0) cap hsp16 hcap
    have hpre_eq :
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
          (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0))) =
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
          StackBelow (MachineRegs.ofState s0).sp cap ∗ spec.pre (MachineRegs.ofState s0)) := by
      rfl
    rw [hpre_eq]
    refine Reaches.mono_post (fun pc' => ?_) hraw
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    have hx30 : (MachineRegs.ofState s0).x30 = s0.readReg64 Reg.x30 := rfl
    rw [hx30, ← sepConj_assoc ⌜pc' = s0.readReg64 Reg.x30⌝, pure_sepConj_pure]
    exact sepConj_mono (pure_elim fun ⟨hpc', hcs⟩ => pure_intro ⟨hpc', hcs⟩) (Entails.refl _)
  exact reaches_stepReaches_nosvc_exact hrun hpc hva hsig hfrozen hpre_nx hwritable hns_svc hctx
    hm_pre hpre_exact hbupd hreaches

/-- Ergonomic `GroundHoldsExactBupd` bridge for `AbiCallOk .sysv`: accepts a single
    `GroundHoldsExactBupd h_pre (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0))`
    assembled directly from `GroundHoldsExactBupd.stackBelow`, `.ptsTo_full`, `.ptsTo_discarded`,
    and `.ptsToUninit` without writing a manual `P_exact` or `hbupd`. -/
theorem abiCallOk_stepReaches_nosvc_ground
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx : SepProp} {spec : AbiSpec} {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre_ground : GroundHoldsExactBupd h_pre
      (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hcall : AbiCallOk (fun _ => False) entryPc ctx spec .sysv) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      s0 := by
  obtain ⟨P_exact, hbupd, hexact⟩ := hpre_ground
  exact abiCallOk_stepReaches_nosvc_exact hrun hpc hsp16 hcap hva hsig hfrozen hpre_nx hwritable
    hns_svc hctx hm_pre hexact (Entails.trans (sepConj_elim_left _ _) hbupd) hcall

/-- ProofLib V4 adapter lifting any `Arm64CcCallOk` contract directly onto full unmasked
    `Arm64.State` execution via `abiCallOk_of_arm64CcCallOk`. -/
theorem arm64CcCallOk_stepReaches_nosvc_exact
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_exact : SepProp}
    {cc : ProofLib.V4.CallConv Arm64Loc} {stackNeed : Nat}
    {spec : ProofLib.V4.V4CallSpec SepProp} {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop ((V4CallSpec.toAbiSpec cc stackNeed spec).post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre_exact : GroundHoldsExact h_pre P_exact)
    (hbupd : (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
      |==> (StackBelow s0.sp cap ∗ (V4CallSpec.toAbiSpec cc stackNeed spec).pre (MachineRegs.ofState s0)))
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreserved rb rb')
    (hok : Arm64CcCallOk (fun _ => False) entryPc ctx cc stackNeed spec) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗
            (V4CallSpec.toAbiSpec cc stackNeed spec).post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      s0 :=
  abiCallOk_stepReaches_nosvc_exact hrun hpc hsp16 hcap hva hsig hfrozen hpre_nx hwritable
    hns_svc hctx hm_pre hpre_exact hbupd
    (abiCallOk_of_arm64CcCallOk (flavor := .sysv) hPres hok)

/-- ProofLib V4 adapter lifting any `wpFn` + `Arm64FnLowerSound` verification directly onto full
    unmasked `Arm64.State` execution via `abiCallOk_of_wpFn`. -/
theorem wpFn_stepReaches_nosvc_exact
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_exact : SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {cc : ProofLib.V4.CallConv Arm64Loc} {stackNeed : Nat}
    {fn : ProofLib.V4.V4Fn} {spec : ProofLib.V4.V4CallSpec SepProp} {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop ((V4CallSpec.toAbiSpec cc stackNeed spec).post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre_exact : GroundHoldsExact h_pre P_exact)
    (hbupd : (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
      |==> (StackBelow s0.sp cap ∗ (V4CallSpec.toAbiSpec cc stackNeed spec).pre (MachineRegs.ofState s0)))
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreserved rb rb')
    (hLower : Arm64FnLowerSound entryPc ctx envCtx cfg cc stackNeed fn)
    (hWp : ∀ (args : List ProofLib.V4.Val) (ab : ProofLib.V4.AllocaId → BitVec 64),
      spec.pre args ⊢ ProofLib.V4.wpFn arm64V4Arch .erased envCtx cfg fn ab
        (spec.post args) (spec.post args) (fun _ _ => False) args) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗
            (V4CallSpec.toAbiSpec cc stackNeed spec).post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      s0 :=
  abiCallOk_stepReaches_nosvc_exact hrun hpc hsp16 hcap hva hsig hfrozen hpre_nx hwritable
    hns_svc hctx hm_pre hpre_exact hbupd
    (abiCallOk_of_wpFn (flavor := .sysv) hPres hLower hWp)

/-- ProofLib V4 adapter lifting any `wpFnTerm` + `Arm64FnLowerSoundTerm` verification directly onto
    full unmasked `Arm64.State` execution via `arm64CcCallOk_of_wpFnTerm`. -/
theorem wpFnTerm_stepReaches_nosvc_exact
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_exact : SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {cc : ProofLib.V4.CallConv Arm64Loc} {stackNeed : Nat}
    {fn : ProofLib.V4.V4Fn} {spec : ProofLib.V4.V4CallSpec SepProp} {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop ((V4CallSpec.toAbiSpec cc stackNeed spec).post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : NoSvcInMem (maskMem s0.mem frozenDom))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre_exact : GroundHoldsExact h_pre P_exact)
    (hbupd : (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
      |==> (StackBelow s0.sp cap ∗ (V4CallSpec.toAbiSpec cc stackNeed spec).pre (MachineRegs.ofState s0)))
    (hPres : ∀ rb rb', CallConvPreserved cc rb rb' → CalleeSavedPreserved rb rb')
    (hLower : Arm64FnLowerSoundTerm entryPc ctx envCtx cfg cc stackNeed fn)
    (hWp : ∀ (args : List ProofLib.V4.Val) (ab : ProofLib.V4.AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        ProofLib.V4.wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
          (fun rets => allocaRes fn.allocas ab ∗ spec.post args rets)
          (fun rets => allocaRes fn.allocas ab ∗ spec.post args rets)
          (fun _ _ => False) args) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗
            (V4CallSpec.toAbiSpec cc stackNeed spec).post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      s0 :=
  arm64CcCallOk_stepReaches_nosvc_exact hrun hpc hsp16 hcap hva hsig hfrozen hpre_nx hwritable
    hns_svc hctx hm_pre hpre_exact hbupd hPres
    (arm64CcCallOk_of_wpFnTerm hLower hWp)

/-! ## 8. `StepReaches` → `ProcessRunsTo` / `ElfRunsTo` Composition -/

/-- Any trace-independent `StepReachesTrace` derivation holds from any starting trace prefix. -/
theorem stepReachesTrace_of_ignore_trace {prog : Program} {done : State → Prop}
    {s : State} {tr₁ tr₂ : List Effect}
    (h : StepReachesTrace prog (fun sf _ => done sf) s tr₁) :
    StepReachesTrace prog (fun sf _ => done sf) s tr₂ := by
  induction h generalizing tr₂ with
  | here hdone => exact .here hdone
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

/-- Compose a `StepReaches` prefix into a trace-independent `StepReachesTrace` continuation. -/
theorem stepReachesTrace_bind_stepReaches {prog : Program} {Q done : State → Prop}
    {s0 : State} {tr : List Effect}
    (h1 : StepReaches prog Q s0)
    (h2 : ∀ sf, Q sf → StepReachesTrace prog (fun s _ => done s) sf []) :
    StepReachesTrace prog (fun s _ => done s) s0 tr := by
  induction h1 generalizing tr with
  | here hq => exact stepReachesTrace_of_ignore_trace (h2 _ hq)
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

/-- Compose a `StepReaches` prefix with a `ProcessRunsTo` continuation into a single
    `ProcessRunsTo` derivation (default trace-independent `tracePost := fun _ _ => True`). -/
theorem processRunsTo_bind_stepReaches {prog : Program} {Q : State → Prop} {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    (h1 : StepReaches prog Q s0)
    (h2 : ∀ sf, Q sf → ProcessRunsTo prog sf post oom) :
    ProcessRunsTo prog s0 post oom :=
  stepReachesTrace_bind_stepReaches h1 h2

/-- Turn a `StepReaches` derivation terminating at a state satisfying `ProcessTerminatedOutcome`
    and `post` (or `.OutOfMemory` with `oom`) directly into `ProcessRunsTo`. -/
theorem processRunsTo_of_stepReaches_terminated {prog : Program} {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    (h : StepReaches prog (fun sf =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out) ∨
      (sf.status = .OutOfMemory ∧ oom sf)) s0) :
    ProcessRunsTo prog s0 post oom :=
  processRunsTo_bind_stepReaches h fun _ hd => by
    rcases hd with ⟨out, hterm, hpost⟩ | ⟨hoom_st, hoom⟩
    · exact StepReachesTrace.here (Or.inl ⟨out, hterm, hpost, trivial⟩)
    · exact StepReachesTrace.here (Or.inr ⟨hoom_st, hoom⟩)

/-- Assemble a whole-binary `ElfRunsTo` theorem directly from `ElfImage.parse`, `loadState`
    existence, and a `StepReaches` derivation from each loaded initial state `s0`. -/
theorem elfRunsTo_of_stepReaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop} {prog : Program}
    (hparse : ElfImage.parse elfBytes = Except.ok img)
    (hrun : ∀ inputs, pre inputs →
      ∃ s0, img.loadState inputs = Except.ok s0 ∧
        StepReaches prog (fun sf => ProcessRunsTo prog sf (post inputs) (oom inputs)) s0) :
    ElfRunsTo elfBytes pre post oom prog := by
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hload, hreach⟩ := hrun inputs hpre
  exact ⟨s0, hload, processRunsTo_bind_stepReaches hreach (fun _ h => h)⟩

/-! ## 9. Compact ELF Carve & `NoSvcInMem` Kernel Checkers -/

/-- A carved ELF virtual-address interval `[vaddr, vaddr + len)` with its segment class
    (`isRx = true` for `Perm.rx` `.text`, `isRx = false` for strict `Perm.ro` `.rodata`). -/
structure FrozenRange where
  vaddr : BitVec 64
  len : Nat
  isRx : Bool
  deriving Repr

@[expose] section
deriving instance DecidableEq for FrozenRange
end

/-- Fast boolean membership test in a single non-wrapping `[vaddr, vaddr + len)` interval. -/
@[expose] def inFrozenRange (r : FrozenRange) (a : BitVec 64) : Bool :=
  decide (r.vaddr.toNat ≤ a.toNat ∧ a.toNat < r.vaddr.toNat + r.len)

/-- Fast boolean membership predicate for a list of carved frozen ranges. -/
@[expose] def inFrozenRanges : List FrozenRange → BitVec 64 → Bool
  | [], _ => false
  | r :: rs, a => inFrozenRange r a || inFrozenRanges rs a

/-- Fast boolean disjointness check between `[base, base + len)` and every range in `ranges`. -/
@[expose] def rangeDisjointFromFrozen (ranges : List FrozenRange) (base : BitVec 64)
    (len : Nat) : Bool :=
  ranges.all fun r =>
    decide (base.toNat + len ≤ r.vaddr.toNat ∨ r.vaddr.toNat + r.len ≤ base.toNat)

theorem inFrozenRange_eq_true_iff (r : FrozenRange) (a : BitVec 64) :
    inFrozenRange r a = true ↔ r.vaddr.toNat ≤ a.toNat ∧ a.toNat < r.vaddr.toNat + r.len := by
  simp [inFrozenRange]

theorem inFrozenRanges_eq_true_iff :
    ∀ (ranges : List FrozenRange) (a : BitVec 64),
      inFrozenRanges ranges a = true ↔
        ∃ r ∈ ranges, r.vaddr.toNat ≤ a.toNat ∧ a.toNat < r.vaddr.toNat + r.len
  | [], _ => by simp [inFrozenRanges]
  | r :: rs, a => by
    simp only [inFrozenRanges, Bool.or_eq_true, inFrozenRange_eq_true_iff,
      inFrozenRanges_eq_true_iff rs a, List.mem_cons]
    constructor
    · rintro (hr | ⟨r', hr', hmem⟩)
      · exact ⟨r, Or.inl rfl, hr⟩
      · exact ⟨r', Or.inr hr', hmem⟩
    · rintro ⟨r', rfl | hr', hmem⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨r', hr', hmem⟩

theorem inFrozenRanges_append (r1 r2 : List FrozenRange) (a : BitVec 64) :
    inFrozenRanges (r1 ++ r2) a = (inFrozenRanges r1 a || inFrozenRanges r2 a) := by
  induction r1 with
  | nil => simp [inFrozenRanges]
  | cons r rs ih => simp [inFrozenRanges, ih, Bool.or_assoc]

theorem rangeDisjointFromFrozen_sound {ranges : List FrozenRange} {base : BitVec 64} {len : Nat}
    (hdisj : rangeDisjointFromFrozen ranges base len = true)
    (hnoWrap : base.toNat + len ≤ 2 ^ 64) :
    ∀ a : BitVec 64, (a - base).toNat < len → inFrozenRanges ranges a = false := by
  intro a ha
  have hall := List.all_eq_true.mp hdisj
  obtain ⟨ha_lo, ha_hi⟩ := mem_range_bounds_of_sub_lt hnoWrap ha
  cases hmem : inFrozenRanges ranges a with
  | false => rfl
  | true =>
    obtain ⟨r, hr_mem, hr_lo, hr_hi⟩ := (inFrozenRanges_eq_true_iff ranges a).mp hmem
    have hr_disj := decide_eq_true_eq.mp (hall r hr_mem)
    omega

private theorem inFrozenRange_of_addrRangeDom {r : FrozenRange}
    (hnoWrap : r.vaddr.toNat + r.len ≤ 2 ^ 64) {a : BitVec 64}
    (ha : addrRangeDom r.vaddr r.len a = true) :
    inFrozenRange r a = true := by
  unfold addrRangeDom at ha
  have hsub_lt : (a - r.vaddr).toNat < r.len := decide_eq_true_eq.mp ha
  exact (inFrozenRange_eq_true_iff r a).mpr (mem_range_bounds_of_sub_lt hnoWrap hsub_lt)

/-- Check that every 4-byte little-endian word in `bs` is neither `0xd4000001#32` (`SVC #0`) nor
    an SVE/SVE2 instruction word (`op0 = 0b0010`, `(w &&& 0x1e000000#32) = 0x04000000#32`), and that
    `bs.length` is a multiple of 4. Short-circuits on bytes 0 and 3 for `O(|bs|)` kernel reduction. -/
@[expose] def sliceNoSvc : List (BitVec 8) → Bool
  | b0 :: b1 :: b2 :: b3 :: rest =>
    !(b0 == 0x01#8 && b1 == 0x00#8 && b2 == 0x00#8 && b3 == 0xd4#8) &&
    !((b3 &&& 0x1e#8) == 0x04#8) &&
    sliceNoSvc rest
  | [] => true
  | _ => false

/-- Check `sliceNoSvc` on every leaf of a raw `SliceTree` (for all-executable trees). -/
@[expose] def rawSliceTreeNoSvc : SliceTree → Bool
  | .empty => true
  | .leaf _ _ slice => sliceNoSvc slice
  | .node l r => rawSliceTreeNoSvc l && rawSliceTreeNoSvc r

private theorem word32_eq_svc0_iff (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0) = 0xd4000001#32 ↔
      b0 = 0x01#8 ∧ b1 = 0x00#8 ∧ b2 = 0x00#8 ∧ b3 = 0xd4#8 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 := congrArg (fun x : BitVec 32 => x.extractLsb' 0 8) h
      have hl : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
          BitVec.getLsbD_append, ↓reduceIte]
      rw [hl] at h0; exact h0
    · have h1 := congrArg (fun x : BitVec 32 => x.extractLsb' 8 8) h
      have hl : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_append, show ¬ (8 + i < 8) by omega, ↓reduceIte,
          show 8 + i - 8 = i by omega]
      rw [hl] at h1; exact h1
    · have h2 := congrArg (fun x : BitVec 32 => x.extractLsb' 16 8) h
      have hl : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_append, show ¬ (16 + i < 8) by omega, show ¬ (16 + i - 8 < 8) by omega,
          ↓reduceIte, show 16 + i - 8 - 8 = i by omega]
      rw [hl] at h2; exact h2
    · have h3 := congrArg (fun x : BitVec 32 => x.extractLsb' 24 8) h
      have hl : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_append, show ¬ (24 + i < 8) by omega, show ¬ (24 + i - 8 < 8) by omega,
          show ¬ (24 + i - 8 - 8 < 8) by omega, ↓reduceIte, show 24 + i - 8 - 8 - 8 = i by omega]
      rw [hl] at h3; exact h3
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    decide

private theorem word32_sve_op0_iff (b0 b1 b2 b3 : BitVec 8) :
    ((b3 ++ b2 ++ b1 ++ b0) &&& 0x1e000000#32) = 0x04000000#32 ↔
      (b3 &&& 0x1e#8) = 0x04#8 := by
  have hmask_hi : ∀ j : Nat, j < 8 →
      (0x1e000000#32 : BitVec 32).getLsbD (24 + j) = (0x1e#8 : BitVec 8).getLsbD j := by
    decide
  have hmask_lo : ∀ j : Nat, j < 24 →
      (0x1e000000#32 : BitVec 32).getLsbD j = false := by
    decide
  have hval_hi : ∀ j : Nat, j < 8 →
      (0x04000000#32 : BitVec 32).getLsbD (24 + j) = (0x04#8 : BitVec 8).getLsbD j := by
    decide
  have hval_lo : ∀ j : Nat, j < 24 →
      (0x04000000#32 : BitVec 32).getLsbD j = false := by
    decide
  constructor
  · intro h
    have h3 := congrArg (fun x : BitVec 32 => x.extractLsb' 24 8) h
    have hl : ((b3 ++ b2 ++ b1 ++ b0) &&& 0x1e000000#32).extractLsb' 24 8 = (b3 &&& 0x1e#8) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
        BitVec.getLsbD_and, BitVec.getLsbD_append, show ¬ (24 + i < 8) by omega,
        show ¬ (24 + i - 8 < 8) by omega, show ¬ (24 + i - 8 - 8 < 8) by omega,
        ↓reduceIte, show 24 + i - 8 - 8 - 8 = i by omega, hmask_hi i hi]
    have hr : (0x04000000#32 : BitVec 32).extractLsb' 24 8 = 0x04#8 := by decide
    rw [hl, hr] at h3
    exact h3
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h24 : 24 ≤ i
    · have hi8 : i - 24 < 8 := by omega
      have hb := congrArg (fun x : BitVec 8 => x.getLsbD (i - 24)) h
      have h24_eq : 24 + (i - 24) = i := by omega
      have hm := hmask_hi (i - 24) hi8
      have hv := hval_hi (i - 24) hi8
      rw [h24_eq] at hm hv
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append, show ¬ (i < 8) by omega,
        show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega, ↓reduceIte,
        show i - 8 - 8 - 8 = i - 24 by omega, hm, hv]
      simpa only [BitVec.getLsbD_and] using hb
    · have hlt24 : i < 24 := by omega
      simp only [BitVec.getLsbD_and, hmask_lo i hlt24, Bool.and_false, hval_lo i hlt24]

theorem sliceNoSvc_sound :
    ∀ (bs : List (BitVec 8)), sliceNoSvc bs = true →
      bs.length % 4 = 0 ∧
      ∀ (off : Nat), off % 4 = 0 → (h4 : off + 4 ≤ bs.length) →
        (bs[off + 3]'(by omega) ++ bs[off + 2]'(by omega) ++
          bs[off + 1]'(by omega) ++ bs[off]'(by omega)) ≠ 0xd4000001#32 ∧
        ((bs[off + 3]'(by omega) ++ bs[off + 2]'(by omega) ++
          bs[off + 1]'(by omega) ++ bs[off]'(by omega)) &&& 0x1e000000#32) ≠ 0x04000000#32
  | [], _ => ⟨rfl, fun _ _ h4 => by simp at h4⟩
  | [_], h => by simp [sliceNoSvc] at h
  | [_, _], h => by simp [sliceNoSvc] at h
  | [_, _, _], h => by simp [sliceNoSvc] at h
  | b0 :: b1 :: b2 :: b3 :: rest, h => by
    unfold sliceNoSvc at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hcur_svc, hcur_sve⟩, hrest⟩ := h
    obtain ⟨hlen, hrec⟩ := sliceNoSvc_sound rest hrest
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    intro off hoff4 h4
    rcases off with _ | _ | _ | _ | k
    · constructor
      · intro heq
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (word32_eq_svc0_iff b0 b1 b2 b3).mp heq
        subst hb0 hb1 hb2 hb3
        cases hcur_svc
      · intro heq
        have hb3 := (word32_sve_op0_iff b0 b1 b2 b3).mp heq
        rw [hb3] at hcur_sve
        cases hcur_sve
    · omega
    · omega
    · omega
    · have hk4 : k % 4 = 0 := by omega
      have hlen_k : k + 4 ≤ rest.length := by simp only [List.length_cons] at h4; omega
      exact hrec k hk4 hlen_k

/-! ### `CarveEntry` & `CarveTree` (Backed by `FastElf` Checkers) -/

/-- A single carved ELF slice entry:
    - `.code`: executable `.rx` `CodeAtom` with its relocated ELF slice.
    - `.rawCode`: executable `.rx` raw machine-code slice at explicit virtual address `vaddr`.
    - `.ro`: strict read-only (`PF_R`, non-`PF_W`, non-`PF_X`) `ObjDataAtom` with an explicit slice
      (for relocated read-only tables).
    - `.roSelf`: relocation-free strict read-only `ObjDataAtom` whose ELF slice equals `atom.bytes`
      directly (zero-copy: `checkSliceTree` verifies `atom.bytes` via `fastMatchBytes`). -/
inductive CarveEntry where
  | code (fileOff len : Nat) (atom : CodeAtom) (slice : List (BitVec 8))
  | rawCode (fileOff len : Nat) (vaddr : BitVec 64) (slice : List (BitVec 8))
  | ro (fileOff len : Nat) (atom : ObjDataAtom) (slice : List (BitVec 8))
  | roSelf (fileOff len : Nat) (atom : ObjDataAtom)

/-- Convert a `CarveEntry` into its `SliceTree` leaf without unfolding `atom.bytes`. -/
@[expose] def CarveEntry.toSliceTree : CarveEntry → SliceTree
  | .code fileOff len _ slice => .leaf fileOff len slice
  | .rawCode fileOff len _ slice => .leaf fileOff len slice
  | .ro fileOff len _ slice => .leaf fileOff len slice
  | .roSelf fileOff len atom => .leaf fileOff len atom.bytes

/-- Convert a `CarveEntry` into its `FrozenRange` under `pl` without unfolding `atom.bytes`. -/
@[expose] def CarveEntry.toFrozenRange (pl : LinkPlacement) : CarveEntry → FrozenRange
  | .code _ len atom _ => ⟨pl.atomAddr atom.id, len, true⟩
  | .rawCode _ len vaddr _ => ⟨vaddr, len, true⟩
  | .ro _ len atom _ => ⟨pl.atomAddr atom.id, len, false⟩
  | .roSelf _ len atom => ⟨pl.atomAddr atom.id, len, false⟩

/-- Persistent separation-logic ownership of a single carved `CarveEntry`. -/
@[expose] def CarveEntry.loadedCtx (pl : LinkPlacement) : CarveEntry → SepProp
  | .code _ _ atom _ => CodeAtomLoaded atom pl
  | .rawCode _ _ vaddr slice => codeAt vaddr slice
  | .ro _ _ atom _ => RODataAtomLoaded atom pl
  | .roSelf _ _ atom => RODataAtomLoaded atom pl

instance instSepPersistentCarveEntryLoadedCtx (pl : LinkPlacement) (e : CarveEntry) :
    SepPersistent (e.loadedCtx pl) := by
  cases e <;> dsimp only [CarveEntry.loadedCtx] <;> infer_instance

/-- Computable `PT_LOAD` + relocation realization check for a single `CarveEntry`, backed by
    `FastElf`'s WHNF-guarded `fastPhdrMapsFileSlice`, `fastCodeAtomRealizesSlice`, and
    `fastDataAtomRealizesSlice`. -/
@[expose] noncomputable def CarveEntry.check (ePhnum : Nat) (hdrBytes : List (BitVec 8))
    (pl : LinkPlacement) : CarveEntry → Bool
  | .code fileOff len atom slice =>
    let base := pl.atomAddr atom.id
    len == fastLenBytes atom.bytes &&
    base.toNat % 4 == 0 &&
    fastPhdrMapsFileSlice hdrBytes ePhnum fileOff base len 5 2 &&
    fastCodeAtomRealizesSlice atom pl slice
  | .rawCode fileOff len vaddr slice =>
    len == fastLenBytes slice &&
    vaddr.toNat % 4 == 0 &&
    fastPhdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 5 2
  | .ro fileOff len atom slice =>
    let base := pl.atomAddr atom.id
    len == atom.size &&
    atom.kind.isReadOnly &&
    fastPhdrMapsFileSlice hdrBytes ePhnum fileOff base len 4 3 &&
    fastDataAtomRealizesSlice atom pl slice
  | .roSelf fileOff len atom =>
    let base := pl.atomAddr atom.id
    len == atom.size &&
    atom.relocs.isEmpty &&
    atom.kind.isReadOnly &&
    base.toNat % Nat.max atom.align 1 == 0 &&
    decide (base.toNat + atom.size ≤ 2 ^ 48) &&
    fastPhdrMapsFileSlice hdrBytes ePhnum fileOff base len 4 3

/-- Fast `SVC #0`-absence check for a single `CarveEntry` (scans `.code`/`.rawCode` slices;
    `.ro` / `.roSelf` entries reside in strict non-executable `Perm.ro` segments). -/
@[expose] def CarveEntry.noSvc : CarveEntry → Bool
  | .code _ _ _ slice => sliceNoSvc slice
  | .rawCode _ _ _ slice => sliceNoSvc slice
  | .ro _ _ _ _ => true
  | .roSelf _ _ _ => true

/-- Balanced binary tree of carved ELF entries ordered by monotonically non-overlapping
    file offsets. -/
inductive CarveTree where
  | empty
  | leaf (e : CarveEntry)
  | node (l r : CarveTree)

/-- Project a `CarveTree` into a `SliceTree` for single-pass `checkSliceTree`. -/
@[expose] def CarveTree.toSliceTree : CarveTree → SliceTree
  | .empty => .empty
  | .leaf e => e.toSliceTree
  | .node l r => .node l.toSliceTree r.toSliceTree

/-- Flatten a `CarveTree` into its `List FrozenRange` under `pl`. -/
@[expose] def CarveTree.toFrozenRanges (pl : LinkPlacement) : CarveTree → List FrozenRange
  | .empty => []
  | .leaf e => [e.toFrozenRange pl]
  | .node l r => l.toFrozenRanges pl ++ r.toFrozenRanges pl

/-- Check `PT_LOAD` mapping and relocation realization on every leaf of a `CarveTree`. -/
@[expose] noncomputable def CarveTree.checkAll (ePhnum : Nat) (hdrBytes : List (BitVec 8))
    (pl : LinkPlacement) : CarveTree → Bool
  | .empty => true
  | .leaf e => e.check ePhnum hdrBytes pl
  | .node l r => l.checkAll ePhnum hdrBytes pl && r.checkAll ePhnum hdrBytes pl

theorem CarveTree.checkAll_node {ePhnum : Nat} {hdrBytes : List (BitVec 8)}
    {pl : LinkPlacement} {l r : CarveTree}
    (hl : l.checkAll ePhnum hdrBytes pl = true)
    (hr : r.checkAll ePhnum hdrBytes pl = true) :
    (CarveTree.node l r).checkAll ePhnum hdrBytes pl = true := by
  simp only [CarveTree.checkAll, hl, hr, Bool.and_self]

/-- Kernel-checkable `SVC #0`-absence scan across every executable leaf of a `CarveTree`. -/
@[expose] def sliceTreeNoSvc : CarveTree → Bool
  | .empty => true
  | .leaf e => e.noSvc
  | .node l r => sliceTreeNoSvc l && sliceTreeNoSvc r

theorem sliceTreeNoSvc_node {l r : CarveTree}
    (hl : sliceTreeNoSvc l = true) (hr : sliceTreeNoSvc r = true) :
    sliceTreeNoSvc (.node l r) = true := by
  simp only [sliceTreeNoSvc, hl, hr, Bool.and_self]

/-- Balanced persistent `SepProp` conjunction of all carved atoms in a `CarveTree`. -/
@[expose] def CarveTree.loadedCtx (pl : LinkPlacement) : CarveTree → SepProp
  | .empty => emp
  | .leaf e => e.loadedCtx pl
  | .node l r => l.loadedCtx pl ∗ r.loadedCtx pl

instance instSepPersistentCarveTreeLoadedCtx (pl : LinkPlacement) (t : CarveTree) :
    SepPersistent (t.loadedCtx pl) := by
  induction t with
  | empty => dsimp only [CarveTree.loadedCtx]; infer_instance
  | leaf e => dsimp only [CarveTree.loadedCtx]; infer_instance
  | node l r ihl ihr => dsimp only [CarveTree.loadedCtx]; infer_instance

private theorem dataAtomRealizesBytes_self_noRelocs {atom : ObjDataAtom} {pl : LinkPlacement}
    {base : BitVec 64} (hnorel : atom.relocs = []) :
    ∀ (fuel off : Nat) (rest : List (BitVec 8)),
      atom.size ≤ off + fuel →
      AtomSep.ObjLink.dataAtomRealizesBytes atom pl base fuel off rest rest = true
  | 0, off, _, hle => by
    unfold AtomSep.ObjLink.dataAtomRealizesBytes
    exact decide_eq_true (by omega)
  | fuel + 1, off, rest, hle => by
    unfold AtomSep.ObjLink.dataAtomRealizesBytes
    by_cases hge : off ≥ atom.size
    · simp only [hge, ↓reduceIte]
    · simp only [hge, ↓reduceIte]
      have hnone : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
      rw [hnone]
      simp only [beq_self_eq_true, Bool.true_and]
      exact dataAtomRealizesBytes_self_noRelocs hnorel fuel (off + 1) rest.tail (by omega)

/-- Zero-copy `dataAtomRealizesSlice` for any relocation-free `ObjDataAtom` using `atom.bytes`. -/
theorem dataAtomRealizesSlice_self_noRelocs {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [])
    (hlen : atom.bytes.length = atom.size)
    (halign : (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0)
    (hbnd : (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48) :
    dataAtomRealizesSlice atom pl atom.bytes = true := by
  unfold dataAtomRealizesSlice
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨hlen, halign⟩, hbnd⟩,
    dataAtomRealizesBytes_self_noRelocs hnorel atom.size 0 atom.bytes (by omega)⟩

private theorem keepsFrozen_isLazyFree {m0 m : Memory} {a : BitVec 64}
    (hkf : m0.KeepsFrozen m) (hfrz : m0.Frozen a) :
    m.isLazyFree a = m0.isLazyFree a := by
  have hvm := (hkf a hfrz).2.2
  simp only [Mem.isLazyFree, Mem.vmMeta] at hvm ⊢
  cases hc0 : m0.cells a with
  | none =>
    rw [hc0] at hvm
    cases hcm : m.cells a with
    | none => rfl
    | some cb =>
      rcases cb with ⟨_ | ⟨p, v⟩, b⟩
      · rfl
      · rw [hcm] at hvm; cases hvm
  | some cb0 =>
    rcases cb0 with ⟨_ | ⟨p0, v0⟩, b0⟩
    · rw [hc0] at hvm
      cases hcm : m.cells a with
      | none => rfl
      | some cb =>
        rcases cb with ⟨_ | ⟨p, v⟩, b⟩
        · rfl
        · rw [hcm] at hvm; cases hvm
    · rw [hc0] at hvm
      cases hcm : m.cells a with
      | none => rw [hcm] at hvm; cases hvm
      | some cb =>
        rcases cb with ⟨_ | ⟨p, v⟩, b⟩
        · rw [hcm] at hvm; cases hvm
        · rw [hcm] at hvm
          injection hvm with hv
          rw [hv]

private theorem entry_pointwise_of_checks
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {s0 s : State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat} {pl : LinkPlacement} {e : CarveEntry}
    (hparse : ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hkf : s0.mem.KeepsFrozen s.mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hmatch : AllSlicesMatch elfBytes e.toSliceTree)
    (hcheck : e.check ePhnum hdrBytes pl = true)
    (hnosvc : e.noSvc = true) :
    let r := e.toFrozenRange pl
    r.vaddr.toNat + r.len ≤ 2 ^ 64 ∧
    (∀ i, i < r.len →
      (if r.isRx then s.mem.perm (r.vaddr + BitVec.ofNat 64 i) = some Perm.rx
       else s.mem.perm (r.vaddr + BitVec.ofNat 64 i) = some Perm.ro) ∧
      s.mem.isLazyFree (r.vaddr + BitVec.ofNat 64 i) = false) ∧
    (r.isRx = true →
      r.vaddr.toNat % 4 = 0 ∧ r.len % 4 = 0 ∧
      ∀ (off : Nat), off % 4 = 0 → off + 4 ≤ r.len →
        s.mem.read32 (r.vaddr + BitVec.ofNat 64 off) ≠ 0xd4000001#32 ∧
        (s.mem.read32 (r.vaddr + BitVec.ofNat 64 off) &&& 0x1e000000#32) ≠ 0x04000000#32) ∧
    (∀ (m : Memory) (dom : BitVec 64 → Bool),
      (∀ a, inFrozenRange r a = true → dom a = true) →
      (∀ a, inFrozenRange r a = true → m.cells a = s.mem.cells a) →
      memPool m dom ⊢ e.loadedCtx pl) := by
  cases e with
  | code fileOff len atom slice =>
    dsimp only [CarveEntry.toSliceTree, CarveEntry.toFrozenRange,
      CarveEntry.check, CarveEntry.noSvc, CarveEntry.loadedCtx] at hmatch hcheck hnosvc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, fastLenBytes_eq_length] at hcheck
    obtain ⟨⟨⟨hlen_eq, halign4⟩, hphdr_fast⟩, hreal_fast⟩ := hcheck
    have hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) len 5 2 = true :=
      fastPhdrMapsFileSlice_sound hphdr_fast
    have hreal : codeAtomRealizesSlice atom pl slice = true :=
      fastCodeAtomRealizesSlice_sound hreal_fast
    obtain ⟨hbrk, hslen, _, hpt0⟩ :=
      phdrMapsFileSlice_rx_sound hparse hload hhdr hmatch.2 hphdr
    have hnoWrap : (pl.atomAddr atom.id).toNat + len ≤ 2 ^ 64 :=
      Nat.le_trans hbrk (Nat.le_of_lt img.brkStart.isLt)
    have hpt : ∀ i (hi : i < len),
        s.mem.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.rx ∧
        s.mem.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
        s.mem.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'(by omega) := by
      intro i hi
      obtain ⟨hp0, hnlf0, hr0⟩ := hpt0 i hi
      have hfrz : s0.mem.Frozen (pl.atomAddr atom.id + BitVec.ofNat 64 i) := by
        simp [Mem.Frozen, hp0, Perm.rx, Perm.frozen]
      obtain ⟨hr_eq, hp_eq, _⟩ := hkf _ hfrz
      have hnlf_eq := keepsFrozen_isLazyFree hkf hfrz
      exact ⟨hp_eq.trans hp0, hnlf_eq.trans hnlf0, hr_eq.trans hr0⟩
    obtain ⟨hslen4, hnosvc_word⟩ := sliceNoSvc_sound slice hnosvc
    refine ⟨hnoWrap, fun i hi => ⟨(hpt i hi).1, (hpt i hi).2.1⟩, ?_, ?_⟩
    · intro _
      refine ⟨halign4, by omega, ?_⟩
      intro off hoff4 h4
      have haddr_k : ∀ k : Nat,
          (pl.atomAddr atom.id + BitVec.ofNat 64 off) + BitVec.ofNat 64 k =
            pl.atomAddr atom.id + BitVec.ofNat 64 (off + k) := fun k => by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      have h0 := (hpt off (by omega)).2.2
      have h1 := (hpt (off + 1) (by omega)).2.2
      have h2 := (hpt (off + 2) (by omega)).2.2
      have h3 := (hpt (off + 3) (by omega)).2.2
      simp only [Mem.read32, BitVec.add_zero, haddr_k 1, haddr_k 2, haddr_k 3, h0, h1, h2, h3]
      exact hnosvc_word off hoff4 (by omega)
    · intro m dom hdom hm
      have hsub : ∀ a, addrRangeDom (pl.atomAddr atom.id) slice.length a = true → dom a = true := by
        intro a ha
        apply hdom
        exact inFrozenRange_of_addrRangeDom (r := ⟨pl.atomAddr atom.id, len, true⟩) hnoWrap
          (by rwa [hslen] at ha)
      have hm_rx : ∀ i (hi : i < slice.length),
          m.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.rx ∧
          m.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
          m.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'hi := by
        intro i hi
        have hi_len : i < len := by omega
        have ha_in : inFrozenRange ⟨pl.atomAddr atom.id, len, true⟩
            (pl.atomAddr atom.id + BitVec.ofNat 64 i) = true := by
          apply (inFrozenRange_eq_true_iff _ _).mpr
          dsimp only
          have htoNat : (pl.atomAddr atom.id + BitVec.ofNat 64 i).toNat =
              (pl.atomAddr atom.id).toNat + i := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hc := hm _ ha_in
        obtain ⟨hp, hnlf, hr⟩ := hpt i hi_len
        exact ⟨by simp only [Mem.perm, hc]; exact hp,
               by simp only [Mem.isLazyFree, hc]; exact hnlf,
               by simp only [Mem.read8, hc]; exact hr⟩
      have hpool := memPool_range_rx m (pl.atomAddr atom.id) slice (by omega) hm_rx
      unfold CodeAtomLoaded
      refine Entails.trans (memPool_sub m hsub) ?_
      rw [hpool]
      refine Entails.trans (sepConj_elim_left _ _) ?_
      exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
        (sepExists_intro (fun sl => ⌜codeAtomRealizesSlice atom pl sl = true⌝ ∗
          codeAt (pl.atomAddr atom.id) sl) slice)
  | rawCode fileOff len vaddr slice =>
    dsimp only [CarveEntry.toSliceTree, CarveEntry.toFrozenRange,
      CarveEntry.check, CarveEntry.noSvc, CarveEntry.loadedCtx] at hmatch hcheck hnosvc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, fastLenBytes_eq_length] at hcheck
    obtain ⟨⟨hlen_eq, halign4⟩, hphdr_fast⟩ := hcheck
    have hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 5 2 = true :=
      fastPhdrMapsFileSlice_sound hphdr_fast
    obtain ⟨hbrk, hslen, _, hpt0⟩ :=
      phdrMapsFileSlice_rx_sound hparse hload hhdr hmatch.2 hphdr
    have hnoWrap : vaddr.toNat + len ≤ 2 ^ 64 :=
      Nat.le_trans hbrk (Nat.le_of_lt img.brkStart.isLt)
    have hpt : ∀ i (hi : i < len),
        s.mem.perm (vaddr + BitVec.ofNat 64 i) = some Perm.rx ∧
        s.mem.isLazyFree (vaddr + BitVec.ofNat 64 i) = false ∧
        s.mem.read8 (vaddr + BitVec.ofNat 64 i) = slice[i]'(by omega) := by
      intro i hi
      obtain ⟨hp0, hnlf0, hr0⟩ := hpt0 i hi
      have hfrz : s0.mem.Frozen (vaddr + BitVec.ofNat 64 i) := by
        simp [Mem.Frozen, hp0, Perm.rx, Perm.frozen]
      obtain ⟨hr_eq, hp_eq, _⟩ := hkf _ hfrz
      have hnlf_eq := keepsFrozen_isLazyFree hkf hfrz
      exact ⟨hp_eq.trans hp0, hnlf_eq.trans hnlf0, hr_eq.trans hr0⟩
    obtain ⟨hslen4, hnosvc_word⟩ := sliceNoSvc_sound slice hnosvc
    refine ⟨hnoWrap, fun i hi => ⟨(hpt i hi).1, (hpt i hi).2.1⟩, ?_, ?_⟩
    · intro _
      refine ⟨halign4, by omega, ?_⟩
      intro off hoff4 h4
      have haddr_k : ∀ k : Nat,
          (vaddr + BitVec.ofNat 64 off) + BitVec.ofNat 64 k =
            vaddr + BitVec.ofNat 64 (off + k) := fun k => by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
      have h0 := (hpt off (by omega)).2.2
      have h1 := (hpt (off + 1) (by omega)).2.2
      have h2 := (hpt (off + 2) (by omega)).2.2
      have h3 := (hpt (off + 3) (by omega)).2.2
      simp only [Mem.read32, BitVec.add_zero, haddr_k 1, haddr_k 2, haddr_k 3, h0, h1, h2, h3]
      exact hnosvc_word off hoff4 (by omega)
    · intro m dom hdom hm
      have hsub : ∀ a, addrRangeDom vaddr slice.length a = true → dom a = true := by
        intro a ha
        apply hdom
        exact inFrozenRange_of_addrRangeDom (r := ⟨vaddr, len, true⟩) hnoWrap
          (by rwa [hslen] at ha)
      have hm_rx : ∀ i (hi : i < slice.length),
          m.perm (vaddr + BitVec.ofNat 64 i) = some Perm.rx ∧
          m.isLazyFree (vaddr + BitVec.ofNat 64 i) = false ∧
          m.read8 (vaddr + BitVec.ofNat 64 i) = slice[i]'hi := by
        intro i hi
        have hi_len : i < len := by omega
        have ha_in : inFrozenRange ⟨vaddr, len, true⟩ (vaddr + BitVec.ofNat 64 i) = true := by
          apply (inFrozenRange_eq_true_iff _ _).mpr
          dsimp only
          have htoNat : (vaddr + BitVec.ofNat 64 i).toNat = vaddr.toNat + i := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hc := hm _ ha_in
        obtain ⟨hp, hnlf, hr⟩ := hpt i hi_len
        exact ⟨by simp only [Mem.perm, hc]; exact hp,
               by simp only [Mem.isLazyFree, hc]; exact hnlf,
               by simp only [Mem.read8, hc]; exact hr⟩
      have hpool := memPool_range_rx m vaddr slice (by omega) hm_rx
      refine Entails.trans (memPool_sub m hsub) ?_
      rw [hpool]
      exact sepConj_elim_left _ _
  | ro fileOff len atom slice =>
    dsimp only [CarveEntry.toSliceTree, CarveEntry.toFrozenRange,
      CarveEntry.check, CarveEntry.noSvc, CarveEntry.loadedCtx] at hmatch hcheck hnosvc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨hlen_eq, _⟩, hphdr_fast⟩, hreal_fast⟩ := hcheck
    have hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) len 4 3 = true :=
      fastPhdrMapsFileSlice_sound hphdr_fast
    have hreal : dataAtomRealizesSlice atom pl slice = true :=
      fastDataAtomRealizesSlice_sound hreal_fast
    obtain ⟨hbrk, hslen, _, hpt0⟩ :=
      phdrMapsFileSlice_ro_strict_sound hparse hload hhdr hmatch.2 hphdr
    have hnoWrap : (pl.atomAddr atom.id).toNat + len ≤ 2 ^ 64 :=
      Nat.le_trans hbrk (Nat.le_of_lt img.brkStart.isLt)
    have hpt : ∀ i (hi : i < len),
        s.mem.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.ro ∧
        s.mem.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
        s.mem.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'(by omega) := by
      intro i hi
      obtain ⟨hp0, hnlf0, hr0⟩ := hpt0 i hi
      have hfrz : s0.mem.Frozen (pl.atomAddr atom.id + BitVec.ofNat 64 i) := by
        simp [Mem.Frozen, hp0, Perm.ro, Perm.frozen]
      obtain ⟨hr_eq, hp_eq, _⟩ := hkf _ hfrz
      have hnlf_eq := keepsFrozen_isLazyFree hkf hfrz
      exact ⟨hp_eq.trans hp0, hnlf_eq.trans hnlf0, hr_eq.trans hr0⟩
    refine ⟨hnoWrap, fun i hi => ⟨(hpt i hi).1, (hpt i hi).2.1⟩, (fun h => by cases h), ?_⟩
    intro m dom hdom hm
    have hsub : ∀ a, addrRangeDom (pl.atomAddr atom.id) slice.length a = true → dom a = true := by
      intro a ha
      apply hdom
      exact inFrozenRange_of_addrRangeDom (r := ⟨pl.atomAddr atom.id, len, false⟩) hnoWrap
        (by rwa [hslen] at ha)
    have hm_ro : ∀ i (hi : i < slice.length),
        m.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.ro ∧
        m.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
        m.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'hi := by
      intro i hi
      have hi_len : i < len := by omega
      have ha_in : inFrozenRange ⟨pl.atomAddr atom.id, len, false⟩
          (pl.atomAddr atom.id + BitVec.ofNat 64 i) = true := by
        apply (inFrozenRange_eq_true_iff _ _).mpr
        dsimp only
        have htoNat : (pl.atomAddr atom.id + BitVec.ofNat 64 i).toNat =
            (pl.atomAddr atom.id).toNat + i := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hc := hm _ ha_in
      obtain ⟨hp, hnlf, hr⟩ := hpt i hi_len
      exact ⟨by simp only [Mem.perm, hc]; exact hp,
             by simp only [Mem.isLazyFree, hc]; exact hnlf,
             by simp only [Mem.read8, hc]; exact hr⟩
    have hpool := memPool_range_ro m (pl.atomAddr atom.id) slice (by omega) hm_ro
    unfold RODataAtomLoaded
    refine Entails.trans (memPool_sub m hsub) ?_
    rw [hpool]
    exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
      (sepExists_intro (fun sl => ⌜dataAtomRealizesSlice atom pl sl = true⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded sl) slice)
  | roSelf fileOff len atom =>
    dsimp only [CarveEntry.toSliceTree, CarveEntry.toFrozenRange,
      CarveEntry.check, CarveEntry.noSvc, CarveEntry.loadedCtx] at hmatch hcheck hnosvc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨hlen_eq, hnorel_b⟩, _⟩, halign⟩, hbnd⟩, hphdr_fast⟩ := hcheck
    have hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) len 4 3 = true :=
      fastPhdrMapsFileSlice_sound hphdr_fast
    have hnorel : atom.relocs = [] := List.isEmpty_iff.mp hnorel_b
    obtain ⟨hbrk, hslen, _, hpt0⟩ :=
      phdrMapsFileSlice_ro_strict_sound hparse hload hhdr hmatch.2 hphdr
    have hreal : dataAtomRealizesSlice atom pl atom.bytes = true :=
      dataAtomRealizesSlice_self_noRelocs hnorel (hslen.trans hlen_eq) halign hbnd
    have hnoWrap : (pl.atomAddr atom.id).toNat + len ≤ 2 ^ 64 :=
      Nat.le_trans hbrk (Nat.le_of_lt img.brkStart.isLt)
    have hpt : ∀ i (hi : i < len),
        s.mem.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.ro ∧
        s.mem.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
        s.mem.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = atom.bytes[i]'(by omega) := by
      intro i hi
      obtain ⟨hp0, hnlf0, hr0⟩ := hpt0 i hi
      have hfrz : s0.mem.Frozen (pl.atomAddr atom.id + BitVec.ofNat 64 i) := by
        simp [Mem.Frozen, hp0, Perm.ro, Perm.frozen]
      obtain ⟨hr_eq, hp_eq, _⟩ := hkf _ hfrz
      have hnlf_eq := keepsFrozen_isLazyFree hkf hfrz
      exact ⟨hp_eq.trans hp0, hnlf_eq.trans hnlf0, hr_eq.trans hr0⟩
    refine ⟨hnoWrap, fun i hi => ⟨(hpt i hi).1, (hpt i hi).2.1⟩, (fun h => by cases h), ?_⟩
    intro m dom hdom hm
    have hsub : ∀ a, addrRangeDom (pl.atomAddr atom.id) atom.bytes.length a = true → dom a = true := by
      intro a ha
      apply hdom
      exact inFrozenRange_of_addrRangeDom (r := ⟨pl.atomAddr atom.id, len, false⟩) hnoWrap
        (by rwa [hslen] at ha)
    have hm_ro : ∀ i (hi : i < atom.bytes.length),
        m.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.ro ∧
        m.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
        m.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = atom.bytes[i]'hi := by
      intro i hi
      have hi_len : i < len := by omega
      have ha_in : inFrozenRange ⟨pl.atomAddr atom.id, len, false⟩
          (pl.atomAddr atom.id + BitVec.ofNat 64 i) = true := by
        apply (inFrozenRange_eq_true_iff _ _).mpr
        dsimp only
        have htoNat : (pl.atomAddr atom.id + BitVec.ofNat 64 i).toNat =
            (pl.atomAddr atom.id).toNat + i := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hc := hm _ ha_in
      obtain ⟨hp, hnlf, hr⟩ := hpt i hi_len
      exact ⟨by simp only [Mem.perm, hc]; exact hp,
             by simp only [Mem.isLazyFree, hc]; exact hnlf,
             by simp only [Mem.read8, hc]; exact hr⟩
    have hpool := memPool_range_ro m (pl.atomAddr atom.id) atom.bytes (by omega) hm_ro
    unfold RODataAtomLoaded
    refine Entails.trans (memPool_sub m hsub) ?_
    rw [hpool]
    exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
      (sepExists_intro (fun sl => ⌜dataAtomRealizesSlice atom pl sl = true⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded sl) atom.bytes)

private theorem tree_invariants_of_checks
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {s0 s : State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hkf : s0.mem.KeepsFrozen s.mem)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum)) :
    ∀ (t : CarveTree),
      AllSlicesMatch elfBytes t.toSliceTree →
      t.checkAll ePhnum hdrBytes pl = true →
      sliceTreeNoSvc t = true →
      (∀ r ∈ t.toFrozenRanges pl,
        r.vaddr.toNat + r.len ≤ 2 ^ 64 ∧
        (∀ i, i < r.len →
          (if r.isRx then s.mem.perm (r.vaddr + BitVec.ofNat 64 i) = some Perm.rx
           else s.mem.perm (r.vaddr + BitVec.ofNat 64 i) = some Perm.ro) ∧
          s.mem.isLazyFree (r.vaddr + BitVec.ofNat 64 i) = false) ∧
        (r.isRx = true →
          r.vaddr.toNat % 4 = 0 ∧ r.len % 4 = 0 ∧
          ∀ (off : Nat), off % 4 = 0 → off + 4 ≤ r.len →
            s.mem.read32 (r.vaddr + BitVec.ofNat 64 off) ≠ 0xd4000001#32 ∧
            (s.mem.read32 (r.vaddr + BitVec.ofNat 64 off) &&& 0x1e000000#32) ≠ 0x04000000#32)) ∧
      (∀ (m : Memory) (dom : BitVec 64 → Bool),
        (∀ a, dom a = true →
          (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false) →
        (∀ a, inFrozenRanges (t.toFrozenRanges pl) a = true → dom a = true) →
        (∀ a, inFrozenRanges (t.toFrozenRanges pl) a = true → m.cells a = s.mem.cells a) →
        memPool m dom ⊢ t.loadedCtx pl)
  | .empty, _, _, _ => by
    refine ⟨(fun _ hr => by cases hr), fun m dom _ _ _ => ?_⟩
    dsimp only [CarveTree.loadedCtx]
    have hsub : ∀ a, (fun _ => false) a = true → dom a = true := fun _ h => by cases h
    have h := memPool_sub m hsub
    rwa [memPool_false] at h
  | .leaf e, hmatch, hcheck, hnosvc => by
    obtain ⟨hnoWrap, hperm, hsvc, hcarve⟩ :=
      entry_pointwise_of_checks hparse hload hkf hhdr hmatch hcheck hnosvc
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [CarveTree.toFrozenRanges, List.mem_singleton] at hr
      subst hr
      exact ⟨hnoWrap, hperm, hsvc⟩
    · intro m dom _ hdom hm
      dsimp only [CarveTree.loadedCtx]
      exact hcarve m dom
        (fun a ha => hdom a (by simp [CarveTree.toFrozenRanges, inFrozenRanges, ha]))
        (fun a ha => hm a (by simp [CarveTree.toFrozenRanges, inFrozenRanges, ha]))
  | .node l r, hmatch, hcheck, hnosvc => by
    dsimp only [CarveTree.toSliceTree, AllSlicesMatch, CarveTree.checkAll,
      sliceTreeNoSvc] at hmatch hcheck hnosvc
    simp only [Bool.and_eq_true] at hcheck hnosvc
    obtain ⟨hl_inv, hl_carve⟩ :=
      tree_invariants_of_checks hparse hload hkf hhdr l hmatch.1 hcheck.1 hnosvc.1
    obtain ⟨hr_inv, hr_carve⟩ :=
      tree_invariants_of_checks hparse hload hkf hhdr r hmatch.2 hcheck.2 hnosvc.2
    refine ⟨?_, ?_⟩
    · intro rng hrng
      simp only [CarveTree.toFrozenRanges, List.mem_append] at hrng
      rcases hrng with hl | hr
      · exact hl_inv rng hl
      · exact hr_inv rng hr
    · intro m dom hfrz_dom hdom hm
      dsimp only [CarveTree.loadedCtx]
      rw [memPool_frozen_dup m hfrz_dom]
      refine sepConj_mono ?_ ?_
      · exact hl_carve m dom hfrz_dom
          (fun a ha => hdom a (by
            simp only [CarveTree.toFrozenRanges, inFrozenRanges_append, ha, Bool.true_or]))
          (fun a ha => hm a (by
            simp only [CarveTree.toFrozenRanges, inFrozenRanges_append, ha, Bool.true_or]))
      · exact hr_carve m dom hfrz_dom
          (fun a ha => hdom a (by
            simp only [CarveTree.toFrozenRanges, inFrozenRanges_append, ha, Bool.or_true]))
          (fun a ha => hm a (by
            simp only [CarveTree.toFrozenRanges, inFrozenRanges_append, ha, Bool.or_true]))

private theorem add_sub_toNat_eq {v a : BitVec 64} (hle : v.toNat ≤ a.toNat) :
    v + BitVec.ofNat 64 (a.toNat - v.toNat) = a := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hv := v.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Master compact ELF carving theorem: given a single `checkSliceTree` proof, a `CarveTree.checkAll`
    proof (backed by `FastElf`), and a `sliceTreeNoSvc` proof, discharges simultaneously:
    1. `hfrozen`: every byte in `inFrozenRanges ranges` is `Perm.rx` or `Perm.ro` and non-`lazyFree`.
    2. `NoSvcInMem (maskMem s.mem (inFrozenRanges ranges))`.
    3. `memPool m (inFrozenRanges ranges) ⊢ |==> t.loadedCtx pl` for every memory `m` agreeing with
       `s.mem` on `inFrozenRanges ranges`. -/
theorem carveTree_sound
    {elfBytes : List (BitVec 8)} {img : ElfImage} {inputs : ProcessInputs} {s0 s : State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {pl : LinkPlacement} {t : CarveTree} {ranges : List FrozenRange}
    (hparse : ElfImage.parse elfBytes = Except.ok img)
    (hload : img.loadState inputs = Except.ok s0)
    (hkf : s0.mem.KeepsFrozen s.mem)
    (hsliceTree : checkSliceTree elfBytes
      (.node (.leaf 0 (64 + 56 * ePhnum) hdrBytes) t.toSliceTree) = true)
    (hcheck : t.checkAll ePhnum hdrBytes pl = true)
    (hnosvc : sliceTreeNoSvc t = true)
    (hranges : ranges = t.toFrozenRanges pl := by rfl) :
    (∀ a, inFrozenRanges ranges a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false) ∧
    NoSvcInMem (maskMem s.mem (inFrozenRanges ranges)) ∧
    (∀ m : Memory,
      (∀ a, inFrozenRanges ranges a = true → m.cells a = s.mem.cells a) →
      memPool m (inFrozenRanges ranges) ⊢ |==> t.loadedCtx pl) := by
  subst hranges
  have hmatch := checkSliceTree_sound hsliceTree
  have hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum) := by
    simpa only [List.drop_zero] using hmatch.1.2
  obtain ⟨hinv, hcarve⟩ :=
    tree_invariants_of_checks hparse hload hkf hhdr t hmatch.2 hcheck hnosvc
  have hfrozen : ∀ a, inFrozenRanges (t.toFrozenRanges pl) a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false := by
    intro a ha
    obtain ⟨r, hr_mem, hlo, hhi⟩ := (inFrozenRanges_eq_true_iff _ a).mp ha
    obtain ⟨_, hperm, _⟩ := hinv r hr_mem
    have hi : a.toNat - r.vaddr.toNat < r.len := by omega
    obtain ⟨hp, hnlf⟩ := hperm (a.toNat - r.vaddr.toNat) hi
    rw [add_sub_toNat_eq hlo] at hp hnlf
    cases hrx : r.isRx
    · simp only [hrx, Bool.false_eq_true, ↓reduceIte] at hp
      exact ⟨Or.inr hp, hnlf⟩
    · simp only [hrx, ↓reduceIte] at hp
      exact ⟨Or.inl hp, hnlf⟩
  have hns : NoSvcInMem (maskMem s.mem (inFrozenRanges (t.toFrozenRanges pl))) := by
    intro pc halign_and hce
    have halign : pc.toNat % 4 = 0 := (bv64_and3_eq_zero_iff pc).mp halign_and
    simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true] at hce
    obtain ⟨hx0, _, _, _⟩ := hce
    have hpc_in : inFrozenRanges (t.toFrozenRanges pl) pc = true := by
      cases hf : inFrozenRanges (t.toFrozenRanges pl) pc with
      | true => rfl
      | false =>
        rw [maskMem_perm_of_not_mem hf] at hx0
        exact False.elim (Bool.false_ne_true hx0)
    obtain ⟨r, hr_mem, hlo, hhi⟩ := (inFrozenRanges_eq_true_iff _ pc).mp hpc_in
    obtain ⟨hnoWrap, hperm, hsvc⟩ := hinv r hr_mem
    have hrx : r.isRx = true := by
      cases hrb : r.isRx with
      | true => rfl
      | false =>
        have hi : pc.toNat - r.vaddr.toNat < r.len := by omega
        have hp := (hperm (pc.toNat - r.vaddr.toNat) hi).1
        simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hp
        rw [add_sub_toNat_eq hlo] at hp
        rw [maskMem_perm_of_mem hpc_in, hp] at hx0
        exact False.elim (Bool.false_ne_true hx0)
    obtain ⟨hv4, hlen4, hne_svc⟩ := hsvc hrx
    let off := pc.toNat - r.vaddr.toNat
    have hoff4 : off % 4 = 0 := by omega
    have hoff_lt : off + 4 ≤ r.len := by omega
    have hpc_eq : r.vaddr + BitVec.ofNat 64 off = pc := add_sub_toNat_eq hlo
    have hbyte_in : ∀ k : Nat, k < 4 →
        inFrozenRanges (t.toFrozenRanges pl) (pc + BitVec.ofNat 64 k) = true := by
      intro k hk
      apply (inFrozenRanges_eq_true_iff _ _).mpr
      refine ⟨r, hr_mem, ?_⟩
      have hpc_lt := pc.isLt
      have htoNat : (pc + BitVec.ofNat 64 k).toNat = pc.toNat + k := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hread_eq :
        (maskMem s.mem (inFrozenRanges (t.toFrozenRanges pl))).read32 pc =
          s.mem.read32 pc := by
      let d : BitVec 64 → Bool := inFrozenRanges (t.toFrozenRanges pl)
      have hr0 : (maskMem s.mem d).read8 (pc + 0#64) = s.mem.read8 (pc + 0#64) :=
        maskMem_read8_of_mem (dom := d) (hbyte_in 0 (by decide))
      have hr1 : (maskMem s.mem d).read8 (pc + 1#64) = s.mem.read8 (pc + 1#64) :=
        maskMem_read8_of_mem (dom := d) (hbyte_in 1 (by decide))
      have hr2 : (maskMem s.mem d).read8 (pc + 2#64) = s.mem.read8 (pc + 2#64) :=
        maskMem_read8_of_mem (dom := d) (hbyte_in 2 (by decide))
      have hr3 : (maskMem s.mem d).read8 (pc + 3#64) = s.mem.read8 (pc + 3#64) :=
        maskMem_read8_of_mem (dom := d) (hbyte_in 3 (by decide))
      dsimp only [d] at hr0 hr1 hr2 hr3
      simp only [Mem.read32, hr0, hr1, hr2, hr3]
    rw [hread_eq, ← hpc_eq]
    exact hne_svc off hoff4 hoff_lt
  refine ⟨hfrozen, hns, ?_⟩
  intro m hm
  have hm_frz : ∀ a, inFrozenRanges (t.toFrozenRanges pl) a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false := by
    intro a ha
    have hc := hm a ha
    obtain ⟨hp, hnlf⟩ := hfrozen a ha
    exact ⟨by simp only [Mem.perm, hc]; exact hp, by simp only [Mem.isLazyFree, hc]; exact hnlf⟩
  exact Entails.trans (hcarve m (inFrozenRanges (t.toFrozenRanges pl)) hm_frz (fun _ h => h) hm)
    (bupd_intro _)

/-- Convenience corollary specializing `carveTree_sound`'s `memPool` entailment to
    `maskMem s.mem keepDom` whenever `frozenDom ⊆ keepDom`. -/
theorem carveTree_masked_carve
    {s : State} {frozenDom keepDom : BitVec 64 → Bool} {ctx : SepProp}
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s.mem.cells a) →
      memPool m frozenDom ⊢ |==> ctx)
    (hsub : ∀ a, frozenDom a = true → keepDom a = true) :
    memPool (maskMem s.mem keepDom) frozenDom ⊢ |==> ctx :=
  hctx (maskMem s.mem keepDom) (fun _ ha => maskMem_cells_of_mem (hsub _ ha))

/-- Lift an entailment `A ⊢ B` through a carved `memPool` context producer. -/
theorem carveTree_ctx_mono
    {s : State} {frozenDom : BitVec 64 → Bool} {A B : SepProp}
    (hctx : ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s.mem.cells a) →
      memPool m frozenDom ⊢ |==> A)
    (hAB : A ⊢ B) :
    ∀ m : Memory,
      (∀ a, frozenDom a = true → m.cells a = s.mem.cells a) →
      memPool m frozenDom ⊢ |==> B :=
  fun m hm => Entails.trans (hctx m hm) (bupd_mono hAB)

/-! ### `O(depth)` Persistent Context Projection & Alias Helpers -/

/-- Duplicate a persistent context `ctx` across two derived sub-contexts `A` and `B`. -/
theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

/-- Project left through a separating conjunction (`O(1)` proof term). -/
theorem proj_l {A B C : SepProp} (h : A ⊢ C) : A ∗ B ⊢ C :=
  Entails.trans (sepConj_elim_left A B) h

/-- Project right through a separating conjunction (`O(1)` proof term). -/
theorem proj_r {A B C : SepProp} (h : B ⊢ C) : A ∗ B ⊢ C :=
  Entails.trans (sepConj_elim_right A B) h

private theorem dataAtomRealizesBytes_eq_noRelocs {sec prim : ObjDataAtom} {pl : LinkPlacement}
    {base : BitVec 64} (hsize : sec.size = prim.size)
    (hrel1 : prim.relocs = []) (hrel2 : sec.relocs = []) :
    ∀ (fuel off : Nat) (aRest sRest : List (BitVec 8)),
      AtomSep.ObjLink.dataAtomRealizesBytes sec pl base fuel off aRest sRest =
        AtomSep.ObjLink.dataAtomRealizesBytes prim pl base fuel off aRest sRest
  | 0, off, _, _ => by simp [AtomSep.ObjLink.dataAtomRealizesBytes, hsize]
  | fuel + 1, off, aRest, sRest => by
    unfold AtomSep.ObjLink.dataAtomRealizesBytes
    rw [hsize]
    split
    · rfl
    · have hr1 : AtomSep.ObjLink.relocSiteAt prim.relocs off = none := by rw [hrel1]; rfl
      have hr2 : AtomSep.ObjLink.relocSiteAt sec.relocs off = none := by rw [hrel2]; rfl
      rw [hr1, hr2]
      dsimp only
      rw [dataAtomRealizesBytes_eq_noRelocs hsize hrel1 hrel2 fuel (off + 1) aRest.tail sRest.tail]

/-- Transfer `RODataAtomLoaded` between two relocation-free read-only atoms placed at the same
    address (such as merged read-only constant-pool aliases). -/
theorem roDataAtomLoaded_of_eq_addr {pl : LinkPlacement} {sec prim : ObjDataAtom}
    (haddr : pl.atomAddr sec.id = pl.atomAddr prim.id)
    (halign : sec.align = prim.align := by rfl)
    (hsize : sec.size = prim.size := by rfl)
    (hbytes : sec.bytes = prim.bytes := by rfl)
    (hrel1 : prim.relocs = [] := by rfl)
    (hrel2 : sec.relocs = [] := by rfl) :
    RODataAtomLoaded prim pl ⊢ RODataAtomLoaded sec pl := by
  unfold RODataAtomLoaded
  refine AtomSep.sepExists_elim fun sl => ?_
  refine AtomSep.pure_sepConj_elim_left fun hreal => ?_
  have hreal' : dataAtomRealizesSlice sec pl sl = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    dsimp only at hreal ⊢
    rw [haddr, halign, hsize, hbytes,
      dataAtomRealizesBytes_eq_noRelocs hsize hrel1 hrel2 prim.size 0 prim.bytes sl]
    exact hreal
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal' Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice sec pl s = true⌝ ∗
      ptsTo (pl.atomAddr sec.id) .discarded s) sl)

/-! ### Fast Byte-Trie Helpers for Generated `LinkPlacement` Lookups -/

/-- Drop 4 elements from a `List UInt8` via direct `List.casesOn` (zero `Nat` counters). -/
@[expose] def plD4 (bs : List UInt8) : List UInt8 :=
  List.casesOn bs [] fun _ bs1 =>
  List.casesOn bs1 [] fun _ bs2 =>
  List.casesOn bs2 [] fun _ bs3 =>
  List.casesOn bs3 [] fun _ bs4 => bs4

/-- Drop 16 elements from a `List UInt8` in four `plD4` steps. -/
@[expose] def plD16 (bs : List UInt8) : List UInt8 :=
  plD4 (plD4 (plD4 (plD4 bs)))

/-- First byte code (`0` if empty, `b + 1` otherwise) for radix-trie branching. -/
@[expose] def plHcode (bs : List UInt8) : Nat :=
  List.casesOn bs 0 fun b _ => Nat.succ b.toBitVec.toFin.val

/-- Force `n : Nat` to WHNF before passing to `k`, preventing call-by-name thunk duplication. -/
@[expose] def plWithNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) fun m => k (Nat.succ m)

/-- Force `bs : List UInt8` to WHNF before passing to `k`. -/
@[expose] def plWithU8 {α : Type} (bs : List UInt8) (k : List UInt8 → α) : α :=
  List.casesOn bs (k []) fun b rest => k (b :: rest)

/-- Exact equality check between a `List UInt8` and a literal `List Nat` of byte codes. -/
@[expose] def plEqBytes : List UInt8 → List Nat → Bool
  | [], [] => true
  | b :: bs, c :: cs => bif Nat.beq b.toBitVec.toFin.val c then plEqBytes bs cs else false
  | _, _ => false

/-- Match a literal byte-code prefix and invoke `k` on the remaining suffix (or return `d`). -/
@[expose] def plMatchPfx {α : Type} : List UInt8 → List Nat → (List UInt8 → α) → α → α
  | bs, [], k, _ => k bs
  | [], _ :: _, _, d => d
  | b :: bs, c :: cs, k, d =>
    bif Nat.beq b.toBitVec.toFin.val c then plMatchPfx bs cs k d else d

theorem plD4_eq_drop (bs : List UInt8) : plD4 bs = bs.drop 4 := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

theorem plD16_eq_drop (bs : List UInt8) : plD16 bs = bs.drop 16 := by
  simp only [plD16, plD4_eq_drop, List.drop_drop]

theorem plHcode_eq (bs : List UInt8) :
    plHcode bs = match bs with | [] => 0 | b :: _ => b.toNat + 1 := by
  cases bs <;> rfl

@[simp] theorem plWithNat_eq {α : Type} (n : Nat) (k : Nat → α) : plWithNat n k = k n := by
  cases n <;> rfl

@[simp] theorem plWithU8_eq {α : Type} (bs : List UInt8) (k : List UInt8 → α) :
    plWithU8 bs k = k bs := by
  cases bs <;> rfl

theorem plEqBytes_eq_true_iff : ∀ (bs : List UInt8) (cs : List Nat),
    plEqBytes bs cs = true ↔ bs.map UInt8.toNat = cs
  | [], [] => by simp [plEqBytes]
  | [], _ :: _ => by simp [plEqBytes]
  | _ :: _, [] => by simp [plEqBytes]
  | b :: bs, c :: cs => by
    unfold plEqBytes
    cases hbc : Nat.beq b.toBitVec.toFin.val c with
    | false =>
      have hne : b.toNat ≠ c := fun h => by
        change b.toBitVec.toFin.val = c at h
        rw [h, Nat.beq_refl] at hbc; cases hbc
      simp [hne]
    | true =>
      have heq : b.toNat = c := Nat.eq_of_beq_eq_true hbc
      simp [heq, plEqBytes_eq_true_iff bs cs]

theorem plMatchPfx_eq {α : Type} :
    ∀ (bs : List UInt8) (pfx : List Nat) (k : List UInt8 → α) (d : α),
      plMatchPfx bs pfx k d =
        if (bs.take pfx.length).map UInt8.toNat = pfx then
          k (bs.drop pfx.length)
        else d
  | bs, [], k, _ => by simp [plMatchPfx]
  | [], _ :: _, _, _ => by simp [plMatchPfx]
  | b :: bs, c :: cs, k, d => by
    unfold plMatchPfx
    simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.drop_succ_cons,
      List.cons.injEq]
    cases hbc : Nat.beq b.toBitVec.toFin.val c with
    | false =>
      have hne : b.toNat ≠ c := fun h => by
        change b.toBitVec.toFin.val = c at h
        rw [h, Nat.beq_refl] at hbc; cases hbc
      simp [hne]
    | true =>
      have heq : b.toNat = c := Nat.eq_of_beq_eq_true hbc
      simp [heq, plMatchPfx_eq bs cs k d]

end ProofLib.Arm64.FastExec

end
