/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Linux.Effects
public import Arm64.Trusted.Syscalls
public import Specs.Dsl.Ct

/-!
# Mechanized `linuxSvcEffects ↔ Syscall.standard` Soundness Proofs (`ProofLib.Testing.Effects.SyscallEffectsSoundness`)

Audits and mechanically links `Arm64.linuxSvcEffects` (`Arm64.Trusted.Linux.Effects`) and
`Specs.Dsl.AllocQuery` (`Specs.Dsl.Ct`) directly to `Arm64.Syscall.standard`
(`Arm64.Trusted.Syscalls`) across all 32 modeled Linux AArch64 syscalls (and all unmodeled
syscall numbers):
1. **Non-VM write-footprint completeness** (`syscall_standard_nonVm_write_footprint`,
   `evalSvcRel_standard_nonVm_write_footprint`): for every non-VM syscall (all 26 non-VM modeled
   syscalls plus unmodeled numbers) whose `linuxSvcEffects` is `.varTime`-free
   (`(ctTrace? _).isSome = true`), every modified memory cell (`s'.mem.cells a ≠ s.mem.cells a`)
   lies inside some `Effect.memWrite ea n ∈ linuxSvcEffects s s'`.
2. **VM syscall memory-range & `.svcObs` completeness** (`syscall_standard_vm_footprint_and_svcObs`):
   for all 6 VM syscalls (`brk`, `munmap`, `mremap`, `mmap`, `mprotect`, `madvise`), every modified
   cell lies in the exact page-aligned address/length range determined by the arguments and return
   value recorded in `.svcObs` (and `mprotect` preserves `read8` everywhere).
3. **Memory read-footprint completeness** (`syscall_standard_nonVm_read_footprint`,
   `syscall_standard_vm_read_footprint`): if two memories share permissions and `metaReadable`
   (`SameMemPerms`, plus `isAnon` for VM syscalls) and agree on every byte in
   `InReadFootprint (linuxSvcEffects s s')`, then `Syscall.standard` admits the exact same
   non-memory post-state (`regs`, `vregs`, `sp`, `pc`, `pstate`, `fpsr`, `dit`, `status`,
   `tpidrEl0`, `exclFails`, `os`).
4. **Register/argument observability & `ctEffect?` soundness**
   (`ctTraceEquiv_linuxSvcEffects_same_nr_status_ret_and_args`,
   `syscall_standard_determined_by_read_args`, `syscall_standard_ctTraceEquiv_args_complete`,
   `ctEffect?_non_write_eq`, `ctEffect?_write_erases_secret_bytes`, `ctEffectEquiv_write_iff`,
   `ctTraceEquiv_openat_same_path`): across all 32 modeled Linux syscalls (including `sigaltstack`
   `s.sp`), `ctTraceEquiv` on `linuxSvcEffects` determines the exact syscall handler arguments and
   enabled `SyscallResult` set; `ctEffect?` erases secret payload bytes on `write`/`writev` while
   retaining lengths, paths, pointers, and return codes.
5. **`AllocQuery` adequacy & regression witnesses**
   (`allocQuery_enabled_outcomes_sufficient`, `sigaltstack_exposes_sp`,
   `allocQuery_mremap_masks_unused_x4_x5`, `allocQuery_and_svcObs_mask_unused_x4_anon_mmap`,
   `sigaltstack_ignores_padding_bytes`, `rt_sigprocmask_signaled_records_mem_and_fails_closed`):
   proves `AllocQuery` captures every field affecting `AllocOutcome` enabledness in
   `execMmapRel`/`execMremapRel` while masking unused scratch registers, and verifies exact
   observability on `sigaltstack` and signaled `rt_sigprocmask`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.SyscallEffectsSoundness

open Arm64

/-! ## 1. Footprint Predicates, `ctTrace?` Helpers, & Memory Primitives -/

/-- Address `a` lies in the wrapping `n`-byte span `[ea, ea + n)`. -/
def InSpan (ea : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  ∃ i : Nat, i < n ∧ a = ea + BitVec.ofNat 64 i

/-- Address `a` is covered by some `.memWrite ea n` event in `effs`. -/
def InWriteFootprint (effs : List Effect) (a : BitVec 64) : Prop :=
  ∃ ea n, Effect.memWrite ea n ∈ effs ∧ InSpan ea n a

/-- Address `a` is covered by some `.memRead ea n` event in `effs`. -/
def InReadFootprint (effs : List Effect) (a : BitVec 64) : Prop :=
  ∃ ea n, Effect.memRead ea n ∈ effs ∧ InSpan ea n a

/-- Two memories have identical per-byte permissions and `metaReadable` flags. -/
def SameMemPerms (m₁ m₂ : Memory) : Prop :=
  (∀ a, m₁.perm a = m₂.perm a) ∧ (∀ a, m₁.metaReadable a = m₂.metaReadable a)

/-- Two memories have identical per-byte permissions, `metaReadable`, and `isAnon` flags. -/
def SameVmPerms (m₁ m₂ : Memory) : Prop :=
  SameMemPerms m₁ m₂ ∧ (∀ a, m₁.isAnon a = m₂.isAnon a)

/-- Two states agree on all non-memory fields. -/
def SameNonMem (s₁ s₂ : State) : Prop :=
  s₁.regs = s₂.regs ∧ s₁.vregs = s₂.vregs ∧ s₁.sp = s₂.sp ∧ s₁.pc = s₂.pc ∧
  s₁.pstate = s₂.pstate ∧ s₁.fpsr = s₂.fpsr ∧ s₁.dit = s₂.dit ∧
  s₁.status = s₂.status ∧ s₁.tpidrEl0 = s₂.tpidrEl0 ∧
  s₁.exclFails = s₂.exclFails ∧ s₁.os = s₂.os

/-- True when `nr` is one of the 6 virtual-memory syscalls (`brk`, `munmap`, `mremap`, `mmap`,
    `mprotect`, `madvise`). -/
def isVmSyscall (nr : BitVec 64) : Bool :=
  nr == SYS_BRK || nr == SYS_MUNMAP || nr == SYS_MREMAP ||
  nr == SYS_MMAP || nr == SYS_MPROTECT || nr == SYS_MADVISE

theorem ctEffect?_eq_none_iff {e : Effect} :
    ctEffect? e = none ↔ e = .varTime := by
  cases e with
  | varTime => simp [ctEffect?]
  | syscall ev =>
    cases ev with
    | write fd data ret =>
      cases data <;> simp [ctEffect?]
    | _ => simp [ctEffect?]
  | _ => simp [ctEffect?]

theorem ctTrace?_isSome_iff_not_mem_varTime (effs : List Effect) :
    (ctTrace? effs).isSome = true ↔ Effect.varTime ∉ effs := by
  induction effs with
  | nil => simp [ctTrace?]
  | cons e es ih =>
    simp only [ctTrace?, List.mapM_cons] at ih ⊢
    cases he : ctEffect? e with
    | none =>
      have hv : e = Effect.varTime := ctEffect?_eq_none_iff.mp he
      subst hv
      simp
    | some e' =>
      have hne : e ≠ Effect.varTime := fun hv => by rw [hv] at he; simp [ctEffect?] at he
      cases hm : es.mapM ctEffect? with
      | none =>
        have hmem : Effect.varTime ∈ es :=
          Classical.byContradiction fun hnot => by
            have hsome := ih.mpr hnot
            rw [hm] at hsome
            cases hsome
        simp [List.mem_cons, hmem]
      | some es' =>
        have hnot : Effect.varTime ∉ es := ih.mp (by rw [hm]; rfl)
        simp [List.mem_cons, hne.symm, hnot]

theorem ctTraceEquiv_not_mem_varTime {tr₁ tr₂ : List Effect} (h : ctTraceEquiv tr₁ tr₂) :
    Effect.varTime ∉ tr₁ ∧ Effect.varTime ∉ tr₂ := by
  rcases h with ⟨t, h1, h2⟩
  exact ⟨(ctTrace?_isSome_iff_not_mem_varTime tr₁).mp (by rw [h1]; rfl),
         (ctTrace?_isSome_iff_not_mem_varTime tr₂).mp (by rw [h2]; rfl)⟩

theorem inSpan_of_sub_lt {base a : BitVec 64} {len : Nat}
    (h : (a - base).toNat < len) : InSpan base len a := by
  refine ⟨(a - base).toNat, h, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  have h1 := a.isLt
  have h2 := base.isLt
  omega

private theorem inSpan_mono {ea a : BitVec 64} {m n : Nat} (hle : m ≤ n)
    (h : InSpan ea m a) : InSpan ea n a := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, by omega, rfl⟩

private theorem inSpan_shift {ea a : BitVec 64} {off m n : Nat} (hle : off + m ≤ n)
    (h : InSpan (ea + BitVec.ofNat 64 off) m a) : InSpan ea n a := by
  rcases h with ⟨i, hi, rfl⟩
  refine ⟨off + i, by omega, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ite_of_pos {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_of_neg {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem write8_cells_ne (m : Memory) (ea a : BitVec 64) (v : BitVec 8)
    (hne : a ≠ ea) : (m.write8 ea v).cells a = m.cells a := by
  simp [AsmCore.Mem.write8, hne]

private theorem writeBytes_cells_outside (m : Memory) (ea a : BitVec 64) (bs : List (BitVec 8))
    (h : ¬ InSpan ea bs.length a) : (m.writeBytes ea bs).cells a = m.cells a := by
  induction bs generalizing m ea with
  | nil => rfl
  | cons b rest ih =>
    have hne : a ≠ ea := fun heq => h ⟨0, by simp, by simpa using heq⟩
    have hrest : ¬ InSpan (ea + 1#64) rest.length a := fun ⟨i, hi, heq⟩ => by
      apply h
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    simp only [AsmCore.Mem.writeBytes]
    rw [ih (m.write8 ea b) (ea + 1#64) hrest, write8_cells_ne m ea a b hne]

private theorem writeBytes_cells_diff_inSpan {m : Memory} {ea a : BitVec 64} {bs : List (BitVec 8)}
    (hdiff : (m.writeBytes ea bs).cells a ≠ m.cells a) : InSpan ea bs.length a :=
  Classical.byContradiction fun hnot => hdiff (writeBytes_cells_outside m ea a bs hnot)

private theorem allPerm_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (p : Option Perm → Bool) (addr : BitVec 64) (n : Nat) :
    m₁.allPerm p addr n = m₂.allPerm p addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.allPerm, hp.1 addr, ih (addr + 1#64)]

private theorem allMetaReadable_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (addr : BitVec 64) (n : Nat) :
    m₁.allMetaReadable addr n = m₂.allMetaReadable addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.allMetaReadable, hp.2 addr, ih (addr + 1#64)]

private theorem canRead_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (addr : BitVec 64) (n : Nat) :
    m₁.canRead addr n = m₂.canRead addr n := by
  simp only [AsmCore.Mem.canRead, allPerm_eq_of_samePerms hp, allMetaReadable_eq_of_samePerms hp]

private theorem canWrite_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (addr : BitVec 64) (n : Nat) :
    m₁.canWrite addr n = m₂.canWrite addr n := by
  simp only [AsmCore.Mem.canWrite, allPerm_eq_of_samePerms hp]

private theorem canMap_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (addr : BitVec 64) (n : Nat) :
    m₁.canMap addr n = m₂.canMap addr n := by
  simp only [AsmCore.Mem.canMap, allPerm_eq_of_samePerms hp]

private theorem countPerm_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (p : Option Perm → Bool) (addr : BitVec 64) (n : Nat) :
    m₁.countPerm p addr n = m₂.countPerm p addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.countPerm, hp.1 addr, ih (addr + 1#64)]

private theorem countRw_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (addr : BitVec 64) (n : Nat) :
    m₁.countRw addr n = m₂.countRw addr n :=
  countPerm_eq_of_samePerms hp _ addr n

private theorem allAnon_eq_of_sameVmPerms {m₁ m₂ : Memory} (hp : SameVmPerms m₁ m₂)
    (addr : BitVec 64) (n : Nat) :
    m₁.allAnon addr n = m₂.allAnon addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.allAnon, hp.2 addr, ih (addr + 1#64)]

private theorem unmapNonFrozen_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (base : BitVec 64) (len : Nat) :
    SameMemPerms (m₁.unmapNonFrozen base len) (m₂.unmapNonFrozen base len) := by
  have hcells : ∀ a,
      ((m₁.unmapNonFrozen base len).cells a = none ∧ (m₂.unmapNonFrozen base len).cells a = none) ∨
      ((m₁.unmapNonFrozen base len).cells a = m₁.cells a ∧ (m₂.unmapNonFrozen base len).cells a = m₂.cells a) := by
    intro a
    by_cases hcond : ((a - base).toNat < len && !(m₁.perm a).frozen) = true
    · have hcond2 : ((a - base).toNat < len && !(m₂.perm a).frozen) = true := by
        rwa [← hp.1 a]
      left
      exact ⟨by dsimp only [AsmCore.Mem.unmapNonFrozen]; rw [ite_of_pos hcond],
             by dsimp only [AsmCore.Mem.unmapNonFrozen]; rw [ite_of_pos hcond2]⟩
    · have hcond2 : ¬ ((a - base).toNat < len && !(m₂.perm a).frozen) = true := by
        rwa [← hp.1 a]
      right
      exact ⟨by dsimp only [AsmCore.Mem.unmapNonFrozen]; rw [ite_of_neg hcond],
             by dsimp only [AsmCore.Mem.unmapNonFrozen]; rw [ite_of_neg hcond2]⟩
  constructor <;> intro a
  · rcases hcells a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [AsmCore.Mem.perm, h1, h2]
    · simp only [AsmCore.Mem.perm, h1, h2]; exact hp.1 a
  · rcases hcells a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [AsmCore.Mem.metaReadable, h1, h2]
    · simp only [AsmCore.Mem.metaReadable, h1, h2]; exact hp.2 a

private theorem write8_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (ea : BitVec 64) (v : BitVec 8) :
    SameMemPerms (m₁.write8 ea v) (m₂.write8 ea v) := by
  constructor <;> intro a
  · by_cases heq : a = ea
    · subst heq
      have hpa := hp.1 a
      simp only [AsmCore.Mem.perm, AsmCore.Mem.write8, ↓reduceIte] at hpa ⊢
      cases h1 : m₁.cells a with
      | none =>
        cases h2 : m₂.cells a with
        | none => rfl
        | some c2 => rcases c2 with ⟨p2, b2⟩; cases p2 <;> simp [h1, h2] at hpa ⊢
      | some c1 =>
        rcases c1 with ⟨p1, b1⟩
        cases h2 : m₂.cells a with
        | none => cases p1 <;> simp [h1, h2] at hpa ⊢
        | some c2 =>
          rcases c2 with ⟨p2, b2⟩
          cases p1 <;> cases p2 <;> simp [h1, h2] at hpa ⊢
          exact hpa
    · simp only [AsmCore.Mem.perm, AsmCore.Mem.write8, heq, ↓reduceIte]
      exact hp.1 a
  · by_cases heq : a = ea
    · subst heq
      have hpa := hp.1 a
      simp only [AsmCore.Mem.metaReadable, AsmCore.Mem.perm, AsmCore.Mem.write8, ↓reduceIte] at hpa ⊢
      cases h1 : m₁.cells a with
      | none =>
        cases h2 : m₂.cells a with
        | none => rfl
        | some c2 => rcases c2 with ⟨p2, b2⟩; cases p2 <;> simp [h1, h2] at hpa ⊢
      | some c1 =>
        rcases c1 with ⟨p1, b1⟩
        cases h2 : m₂.cells a with
        | none => cases p1 <;> simp [h1, h2] at hpa ⊢
        | some c2 =>
          rcases c2 with ⟨p2, b2⟩
          cases p1 <;> cases p2 <;> simp [h1, h2, AsmCore.VmMeta.onWrite, AsmCore.VmMeta.readable] at hpa ⊢
    · simp only [AsmCore.Mem.metaReadable, AsmCore.Mem.write8, heq, ↓reduceIte]
      exact hp.2 a

private theorem writeBytes_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (ea : BitVec 64) (bs : List (BitVec 8)) :
    SameMemPerms (m₁.writeBytes ea bs) (m₂.writeBytes ea bs) := by
  induction bs generalizing m₁ m₂ ea with
  | nil => exact hp
  | cons b rest ih =>
    exact ih (write8_samePerms hp ea b) (ea + 1#64)

private theorem readBytes_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64} {n : Nat}
    (hag : ∀ a, InSpan ea n a → m₁.read8 a = m₂.read8 a) :
    m₁.readBytes ea n = m₂.readBytes ea n := by
  induction n generalizing ea with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.readBytes]
    congr 1
    · exact hag ea ⟨0, by omega, by simp⟩
    · apply ih
      intro a ⟨i, hi, heq⟩
      apply hag a ⟨i + 1, by omega, ?_⟩
      rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

private theorem read32_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64}
    (hag : ∀ a, InSpan ea 4 a → m₁.read8 a = m₂.read8 a) :
    m₁.read32 ea = m₂.read32 ea := by
  simp only [AsmCore.Mem.read32]
  rw [hag _ ⟨0, by omega, rfl⟩, hag _ ⟨1, by omega, rfl⟩,
      hag _ ⟨2, by omega, rfl⟩, hag _ ⟨3, by omega, rfl⟩]

private theorem read64_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64}
    (hag : ∀ a, InSpan ea 8 a → m₁.read8 a = m₂.read8 a) :
    m₁.read64 ea = m₂.read64 ea := by
  simp only [AsmCore.Mem.read64]
  rw [hag _ ⟨0, by omega, rfl⟩, hag _ ⟨1, by omega, rfl⟩,
      hag _ ⟨2, by omega, rfl⟩, hag _ ⟨3, by omega, rfl⟩,
      hag _ ⟨4, by omega, rfl⟩, hag _ ⟨5, by omega, rfl⟩,
      hag _ ⟨6, by omega, rfl⟩, hag _ ⟨7, by omega, rfl⟩]

private theorem canRead_implies_allPerm_r {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : m.canRead addr n = true) : m.allPerm (·.r) addr n = true := by
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at h
  exact h.1

private theorem canRead_one_implies_perm_r {m : Memory} {addr : BitVec 64}
    (h : m.canRead addr 1 = true) : (m.perm addr).r = true := by
  have hr := canRead_implies_allPerm_r h
  simp only [AsmCore.Mem.allPerm, Bool.and_true] at hr
  exact hr

/-! ## 2. Encoder Length, `applySyscallResult`, & `wrapSvcState` Helpers -/

private theorem leBytes32_length (v : BitVec 32) : (leBytes32 v).length = 4 := rfl
private theorem leBytes64_length (v : BitVec 64) : (leBytes64 v).length = 8 := rfl

private theorem encodeGenericStat_length (e : FsEntry) :
    (AsmCore.encodeGenericStat e).length = 128 := by
  cases e <;> simp [AsmCore.encodeGenericStat, leBytes64, leBytes32]

private theorem encodeTimespec_length (ts : Timespec) : (encodeTimespec ts).length = 16 := by
  simp [encodeTimespec, leBytes64]

private theorem sigAltStack_toBytes_length (sas : SigAltStack) (sp : BitVec 64) :
    (sas.toBytes sp).length = 24 := by
  simp [SigAltStack.toBytes, AsmCore.SigAltStack.toBytes, leBytes64, leBytes32]

private theorem sigAction_toBytes_length (sa : SigAction) :
    sa.toBytes.length = 32 := by
  simp [SigAction.toBytes, AsmCore.SigAction.toBytes, leBytes64]

private theorem flatMap_leBytes64_length (ws : List (BitVec 64)) :
    (ws.flatMap leBytes64).length = 8 * ws.length := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
    simp [List.flatMap_cons, leBytes64, ih]
    omega

private theorem encodeSchedAffinityMask_length (nrCpuIds : Nat) (words : List (BitVec 64))
    (numWords : Nat) :
    (encodeSchedAffinityMask nrCpuIds words numWords).length = 8 * numWords := by
  unfold AsmCore.encodeSchedAffinityMask
  dsimp only
  rw [flatMap_leBytes64_length]
  split
  · split
    · rename_i heq
      have hlen : numWords = 0 := by
        have := congrArg List.length heq
        simpa using this
      simp [hlen]
    · rename_i w0 ws heq
      have hlen := congrArg List.length heq
      simp at hlen
      simp [← hlen]
  · simp

private theorem applySyscallResult_retVal_x0 (s : State) (m : Memory) (os : LinuxOsState)
    (ret : BitVec 64) :
    (applySyscallResult s (AsmCore.SyscallResult.retVal m os ret)).readReg64 Reg.x0 = ret := by
  simp [AsmCore.SyscallResult.retVal, CpuState.readReg64, RegFile.read, RegFile.write]

private theorem applySyscallResult_sameNonMem {s : State} {m₂ : Memory}
    {r₁ r₂ : SyscallResult}
    (hos : r₁.os = r₂.os) (hst : r₁.status = r₂.status)
    (hret : r₁.ret = r₂.ret) (hwr : r₁.writeRet = r₂.writeRet)
    (hap : r₁.advancePc = r₂.advancePc) :
    SameNonMem (applySyscallResult s r₁) (applySyscallResult (s.setMem m₂) r₂) := by
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, hos⟩
  · simp [CpuState.setMem, hwr, hret]
  · simp [CpuState.setMem, hap]
  · simp [CpuState.setMem, hst]

theorem linuxSvcEffects_wrapSvcState (s sRaw : State) :
    linuxSvcEffects s (wrapSvcState s sRaw) = linuxSvcEffects s sRaw := by
  rfl

private theorem slt_ofNat_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).slt 0#64 = false := by
  rw [BitVec.slt]
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt : (BitVec.ofNat 64 n).toNat < 2 ^ 63 := by
      rw [BitVec.toNat_ofNat]; omega
    simp [BitVec.toNat_ofNat]
    omega
  simp [h1]

private theorem ofNat_toNat_of_lt {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hn

private theorem max_rw_count_lt_2_63 : MAX_RW_COUNT < 2 ^ 63 := by decide
private theorem max_rw_count_lt_2_64 : MAX_RW_COUNT < 2 ^ 64 := by decide

/-! ## 3. Logical Reader Alignment (`readCString`, `readIovecs`, `execIovLoop`) -/

private theorem readLogicalCStringAux_length_ge (m : Memory) (ptr : BitVec 64) (fuel : Nat)
    (acc : List Char) (path : String)
    (h : readLogicalCStringAux m ptr fuel acc = some path) :
    acc.length ≤ path.length := by
  induction fuel generalizing ptr acc with
  | zero => simp [readLogicalCStringAux] at h
  | succ k ih =>
    simp only [readLogicalCStringAux] at h
    split at h
    · cases h
    · split at h
      · cases h; simp
      · have hle := ih (ptr + 1#64) (Char.ofNat (m.read8 ptr).toNat :: acc) h
        simp at hle
        omega

private theorem readLogicalCStringAux_to_readCStringAux (m : Memory) (ptr : BitVec 64)
    (fuel : Nat) (acc : List Char) (path : String)
    (h : readLogicalCStringAux m ptr fuel acc = some path) :
    readCStringAux m ptr fuel acc = .ok path := by
  induction fuel generalizing ptr acc with
  | zero => simp [readLogicalCStringAux] at h
  | succ k ih =>
    simp only [readLogicalCStringAux] at h
    split at h
    · cases h
    · rename_i hcr
      have hcr' : m.canRead ptr 1 = true := by simpa using hcr
      have hpr : (m.perm ptr).r = true := canRead_one_implies_perm_r hcr'
      simp only [readCStringAux, AsmCore.readCStringAux, hpr, hcr', Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hb
        simp only [hb, ↓reduceIte]
        cases h; rfl
      · rename_i hb
        simp only [hb]
        exact ih (ptr + 1#64) (Char.ofNat (m.read8 ptr).toNat :: acc) h

private theorem readLogicalCStringAux_eq_of_agree {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (ptr : BitVec 64) (fuel : Nat) (acc : List Char) (path : String)
    (h : readLogicalCStringAux m₁ ptr fuel acc = some path)
    (hag : ∀ a, InSpan ptr (path.length - acc.length + 1) a → m₁.read8 a = m₂.read8 a) :
    readLogicalCStringAux m₂ ptr fuel acc = some path := by
  induction fuel generalizing ptr acc with
  | zero => simp [readLogicalCStringAux] at h
  | succ k ih =>
    simp only [readLogicalCStringAux] at h ⊢
    rw [← canRead_eq_of_samePerms hp]
    split at h
    · cases h
    · rename_i hcr
      simp only [hcr]
      have h0 : m₁.read8 ptr = m₂.read8 ptr := hag ptr ⟨0, by omega, by simp⟩
      rw [← h0]
      split at h
      · rename_i hb; simp only [hb, ↓reduceIte]; exact h
      · rename_i hb
        simp only [hb]
        have hge := readLogicalCStringAux_length_ge m₁ (ptr + 1#64) k
          (Char.ofNat (m₁.read8 ptr).toNat :: acc) path h
        simp only [List.length_cons] at hge
        apply ih (ptr + 1#64) (Char.ofNat (m₁.read8 ptr).toNat :: acc) h
        intro a ⟨i, hi, heq⟩
        apply hag a ⟨i + 1, by simp only [List.length_cons] at hi; omega, ?_⟩
        rw [heq, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

private theorem readLogicalIovecsAux_to_readIovecs (m : Memory) (os : LinuxOsState)
    (vec : BitVec 64) (n : Nat) (iovs : List (BitVec 64 × BitVec 64))
    (h : readLogicalIovecsAux m vec n = some iovs) :
    readIovecs m os vec n = .ok iovs := by
  induction n generalizing vec iovs with
  | zero =>
    simp [readLogicalIovecsAux] at h
    subst h
    rfl
  | succ k ih =>
    simp only [readLogicalIovecsAux] at h
    split at h
    · cases h
    · rename_i hcr
      have hcr' : m.canRead vec 16 = true := by simpa using hcr
      have hpr : m.allPerm (·.r) vec 16 = true := canRead_implies_allPerm_r hcr'
      split at h
      · cases h
      · rename_i hslt
        simp only [readIovecs, AsmCore.readIovecs, hpr, hcr', hslt, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        cases hrest : readLogicalIovecsAux m (vec + 16#64) k with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h
          subst h
          rw [ih (vec + 16#64) rest hrest]
          rfl

private theorem readLogicalIovecsAux_eq_of_agree {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (vec : BitVec 64) (n : Nat) (iovs : List (BitVec 64 × BitVec 64))
    (h : readLogicalIovecsAux m₁ vec n = some iovs)
    (hag : ∀ a, InSpan vec (16 * n) a → m₁.read8 a = m₂.read8 a) :
    readLogicalIovecsAux m₂ vec n = some iovs := by
  induction n generalizing vec iovs with
  | zero =>
    simp [readLogicalIovecsAux] at h ⊢
    exact h
  | succ k ih =>
    simp only [readLogicalIovecsAux] at h ⊢
    rw [← canRead_eq_of_samePerms hp]
    split at h
    · cases h
    · rename_i hcr
      simp only [hcr]
      have hbase : m₁.read64 vec = m₂.read64 vec :=
        read64_eq_of_agree (fun a ha => hag a (inSpan_mono (by omega) ha))
      have hlen : m₁.read64 (vec + 8#64) = m₂.read64 (vec + 8#64) :=
        read64_eq_of_agree (fun a ha => hag a (inSpan_shift (off := 8) (by omega) ha))
      rw [← hbase, ← hlen]
      split at h
      · cases h
      · rename_i hslt
        simp only [hslt]
        cases hrest : readLogicalIovecsAux m₁ (vec + 16#64) k with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h
          subst h
          have hrest2 := ih (vec + 16#64) rest hrest
            (fun a ha => hag a (inSpan_shift (off := 16) (by omega) ha))
          simp [hrest2]

/-! ## 4. Per-Syscall Write-Footprint & Read-Footprint Lemmas -/

private theorem execReadCommon_props_aux (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (useExplicitPos : Bool) (r : SyscallResult)
    (hr : r = AsmCore.execReadCommon arm64Abi args mem os useExplicitPos)
    (hrun : r.status = .Running) :
    (r.ret.slt 0#64 = true → r.mem = mem) ∧
    (r.ret.slt 0#64 = false →
      r.ret.toNat ≤ args.a2.toNat ∧ r.ret.toNat ≤ MAX_RW_COUNT ∧
      ∀ a, r.mem.cells a ≠ mem.cells a → r.ret.toNat > 0 ∧ InSpan args.a1 r.ret.toNat a) := by
  have hneg_branch : ∀ err : BitVec 64, err.slt 0#64 = true →
      r = AsmCore.SyscallResult.retVal mem os err →
      (r.ret.slt 0#64 = true → r.mem = mem) ∧
      (r.ret.slt 0#64 = false →
        r.ret.toNat ≤ args.a2.toNat ∧ r.ret.toNat ≤ MAX_RW_COUNT ∧
        ∀ a, r.mem.cells a ≠ mem.cells a → r.ret.toNat > 0 ∧ InSpan args.a1 r.ret.toNat a) := by
    intro err herr hreq; subst hreq
    exact ⟨fun _ => rfl, fun hf => by simp [AsmCore.SyscallResult.retVal, herr] at hf⟩
  have htrap_branch : ∀ msg : String, r = AsmCore.SyscallResult.trap mem os msg →
      (r.ret.slt 0#64 = true → r.mem = mem) ∧
      (r.ret.slt 0#64 = false →
        r.ret.toNat ≤ args.a2.toNat ∧ r.ret.toNat ≤ MAX_RW_COUNT ∧
        ∀ a, r.mem.cells a ≠ mem.cells a → r.ret.toNat > 0 ∧ InSpan args.a1 r.ret.toNat a) := by
    intro msg hreq; subst hreq; simp [AsmCore.SyscallResult.trap] at hrun
  unfold AsmCore.execReadCommon at hr
  dsimp only at hr
  by_cases h1 : (useExplicitPos && args.a3.slt 0#64) = true
  · rw [ite_of_pos h1] at hr; exact hneg_branch _ (by decide) hr
  · rw [ite_of_neg h1] at hr
    by_cases h2 : (args.a0.truncate 32).slt 0#32 = true
    · rw [ite_of_pos h2] at hr; exact hneg_branch _ (by decide) hr
    · rw [ite_of_neg h2] at hr
      cases hfd : os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
      | none =>
        rw [hfd] at hr; dsimp only at hr
        by_cases h3 : (decide ((args.a0.truncate 32).zeroExtend 64 < 3#64) &&
            !os.fs.isStdioClosed ((args.a0.truncate 32).zeroExtend 64)) = true
        · rw [ite_of_pos h3] at hr; exact htrap_branch _ hr
        · rw [ite_of_neg h3] at hr; exact hneg_branch _ (by decide) hr
      | some desc =>
        rw [hfd] at hr; dsimp only at hr
        by_cases hdir : (!useExplicitPos && desc.kind == .localDir) = true
        · rw [ite_of_pos hdir] at hr
          by_cases hcr : (!desc.accMode.canRead) = true
          · rw [ite_of_pos hcr] at hr; exact hneg_branch _ (by decide) hr
          · rw [ite_of_neg hcr] at hr
            by_cases hv : args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat
            · rw [ite_of_pos hv] at hr; exact hneg_branch _ (by decide) hr
            · rw [ite_of_neg hv] at hr
              by_cases hl : decide (desc.offset + args.a2.toNat > MAX_LFS_FILESIZE) = true
              · rw [ite_of_pos hl] at hr; exact hneg_branch _ (by decide) hr
              · rw [ite_of_neg hl] at hr; exact hneg_branch _ (by decide) hr
        · rw [ite_of_neg hdir] at hr
          by_cases hk : (!(desc.kind == .localFile || (!useExplicitPos && desc.kind == .stdio))) = true
          · rw [ite_of_pos hk] at hr; exact htrap_branch _ hr
          · rw [ite_of_neg hk] at hr
            by_cases hcr : (!desc.accMode.canRead) = true
            · rw [ite_of_pos hcr] at hr; exact hneg_branch _ (by decide) hr
            · rw [ite_of_neg hcr] at hr
              by_cases hv : decide (args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat) = true
              · rw [ite_of_pos hv] at hr; exact hneg_branch _ (by decide) hr
              · rw [ite_of_neg hv] at hr
                have hcopy_branch : ∀ (chunk : List (BitVec 8)) (os1 : LinuxOsState),
                    chunk.length ≤ min args.a2.toNat MAX_RW_COUNT →
                    r = (if mem.canWrite args.a1 chunk.length = true then
                      AsmCore.SyscallResult.retVal (mem.writeBytes args.a1 chunk) os1 (BitVec.ofNat 64 chunk.length)
                    else if (!mem.canWrite args.a1 1) = true then
                      AsmCore.SyscallResult.retVal mem os EFAULT_RET
                    else AsmCore.SyscallResult.trap mem os "unmodeled partial-fault short read") →
                    (r.ret.slt 0#64 = true → r.mem = mem) ∧
                    (r.ret.slt 0#64 = false →
                      r.ret.toNat ≤ args.a2.toNat ∧ r.ret.toNat ≤ MAX_RW_COUNT ∧
                      ∀ a, r.mem.cells a ≠ mem.cells a → r.ret.toNat > 0 ∧ InSpan args.a1 r.ret.toNat a) := by
                  intro chunk os1 hclen hrc
                  by_cases hcw1 : mem.canWrite args.a1 chunk.length = true
                  · rw [ite_of_pos hcw1] at hrc; subst hrc
                    have hclen_le_a2 : chunk.length ≤ args.a2.toNat := Nat.le_trans hclen (Nat.min_le_left _ _)
                    have hclen_le_max : chunk.length ≤ MAX_RW_COUNT := Nat.le_trans hclen (Nat.min_le_right _ _)
                    have hclen_lt63 : chunk.length < 2 ^ 63 := Nat.lt_of_le_of_lt hclen_le_max max_rw_count_lt_2_63
                    have hclen_lt64 : chunk.length < 2 ^ 64 := Nat.lt_of_le_of_lt hclen_le_max max_rw_count_lt_2_64
                    have hslt : (BitVec.ofNat 64 chunk.length).slt 0#64 = false := slt_ofNat_false_of_lt hclen_lt63
                    have htn : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := ofNat_toNat_of_lt hclen_lt64
                    constructor
                    · intro htrue; simp only [AsmCore.SyscallResult.retVal, hslt] at htrue; cases htrue
                    · intro _
                      simp only [AsmCore.SyscallResult.retVal, htn]
                      refine ⟨hclen_le_a2, hclen_le_max, fun a hdiff => ?_⟩
                      have hsp := writeBytes_cells_diff_inSpan hdiff
                      have hpos : chunk.length > 0 := by rcases hsp with ⟨i, hi, _⟩; omega
                      exact ⟨hpos, hsp⟩
                  · rw [ite_of_neg hcw1] at hrc
                    by_cases hcw2 : (!mem.canWrite args.a1 1) = true
                    · rw [ite_of_pos hcw2] at hrc; exact hneg_branch _ (by decide) hrc
                    · rw [ite_of_neg hcw2] at hrc; exact htrap_branch _ hrc
                by_cases hstd : (desc.kind == .stdio) = true
                · rw [ite_of_pos hstd] at hr
                  by_cases hemp : ((os.fs.stdin.drop os.fs.stdinPos).isEmpty &&
                      decide (min args.a2.toNat MAX_RW_COUNT > 0)) = true
                  · rw [ite_of_pos hemp] at hr
                    cases hq : os.fs.stdinQueue with
                    | cons nextChunk rest =>
                      rw [hq] at hr; dsimp only at hr
                      exact hcopy_branch _ _ (List.length_take_le _ _) hr
                    | nil =>
                      rw [hq] at hr; dsimp only at hr
                      by_cases hcw0 : mem.canWrite args.a1 0 = true
                      · rw [ite_of_pos hcw0] at hr; subst hr
                        exact ⟨fun h => by simp [AsmCore.SyscallResult.retVal] at h,
                          fun _ => ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => absurd rfl h⟩⟩
                      · rw [ite_of_neg hcw0] at hr; exact hneg_branch _ (by decide) hr
                  · rw [ite_of_neg hemp] at hr
                    exact hcopy_branch _ _ (List.length_take_le _ _) hr
                · rw [ite_of_neg hstd] at hr
                  let pos := if useExplicitPos then args.a3.toNat else desc.offset
                  by_cases hl : decide (pos + args.a2.toNat > MAX_LFS_FILESIZE) = true
                  · rw [ite_of_pos hl] at hr; exact hneg_branch _ (by decide) hr
                  · rw [ite_of_neg hl] at hr
                    exact hcopy_branch _ _ (List.length_take_le _ _) hr

private theorem execReadCommon_props (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (useExplicitPos : Bool) :
    let r := AsmCore.execReadCommon arm64Abi args mem os useExplicitPos
    r.status = .Running →
    (r.ret.slt 0#64 = true → r.mem = mem) ∧
    (r.ret.slt 0#64 = false →
      r.ret.toNat ≤ args.a2.toNat ∧ r.ret.toNat ≤ MAX_RW_COUNT ∧
      ∀ a, r.mem.cells a ≠ mem.cells a → r.ret.toNat > 0 ∧ InSpan args.a1 r.ret.toNat a) :=
  execReadCommon_props_aux args mem os useExplicitPos _ rfl

private def SameResultNonMem (r₁ r₂ : SyscallResult) : Prop :=
  r₁.os = r₂.os ∧ r₁.status = r₂.status ∧ r₁.ret = r₂.ret ∧
  r₁.writeRet = r₂.writeRet ∧ r₁.advancePc = r₂.advancePc

private theorem sameResultNonMem_refl (r : SyscallResult) : SameResultNonMem r r :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem sameResultNonMem_retVal {m₁ m₂ : Memory} {os₁ os₂ : LinuxOsState}
    {v₁ v₂ : BitVec 64} (hos : os₁ = os₂) (hv : v₁ = v₂) :
    SameResultNonMem (AsmCore.SyscallResult.retVal m₁ os₁ v₁)
                     (AsmCore.SyscallResult.retVal m₂ os₂ v₂) :=
  ⟨hos, rfl, hv, rfl, rfl⟩

private theorem sameResultNonMem_trap {m₁ m₂ : Memory} {os₁ os₂ : LinuxOsState} {msg : String}
    (hos : os₁ = os₂) :
    SameResultNonMem (AsmCore.SyscallResult.trap m₁ os₁ msg)
                     (AsmCore.SyscallResult.trap m₂ os₂ msg) :=
  ⟨hos, rfl, rfl, rfl, rfl⟩

private theorem sameResultNonMem_dite {P : Prop} [Decidable P] {a₁ b₁ a₂ b₂ : SyscallResult}
    (ht : P → SameResultNonMem a₁ a₂) (hf : ¬ P → SameResultNonMem b₁ b₂) :
    SameResultNonMem (if P then a₁ else b₁) (if P then a₂ else b₂) := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact hf h

private theorem execReadCommon_read_indep (args : SyscallArgs) {m₁ m₂ : Memory}
    (hp : SameMemPerms m₁ m₂) (os : LinuxOsState) (useExplicitPos : Bool) :
    let r₁ := AsmCore.execReadCommon arm64Abi args m₁ os useExplicitPos
    let r₂ := AsmCore.execReadCommon arm64Abi args m₂ os useExplicitPos
    SameResultNonMem r₁ r₂ ∧ SameMemPerms r₁.mem r₂.mem := by
  have haux : ∀ (r₁ r₂ : SyscallResult),
      r₁ = AsmCore.execReadCommon arm64Abi args m₁ os useExplicitPos →
      r₂ = AsmCore.execReadCommon arm64Abi args m₂ os useExplicitPos →
      SameResultNonMem r₁ r₂ ∧ SameMemPerms r₁.mem r₂.mem := by
    intro r₁ r₂ hr₁ hr₂
    unfold AsmCore.execReadCommon at hr₁ hr₂
    dsimp only at hr₁ hr₂
    have hcw : ∀ a n, m₁.canWrite a n = m₂.canWrite a n := fun a n => canWrite_eq_of_samePerms hp a n
    by_cases h1 : (useExplicitPos && args.a3.slt 0#64) = true
    · rw [ite_of_pos h1] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
    · rw [ite_of_neg h1] at hr₁ hr₂
      by_cases h2 : (args.a0.truncate 32).slt 0#32 = true
      · rw [ite_of_pos h2] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
      · rw [ite_of_neg h2] at hr₁ hr₂
        cases hfd : os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
        | none =>
          rw [hfd] at hr₁ hr₂; dsimp only at hr₁ hr₂
          by_cases h3 : (decide ((args.a0.truncate 32).zeroExtend 64 < 3#64) &&
              !os.fs.isStdioClosed ((args.a0.truncate 32).zeroExtend 64)) = true
          · rw [ite_of_pos h3] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_trap rfl, hp⟩
          · rw [ite_of_neg h3] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
        | some desc =>
          rw [hfd] at hr₁ hr₂; dsimp only at hr₁ hr₂
          by_cases hdir : (!useExplicitPos && desc.kind == .localDir) = true
          · rw [ite_of_pos hdir] at hr₁ hr₂
            by_cases hcr : (!desc.accMode.canRead) = true
            · rw [ite_of_pos hcr] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
            · rw [ite_of_neg hcr] at hr₁ hr₂
              by_cases hv : args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat
              · rw [ite_of_pos hv] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
              · rw [ite_of_neg hv] at hr₁ hr₂
                by_cases hl : decide (desc.offset + args.a2.toNat > MAX_LFS_FILESIZE) = true
                · rw [ite_of_pos hl] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                · rw [ite_of_neg hl] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
          · rw [ite_of_neg hdir] at hr₁ hr₂
            by_cases hk : (!(desc.kind == .localFile || (!useExplicitPos && desc.kind == .stdio))) = true
            · rw [ite_of_pos hk] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_trap rfl, hp⟩
            · rw [ite_of_neg hk] at hr₁ hr₂
              by_cases hcr : (!desc.accMode.canRead) = true
              · rw [ite_of_pos hcr] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
              · rw [ite_of_neg hcr] at hr₁ hr₂
                by_cases hv : decide (args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat) = true
                · rw [ite_of_pos hv] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                · rw [ite_of_neg hv] at hr₁ hr₂
                  have hcopy_branch : ∀ (chunk : List (BitVec 8)) (os1 : LinuxOsState),
                      r₁ = (if m₁.canWrite args.a1 chunk.length = true then
                        AsmCore.SyscallResult.retVal (m₁.writeBytes args.a1 chunk) os1 (BitVec.ofNat 64 chunk.length)
                      else if (!m₁.canWrite args.a1 1) = true then
                        AsmCore.SyscallResult.retVal m₁ os EFAULT_RET
                      else AsmCore.SyscallResult.trap m₁ os "unmodeled partial-fault short read") →
                      r₂ = (if m₂.canWrite args.a1 chunk.length = true then
                        AsmCore.SyscallResult.retVal (m₂.writeBytes args.a1 chunk) os1 (BitVec.ofNat 64 chunk.length)
                      else if (!m₂.canWrite args.a1 1) = true then
                        AsmCore.SyscallResult.retVal m₂ os EFAULT_RET
                      else AsmCore.SyscallResult.trap m₂ os "unmodeled partial-fault short read") →
                      SameResultNonMem r₁ r₂ ∧ SameMemPerms r₁.mem r₂.mem := by
                    intro chunk os1 hrc₁ hrc₂
                    rw [hcw args.a1 chunk.length, hcw args.a1 1] at hrc₁
                    by_cases hcw1 : m₂.canWrite args.a1 chunk.length = true
                    · rw [ite_of_pos hcw1] at hrc₁ hrc₂; subst hrc₁ hrc₂
                      exact ⟨sameResultNonMem_retVal rfl rfl, writeBytes_samePerms hp _ _⟩
                    · rw [ite_of_neg hcw1] at hrc₁ hrc₂
                      by_cases hcw2 : (!m₂.canWrite args.a1 1) = true
                      · rw [ite_of_pos hcw2] at hrc₁ hrc₂; subst hrc₁ hrc₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                      · rw [ite_of_neg hcw2] at hrc₁ hrc₂; subst hrc₁ hrc₂; exact ⟨sameResultNonMem_trap rfl, hp⟩
                  by_cases hstd : (desc.kind == .stdio) = true
                  · rw [ite_of_pos hstd] at hr₁ hr₂
                    by_cases hemp : ((os.fs.stdin.drop os.fs.stdinPos).isEmpty &&
                        decide (min args.a2.toNat MAX_RW_COUNT > 0)) = true
                    · rw [ite_of_pos hemp] at hr₁ hr₂
                      cases hq : os.fs.stdinQueue with
                      | cons nextChunk rest =>
                        rw [hq] at hr₁ hr₂; dsimp only at hr₁ hr₂
                        exact hcopy_branch _ _ hr₁ hr₂
                      | nil =>
                        rw [hq] at hr₁ hr₂; dsimp only at hr₁ hr₂
                        rw [hcw args.a1 0] at hr₁
                        by_cases hcw0 : m₂.canWrite args.a1 0 = true
                        · rw [ite_of_pos hcw0] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                        · rw [ite_of_neg hcw0] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                    · rw [ite_of_neg hemp] at hr₁ hr₂
                      exact hcopy_branch _ _ hr₁ hr₂
                  · rw [ite_of_neg hstd] at hr₁ hr₂
                    let pos := if useExplicitPos then args.a3.toNat else desc.offset
                    by_cases hl : decide (pos + args.a2.toNat > MAX_LFS_FILESIZE) = true
                    · rw [ite_of_pos hl] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨sameResultNonMem_retVal rfl rfl, hp⟩
                    · rw [ite_of_neg hl] at hr₁ hr₂
                      exact hcopy_branch _ _ hr₁ hr₂
  exact haux _ _ rfl rfl

private theorem execWrite_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execWrite arm64Abi args mem os).mem = mem := by
  have haux : ∀ r, r = AsmCore.execWrite arm64Abi args mem os → r.mem = mem := by
    intro r hr
    unfold AsmCore.execWrite at hr
    dsimp only at hr
    by_cases hneg : (args.a0.truncate 32).slt 0#32 = true
    · rw [ite_of_pos hneg] at hr; subst hr; rfl
    · rw [ite_of_neg hneg] at hr
      let fd32 := (args.a0.truncate 32).zeroExtend 64
      cases hfd : os.fs.fds fd32 with
      | none =>
        rw [hfd] at hr; dsimp only at hr
        by_cases hlt3 : (decide (fd32 < 3#64) && !os.fs.isStdioClosed fd32) = true
        · rw [ite_of_pos hlt3] at hr; subst hr; rfl
        · rw [ite_of_neg hlt3] at hr; subst hr; rfl
      | some desc =>
        rw [hfd] at hr; dsimp only at hr
        by_cases hstd : ((fd32 == 1#64 || fd32 == 2#64) && desc.kind == .stdio) = true
        · rw [ite_of_pos hstd] at hr
          by_cases hwr : (!desc.accMode.canWrite) = true
          · rw [ite_of_pos hwr] at hr; subst hr; rfl
          · rw [ite_of_neg hwr] at hr
            by_cases hcl : os.fs.isStdioClosed fd32 = true
            · rw [ite_of_pos hcl] at hr; subst hr; rfl
            · rw [ite_of_neg hcl] at hr
              by_cases hvalim : decide (args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat) = true
              · rw [ite_of_pos hvalim] at hr; subst hr; rfl
              · rw [ite_of_neg hvalim] at hr
                by_cases hnz : (args.a2 == 0#64) = true
                · rw [ite_of_pos hnz] at hr; subst hr; rfl
                · rw [ite_of_neg hnz] at hr
                  let count' := min args.a2.toNat MAX_RW_COUNT
                  by_cases hcanr : mem.canRead args.a1 count' = true
                  · rw [ite_of_pos hcanr] at hr; subst hr; rfl
                  · rw [ite_of_neg hcanr] at hr
                    by_cases hp1 : (!mem.allPerm (·.r) args.a1 1) = true
                    · rw [ite_of_pos hp1] at hr; subst hr; rfl
                    · rw [ite_of_neg hp1] at hr
                      by_cases hpc : (!mem.allPerm (·.r) args.a1 count') = true
                      · rw [ite_of_pos hpc] at hr; subst hr; rfl
                      · rw [ite_of_neg hpc] at hr; subst hr; rfl
        · rw [ite_of_neg hstd] at hr
          by_cases hdir : (desc.kind == .localDir) = true
          · rw [ite_of_pos hdir] at hr; subst hr; rfl
          · rw [ite_of_neg hdir] at hr
            by_cases hfile : (desc.kind != .localFile) = true
            · rw [ite_of_pos hfile] at hr; subst hr; rfl
            · rw [ite_of_neg hfile] at hr
              by_cases hwr : (!desc.accMode.canWrite) = true
              · rw [ite_of_pos hwr] at hr; subst hr; rfl
              · rw [ite_of_neg hwr] at hr
                by_cases hvalim : decide (args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat) = true
                · rw [ite_of_pos hvalim] at hr; subst hr; rfl
                · rw [ite_of_neg hvalim] at hr
                  by_cases hlfs : desc.offset + args.a2.toNat > MAX_LFS_FILESIZE
                  · rw [ite_of_pos hlfs] at hr; subst hr; rfl
                  · rw [ite_of_neg hlfs] at hr
                    by_cases hnz : (args.a2 == 0#64) = true
                    · rw [ite_of_pos hnz] at hr; subst hr; rfl
                    · rw [ite_of_neg hnz] at hr
                      let count' := min args.a2.toNat MAX_RW_COUNT
                      let pos := os.fs.writePos desc
                      have hfsize_mem : (AsmCore.fsizeExceededResult mem os).mem = mem := by
                        unfold AsmCore.fsizeExceededResult; dsimp only
                        split
                        · rfl
                        · split <;> rfl
                      suffices ∀ (count'' : Nat),
                          r = (if pos + count'' > MAX_LFS_FILESIZE then
                                AsmCore.SyscallResult.trap mem os "append write exceeds MAX_LFS_FILESIZE"
                              else if decide (pos + count'' > FS_SAFE_MAX_FILESIZE) then
                                AsmCore.SyscallResult.trap mem os "unmodeled file write past FS_SAFE_MAX_FILESIZE"
                              else if mem.canRead args.a1 count'' then
                                let data := mem.readBytes args.a1 count''
                                let newBytes := AsmCore.writeFileBytes (os.fs.fileBytes desc.path) pos data
                                let fs' := (os.fs.setFile desc.path (some (.file newBytes))).setFd fd32
                                  (some { desc with offset := pos + count'' })
                                let events := TraceEvent.ofBytes (AsmCore.OutputStream.fd fd32) data
                                AsmCore.SyscallResult.retVal mem ((os.setFs fs').appendTrace events) (BitVec.ofNat 64 count'')
                              else if !mem.allPerm (·.r) args.a1 1 then
                                AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
                              else if !mem.allPerm (·.r) args.a1 count'' then
                                AsmCore.SyscallResult.trap mem os "unmodeled partial-fault short write"
                              else
                                AsmCore.SyscallResult.trap mem os "write from lazy-free memory") →
                          r.mem = mem by
                        cases hrl : os.rlimits.rlimFsize with
                        | none => rw [hrl] at hr; dsimp only at hr; exact this count' hr
                        | some lim =>
                          rw [hrl] at hr; dsimp only at hr
                          by_cases hge : decide (pos ≥ lim) = true
                          · rw [ite_of_pos hge] at hr; dsimp only at hr; subst hr; exact hfsize_mem
                          · rw [ite_of_neg hge] at hr; dsimp only at hr; exact this (min count' (lim - pos)) hr
                      intro count'' hr
                      by_cases hmax1 : pos + count'' > MAX_LFS_FILESIZE
                      · rw [ite_of_pos hmax1] at hr; subst hr; rfl
                      · rw [ite_of_neg hmax1] at hr
                        by_cases hmax2 : decide (pos + count'' > FS_SAFE_MAX_FILESIZE) = true
                        · rw [ite_of_pos hmax2] at hr; subst hr; rfl
                        · rw [ite_of_neg hmax2] at hr
                          by_cases hcanr : mem.canRead args.a1 count'' = true
                          · rw [ite_of_pos hcanr] at hr; subst hr; rfl
                          · rw [ite_of_neg hcanr] at hr
                            by_cases hp1 : (!mem.allPerm (·.r) args.a1 1) = true
                            · rw [ite_of_pos hp1] at hr; subst hr; rfl
                            · rw [ite_of_neg hp1] at hr
                              by_cases hpc : (!mem.allPerm (·.r) args.a1 count'') = true
                              · rw [ite_of_pos hpc] at hr; subst hr; rfl
                              · rw [ite_of_neg hpc] at hr; subst hr; rfl
  exact haux _ rfl

private theorem execWrite_props_aux (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (r : SyscallResult) (hr : r = AsmCore.execWrite arm64Abi args mem os)
    (hrun : r.status = .Running) (hslt : r.ret.slt 0#64 = false) :
    r.ret.toNat ≤ min args.a2.toNat MAX_RW_COUNT := by
  have hneg : ∀ err : BitVec 64, err.slt 0#64 = true →
      r = AsmCore.SyscallResult.retVal mem os err → r.ret.toNat ≤ min args.a2.toNat MAX_RW_COUNT := by
    intro err herr hreq; subst hreq; simp [AsmCore.SyscallResult.retVal, herr] at hslt
  have htrap : ∀ msg : String, r = AsmCore.SyscallResult.trap mem os msg →
      r.ret.toNat ≤ min args.a2.toNat MAX_RW_COUNT := by
    intro msg hreq; subst hreq; simp [AsmCore.SyscallResult.trap] at hrun
  unfold AsmCore.execWrite at hr
  dsimp only at hr
  by_cases h1 : (args.a0.truncate 32).slt 0#32 = true
  · rw [ite_of_pos h1] at hr; exact hneg _ (by decide) hr
  · rw [ite_of_neg h1] at hr
    let fd32 := (args.a0.truncate 32).zeroExtend 64
    cases hfd : os.fs.fds fd32 with
    | none =>
      rw [hfd] at hr; dsimp only at hr
      by_cases hlt3 : (decide (fd32 < 3#64) && !os.fs.isStdioClosed fd32) = true
      · rw [ite_of_pos hlt3] at hr; exact htrap _ hr
      · rw [ite_of_neg hlt3] at hr; exact hneg _ (by decide) hr
    | some desc =>
      rw [hfd] at hr; dsimp only at hr
      by_cases hstd : ((fd32 == 1#64 || fd32 == 2#64) && desc.kind == .stdio) = true
      · rw [ite_of_pos hstd] at hr
        by_cases hwr : (!desc.accMode.canWrite) = true
        · rw [ite_of_pos hwr] at hr; exact hneg _ (by decide) hr
        · rw [ite_of_neg hwr] at hr
          by_cases hcl : os.fs.isStdioClosed fd32 = true
          · rw [ite_of_pos hcl] at hr; exact htrap _ hr
          · rw [ite_of_neg hcl] at hr
            by_cases hvalim : decide (args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat) = true
            · rw [ite_of_pos hvalim] at hr; exact hneg _ (by decide) hr
            · rw [ite_of_neg hvalim] at hr
              by_cases hnz : (args.a2 == 0#64) = true
              · rw [ite_of_pos hnz] at hr; subst hr
                have hz : args.a2 = 0#64 := by simpa using hnz
                simp [hz, AsmCore.SyscallResult.retVal]
              · rw [ite_of_neg hnz] at hr
                let count' := min args.a2.toNat MAX_RW_COUNT
                by_cases hcanr : mem.canRead args.a1 count' = true
                · rw [ite_of_pos hcanr] at hr; subst hr
                  have hle : count' ≤ MAX_RW_COUNT := Nat.min_le_right _ _
                  simp [AsmCore.SyscallResult.retVal, ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hle max_rw_count_lt_2_64), count']
                · rw [ite_of_neg hcanr] at hr
                  by_cases hp1 : (!mem.allPerm (·.r) args.a1 1) = true
                  · rw [ite_of_pos hp1] at hr; exact hneg _ (by decide) hr
                  · rw [ite_of_neg hp1] at hr
                    by_cases hpc : (!mem.allPerm (·.r) args.a1 count') = true
                    · rw [ite_of_pos hpc] at hr; exact htrap _ hr
                    · rw [ite_of_neg hpc] at hr; exact htrap _ hr
      · rw [ite_of_neg hstd] at hr
        by_cases hdir : (desc.kind == .localDir) = true
        · rw [ite_of_pos hdir] at hr; exact hneg _ (by decide) hr
        · rw [ite_of_neg hdir] at hr
          by_cases hfile : (desc.kind != .localFile) = true
          · rw [ite_of_pos hfile] at hr; exact htrap _ hr
          · rw [ite_of_neg hfile] at hr
            by_cases hwr : (!desc.accMode.canWrite) = true
            · rw [ite_of_pos hwr] at hr; exact hneg _ (by decide) hr
            · rw [ite_of_neg hwr] at hr
              by_cases hvalim : decide (args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat) = true
              · rw [ite_of_pos hvalim] at hr; exact hneg _ (by decide) hr
              · rw [ite_of_neg hvalim] at hr
                by_cases hlfs : desc.offset + args.a2.toNat > MAX_LFS_FILESIZE
                · rw [ite_of_pos hlfs] at hr; exact hneg _ (by decide) hr
                · rw [ite_of_neg hlfs] at hr
                  by_cases hnz : (args.a2 == 0#64) = true
                  · rw [ite_of_pos hnz] at hr; subst hr
                    have hz : args.a2 = 0#64 := by simpa using hnz
                    simp [hz, AsmCore.SyscallResult.retVal]
                  · rw [ite_of_neg hnz] at hr
                    let count' := min args.a2.toNat MAX_RW_COUNT
                    let pos := os.fs.writePos desc
                    suffices ∀ (count'' : Nat), count'' ≤ count' →
                        r = (if pos + count'' > MAX_LFS_FILESIZE then
                              AsmCore.SyscallResult.trap mem os "append write exceeds MAX_LFS_FILESIZE"
                            else if decide (pos + count'' > FS_SAFE_MAX_FILESIZE) then
                              AsmCore.SyscallResult.trap mem os "unmodeled file write past FS_SAFE_MAX_FILESIZE"
                            else if mem.canRead args.a1 count'' then
                              let data := mem.readBytes args.a1 count''
                              let newBytes := AsmCore.writeFileBytes (os.fs.fileBytes desc.path) pos data
                              let fs' := (os.fs.setFile desc.path (some (.file newBytes))).setFd fd32
                                (some { desc with offset := pos + count'' })
                              let events := TraceEvent.ofBytes (AsmCore.OutputStream.fd fd32) data
                              AsmCore.SyscallResult.retVal mem ((os.setFs fs').appendTrace events) (BitVec.ofNat 64 count'')
                            else if !mem.allPerm (·.r) args.a1 1 then
                              AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
                            else if !mem.allPerm (·.r) args.a1 count'' then
                              AsmCore.SyscallResult.trap mem os "unmodeled partial-fault short write"
                            else
                              AsmCore.SyscallResult.trap mem os "write from lazy-free memory") →
                        r.ret.toNat ≤ min args.a2.toNat MAX_RW_COUNT by
                      cases hrl : os.rlimits.rlimFsize with
                      | none => rw [hrl] at hr; dsimp only at hr; exact this count' (Nat.le_refl _) hr
                      | some lim =>
                        rw [hrl] at hr; dsimp only at hr
                        by_cases hge : decide (pos ≥ lim) = true
                        · rw [ite_of_pos hge] at hr; dsimp only at hr
                          unfold AsmCore.fsizeExceededResult at hr; dsimp only at hr
                          split at hr
                          · exact hneg _ (by decide) hr
                          · split at hr
                            · subst hr; simp [AsmCore.SyscallResult.halt] at hrun
                            · exact htrap _ hr
                        · rw [ite_of_neg hge] at hr; dsimp only at hr; exact this (min count' (lim - pos)) (Nat.min_le_left _ _) hr
                    intro count'' hcle hr
                    by_cases hmax1 : pos + count'' > MAX_LFS_FILESIZE
                    · rw [ite_of_pos hmax1] at hr; exact htrap _ hr
                    · rw [ite_of_neg hmax1] at hr
                      by_cases hmax2 : decide (pos + count'' > FS_SAFE_MAX_FILESIZE) = true
                      · rw [ite_of_pos hmax2] at hr; exact htrap _ hr
                      · rw [ite_of_neg hmax2] at hr
                        by_cases hcanr : mem.canRead args.a1 count'' = true
                        · rw [ite_of_pos hcanr] at hr; subst hr
                          have hle : count'' ≤ MAX_RW_COUNT := Nat.le_trans hcle (Nat.min_le_right _ _)
                          simpa [AsmCore.SyscallResult.retVal, ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hle max_rw_count_lt_2_64)] using hcle
                        · rw [ite_of_neg hcanr] at hr
                          by_cases hp1 : (!mem.allPerm (·.r) args.a1 1) = true
                          · rw [ite_of_pos hp1] at hr; exact hneg _ (by decide) hr
                          · rw [ite_of_neg hp1] at hr
                            by_cases hpc : (!mem.allPerm (·.r) args.a1 count'') = true
                            · rw [ite_of_pos hpc] at hr; exact htrap _ hr
                            · rw [ite_of_neg hpc] at hr; exact htrap _ hr

private theorem execWrite_props (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    let r := AsmCore.execWrite arm64Abi args mem os
    r.status = .Running →
    (r.ret.slt 0#64 = false → r.ret.toNat ≤ min args.a2.toNat MAX_RW_COUNT) :=
  execWrite_props_aux args mem os _ rfl

private theorem execWrite_read_indep (args : SyscallArgs) {m₁ m₂ : Memory}
    (hp : SameMemPerms m₁ m₂) (os : LinuxOsState)
    (hag :
      (AsmCore.execWrite arm64Abi args m₁ os).status = .Running →
      !(AsmCore.execWrite arm64Abi args m₁ os).ret.slt 0#64 = true →
      (AsmCore.execWrite arm64Abi args m₁ os).ret.toNat > 0 →
      ∀ a, InSpan args.a1 (AsmCore.execWrite arm64Abi args m₁ os).ret.toNat a → m₁.read8 a = m₂.read8 a) :
    SameResultNonMem (AsmCore.execWrite arm64Abi args m₁ os)
                     (AsmCore.execWrite arm64Abi args m₂ os) := by
  have haux : ∀ (r₁ r₂ : SyscallResult),
      r₁ = AsmCore.execWrite arm64Abi args m₁ os →
      r₂ = AsmCore.execWrite arm64Abi args m₂ os →
      (r₁.status = .Running → !r₁.ret.slt 0#64 = true → r₁.ret.toNat > 0 →
        ∀ a, InSpan args.a1 r₁.ret.toNat a → m₁.read8 a = m₂.read8 a) →
      SameResultNonMem r₁ r₂ := by
    intro r₁ r₂ hr₁ hr₂ hag'
    unfold AsmCore.execWrite at hr₁ hr₂
    dsimp only at hr₁ hr₂
    have hcr : ∀ a n, m₁.canRead a n = m₂.canRead a n := fun a n => canRead_eq_of_samePerms hp a n
    have hap : ∀ p a n, m₁.allPerm p a n = m₂.allPerm p a n := fun p a n => allPerm_eq_of_samePerms hp p a n
    by_cases hneg : (args.a0.truncate 32).slt 0#32 = true
    · rw [ite_of_pos hneg] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
    · rw [ite_of_neg hneg] at hr₁ hr₂
      let fd32 := (args.a0.truncate 32).zeroExtend 64
      cases hfd : os.fs.fds fd32 with
      | none =>
        rw [hfd] at hr₁ hr₂; dsimp only at hr₁ hr₂
        by_cases hlt3 : (decide (fd32 < 3#64) && !os.fs.isStdioClosed fd32) = true
        · rw [ite_of_pos hlt3] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
        · rw [ite_of_neg hlt3] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
      | some desc =>
        rw [hfd] at hr₁ hr₂; dsimp only at hr₁ hr₂
        by_cases hstd : ((fd32 == 1#64 || fd32 == 2#64) && desc.kind == .stdio) = true
        · rw [ite_of_pos hstd] at hr₁ hr₂
          by_cases hwr : (!desc.accMode.canWrite) = true
          · rw [ite_of_pos hwr] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg hwr] at hr₁ hr₂
            by_cases hcl : os.fs.isStdioClosed fd32 = true
            · rw [ite_of_pos hcl] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
            · rw [ite_of_neg hcl] at hr₁ hr₂
              by_cases hvalim : decide (args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat) = true
              · rw [ite_of_pos hvalim] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
              · rw [ite_of_neg hvalim] at hr₁ hr₂
                by_cases hnz : (args.a2 == 0#64) = true
                · rw [ite_of_pos hnz] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                · rw [ite_of_neg hnz] at hr₁ hr₂
                  let count' := min args.a2.toNat MAX_RW_COUNT
                  rw [hcr args.a1 count', hap (·.r) args.a1 1, hap (·.r) args.a1 count'] at hr₁
                  by_cases hcanr : m₂.canRead args.a1 count' = true
                  · rw [ite_of_pos hcanr] at hr₁ hr₂; subst hr₁ hr₂
                    have hpos : count' > 0 := by
                      have ha2 : args.a2.toNat > 0 :=
                        Classical.byContradiction fun h0 => by
                          have : args.a2 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
                          exact hnz (by simp [this])
                      have hm : MAX_RW_COUNT > 0 := by decide
                      omega
                    have hlt63 : count' < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) max_rw_count_lt_2_63
                    have hlt64 : count' < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) max_rw_count_lt_2_64
                    have hslt : (BitVec.ofNat 64 (min args.a2.toNat MAX_RW_COUNT)).slt 0#64 = false := slt_ofNat_false_of_lt hlt63
                    have htn : (BitVec.ofNat 64 (min args.a2.toNat MAX_RW_COUNT)).toNat = min args.a2.toNat MAX_RW_COUNT := ofNat_toNat_of_lt hlt64
                    have hbytes : m₁.readBytes args.a1 (min args.a2.toNat MAX_RW_COUNT) = m₂.readBytes args.a1 (min args.a2.toNat MAX_RW_COUNT) := by
                      apply readBytes_eq_of_agree
                      intro a ha
                      apply hag' rfl
                      · simp [AsmCore.SyscallResult.retVal, hslt]
                      · simp [AsmCore.SyscallResult.retVal, htn]; exact hpos
                      · simpa [AsmCore.SyscallResult.retVal, htn] using ha
                    exact sameResultNonMem_retVal (by rw [hbytes]) rfl
                  · rw [ite_of_neg hcanr] at hr₁ hr₂
                    by_cases hp1 : (!m₂.allPerm (·.r) args.a1 1) = true
                    · rw [ite_of_pos hp1] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                    · rw [ite_of_neg hp1] at hr₁ hr₂
                      by_cases hpc : (!m₂.allPerm (·.r) args.a1 count') = true
                      · rw [ite_of_pos hpc] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
                      · rw [ite_of_neg hpc] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
        · rw [ite_of_neg hstd] at hr₁ hr₂
          by_cases hdir : (desc.kind == .localDir) = true
          · rw [ite_of_pos hdir] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg hdir] at hr₁ hr₂
            by_cases hfile : (desc.kind != .localFile) = true
            · rw [ite_of_pos hfile] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
            · rw [ite_of_neg hfile] at hr₁ hr₂
              by_cases hwr : (!desc.accMode.canWrite) = true
              · rw [ite_of_pos hwr] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
              · rw [ite_of_neg hwr] at hr₁ hr₂
                by_cases hvalim : decide (args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat) = true
                · rw [ite_of_pos hvalim] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                · rw [ite_of_neg hvalim] at hr₁ hr₂
                  by_cases hlfs : desc.offset + args.a2.toNat > MAX_LFS_FILESIZE
                  · rw [ite_of_pos hlfs] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                  · rw [ite_of_neg hlfs] at hr₁ hr₂
                    by_cases hnz : (args.a2 == 0#64) = true
                    · rw [ite_of_pos hnz] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                    · rw [ite_of_neg hnz] at hr₁ hr₂
                      let count' := min args.a2.toNat MAX_RW_COUNT
                      let pos := os.fs.writePos desc
                      have hfsize_same : SameResultNonMem (AsmCore.fsizeExceededResult m₁ os) (AsmCore.fsizeExceededResult m₂ os) := by
                        unfold AsmCore.fsizeExceededResult; dsimp only
                        split
                        · exact sameResultNonMem_retVal rfl rfl
                        · split
                          · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                          · exact sameResultNonMem_trap rfl
                      suffices ∀ (count'' : Nat), count'' ≤ count' →
                          r₁ = (if pos + count'' > MAX_LFS_FILESIZE then
                                AsmCore.SyscallResult.trap m₁ os "append write exceeds MAX_LFS_FILESIZE"
                              else if decide (pos + count'' > FS_SAFE_MAX_FILESIZE) then
                                AsmCore.SyscallResult.trap m₁ os "unmodeled file write past FS_SAFE_MAX_FILESIZE"
                              else if m₁.canRead args.a1 count'' then
                                let data := m₁.readBytes args.a1 count''
                                let newBytes := AsmCore.writeFileBytes (os.fs.fileBytes desc.path) pos data
                                let fs' := (os.fs.setFile desc.path (some (.file newBytes))).setFd fd32
                                  (some { desc with offset := pos + count'' })
                                let events := TraceEvent.ofBytes (AsmCore.OutputStream.fd fd32) data
                                AsmCore.SyscallResult.retVal m₁ ((os.setFs fs').appendTrace events) (BitVec.ofNat 64 count'')
                              else if !m₁.allPerm (·.r) args.a1 1 then
                                AsmCore.SyscallResult.retVal m₁ os AsmCore.EFAULT_RET
                              else if !m₁.allPerm (·.r) args.a1 count'' then
                                AsmCore.SyscallResult.trap m₁ os "unmodeled partial-fault short write"
                              else
                                AsmCore.SyscallResult.trap m₁ os "write from lazy-free memory") →
                          r₂ = (if pos + count'' > MAX_LFS_FILESIZE then
                                AsmCore.SyscallResult.trap m₂ os "append write exceeds MAX_LFS_FILESIZE"
                              else if decide (pos + count'' > FS_SAFE_MAX_FILESIZE) then
                                AsmCore.SyscallResult.trap m₂ os "unmodeled file write past FS_SAFE_MAX_FILESIZE"
                              else if m₂.canRead args.a1 count'' then
                                let data := m₂.readBytes args.a1 count''
                                let newBytes := AsmCore.writeFileBytes (os.fs.fileBytes desc.path) pos data
                                let fs' := (os.fs.setFile desc.path (some (.file newBytes))).setFd fd32
                                  (some { desc with offset := pos + count'' })
                                let events := TraceEvent.ofBytes (AsmCore.OutputStream.fd fd32) data
                                AsmCore.SyscallResult.retVal m₂ ((os.setFs fs').appendTrace events) (BitVec.ofNat 64 count'')
                              else if !m₂.allPerm (·.r) args.a1 1 then
                                AsmCore.SyscallResult.retVal m₂ os AsmCore.EFAULT_RET
                              else if !m₂.allPerm (·.r) args.a1 count'' then
                                AsmCore.SyscallResult.trap m₂ os "unmodeled partial-fault short write"
                              else
                                AsmCore.SyscallResult.trap m₂ os "write from lazy-free memory") →
                          SameResultNonMem r₁ r₂ by
                        cases hrl : os.rlimits.rlimFsize with
                        | none => rw [hrl] at hr₁ hr₂; dsimp only at hr₁ hr₂; exact this count' (Nat.le_refl _) hr₁ hr₂
                        | some lim =>
                          rw [hrl] at hr₁ hr₂; dsimp only at hr₁ hr₂
                          by_cases hge : decide (pos ≥ lim) = true
                          · rw [ite_of_pos hge] at hr₁ hr₂; dsimp only at hr₁ hr₂; subst hr₁ hr₂; exact hfsize_same
                          · rw [ite_of_neg hge] at hr₁ hr₂; dsimp only at hr₁ hr₂; exact this (min count' (lim - pos)) (Nat.min_le_left _ _) hr₁ hr₂
                      intro count'' hcle hr₁ hr₂
                      by_cases hmax1 : pos + count'' > MAX_LFS_FILESIZE
                      · rw [ite_of_pos hmax1] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
                      · rw [ite_of_neg hmax1] at hr₁ hr₂
                        by_cases hmax2 : decide (pos + count'' > FS_SAFE_MAX_FILESIZE) = true
                        · rw [ite_of_pos hmax2] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
                        · rw [ite_of_neg hmax2] at hr₁ hr₂
                          rw [hcr args.a1 count'', hap (·.r) args.a1 1, hap (·.r) args.a1 count''] at hr₁
                          by_cases hcanr : m₂.canRead args.a1 count'' = true
                          · rw [ite_of_pos hcanr] at hr₁ hr₂; subst hr₁ hr₂
                            have hle : count'' ≤ MAX_RW_COUNT := Nat.le_trans hcle (Nat.min_le_right _ _)
                            have hlt63 : count'' < 2 ^ 63 := Nat.lt_of_le_of_lt hle max_rw_count_lt_2_63
                            have hlt64 : count'' < 2 ^ 64 := Nat.lt_of_le_of_lt hle max_rw_count_lt_2_64
                            have hslt : (BitVec.ofNat 64 count'').slt 0#64 = false := slt_ofNat_false_of_lt hlt63
                            have htn : (BitVec.ofNat 64 count'').toNat = count'' := ofNat_toNat_of_lt hlt64
                            have hbytes : m₁.readBytes args.a1 count'' = m₂.readBytes args.a1 count'' := by
                              by_cases hc0 : count'' = 0
                              · subst hc0; rfl
                              · apply readBytes_eq_of_agree
                                intro a ha
                                apply hag' rfl
                                · simp [AsmCore.SyscallResult.retVal, hslt]
                                · simp [AsmCore.SyscallResult.retVal, htn]; omega
                                · simpa [AsmCore.SyscallResult.retVal, htn] using ha
                            exact sameResultNonMem_retVal (by rw [hbytes]) rfl
                          · rw [ite_of_neg hcanr] at hr₁ hr₂
                            by_cases hp1 : (!m₂.allPerm (·.r) args.a1 1) = true
                            · rw [ite_of_pos hp1] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                            · rw [ite_of_neg hp1] at hr₁ hr₂
                              by_cases hpc : (!m₂.allPerm (·.r) args.a1 count'') = true
                              · rw [ite_of_pos hpc] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
                              · rw [ite_of_neg hpc] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
  exact haux _ _ rfl rfl hag

private theorem execIovLoop_read_write_footprint (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) (mem : Memory) (os : LinuxOsState) (acc : Nat)
    (hbound : acc + (segs.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT) :
    let r := execIovLoop AsmCore.execRead arm64Abi args mem os acc segs
    r.status = .Running →
    (r.ret.slt 0#64 = true → acc = 0 ∧ r.mem = mem) ∧
    (r.ret.slt 0#64 = false →
      acc ≤ r.ret.toNat ∧ r.ret.toNat ≤ acc + (segs.map fun p => p.2.toNat).sum ∧
      ∀ a, r.mem.cells a ≠ mem.cells a →
        InWriteFootprint (iovTransferEvents (DivW := RegWidth) true segs (r.ret.toNat - acc)) a) := by
  induction segs generalizing mem os acc with
  | nil =>
    intro r _
    have hlt63 : acc < 2 ^ 63 := Nat.lt_of_le_of_lt (by simpa using hbound) max_rw_count_lt_2_63
    have hlt64 : acc < 2 ^ 64 := Nat.lt_of_le_of_lt (by simpa using hbound) max_rw_count_lt_2_64
    have hslt : (BitVec.ofNat 64 acc).slt 0#64 = false := slt_ofNat_false_of_lt hlt63
    have htn : (BitVec.ofNat 64 acc).toNat = acc := ofNat_toNat_of_lt hlt64
    constructor
    · intro h; simp [r, execIovLoop, AsmCore.SyscallResult.retVal, hslt] at h
    · intro _
      simp only [r, execIovLoop, AsmCore.SyscallResult.retVal, htn, List.map_nil, List.sum_nil]
      exact ⟨Nat.le_refl _, by omega, fun _ hdiff => absurd rfl hdiff⟩
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    intro r hrun
    dsimp only [r, execIovLoop, AsmCore.execIovLoop] at hrun ⊢
    generalize hr0_eq : AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } mem os = r0 at hrun ⊢
    cases hr0st : r0.status with
    | Running =>
      simp only [hr0st] at hrun ⊢
      have hprops0 := execReadCommon_props_aux { args with a1 := base, a2 := len } mem os false r0 hr0_eq.symm hr0st
      by_cases hneg0 : r0.ret.slt 0#64 = true
      · simp only [hneg0, ↓reduceIte] at hrun ⊢
        by_cases hacc0 : acc = 0
        · simp only [hacc0, ↓reduceIte] at hrun ⊢
          constructor
          · intro _; exact ⟨trivial, hprops0.1 hneg0⟩
          · intro hf; simp [AsmCore.SyscallResult.retVal, hneg0] at hf
        · simp [hacc0, AsmCore.SyscallResult.trap] at hrun
      · have hneg0f : r0.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hneg0
        simp only [hneg0f, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        have ⟨hle_len, _, hwf0⟩ := hprops0.2 hneg0f
        dsimp only at hle_len hwf0
        by_cases hshort : r0.ret.toNat < len.toNat
        · simp only [hshort, ↓reduceIte] at hrun ⊢
          have htot_le : acc + r0.ret.toNat ≤ MAX_RW_COUNT := by
            simp only [List.map_cons, List.sum_cons] at hbound; omega
          have hlt63 : acc + r0.ret.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt htot_le max_rw_count_lt_2_63
          have hlt64 : acc + r0.ret.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt htot_le max_rw_count_lt_2_64
          have hslt : (BitVec.ofNat 64 (acc + r0.ret.toNat)).slt 0#64 = false := slt_ofNat_false_of_lt hlt63
          have htn : (BitVec.ofNat 64 (acc + r0.ret.toNat)).toNat = acc + r0.ret.toNat := ofNat_toNat_of_lt hlt64
          constructor
          · intro hf; simp [AsmCore.SyscallResult.retVal, hslt] at hf
          · intro _
            simp only [AsmCore.SyscallResult.retVal, htn, List.map_cons, List.sum_cons]
            refine ⟨by omega, by omega, fun a hdiff => ?_⟩
            have ⟨hpos, hsp⟩ := hwf0 a hdiff
            have hsub : acc + r0.ret.toNat - acc = r0.ret.toNat := by omega
            rw [hsub]
            cases hret0 : r0.ret.toNat with
            | zero => omega
            | succ k =>
              have hmin : min len.toNat (k + 1) = k + 1 := Nat.min_eq_right (by omega)
              refine ⟨base, k + 1, ?_, by simpa [hret0] using hsp⟩
              simp [iovTransferEvents, hmin]
        · simp only [hshort, ↓reduceIte] at hrun ⊢
          have heq_len : r0.ret.toNat = len.toNat := by omega
          have hbound' : acc + r0.ret.toNat + (rest.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT := by
            simp only [List.map_cons, List.sum_cons] at hbound; omega
          have hih := ih r0.mem r0.os (acc + r0.ret.toNat) hbound' hrun
          constructor
          · intro hneg
            have ⟨hacc', hmem'⟩ := hih.1 hneg
            have hacc0 : acc = 0 := by omega
            have hr00 : r0.ret.toNat = 0 := by omega
            have hr0mem : r0.mem = mem := AsmCore.Mem.ext (funext fun a =>
              Classical.byContradiction fun hdiff => by
                have ⟨hpos, _⟩ := hwf0 a hdiff
                omega)
            exact ⟨hacc0, hmem'.trans hr0mem⟩
          · intro hpos_ret
            have ⟨hge, hle_sum, hwf_rest⟩ := hih.2 hpos_ret
            refine ⟨by omega, by simp only [List.map_cons, List.sum_cons]; omega, fun a hdiff => ?_⟩
            generalize hrf_eq : execIovLoop AsmCore.execRead arm64Abi args r0.mem r0.os (acc + r0.ret.toNat) rest = rFinal
            rw [hrf_eq] at hge hle_sum hwf_rest hdiff
            have hrem_pos : rFinal.ret.toNat - acc > 0 :=
              Classical.byContradiction fun h0 => by
                have hrem0 : rFinal.ret.toNat = acc := by omega
                have hlen0 : len.toNat = 0 := by omega
                have hdiff_rest : rFinal.mem.cells a = r0.mem.cells a :=
                  Classical.byContradiction fun hne => by
                    have hwf := hwf_rest a hne
                    have hsub0 : rFinal.ret.toNat - (acc + r0.ret.toNat) = 0 := by omega
                    rw [hsub0] at hwf
                    rcases hwf with ⟨_, _, hmem_ev, _⟩
                    simp [iovTransferEvents] at hmem_ev
                have hdiff0 : r0.mem.cells a = mem.cells a :=
                  Classical.byContradiction fun hne => by
                    have ⟨hp0, _⟩ := hwf0 a hne
                    omega
                exact hdiff (hdiff_rest.trans hdiff0)
            cases hrem : rFinal.ret.toNat - acc with
            | zero => omega
            | succ k =>
              have hmin : min len.toNat (k + 1) = len.toNat := Nat.min_eq_left (by omega)
              have hrem_next : k + 1 - len.toNat = rFinal.ret.toNat - (acc + r0.ret.toNat) := by omega
              by_cases hchg0 : r0.mem.cells a ≠ mem.cells a
              · have ⟨hpos0, hsp0⟩ := hwf0 a hchg0
                refine ⟨base, len.toNat, ?_, by simpa [heq_len] using hsp0⟩
                simp only [iovTransferEvents, hmin]
                have hlen_pos : len.toNat > 0 := by omega
                simp [hlen_pos]
              · have hchg_rest : rFinal.mem.cells a ≠ r0.mem.cells a := by
                  intro heq; exact hdiff (heq.trans (Classical.not_not.mp hchg0))
                rcases hwf_rest a hchg_rest with ⟨ea, n, hmem_ev, hsp⟩
                refine ⟨ea, n, ?_, hsp⟩
                simp only [iovTransferEvents, hmin, hrem_next]
                exact List.mem_append_right _ hmem_ev
    | _ =>
      simp [hr0st] at hrun

private theorem execIovLoop_write_mem_eq (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) (mem : Memory) (os : LinuxOsState) (acc : Nat) :
    (execIovLoop AsmCore.execWrite arm64Abi args mem os acc segs).mem = mem := by
  induction segs generalizing os acc with
  | nil => rfl
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    dsimp only [execIovLoop, AsmCore.execIovLoop]
    have hm : (AsmCore.execWrite arm64Abi { args with a1 := base, a2 := len } mem os).mem = mem :=
      execWrite_mem_eq _ mem os
    split
    · split
      · split <;> simp [AsmCore.SyscallResult.retVal, AsmCore.SyscallResult.trap, hm]
      · split
        · simp [AsmCore.SyscallResult.retVal, hm]
        · rw [hm]; exact ih _ _
    · exact hm

private theorem execIovLoop_write_bounds (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) (mem : Memory) (os : LinuxOsState) (acc : Nat)
    (hbound : acc + (segs.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT) :
    let r := execIovLoop AsmCore.execWrite arm64Abi args mem os acc segs
    r.status = .Running →
    (r.ret.slt 0#64 = true → acc = 0) ∧
    (r.ret.slt 0#64 = false → acc ≤ r.ret.toNat ∧ r.ret.toNat ≤ acc + (segs.map fun p => p.2.toNat).sum) := by
  induction segs generalizing os acc with
  | nil =>
    intro r _
    have hlt63 : acc < 2 ^ 63 := Nat.lt_of_le_of_lt (by simpa using hbound) max_rw_count_lt_2_63
    have hlt64 : acc < 2 ^ 64 := Nat.lt_of_le_of_lt (by simpa using hbound) max_rw_count_lt_2_64
    constructor
    · intro hf; simp [r, execIovLoop, AsmCore.SyscallResult.retVal, slt_ofNat_false_of_lt hlt63] at hf
    · intro _; simp [r, execIovLoop, AsmCore.SyscallResult.retVal, ofNat_toNat_of_lt hlt64]
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    intro r hrun
    dsimp only [r, execIovLoop, AsmCore.execIovLoop] at hrun ⊢
    generalize hw0_eq : AsmCore.execWrite arm64Abi { args with a1 := base, a2 := len } mem os = w0 at hrun ⊢
    have hm0 : w0.mem = mem := hw0_eq ▸ execWrite_mem_eq _ mem os
    cases hw0st : w0.status with
    | Running =>
      simp only [hw0st] at hrun ⊢
      by_cases hneg0 : w0.ret.slt 0#64 = true
      · simp only [hneg0, ↓reduceIte] at hrun ⊢
        by_cases hacc0 : acc = 0
        · simp only [hacc0, ↓reduceIte]
          exact ⟨fun _ => trivial, fun hf => by simp [AsmCore.SyscallResult.retVal, hneg0] at hf⟩
        · simp [hacc0, AsmCore.SyscallResult.trap] at hrun
      · have hneg0f : w0.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hneg0
        simp only [hneg0f, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        have hlen_le : len.toNat ≤ MAX_RW_COUNT := by
          simp only [List.map_cons, List.sum_cons] at hbound; omega
        have hret0_le : w0.ret.toNat ≤ len.toNat := by
          have := execWrite_props_aux { args with a1 := base, a2 := len } mem os w0 hw0_eq.symm hw0st hneg0f
          simpa [Nat.min_eq_left hlen_le] using this
        by_cases hshort : w0.ret.toNat < len.toNat
        · simp only [hshort, ↓reduceIte]
          have hle_max : acc + w0.ret.toNat ≤ MAX_RW_COUNT := by
            simp only [List.map_cons, List.sum_cons] at hbound; omega
          have hlt63 : acc + w0.ret.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hle_max max_rw_count_lt_2_63
          have hlt64 : acc + w0.ret.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hle_max max_rw_count_lt_2_64
          constructor
          · intro hf; simp [AsmCore.SyscallResult.retVal, slt_ofNat_false_of_lt hlt63] at hf
          · intro _; simp only [AsmCore.SyscallResult.retVal, ofNat_toNat_of_lt hlt64, List.map_cons, List.sum_cons]; omega
        · simp only [hshort, ↓reduceIte, hm0] at hrun ⊢
          have hbound' : acc + w0.ret.toNat + (rest.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT := by
            simp only [List.map_cons, List.sum_cons] at hbound; omega
          have hih := ih w0.os (acc + w0.ret.toNat) hbound' hrun
          constructor
          · intro hneg; have := hih.1 hneg; omega
          · intro hpos; have := hih.2 hpos; simp only [List.map_cons, List.sum_cons]; omega
    | _ => simp [hw0st] at hrun

private theorem execIovLoop_read_indep (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (os : LinuxOsState) (acc : Nat) :
    let r₁ := execIovLoop AsmCore.execRead arm64Abi args m₁ os acc segs
    let r₂ := execIovLoop AsmCore.execRead arm64Abi args m₂ os acc segs
    r₁.os = r₂.os ∧ r₁.status = r₂.status ∧ r₁.ret = r₂.ret ∧
    r₁.writeRet = r₂.writeRet ∧ r₁.advancePc = r₂.advancePc := by
  induction segs generalizing m₁ m₂ os acc with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    dsimp only [execIovLoop, AsmCore.execIovLoop]
    have h0 := execReadCommon_read_indep { args with a1 := base, a2 := len } hp os false
    rcases h0 with ⟨⟨hos0, hst0, hret0, hwr0, hap0⟩, hpm0⟩
    change (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₁ os).status =
      (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₂ os).status at hst0
    change (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₁ os).os =
      (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₂ os).os at hos0
    change (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₁ os).ret =
      (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₂ os).ret at hret0
    change (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₁ os).writeRet =
      (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₂ os).writeRet at hwr0
    change (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₁ os).advancePc =
      (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₂ os).advancePc at hap0
    rw [← hst0]
    cases hst : (AsmCore.execRead arm64Abi { args with a1 := base, a2 := len } m₁ os).status with
    | Running =>
      simp only [← hret0]
      split
      · split <;> exact ⟨hos0, rfl, rfl, rfl, rfl⟩
      · split
        · exact ⟨hos0, rfl, rfl, rfl, rfl⟩
        · rw [← hos0]; exact ih hpm0 _ _
    | _ => exact ⟨hos0, hst0, hret0, hwr0, hap0⟩

private theorem execIovLoop_write_read_indep (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (os : LinuxOsState) (acc : Nat)
    (hbound : acc + (segs.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT) :
    let r₁ := execIovLoop AsmCore.execWrite arm64Abi args m₁ os acc segs
    let r₂ := execIovLoop AsmCore.execWrite arm64Abi args m₂ os acc segs
    r₁.status = .Running →
    (∀ a, InReadFootprint
      (iovTransferEvents (DivW := RegWidth) false segs
        (if !r₁.ret.slt 0#64 then r₁.ret.toNat - acc else 0)) a →
      m₁.read8 a = m₂.read8 a) →
    SameResultNonMem r₁ r₂ := by
  induction segs generalizing os acc with
  | nil =>
    intro _ _ _ _; exact sameResultNonMem_retVal rfl rfl
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    intro r₁ r₂ hrun hag
    have hstep : ∀ (w₁ w₂ : SyscallResult),
        w₁ = AsmCore.execWrite arm64Abi { args with a1 := base, a2 := len } m₁ os →
        w₂ = AsmCore.execWrite arm64Abi { args with a1 := base, a2 := len } m₂ os →
        SameResultNonMem r₁ r₂ := by
      intro w₁ w₂ hw1_eq hw2_eq
      have hr1_def : r₁ = match w₁.status with
          | .Running =>
            if w₁.ret.slt 0#64 then
              if acc = 0 then AsmCore.SyscallResult.retVal w₁.mem w₁.os w₁.ret
              else AsmCore.SyscallResult.trap w₁.mem w₁.os "vectored transfer failed after partial progress"
            else if w₁.ret.toNat < len.toNat then
              AsmCore.SyscallResult.retVal w₁.mem w₁.os (BitVec.ofNat 64 (acc + w₁.ret.toNat))
            else execIovLoop AsmCore.execWrite arm64Abi args w₁.mem w₁.os (acc + w₁.ret.toNat) rest
          | _ => w₁ := by rw [hw1_eq]; rfl
      have hr2_def : r₂ = match w₂.status with
          | .Running =>
            if w₂.ret.slt 0#64 then
              if acc = 0 then AsmCore.SyscallResult.retVal w₂.mem w₂.os w₂.ret
              else AsmCore.SyscallResult.trap w₂.mem w₂.os "vectored transfer failed after partial progress"
            else if w₂.ret.toNat < len.toNat then
              AsmCore.SyscallResult.retVal w₂.mem w₂.os (BitVec.ofNat 64 (acc + w₂.ret.toNat))
            else execIovLoop AsmCore.execWrite arm64Abi args w₂.mem w₂.os (acc + w₂.ret.toNat) rest
          | _ => w₂ := by rw [hw2_eq]; rfl
      have hm1 : w₁.mem = m₁ := hw1_eq ▸ execWrite_mem_eq _ m₁ os
      have hm2 : w₂.mem = m₂ := hw2_eq ▸ execWrite_mem_eq _ m₂ os
      cases hw1st : w₁.status with
      | Running =>
        have hlen_le_max : len.toNat ≤ MAX_RW_COUNT := by
          simp only [List.map_cons, List.sum_cons] at hbound; omega
        by_cases hneg1 : w₁.ret.slt 0#64 = true
        · have hr1_neg : r₁ = if acc = 0 then AsmCore.SyscallResult.retVal w₁.mem w₁.os w₁.ret
              else AsmCore.SyscallResult.trap w₁.mem w₁.os "vectored transfer failed after partial progress" := by
            rw [hr1_def, hw1st]; simp only [hneg1, ↓reduceIte]
          have hacc0 : acc = 0 := Classical.byContradiction fun hne => by
            rw [hr1_neg] at hrun; simp [hne, AsmCore.SyscallResult.trap] at hrun
          have hw0 : SameResultNonMem w₁ w₂ := by
            rw [hw1_eq, hw2_eq]
            apply execWrite_read_indep { args with a1 := base, a2 := len } hp os
            intro _ hnslt _
            rw [← hw1_eq, hneg1] at hnslt; cases hnslt
          rcases hw0 with ⟨hos0, hst0, hret0, _, _⟩
          have hw2st : w₂.status = .Running := hst0.symm.trans hw1st
          have hr1_val : r₁ = AsmCore.SyscallResult.retVal w₁.mem w₁.os w₁.ret := by
            rw [hr1_neg]; simp only [hacc0, ↓reduceIte]
          have hr2_val : r₂ = AsmCore.SyscallResult.retVal w₂.mem w₂.os w₂.ret := by
            rw [hr2_def, hw2st]; simp only [← hret0, hneg1, hacc0, ↓reduceIte]
          rw [hr1_val, hr2_val]
          exact sameResultNonMem_retVal hos0 hret0
        · have hneg1f : w₁.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hneg1
          have hret1_le : w₁.ret.toNat ≤ len.toNat := by
            have := execWrite_props_aux { args with a1 := base, a2 := len } m₁ os w₁ hw1_eq hw1st hneg1f
            simpa [Nat.min_eq_left hlen_le_max] using this
          by_cases hshort : w₁.ret.toNat < len.toNat
          · have hr1_eq : r₁ = AsmCore.SyscallResult.retVal w₁.mem w₁.os (BitVec.ofNat 64 (acc + w₁.ret.toNat)) := by
              rw [hr1_def, hw1st]; simp only [hneg1f, Bool.false_eq_true, ↓reduceIte, hshort]
            have hle_max : acc + w₁.ret.toNat ≤ MAX_RW_COUNT := by
              simp only [List.map_cons, List.sum_cons] at hbound; omega
            have hlt63 : acc + w₁.ret.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hle_max max_rw_count_lt_2_63
            have hlt64 : acc + w₁.ret.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hle_max max_rw_count_lt_2_64
            have hslt_r1 : (BitVec.ofNat 64 (acc + w₁.ret.toNat)).slt 0#64 = false := slt_ofNat_false_of_lt hlt63
            have htn_r1 : (BitVec.ofNat 64 (acc + w₁.ret.toNat)).toNat = acc + w₁.ret.toNat := ofNat_toNat_of_lt hlt64
            have hw0 : SameResultNonMem w₁ w₂ := by
              rw [hw1_eq, hw2_eq]
              apply execWrite_read_indep { args with a1 := base, a2 := len } hp os
              intro _ _ hpos1 a hsp1
              rw [← hw1_eq] at hpos1 hsp1
              apply hag a
              rw [hr1_eq]
              simp only [AsmCore.SyscallResult.retVal, hslt_r1, Bool.not_false, ↓reduceIte, htn_r1, Nat.add_sub_cancel_left]
              cases hwn : w₁.ret.toNat with
              | zero => omega
              | succ k =>
                have hmin : min len.toNat (k + 1) = k + 1 := Nat.min_eq_right (by omega)
                refine ⟨base, k + 1, ?_, by simpa [hwn] using hsp1⟩
                simp [iovTransferEvents, hmin]
            rcases hw0 with ⟨hos0, hst0, hret0, _, _⟩
            have hw2st : w₂.status = .Running := hst0.symm.trans hw1st
            have hr2_eq : r₂ = AsmCore.SyscallResult.retVal w₂.mem w₂.os (BitVec.ofNat 64 (acc + w₁.ret.toNat)) := by
              rw [hr2_def, hw2st]; simp only [← hret0, hneg1f, Bool.false_eq_true, ↓reduceIte, hshort]
            rw [hr1_eq, hr2_eq]
            exact sameResultNonMem_retVal hos0 rfl
          · have hret1_eq : w₁.ret.toNat = len.toNat := by omega
            have hr1_eq : r₁ = execIovLoop AsmCore.execWrite arm64Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest := by
              rw [hr1_def, hw1st]; simp only [hneg1f, Bool.false_eq_true, ↓reduceIte, hshort, hm1]
            have hrun' : (execIovLoop AsmCore.execWrite arm64Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).status = .Running :=
              hr1_eq ▸ hrun
            have hbound' : acc + w₁.ret.toNat + (rest.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT := by
              simp only [List.map_cons, List.sum_cons] at hbound; omega
            have hrf_b := execIovLoop_write_bounds args rest m₁ w₁.os (acc + w₁.ret.toNat) hbound' hrun'
            have hw0 : SameResultNonMem w₁ w₂ := by
              rw [hw1_eq, hw2_eq]
              apply execWrite_read_indep { args with a1 := base, a2 := len } hp os
              intro _ _ hpos1 a hsp1
              rw [← hw1_eq] at hpos1 hsp1
              by_cases hnegf : (execIovLoop AsmCore.execWrite arm64Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.slt 0#64 = true
              · have hacc' := hrf_b.1 hnegf; omega
              · have hnegff : (execIovLoop AsmCore.execWrite arm64Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.slt 0#64 = false :=
                  Bool.eq_false_iff.mpr hnegf
                have hrf_eq := hrf_b.2 hnegff
                apply hag a
                rw [hr1_eq]
                simp only [hnegff, Bool.not_false, ↓reduceIte]
                cases hrem : (execIovLoop AsmCore.execWrite arm64Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.toNat - acc with
                | zero => omega
                | succ k =>
                  have hmin : min len.toNat (k + 1) = len.toNat := Nat.min_eq_left (by omega)
                  refine ⟨base, len.toNat, ?_, by simpa [hret1_eq] using hsp1⟩
                  simp only [iovTransferEvents, hmin]
                  have hlen_pos : len.toNat > 0 := by omega
                  simp [hlen_pos]
            rcases hw0 with ⟨hos0, hst0, hret0, _, _⟩
            have hw2st : w₂.status = .Running := hst0.symm.trans hw1st
            have hr2_eq : r₂ = execIovLoop AsmCore.execWrite arm64Abi args m₂ w₁.os (acc + w₁.ret.toNat) rest := by
              rw [hr2_def, hw2st]
              simp only [← hret0, hneg1f, Bool.false_eq_true, ↓reduceIte, hshort, hm2, ← hos0]
            rw [hr1_eq, hr2_eq]
            apply ih w₁.os (acc + w₁.ret.toNat) hbound' hrun'
            intro a ha
            apply hag a
            rw [hr1_eq]
            by_cases hnegf : (execIovLoop AsmCore.execWrite arm64Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.slt 0#64 = true
            · simp only [hnegf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, iovTransferEvents] at ha
              rcases ha with ⟨_, _, hm, _⟩
              cases hm
            · have hnegff : (execIovLoop AsmCore.execWrite arm64Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.slt 0#64 = false :=
                Bool.eq_false_iff.mpr hnegf
              have hrf_eq := hrf_b.2 hnegff
              simp only [hnegff, Bool.not_false, ↓reduceIte] at ha ⊢
              rcases ha with ⟨ea, n, hmem_ev, hsp⟩
              cases hrem : (execIovLoop AsmCore.execWrite arm64Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.toNat - acc with
              | zero =>
                have hsub0 : (execIovLoop AsmCore.execWrite arm64Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.toNat - (acc + w₁.ret.toNat) = 0 := by omega
                rw [hsub0] at hmem_ev
                simp [iovTransferEvents] at hmem_ev
              | succ k =>
                have hmin : min len.toNat (k + 1) = len.toNat := Nat.min_eq_left (by omega)
                have hrem_next : k + 1 - len.toNat = (execIovLoop AsmCore.execWrite arm64Abi args m₁ w₁.os (acc + w₁.ret.toNat) rest).ret.toNat - (acc + w₁.ret.toNat) := by omega
                refine ⟨ea, n, ?_, hsp⟩
                simp only [iovTransferEvents, hmin, hrem_next]
                exact List.mem_append_right _ hmem_ev
      | _ =>
        have hr1_eq : r₁ = w₁ := by rw [hr1_def, hw1st]
        rw [hr1_eq, hw1st] at hrun
        cases hrun
    exact hstep _ _ rfl rfl

/-! ## 5. `Syscall.standard` Dispatch & Non-VM Write-Footprint Completeness -/

private theorem slt_false_of_toNat_lt {x : BitVec 64} (h : x.toNat < 2 ^ 63) :
    x.slt 0#64 = false := by
  have hx : x = BitVec.ofNat 64 x.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hx]
  exact slt_ofNat_false_of_lt h

private theorem applySyscallResult_status_running {s : State} {r : SyscallResult}
    (hrun : s.status = .Running) :
    (applySyscallResult s r).status = r.status := by
  cases hr : r.status <;> simp [hr, hrun]

private theorem applySyscallResult_readReg64_x0 {s : State} {r : SyscallResult}
    (hw : r.writeRet = true) :
    (applySyscallResult s r).readReg64 Reg.x0 = r.ret := by
  simp [hw, CpuState.readReg64, RegFile.read, RegFile.write]

private theorem applySyscallResult_mem (s : State) (r : SyscallResult) :
    (applySyscallResult s r).mem = r.mem := rfl

private theorem execExit_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execExit arm64Abi args mem os).mem = mem := rfl

private theorem execSetTidAddress_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execSetTidAddress arm64Abi args mem os).mem = mem := rfl

private theorem execGetpid_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execGetpid arm64Abi args mem os).mem = mem := rfl

private theorem execFcntl_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execFcntl arm64Abi args mem os).mem = mem := by
  unfold AsmCore.execFcntl; dsimp only
  repeat (first | rfl | split)

private theorem execClose_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execClose arm64Abi args mem os).mem = mem := by
  unfold AsmCore.execClose; dsimp only
  repeat (first | rfl | split)

private theorem execLseek_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execLseek arm64Abi args mem os).mem = mem := by
  unfold AsmCore.execLseek; dsimp only
  repeat (first | rfl | split)

private theorem applyOpenVerdict_mem_eq (mem : Memory) (os : LinuxOsState) (v : AsmCore.OpenVerdict) :
    (AsmCore.applyOpenVerdict mem os v).mem = mem := by
  cases v with
  | opened fd fs' ch => cases ch <;> rfl
  | errno _ => rfl
  | trap _ => rfl

private theorem execOpenat_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execOpenat arm64Abi args mem os).mem = mem := by
  unfold AsmCore.execOpenat; dsimp only
  cases AsmCore.checkOpenFlags arm64Abi (args.a2.truncate 32) with
  | some v => exact applyOpenVerdict_mem_eq mem os v
  | none =>
    dsimp only
    by_cases hcl : os.fs.hasClosedFreeStdioSlot = true
    · simp only [hcl]; rfl
    · simp only [hcl]
      cases AsmCore.readCString mem args.a1 with
      | trap _ => rfl
      | errno _ => cases os.fs.allocFd <;> rfl
      | ok _ => exact applyOpenVerdict_mem_eq mem os _

private theorem execTkill_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execTkill arm64Abi args mem os).mem = mem := by
  unfold AsmCore.execTkill; dsimp only
  split; · rfl
  split; · split <;> rfl
  split; · rfl
  split; · rfl
  split
  · split; · rfl
    split; · rfl
    split <;> rfl
  · rfl

private theorem execTgkill_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execTgkill arm64Abi args mem os).mem = mem := by
  unfold AsmCore.execTgkill; dsimp only
  split; · rfl
  split; · split <;> rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split
  · split; · rfl
    split; · rfl
    split <;> rfl
  · rfl

private theorem execFutex_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execFutex arm64Abi args mem os).mem = mem := by
  unfold AsmCore.execFutex; dsimp only
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  split <;> rfl

private theorem readIovecs_error_mem_eq (mem : Memory) (os : LinuxOsState) (vec : BitVec 64)
    (n : Nat) (r : SyscallResult) (h : readIovecs mem os vec n = .error r) :
    r.mem = mem := by
  induction n generalizing vec with
  | zero => simp [readIovecs, AsmCore.readIovecs] at h
  | succ k ih =>
    simp only [readIovecs, AsmCore.readIovecs] at h
    split at h; · cases h; rfl
    split at h; · cases h; rfl
    split at h; · cases h; rfl
    cases hrest : readIovecs mem os (vec + 16#64) k with
    | error r' =>
      simp only [hrest, Except.map] at h
      cases h
      exact ih (vec + 16#64) hrest
    | ok _ => simp [hrest, Except.map] at h

private theorem execWritev_mem_eq (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    (AsmCore.execWritev arm64Abi args mem os).mem = mem := by
  have haux : ∀ r, r = AsmCore.execWritev arm64Abi args mem os → r.mem = mem := by
    intro r hr
    unfold AsmCore.execWritev AsmCore.execRwvCommon at hr
    dsimp only at hr
    cases hst : (AsmCore.execWrite arm64Abi { args with a1 := 0#64, a2 := 0#64 } mem os).status with
    | Running =>
      rw [hst] at hr; dsimp only at hr
      let pr := (AsmCore.execWrite arm64Abi { args with a1 := 0#64, a2 := 0#64 } mem os).ret
      by_cases h1 : (pr.slt 0#64 && !(false && pr == -EISDIR)) = true
      · rw [ite_of_pos h1] at hr; subst hr; rfl
      · rw [ite_of_neg h1] at hr
        by_cases h2 : (args.a2.truncate 32).toNat > UIO_MAXIOV
        · rw [ite_of_pos h2] at hr; subst hr; rfl
        · rw [ite_of_neg h2] at hr
          by_cases h3 : (args.a2.truncate 32).toNat = 0
          · rw [ite_of_pos h3] at hr; subst hr; rfl
          · rw [ite_of_neg h3] at hr
            by_cases h4 : args.a1.toNat + 16 * (args.a2.truncate 32).toNat > arm64Abi.userVaLimit.toNat
            · rw [ite_of_pos h4] at hr; subst hr; rfl
            · rw [ite_of_neg h4] at hr
              cases hri : AsmCore.readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
              | error r' =>
                rw [hri] at hr; rw [hr]
                exact readIovecs_error_mem_eq mem os args.a1 _ r' hri
              | ok segs =>
                rw [hri] at hr; dsimp only at hr
                by_cases h5 : (segs.map fun p => p.2.toNat).sum > MAX_RW_COUNT
                · rw [ite_of_pos h5] at hr; subst hr; rfl
                · rw [ite_of_neg h5] at hr
                  by_cases h6 : (segs.any fun p => decide (p.1.toNat + p.2.toNat > arm64Abi.userVaLimit.toNat)) = true
                  · rw [ite_of_pos h6] at hr; subst hr; rfl
                  · rw [ite_of_neg h6] at hr
                    by_cases h7 : (segs.map fun p => p.2.toNat).sum = 0
                    · rw [ite_of_pos h7] at hr; subst hr; rfl
                    · rw [ite_of_neg h7] at hr
                      cases hfd : os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
                      | none =>
                        rw [hfd] at hr; dsimp only at hr
                        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hr
                        cases hrl : os.rlimits.rlimFsize <;> (rw [hrl] at hr; dsimp only at hr; subst hr; exact execIovLoop_write_mem_eq args segs mem os 0)
                      | some desc =>
                        rw [hfd] at hr; dsimp only at hr
                        split at hr
                        · subst hr; rfl
                        · simp only [Bool.not_false, ↓reduceIte] at hr
                          cases hrl : os.rlimits.rlimFsize with
                          | none => rw [hrl] at hr; dsimp only at hr; subst hr; exact execIovLoop_write_mem_eq args segs mem os 0
                          | some lim =>
                            rw [hrl] at hr; dsimp only at hr
                            split at hr
                            · split at hr
                              · subst hr; unfold AsmCore.fsizeExceededResult; dsimp only; split
                                · rfl
                                · split <;> rfl
                              · subst hr; exact execIovLoop_write_mem_eq args _ mem os 0
                            · subst hr; exact execIovLoop_write_mem_eq args segs mem os 0
    | _ => rw [hst] at hr; subst hr; rfl
  exact haux _ rfl

private theorem dispatch_cons_cases (k : BitVec 64) (h : Syscall.SyscallRel)
    (rest : List (BitVec 64 × Syscall.SyscallRel)) (s s' : State)
    (hs : Syscall.dispatch ((k, h) :: rest) s s') :
    (s.readReg64 Reg.x8 = k ∧ h s s') ∨ (s.readReg64 Reg.x8 ≠ k ∧ Syscall.dispatch rest s s') := by
  unfold Syscall.dispatch at hs ⊢
  simp only [List.find?] at hs
  cases hk : (k == s.readReg64 Reg.x8) with
  | true =>
    rw [hk] at hs
    have heq : k = s.readReg64 Reg.x8 := by simpa using hk
    exact Or.inl ⟨heq.symm, hs⟩
  | false =>
    rw [hk] at hs
    have hne : s.readReg64 Reg.x8 ≠ k := fun heq => by rw [heq] at hk; simp at hk
    exact Or.inr ⟨hne, hs⟩

private inductive StandardCase (s s' : State) : Prop where
  | read             (hnr : s.readReg64 Reg.x8 = SYS_READ) (h : s' = execRead s)
  | write            (hnr : s.readReg64 Reg.x8 = SYS_WRITE) (h : s' = execWrite s)
  | readv            (hnr : s.readReg64 Reg.x8 = SYS_READV) (h : s' = execReadv s)
  | writev           (hnr : s.readReg64 Reg.x8 = SYS_WRITEV) (h : s' = execWritev s)
  | exit             (hnr : s.readReg64 Reg.x8 = SYS_EXIT) (h : s' = execExit s)
  | exitGroup        (hnr : s.readReg64 Reg.x8 = SYS_EXIT_GROUP) (h : s' = execExit s)
  | fcntl            (hnr : s.readReg64 Reg.x8 = SYS_FCNTL) (h : s' = execFcntl s)
  | ioctl            (hnr : s.readReg64 Reg.x8 = SYS_IOCTL) (h : s' = execIoctl s)
  | openat           (hnr : s.readReg64 Reg.x8 = SYS_OPENAT) (h : s' = execOpenat s)
  | close            (hnr : s.readReg64 Reg.x8 = SYS_CLOSE) (h : s' = execClose s)
  | lseek            (hnr : s.readReg64 Reg.x8 = SYS_LSEEK) (h : s' = execLseek s)
  | pread64          (hnr : s.readReg64 Reg.x8 = SYS_PREAD64) (h : s' = execPread64 s)
  | fstat            (hnr : s.readReg64 Reg.x8 = SYS_FSTAT) (h : s' = execFstat s)
  | ppoll            (hnr : s.readReg64 Reg.x8 = SYS_PPOLL) (h : s' = execPpoll s)
  | brk              (hnr : s.readReg64 Reg.x8 = SYS_BRK) (h : s' = execBrk s)
  | munmap           (hnr : s.readReg64 Reg.x8 = SYS_MUNMAP) (h : s' = execMunmap s)
  | mremap           (hnr : s.readReg64 Reg.x8 = SYS_MREMAP) (h : execMremapRel s s')
  | mmap             (hnr : s.readReg64 Reg.x8 = SYS_MMAP) (h : execMmapRel s s')
  | mprotect         (hnr : s.readReg64 Reg.x8 = SYS_MPROTECT) (h : s' = execMprotect s)
  | madvise          (hnr : s.readReg64 Reg.x8 = SYS_MADVISE) (h : s' = execMadvise s)
  | tkill            (hnr : s.readReg64 Reg.x8 = SYS_TKILL) (h : s' = execTkill s)
  | tgkill           (hnr : s.readReg64 Reg.x8 = SYS_TGKILL) (h : s' = execTgkill s)
  | sigaltstack      (hnr : s.readReg64 Reg.x8 = SYS_SIGALTSTACK) (h : s' = execSigaltstack s)
  | rtSigaction      (hnr : s.readReg64 Reg.x8 = SYS_RT_SIGACTION) (h : s' = execRtSigaction s)
  | rtSigprocmask    (hnr : s.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK) (h : s' = execRtSigprocmask s)
  | clockGettime     (hnr : s.readReg64 Reg.x8 = SYS_CLOCK_GETTIME) (h : execClockGettimeRel s s')
  | getrandom        (hnr : s.readReg64 Reg.x8 = SYS_GETRANDOM) (h : execGetrandomRel s s')
  | setTidAddress    (hnr : s.readReg64 Reg.x8 = SYS_SET_TID_ADDRESS) (h : s' = execSetTidAddress s)
  | futex            (hnr : s.readReg64 Reg.x8 = SYS_FUTEX) (h : s' = execFutex s)
  | schedGetaffinity (hnr : s.readReg64 Reg.x8 = SYS_SCHED_GETAFFINITY) (h : execSchedGetaffinityRel s s')
  | getpid           (hnr : s.readReg64 Reg.x8 = SYS_GETPID) (h : s' = execGetpid s)
  | gettid           (hnr : s.readReg64 Reg.x8 = SYS_GETTID) (h : s' = execGetpid s)
  | unmodeled        (hnotVm : isVmSyscall (s.readReg64 Reg.x8) = false)
                     (hnone : Syscall.standardTable.find? (·.1 == s.readReg64 Reg.x8) = none)
                     (h : s' = s.setStatus (.Exception "unmodeled syscall (svc)"))

private theorem standard_to_case {s s' : State} (h : Syscall.standard s s') : StandardCase s s' := by
  unfold Syscall.standard Syscall.standardTable Syscall.stdioTable Syscall.fileIoOnlyTable
    Syscall.pollTable Syscall.allocTable Syscall.signalsTable Syscall.timeTable
    Syscall.randomTable Syscall.miscTable at h
  dsimp only [List.append_assoc, List.cons_append, List.nil_append] at h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h01, h⟩; · exact .read hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h02, h⟩; · exact .write hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h03, h⟩; · exact .readv hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h04, h⟩; · exact .writev hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h05, h⟩; · exact .exit hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h06, h⟩; · exact .exitGroup hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h07, h⟩; · exact .fcntl hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h08, h⟩; · exact .ioctl hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h09, h⟩; · exact .openat hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h10, h⟩; · exact .close hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h11, h⟩; · exact .lseek hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h12, h⟩; · exact .pread64 hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h13, h⟩; · exact .fstat hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h14, h⟩; · exact .ppoll hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨hne_brk, h⟩; · exact .brk hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨hne_munmap, h⟩; · exact .munmap hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨hne_mremap, h⟩; · exact .mremap hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨hne_mmap, h⟩; · exact .mmap hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨hne_mprotect, h⟩; · exact .mprotect hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨hne_madvise, h⟩; · exact .madvise hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h21, h⟩; · exact .tkill hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h22, h⟩; · exact .tgkill hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h23, h⟩; · exact .sigaltstack hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h24, h⟩; · exact .rtSigaction hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h25, h⟩; · exact .rtSigprocmask hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h26, h⟩; · exact .clockGettime hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h27, h⟩; · exact .getrandom hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h28, h⟩; · exact .setTidAddress hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h29, h⟩; · exact .futex hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h30, h⟩; · exact .schedGetaffinity hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h31, h⟩; · exact .getpid hnr h
  rcases dispatch_cons_cases _ _ _ _ _ h with ⟨hnr, h⟩ | ⟨h32, h⟩; · exact .gettid hnr h
  refine .unmodeled ?_ ?_ h
  · simp [isVmSyscall, hne_brk, hne_munmap, hne_mremap, hne_mmap, hne_mprotect, hne_madvise]
  · unfold Syscall.standardTable Syscall.stdioTable Syscall.fileIoOnlyTable
      Syscall.pollTable Syscall.allocTable Syscall.signalsTable Syscall.timeTable
      Syscall.randomTable Syscall.miscTable
    have hbeq : ∀ {k : BitVec 64}, s.readReg64 Reg.x8 ≠ k → (k == s.readReg64 Reg.x8) = false :=
      fun hne => beq_false_of_ne (Ne.symm hne)
    simp only [List.cons_append, List.nil_append, List.find?_cons, List.find?_nil,
      hbeq h01, hbeq h02, hbeq h03, hbeq h04, hbeq h05, hbeq h06, hbeq h07, hbeq h08,
      hbeq h09, hbeq h10, hbeq h11, hbeq h12, hbeq h13, hbeq h14, hbeq hne_brk, hbeq hne_munmap,
      hbeq hne_mremap, hbeq hne_mmap, hbeq hne_mprotect, hbeq hne_madvise, hbeq h21, hbeq h22,
      hbeq h23, hbeq h24, hbeq h25, hbeq h26, hbeq h27, hbeq h28, hbeq h29, hbeq h30, hbeq h31,
      hbeq h32]

private theorem execIoctl_write_footprint (s : State) (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_IOCTL) :
    ∀ a, (execIoctl s).mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s (execIoctl s)) a := by
  intro a hdiff
  unfold execIoctl at hdiff ⊢
  generalize hr_eq : AsmCore.execIoctl arm64Abi (arm64Args s) s.mem s.os = r at hdiff ⊢
  have haux : ∀ r0, r0 = AsmCore.execIoctl arm64Abi (arm64Args s) s.mem s.os →
      r0.mem.cells a ≠ s.mem.cells a →
      r0.status = .Running ∧ r0.ret = 0#64 ∧ r0.writeRet = true ∧
      ∃ n,
        (((arm64Args s).a1.truncate 32 = AsmCore.FIONREAD_W32 ∧ n = 4) ∨
         ((arm64Args s).a1.truncate 32 = AsmCore.TIOCGWINSZ_W32 ∧ n = 8) ∨
         ((arm64Args s).a1.truncate 32 = AsmCore.TCGETS_W32 ∧ n = 36)) ∧
        InSpan (arm64Args s).a2 n a := by
    intro r0 hr0 hd
    unfold AsmCore.execIoctl at hr0; dsimp only at hr0
    by_cases hneg : ((arm64Args s).a0.truncate 32).slt 0#32 = true
    · rw [ite_of_pos hneg] at hr0; subst hr0; exact absurd rfl hd
    · rw [ite_of_neg hneg] at hr0
      cases hfd : s.os.fs.fds (((arm64Args s).a0.truncate 32).zeroExtend 64) with
      | none =>
        rw [hfd] at hr0; dsimp only at hr0
        split at hr0 <;> (subst hr0; exact absurd rfl hd)
      | some desc =>
        rw [hfd] at hr0; dsimp only at hr0
        by_cases hcl : ((desc.kind == .localFile || desc.kind == .localDir || desc.kind == .stdio) &&
            ((arm64Args s).a1.truncate 32 == AsmCore.FIOCLEX_W32 || (arm64Args s).a1.truncate 32 == AsmCore.FIONCLEX_W32)) = true
        · rw [ite_of_pos hcl] at hr0; subst hr0; exact absurd rfl hd
        · rw [ite_of_neg hcl] at hr0
          by_cases hstd : (desc.kind == .stdio) = true
          · rw [ite_of_pos hstd] at hr0
            by_cases htty : AsmCore.isTtyOnlyIoctl ((arm64Args s).a1.truncate 32) = true
            · rw [ite_of_pos htty] at hr0
              cases hsk : s.os.fs.stdioKindOf (((arm64Args s).a0.truncate 32).zeroExtend 64) desc with
              | pipe => rw [hsk] at hr0; dsimp only at hr0; subst hr0; exact absurd rfl hd
              | regFile => rw [hsk] at hr0; dsimp only at hr0; subst hr0; exact absurd rfl hd
              | tty =>
                rw [hsk] at hr0; dsimp only at hr0
                by_cases hws : ((arm64Args s).a1.truncate 32 == AsmCore.TIOCGWINSZ_W32) = true
                · rw [ite_of_pos hws] at hr0
                  split at hr0
                  · subst hr0; exact absurd rfl hd
                  · subst hr0
                    have hsp := writeBytes_cells_diff_inSpan hd
                    exact ⟨rfl, rfl, rfl, 8, Or.inr (Or.inl ⟨by simpa using hws, rfl⟩), hsp⟩
                · rw [ite_of_neg hws] at hr0
                  by_cases htc : ((arm64Args s).a1.truncate 32 == AsmCore.TCGETS_W32) = true
                  · rw [ite_of_pos htc] at hr0
                    split at hr0
                    · subst hr0; exact absurd rfl hd
                    · subst hr0
                      have hsp := writeBytes_cells_diff_inSpan hd
                      have hlen36 : s.os.fs.ttyTermios.toBytes.length = 36 := by
                        simp only [AsmCore.TtyTermios.toBytes, List.length_append, List.length_cons,
                          List.length_nil, Vector.length_toList]
                      rw [hlen36] at hsp
                      exact ⟨rfl, rfl, rfl, 36, Or.inr (Or.inr ⟨by simpa using htc, rfl⟩), hsp⟩
                  · rw [ite_of_neg htc] at hr0; subst hr0; exact absurd rfl hd
            · rw [ite_of_neg htty] at hr0; subst hr0; exact absurd rfl hd
          · rw [ite_of_neg hstd] at hr0
            by_cases hf : (desc.kind != .localFile) = true
            · rw [ite_of_pos hf] at hr0; subst hr0; exact absurd rfl hd
            · rw [ite_of_neg hf] at hr0
              by_cases hfr : ((arm64Args s).a1.truncate 32 == AsmCore.FIONREAD_W32) = true
              · rw [ite_of_pos hfr] at hr0
                by_cases hef : (!decide ((arm64Args s).a2.toNat + 4 ≤ 2 ^ 64) || !s.mem.canWrite (arm64Args s).a2 4) = true
                · rw [ite_of_pos hef] at hr0; subst hr0; exact absurd rfl hd
                · rw [ite_of_neg hef] at hr0; subst hr0
                  have hsp := writeBytes_cells_diff_inSpan hd
                  rw [leBytes32_length] at hsp
                  exact ⟨rfl, rfl, rfl, 4, Or.inl ⟨by simpa using hfr, rfl⟩, hsp⟩
              · rw [ite_of_neg hfr] at hr0
                by_cases htty : AsmCore.isTtyOnlyIoctl ((arm64Args s).a1.truncate 32) = true
                · rw [ite_of_pos htty] at hr0; subst hr0; exact absurd rfl hd
                · rw [ite_of_neg htty] at hr0; subst hr0; exact absurd rfl hd
  have ⟨hrst, hret, hwr, n, hcmdn, hsp⟩ := haux r hr_eq.symm hdiff
  have hst' : (applySyscallResult s r).status = .Running := by
    rw [applySyscallResult_status_running hrun, hrst]
  have hx0' : (applySyscallResult s r).readReg64 Reg.x0 = 0#64 := by
    rw [applySyscallResult_readReg64_x0 hwr, hret]
  rcases hcmdn with ⟨hcmd, rfl⟩ | ⟨hcmd, rfl⟩ | ⟨hcmd, rfl⟩
  · have hw1 : s.readReg32 Reg.x1 = 0x541B#32 := by simpa [CpuState.readReg32, AsmCore.FIONREAD_W32] using hcmd
    refine ⟨s.readReg64 Reg.x2, 4, ?_, hsp⟩
    unfold linuxSvcEffects; rw [hst', hnr, hx0', hw1]; simp [SYS_IOCTL]
  · have hw1 : s.readReg32 Reg.x1 = 0x5413#32 := by simpa [CpuState.readReg32, AsmCore.TIOCGWINSZ_W32] using hcmd
    refine ⟨s.readReg64 Reg.x2, 8, ?_, hsp⟩
    unfold linuxSvcEffects; rw [hst', hnr, hx0', hw1]; simp [SYS_IOCTL]
  · have hw1 : s.readReg32 Reg.x1 = 0x5401#32 := by simpa [CpuState.readReg32, AsmCore.TCGETS_W32] using hcmd
    refine ⟨s.readReg64 Reg.x2, 36, ?_, hsp⟩
    unfold linuxSvcEffects; rw [hst', hnr, hx0', hw1]; simp [SYS_IOCTL]

private theorem execReadCommon_writeRet_of_running (args : SyscallArgs) (mem : Memory)
    (os : LinuxOsState) (useExplicitPos : Bool) (r : SyscallResult)
    (hr : r = AsmCore.execReadCommon arm64Abi args mem os useExplicitPos)
    (hrun : r.status = .Running) : r.writeRet = true := by
  have hite : ∀ {P : Prop} [Decidable P] {a b : SyscallResult},
      (a.status = .Running → a.writeRet = true) →
      (b.status = .Running → b.writeRet = true) →
      (if P then a else b).status = .Running → (if P then a else b).writeRet = true := by
    intro P _ a b ha hb; by_cases h : P <;> simp only [h, ↓reduceIte]
    · exact ha
    · exact hb
  subst hr
  revert hrun
  unfold AsmCore.execReadCommon; dsimp only
  apply hite; · intro _; rfl
  apply hite; · intro _; rfl
  cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
  | none =>
    dsimp only; apply hite
    · intro h; cases h
    · intro _; rfl
  | some desc =>
    dsimp only
    apply hite
    · repeat (first | (intro _; rfl) | apply hite)
    · apply hite; · intro h; cases h
      apply hite; · intro _; rfl
      apply hite; · intro _; rfl
      apply hite
      · apply hite
        · cases os.fs.stdinQueue with
          | cons _ _ =>
            dsimp only; apply hite; · intro _; rfl
            apply hite; · intro _; rfl
            intro h; cases h
          | nil =>
            dsimp only; apply hite <;> (intro _; rfl)
        · apply hite; · intro _; rfl
          apply hite; · intro _; rfl
          intro h; cases h
      · apply hite; · intro _; rfl
        apply hite; · intro _; rfl
        apply hite; · intro _; rfl
        intro h; cases h

private theorem execRead_write_footprint (s : State) (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_READ)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execRead s)) :
    ∀ a, (execRead s).mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s (execRead s)) a := by
  intro a hdiff
  unfold execRead at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execRead arm64Abi (arm64Args s) s.mem s.os = r at hdiff hnovt ⊢
  cases hrst : r.status with
  | Running =>
    have hprops := execReadCommon_props_aux (arm64Args s) s.mem s.os false r hr_eq.symm hrst
    by_cases hslt : r.ret.slt 0#64 = true
    · exact absurd (congrArg (fun m => m.cells a) (hprops.1 hslt)) hdiff
    · have hsltf : r.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hslt
      have ⟨_, _, hwf⟩ := hprops.2 hsltf
      have ⟨hpos, hsp⟩ := hwf a hdiff
      have hwr := execReadCommon_writeRet_of_running (arm64Args s) s.mem s.os false r hr_eq.symm hrst
      have hst' : (applySyscallResult s r).status = .Running := by
        rw [applySyscallResult_status_running hrun, hrst]
      have hx0' : (applySyscallResult s r).readReg64 Reg.x0 = r.ret :=
        applySyscallResult_readReg64_x0 hwr
      refine ⟨s.readReg64 Reg.x1, r.ret.toNat, ?_, hsp⟩
      unfold linuxSvcEffects
      rw [hst', hnr, hx0']
      simp [SYS_READ, hsltf, hpos]
  | _ =>
    have hst' : (applySyscallResult s r).status = r.status := applySyscallResult_status_running hrun
    rw [hrst] at hst'
    unfold linuxSvcEffects at hnovt
    rw [hst', hnr] at hnovt
    simp [SYS_READ] at hnovt

private theorem execPread64_write_footprint (s : State) (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_PREAD64)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execPread64 s)) :
    ∀ a, (execPread64 s).mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s (execPread64 s)) a := by
  intro a hdiff
  unfold execPread64 at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execPread64 arm64Abi (arm64Args s) s.mem s.os = r at hdiff hnovt ⊢
  cases hrst : r.status with
  | Running =>
    have hprops := execReadCommon_props_aux (arm64Args s) s.mem s.os true r hr_eq.symm hrst
    by_cases hslt : r.ret.slt 0#64 = true
    · exact absurd (congrArg (fun m => m.cells a) (hprops.1 hslt)) hdiff
    · have hsltf : r.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hslt
      have ⟨_, _, hwf⟩ := hprops.2 hsltf
      have ⟨hpos, hsp⟩ := hwf a hdiff
      have hwr := execReadCommon_writeRet_of_running (arm64Args s) s.mem s.os true r hr_eq.symm hrst
      have hst' : (applySyscallResult s r).status = .Running := by
        rw [applySyscallResult_status_running hrun, hrst]
      have hx0' : (applySyscallResult s r).readReg64 Reg.x0 = r.ret :=
        applySyscallResult_readReg64_x0 hwr
      refine ⟨s.readReg64 Reg.x1, r.ret.toNat, ?_, hsp⟩
      unfold linuxSvcEffects
      rw [hst', hnr, hx0']
      simp [SYS_PREAD64, hsltf, hpos]
  | _ =>
    have hst' : (applySyscallResult s r).status = r.status := applySyscallResult_status_running hrun
    rw [hrst] at hst'
    unfold linuxSvcEffects at hnovt
    rw [hst', hnr] at hnovt
    simp [SYS_PREAD64] at hnovt

private theorem execIovLoop_writeRet_of_running (step : SyscallHandler) (args : SyscallArgs)
    (segs : List (BitVec 64 × BitVec 64)) (mem : Memory) (os : LinuxOsState) (acc : Nat)
    (hrun : (execIovLoop step arm64Abi args mem os acc segs).status = .Running) :
    (execIovLoop step arm64Abi args mem os acc segs).writeRet = true := by
  induction segs generalizing mem os acc with
  | nil => rfl
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    dsimp only [execIovLoop, AsmCore.execIovLoop] at hrun ⊢
    generalize hr0_eq : step arm64Abi { args with a1 := base, a2 := len } mem os = r0 at hrun ⊢
    cases hr0st : r0.status with
    | Running =>
      simp only [hr0st] at hrun ⊢
      by_cases hneg : r0.ret.slt 0#64 = true
      · rw [ite_of_pos hneg] at hrun ⊢
        by_cases hacc : acc = 0
        · rw [ite_of_pos hacc]; rfl
        · rw [ite_of_neg hacc] at hrun; cases hrun
      · rw [ite_of_neg hneg] at hrun ⊢
        by_cases hshort : r0.ret.toNat < len.toNat
        · rw [ite_of_pos hshort]; rfl
        · rw [ite_of_neg hshort] at hrun ⊢
          exact ih r0.mem r0.os (acc + r0.ret.toNat) hrun
    | _ =>
      simp only [hr0st] at hrun
      cases hrun

private theorem execReadv_write_footprint (s : State) (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_READV)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execReadv s)) :
    ∀ a, (execReadv s).mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s (execReadv s)) a := by
  intro a hdiff
  unfold execReadv at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execReadv arm64Abi (arm64Args s) s.mem s.os = r at hdiff hnovt ⊢
  cases hrst : r.status with
  | Running =>
    have hst' : (applySyscallResult s r).status = .Running := by
      rw [applySyscallResult_status_running hrun, hrst]
    have hle1024 : ¬ (s.readReg32 Reg.x2).toNat > 1024 := by
      intro hgt
      unfold linuxSvcEffects at hnovt
      rw [hst', hnr] at hnovt
      simp [SYS_READV, hgt] at hnovt
    cases hiov : readLogicalIovecsAux s.mem (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat with
    | none =>
      unfold linuxSvcEffects at hnovt
      rw [hst', hnr] at hnovt
      simp [SYS_READV, hle1024, hiov] at hnovt
    | some iovs =>
      have hri : readIovecs s.mem s.os (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat = .ok iovs :=
        readLogicalIovecsAux_to_readIovecs s.mem s.os _ _ iovs hiov
      have hloop : r = execIovLoop AsmCore.execRead arm64Abi (arm64Args s) s.mem s.os 0 iovs ∧
          (iovs.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT := by
        have hr0 := hr_eq.symm
        unfold AsmCore.execReadv AsmCore.execRwvCommon at hr0
        dsimp only at hr0
        cases hps : (AsmCore.execRead arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).status with
        | Running =>
          rw [hps] at hr0; dsimp only at hr0
          let pr := (AsmCore.execRead arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).ret
          by_cases h1 : (pr.slt 0#64 && !(true && pr == -EISDIR)) = true
          · rw [ite_of_pos h1] at hr0; rw [hr0] at hdiff; exact absurd rfl hdiff
          · rw [ite_of_neg h1] at hr0
            by_cases h2 : ((arm64Args s).a2.truncate 32).toNat > UIO_MAXIOV
            · rw [ite_of_pos h2] at hr0; rw [hr0] at hdiff; exact absurd rfl hdiff
            · rw [ite_of_neg h2] at hr0
              by_cases h3 : ((arm64Args s).a2.truncate 32).toNat = 0
              · rw [ite_of_pos h3] at hr0; rw [hr0] at hdiff; exact absurd rfl hdiff
              · rw [ite_of_neg h3] at hr0
                by_cases h4 : (arm64Args s).a1.toNat + 16 * ((arm64Args s).a2.truncate 32).toNat > arm64Abi.userVaLimit.toNat
                · rw [ite_of_pos h4] at hr0; rw [hr0] at hdiff; exact absurd rfl hdiff
                · rw [ite_of_neg h4] at hr0
                  have hri' : AsmCore.readIovecs s.mem s.os (arm64Args s).a1 ((arm64Args s).a2.truncate 32).toNat = .ok iovs := hri
                  rw [hri'] at hr0; dsimp only at hr0
                  by_cases hmax : (iovs.map fun p => p.2.toNat).sum > MAX_RW_COUNT
                  · rw [ite_of_pos hmax] at hr0; rw [hr0] at hrst; cases hrst
                  · rw [ite_of_neg hmax] at hr0
                    by_cases h6 : (iovs.any fun p => decide (p.1.toNat + p.2.toNat > arm64Abi.userVaLimit.toNat)) = true
                    · rw [ite_of_pos h6] at hr0; rw [hr0] at hdiff; exact absurd rfl hdiff
                    · rw [ite_of_neg h6] at hr0
                      by_cases h7 : (iovs.map fun p => p.2.toNat).sum = 0
                      · rw [ite_of_pos h7] at hr0; rw [hr0] at hdiff; exact absurd rfl hdiff
                      · rw [ite_of_neg h7] at hr0
                        cases hfd : s.os.fs.fds (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) with
                        | none =>
                          rw [hfd] at hr0; dsimp only at hr0
                          exact ⟨hr0, by omega⟩
                        | some desc =>
                          rw [hfd] at hr0; dsimp only at hr0
                          split at hr0
                          · rw [hr0] at hdiff; exact absurd rfl hdiff
                          · exact ⟨hr0, by omega⟩
        | _ => rw [hps] at hr0; rw [hr0] at hdiff; exact absurd rfl hdiff
      rcases hloop with ⟨hr_loop, hbound⟩
      have hprops := execIovLoop_read_write_footprint (arm64Args s) iovs s.mem s.os 0 (by omega)
      dsimp only at hprops
      rw [← hr_loop] at hprops
      have hprops' := hprops hrst
      by_cases hslt : r.ret.slt 0#64 = true
      · exact absurd (congrArg (fun m => m.cells a) (hprops'.1 hslt).2) hdiff
      · have hsltf : r.ret.slt 0#64 = false := Bool.eq_false_iff.mpr hslt
        have ⟨_, _, hwf⟩ := hprops'.2 hsltf
        have hmem_buf := hwf a hdiff
        simp only [Nat.sub_zero] at hmem_buf
        rcases hmem_buf with ⟨ea, n, hmem_ev, hsp⟩
        have hwr : r.writeRet = true := by
          rw [hr_loop]
          exact execIovLoop_writeRet_of_running AsmCore.execRead (arm64Args s) iovs s.mem s.os 0 (hr_loop ▸ hrst)
        have hx0' : (applySyscallResult s r).readReg64 Reg.x0 = r.ret :=
          applySyscallResult_readReg64_x0 hwr
        refine ⟨ea, n, ?_, hsp⟩
        unfold linuxSvcEffects
        rw [hst', hnr, hx0']
        simp only [SYS_READV, hle1024, ↓reduceIte, hiov, hsltf, Bool.not_false]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hmem_ev))
  | _ =>
    have hst' : (applySyscallResult s r).status = r.status := applySyscallResult_status_running hrun
    rw [hrst] at hst'
    unfold linuxSvcEffects at hnovt
    rw [hst', hnr] at hnovt
    simp [SYS_READV] at hnovt

private theorem execFstat_write_footprint (s : State) (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_FSTAT) :
    ∀ a, (execFstat s).mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s (execFstat s)) a := by
  intro a hdiff
  unfold execFstat at hdiff ⊢
  generalize hr_eq : AsmCore.execFstat arm64Abi (arm64Args s) s.mem s.os = r at hdiff ⊢
  have haux : ∀ r0, r0 = AsmCore.execFstat arm64Abi (arm64Args s) s.mem s.os →
      r0.mem.cells a ≠ s.mem.cells a →
      r0.status = .Running ∧ r0.ret = 0#64 ∧ r0.writeRet = true ∧ InSpan (arm64Args s).a1 128 a := by
    intro r0 hr0 hd
    unfold AsmCore.execFstat at hr0; dsimp only at hr0
    by_cases h1 : ((arm64Args s).a0.truncate 32).slt 0#32 = true
    · rw [ite_of_pos h1] at hr0; subst hr0; exact absurd rfl hd
    · rw [ite_of_neg h1] at hr0
      cases hfd : s.os.fs.fds (((arm64Args s).a0.truncate 32).zeroExtend 64) with
      | none =>
        rw [hfd] at hr0; dsimp only at hr0
        split at hr0 <;> (subst hr0; exact absurd rfl hd)
      | some desc =>
        rw [hfd] at hr0; dsimp only at hr0
        by_cases hstd : (desc.kind == .stdio) = true
        · rw [ite_of_pos hstd] at hr0
          cases hsk : s.os.fs.stdioKindOf (((arm64Args s).a0.truncate 32).zeroExtend 64) desc with
          | regFile =>
            rw [hsk] at hr0; dsimp only at hr0
            split at hr0
            · subst hr0; exact absurd rfl hd
            · subst hr0
              have hsp := writeBytes_cells_diff_inSpan hd
              rw [encodeGenericStat_length] at hsp
              exact ⟨rfl, rfl, rfl, hsp⟩
          | pipe =>
            rw [hsk] at hr0; dsimp only at hr0
            split at hr0
            · subst hr0; exact absurd rfl hd
            · subst hr0
              have hsp := writeBytes_cells_diff_inSpan hd
              have hlen : (AsmCore.encodeGenericStdioStat .pipe).length = 128 := by decide +kernel
              rw [hlen] at hsp
              exact ⟨rfl, rfl, rfl, hsp⟩
          | tty =>
            rw [hsk] at hr0; dsimp only at hr0
            split at hr0
            · subst hr0; exact absurd rfl hd
            · subst hr0
              have hsp := writeBytes_cells_diff_inSpan hd
              have hlen : (AsmCore.encodeGenericStdioStat .tty).length = 128 := by decide +kernel
              rw [hlen] at hsp
              exact ⟨rfl, rfl, rfl, hsp⟩
        · rw [ite_of_neg hstd] at hr0
          by_cases hk : (desc.kind != .localFile && desc.kind != .localDir) = true
          · rw [ite_of_pos hk] at hr0; subst hr0; exact absurd rfl hd
          · rw [ite_of_neg hk] at hr0
            let entry := if desc.kind == .localDir then FsEntry.dir else (s.os.fs.files desc.path).getD (.file [])
            by_cases hcw : (!s.mem.canWrite (arm64Args s).a1 (arm64Abi.encodeStat entry).length) = true
            · rw [ite_of_pos hcw] at hr0; subst hr0; exact absurd rfl hd
            · rw [ite_of_neg hcw] at hr0; subst hr0
              have hsp := writeBytes_cells_diff_inSpan hd
              rw [encodeGenericStat_length] at hsp
              exact ⟨rfl, rfl, rfl, hsp⟩
  have ⟨hrst, hret, hwr, hsp⟩ := haux r hr_eq.symm hdiff
  have hst' : (applySyscallResult s r).status = .Running := by
    rw [applySyscallResult_status_running hrun, hrst]
  have hx0' : (applySyscallResult s r).readReg64 Reg.x0 = 0#64 := by
    rw [applySyscallResult_readReg64_x0 hwr, hret]
  refine ⟨s.readReg64 Reg.x1, 128, ?_, hsp⟩
  unfold linuxSvcEffects
  rw [hst', hnr, hx0']
  simp [SYS_FSTAT]

private theorem execClockGettimeRel_write_footprint {s s' : State} (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_CLOCK_GETTIME) (h : execClockGettimeRel s s') :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  intro a hdiff
  unfold execClockGettimeRel AsmCore.execClockGettimeRel at h
  dsimp only at h
  by_cases h1 : ((arm64Args s).a0.truncate 32).toNat > 7
  · rw [ite_of_pos h1] at h; rw [h] at hdiff; exact absurd rfl hdiff
  · rw [ite_of_neg h1] at h
    by_cases h2 : (!s.mem.canWrite (arm64Args s).a1 16) = true
    · rw [ite_of_pos h2] at h; rw [h] at hdiff; exact absurd rfl hdiff
    · rw [ite_of_neg h2] at h
      rcases h with ⟨ts, hs'⟩
      subst hs'
      have hsp := writeBytes_cells_diff_inSpan hdiff
      rw [encodeTimespec_length] at hsp
      have hst' : (applySyscallResult s (AsmCore.SyscallResult.retVal (s.mem.writeBytes (arm64Args s).a1 (encodeTimespec ts)) s.os 0#64)).status = .Running :=
        applySyscallResult_status_running hrun
      have hx0' : (applySyscallResult s (AsmCore.SyscallResult.retVal (s.mem.writeBytes (arm64Args s).a1 (encodeTimespec ts)) s.os 0#64)).readReg64 Reg.x0 = 0#64 :=
        applySyscallResult_retVal_x0 s _ _ 0#64
      refine ⟨s.readReg64 Reg.x1, 16, ?_, hsp⟩
      unfold linuxSvcEffects
      rw [hst', hnr, hx0']
      simp [SYS_CLOCK_GETTIME]

private theorem execSchedGetaffinityRel_write_footprint {s s' : State} (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_SCHED_GETAFFINITY) (h : execSchedGetaffinityRel s s') :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  intro a hdiff
  unfold execSchedGetaffinityRel AsmCore.execSchedGetaffinityRel at h
  dsimp only at h
  by_cases h1 : (((s.readReg64 Reg.x1).truncate 32 * 8#32) == 0#32 || ((s.readReg64 Reg.x1).truncate 32 &&& 7#32) != 0#32) = true
  · rw [ite_of_pos h1] at h; rw [h] at hdiff; exact absurd rfl hdiff
  · rw [ite_of_neg h1] at h
    have hand0 : ((s.readReg64 Reg.x1).truncate 32 &&& 7#32) = 0#32 := by
      have hf : (((s.readReg64 Reg.x1).truncate 32 * 8#32) == 0#32 || ((s.readReg64 Reg.x1).truncate 32 &&& 7#32) != 0#32) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
      exact hf.2
    have hlen_mod8 : ((s.readReg64 Reg.x1).truncate 32).toNat % 8 = 0 := by
      have htn := congrArg BitVec.toNat hand0
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at htn
      have hmod : ((s.readReg64 Reg.x1).truncate 32).toNat &&& 7 =
          ((s.readReg64 Reg.x1).truncate 32).toNat % 8 :=
        Nat.and_two_pow_sub_one_eq_mod _ 3
      rw [← hmod]
      simpa using htn
    rcases h with ⟨nrCpuIds, hge1, hle8192, h⟩
    by_cases h2 : (((s.readReg64 Reg.x1).truncate 32 * 8#32).toNat < nrCpuIds)
    · rw [ite_of_pos h2] at h; rw [h] at hdiff; exact absurd rfl hdiff
    · rw [ite_of_neg h2] at h
      rcases h with henomem | h
      · rw [henomem] at hdiff; exact absurd rfl hdiff
      · by_cases h3 : ((s.readReg64 Reg.x0).truncate 32).slt 0#32 = true
        · rw [ite_of_pos h3] at h; rw [h] at hdiff; exact absurd rfl hdiff
        · rw [ite_of_neg h3] at h
          by_cases h4 : ((s.readReg64 Reg.x0).truncate 32 != 0#32 && (s.readReg64 Reg.x0).truncate 32 != 1#32) = true
          · rw [ite_of_pos h4] at h; rw [h] at hdiff; exact absurd rfl hdiff
          · rw [ite_of_neg h4] at h
            rcases h with heperm | h
            · rw [heperm] at hdiff; exact absurd rfl hdiff
            · let cpumaskSize := ((nrCpuIds + 63) / 64) * 8
              let retlen := min ((s.readReg64 Reg.x1).truncate 32).toNat cpumaskSize
              by_cases h5 : (!decide ((s.readReg64 Reg.x2).toNat + retlen ≤ arm64Abi.userVaLimit.toNat) || !s.mem.canWrite (s.readReg64 Reg.x2) retlen) = true
              · rw [ite_of_pos h5] at h
                by_cases h6 : (!decide ((s.readReg64 Reg.x2).toNat + retlen ≤ arm64Abi.userVaLimit.toNat) || !s.mem.canWrite (s.readReg64 Reg.x2) 1) = true
                · rw [ite_of_pos h6] at h; rw [h] at hdiff; exact absurd rfl hdiff
                · rw [ite_of_neg h6] at h; rw [h] at hdiff; exact absurd rfl hdiff
              · rw [ite_of_neg h5] at h
                rcases h with ⟨words, hs'⟩
                subst hs'
                have hsp := writeBytes_cells_diff_inSpan hdiff
                rw [encodeSchedAffinityMask_length] at hsp
                have hretlen_mod8 : min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8) % 8 = 0 := by
                  by_cases hle : ((s.readReg64 Reg.x1).truncate 32).toNat ≤ ((nrCpuIds + 63) / 64) * 8
                  · rw [Nat.min_eq_left hle]; exact hlen_mod8
                  · rw [Nat.min_eq_right (by omega)]; omega
                have h8eq : 8 * (min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8) / 8) =
                    min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8) := by omega
                have hretlen_le : min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8) ≤ 1024 := by omega
                have hlt63 : min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8) < 2 ^ 63 := by omega
                have hlt64 : min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8) < 2 ^ 64 := by omega
                have hslt : (BitVec.ofNat 64 (min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8))).slt 0#64 = false :=
                  slt_ofNat_false_of_lt hlt63
                have htn : (BitVec.ofNat 64 (min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8))).toNat =
                    min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8) :=
                  ofNat_toNat_of_lt hlt64
                rw [h8eq] at hsp
                have hpos : min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8) > 0 := by
                  rcases hsp with ⟨i, hi, _⟩; omega
                have hst' : (applySyscallResult s (AsmCore.SyscallResult.retVal
                    (s.mem.writeBytes (s.readReg64 Reg.x2) (encodeSchedAffinityMask nrCpuIds words (retlen / 8)))
                    s.os (BitVec.ofNat 64 retlen))).status = .Running :=
                  applySyscallResult_status_running hrun
                have hx0' : (applySyscallResult s (AsmCore.SyscallResult.retVal
                    (s.mem.writeBytes (s.readReg64 Reg.x2) (encodeSchedAffinityMask nrCpuIds words (retlen / 8)))
                    s.os (BitVec.ofNat 64 retlen))).readReg64 Reg.x0 = BitVec.ofNat 64 retlen :=
                  applySyscallResult_retVal_x0 s _ _ _
                refine ⟨s.readReg64 Reg.x2, min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8), ?_, hsp⟩
                unfold linuxSvcEffects
                change Effect.memWrite (s.readReg64 Reg.x2) _ ∈ _
                rw [hst', hnr, hx0']
                simp only [SYS_SCHED_GETAFFINITY, retlen, cpumaskSize, hslt, htn, Bool.not_false,
                  Bool.true_and, decide_eq_true_eq, hpos, ↓reduceIte]
                simp

private theorem execSigaltstack_write_footprint (s : State) (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_SIGALTSTACK)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execSigaltstack s)) :
    ∀ a, (execSigaltstack s).mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s (execSigaltstack s)) a := by
  intro a hdiff
  unfold execSigaltstack at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execSigaltstack arm64Abi (arm64Args s) s.mem s.os = r at hdiff hnovt ⊢
  have haux : ∀ r0, r0 = AsmCore.execSigaltstack arm64Abi (arm64Args s) s.mem s.os →
      r0.mem.cells a ≠ s.mem.cells a →
      r0.status = .Running ∧ r0.ret = 0#64 ∧ r0.writeRet = true ∧
      s.readReg64 Reg.x1 ≠ 0#64 ∧ InSpan (s.readReg64 Reg.x1) 24 a := by
    intro r0 hr0 hd
    unfold AsmCore.execSigaltstack at hr0; dsimp only at hr0
    by_cases h1 : (s.readReg64 Reg.x0 != 0#64 && (!decide ((s.readReg64 Reg.x0).toNat + 24 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) (s.readReg64 Reg.x0) 24)) = true
    · rw [ite_of_pos h1] at hr0; subst hr0; exact absurd rfl hd
    · rw [ite_of_neg h1] at hr0
      by_cases h2 : (s.readReg64 Reg.x0 != 0#64 && !s.mem.canRead (s.readReg64 Reg.x0) 24) = true
      · rw [ite_of_pos h2] at hr0; subst hr0; exact absurd rfl hd
      · rw [ite_of_neg h2] at hr0
        by_cases h3 : (s.readReg64 Reg.x0 != 0#64 && s.os.sigAltStack.onSigStack s.sp) = true
        · rw [ite_of_pos h3] at hr0; subst hr0; exact absurd rfl hd
        · rw [ite_of_neg h3] at hr0
          let ssMode := s.mem.read32 (s.readReg64 Reg.x0 + 8#64) &&& ~~~SS_AUTODISARM
          by_cases h4 : (s.readReg64 Reg.x0 != 0#64 && ssMode != SS_DISABLE && ssMode != SS_ONSTACK && ssMode != 0#32) = true
          · rw [ite_of_pos h4] at hr0; subst hr0; exact absurd rfl hd
          · rw [ite_of_neg h4] at hr0
            by_cases h5 : (s.readReg64 Reg.x0 != 0#64 && ssMode != SS_DISABLE &&
                decide ((s.mem.read64 (s.readReg64 Reg.x0 + 16#64)).toNat < arm64Abi.minSigStkSz.toNat) &&
                s.os.sigAltStack != AsmCore.SigAltStack.mk (s.mem.read64 (s.readReg64 Reg.x0))
                  (s.mem.read64 (s.readReg64 Reg.x0 + 16#64))
                  (s.mem.read32 (s.readReg64 Reg.x0 + 8#64))) = true
            · rw [ite_of_pos h5] at hr0; subst hr0; exact absurd rfl hd
            · rw [ite_of_neg h5] at hr0
              by_cases huoss0 : (s.readReg64 Reg.x1 == 0#64) = true
              · rw [ite_of_pos huoss0] at hr0; subst hr0; exact absurd rfl hd
              · rw [ite_of_neg huoss0] at hr0
                by_cases hcw : (!decide ((s.readReg64 Reg.x1).toNat + 24 ≤ 2 ^ 64) || !s.mem.canWrite (s.readReg64 Reg.x1) 24) = true
                · rw [ite_of_pos hcw] at hr0; subst hr0; exact absurd rfl hd
                · rw [ite_of_neg hcw] at hr0; subst hr0
                  have hsp := writeBytes_cells_diff_inSpan hd
                  rw [sigAltStack_toBytes_length] at hsp
                  have hne : s.readReg64 Reg.x1 ≠ 0#64 := fun heq => huoss0 (by simp [heq])
                  exact ⟨rfl, rfl, rfl, hne, hsp⟩
  have ⟨hrst, hret, hwr, hne, hsp⟩ := haux r hr_eq.symm hdiff
  have hst' : (applySyscallResult s r).status = .Running := by
    rw [applySyscallResult_status_running hrun, hrst]
  have hx0' : (applySyscallResult s r).readReg64 Reg.x0 = 0#64 := by
    rw [applySyscallResult_readReg64_x0 hwr, hret]
  have hbne : (s.readReg64 Reg.x1 != 0#64) = true := bne_iff_ne.mpr hne
  refine ⟨s.readReg64 Reg.x1, 24, ?_, hsp⟩
  unfold linuxSvcEffects at hnovt ⊢
  rw [hst', hnr, hx0'] at hnovt ⊢
  simp only [SYS_SIGALTSTACK, hbne, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hnovt ⊢
  by_cases ha0 : (s.readReg64 Reg.x0 == 0#64) = true
  · rw [ite_of_pos ha0]; simp
  · rw [ite_of_neg ha0] at hnovt ⊢
    by_cases hcr : s.mem.canRead (s.readReg64 Reg.x0) 24 = true
    · rw [ite_of_pos hcr]; simp
    · rw [ite_of_neg hcr] at hnovt; simp at hnovt

private theorem execRtSigaction_write_footprint (s : State) (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_RT_SIGACTION)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execRtSigaction s)) :
    ∀ a, (execRtSigaction s).mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s (execRtSigaction s)) a := by
  intro a hdiff
  unfold execRtSigaction at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execRtSigaction arm64Abi (arm64Args s) s.mem s.os = r at hdiff hnovt ⊢
  have haux : ∀ r0, r0 = AsmCore.execRtSigaction arm64Abi (arm64Args s) s.mem s.os →
      r0.mem.cells a ≠ s.mem.cells a →
      r0.status = .Running ∧ r0.ret = 0#64 ∧ r0.writeRet = true ∧
      s.readReg64 Reg.x2 ≠ 0#64 ∧ InSpan (s.readReg64 Reg.x2) 32 a := by
    intro r0 hr0 hd
    unfold AsmCore.execRtSigaction at hr0; dsimp only at hr0
    let signum := (s.readReg64 Reg.x0).truncate 32
    let act := s.readReg64 Reg.x1
    let oldact := s.readReg64 Reg.x2
    let sigsetsize := s.readReg64 Reg.x3
    by_cases h1 : (sigsetsize != 8#64) = true
    · rw [ite_of_pos h1] at hr0; subst hr0; exact absurd rfl hd
    · rw [ite_of_neg h1] at hr0
      by_cases h2 : (act != 0#64 && (!decide (act.toNat + 32 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) act 32)) = true
      · rw [ite_of_pos h2] at hr0; subst hr0; exact absurd rfl hd
      · rw [ite_of_neg h2] at hr0
        by_cases h3 : (act != 0#64 && !s.mem.canRead act 32) = true
        · rw [ite_of_pos h3] at hr0; subst hr0; exact absurd rfl hd
        · rw [ite_of_neg h3] at hr0
          by_cases h4 : (signum.sle 0#32 || decide (signum.toNat > 64)) = true
          · rw [ite_of_pos h4] at hr0; subst hr0; exact absurd rfl hd
          · rw [ite_of_neg h4] at hr0
            by_cases h5 : (act != 0#64 && (signum == LINUX_SIGKILL || signum == LINUX_SIGSTOP)) = true
            · rw [ite_of_pos h5] at hr0; subst hr0; exact absurd rfl hd
            · rw [ite_of_neg h5] at hr0
              by_cases h6 : (act != 0#64 && s.mem.read64 act != SIG_DFL && s.mem.read64 act != SIG_IGN &&
                  signum != LINUX_SIGSEGV && signum != LINUX_SIGBUS) = true
              · rw [ite_of_pos h6] at hr0; subst hr0; exact absurd rfl hd
              · rw [ite_of_neg h6] at hr0
                by_cases hold0 : (oldact == 0#64) = true
                · rw [ite_of_pos hold0] at hr0; subst hr0; exact absurd rfl hd
                · rw [ite_of_neg hold0] at hr0
                  by_cases hcw : (!decide (oldact.toNat + 32 ≤ 2 ^ 64) || !s.mem.canWrite oldact 32) = true
                  · rw [ite_of_pos hcw] at hr0; subst hr0; exact absurd rfl hd
                  · rw [ite_of_neg hcw] at hr0; subst hr0
                    have hsp := writeBytes_cells_diff_inSpan hd
                    rw [sigAction_toBytes_length] at hsp
                    have hne : s.readReg64 Reg.x2 ≠ 0#64 := fun heq => hold0 (by simp [oldact, heq])
                    exact ⟨rfl, rfl, rfl, hne, hsp⟩
  have ⟨hrst, hret, hwr, hne, hsp⟩ := haux r hr_eq.symm hdiff
  have hst' : (applySyscallResult s r).status = .Running := by
    rw [applySyscallResult_status_running hrun, hrst]
  have hx0' : (applySyscallResult s r).readReg64 Reg.x0 = 0#64 := by
    rw [applySyscallResult_readReg64_x0 hwr, hret]
  have hbne : (s.readReg64 Reg.x2 != 0#64) = true := bne_iff_ne.mpr hne
  refine ⟨s.readReg64 Reg.x2, 32, ?_, hsp⟩
  unfold linuxSvcEffects at hnovt ⊢
  rw [hst', hnr, hx0'] at hnovt ⊢
  simp only [SYS_RT_SIGACTION, hbne, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hnovt ⊢
  by_cases ha1 : (s.readReg64 Reg.x1 == 0#64) = true
  · rw [ite_of_pos ha1]; simp
  · rw [ite_of_neg ha1] at hnovt ⊢
    by_cases hcr : s.mem.canRead (s.readReg64 Reg.x1) 32 = true
    · rw [ite_of_pos hcr]; simp
    · rw [ite_of_neg hcr] at hnovt; simp at hnovt

private theorem execRtSigprocmask_write_footprint (s : State) (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execRtSigprocmask s)) :
    ∀ a, (execRtSigprocmask s).mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s (execRtSigprocmask s)) a := by
  intro a hdiff
  unfold execRtSigprocmask at hdiff hnovt ⊢
  generalize hr_eq : AsmCore.execRtSigprocmask arm64Abi (arm64Args s) s.mem s.os = r at hdiff hnovt ⊢
  cases hrst : r.status with
  | Running =>
    have haux : ∀ r0, r0 = AsmCore.execRtSigprocmask arm64Abi (arm64Args s) s.mem s.os →
        r0.status = .Running → r0.mem.cells a ≠ s.mem.cells a →
        r0.ret = 0#64 ∧ r0.writeRet = true ∧ s.readReg64 Reg.x2 ≠ 0#64 ∧ InSpan (s.readReg64 Reg.x2) 8 a := by
      intro r0 hr0 hr0st hd
      unfold AsmCore.execRtSigprocmask at hr0; dsimp only at hr0
      let how := (s.readReg64 Reg.x0).truncate 32
      let set := s.readReg64 Reg.x1
      let oldset := s.readReg64 Reg.x2
      let sigsetsize := s.readReg64 Reg.x3
      by_cases h1 : (sigsetsize != 8#64) = true
      · rw [ite_of_pos h1] at hr0; subst hr0; exact absurd rfl hd
      · rw [ite_of_neg h1] at hr0
        by_cases h2 : (set != 0#64 && !decide (set.toNat + 8 ≤ 2 ^ 64)) = true
        · rw [ite_of_pos h2] at hr0; subst hr0; exact absurd rfl hd
        · rw [ite_of_neg h2] at hr0
          by_cases h3 : (set != 0#64 && !s.mem.allPerm (·.r) set 8) = true
          · rw [ite_of_pos h3] at hr0; subst hr0; exact absurd rfl hd
          · rw [ite_of_neg h3] at hr0
            by_cases h4 : (set != 0#64 && !s.mem.canRead set 8) = true
            · rw [ite_of_pos h4] at hr0; subst hr0; exact absurd rfl hd
            · rw [ite_of_neg h4] at hr0
              by_cases h5 : (set != 0#64 && how != 0#32 && how != 1#32 && how != 2#32) = true
              · rw [ite_of_pos h5] at hr0; subst hr0; exact absurd rfl hd
              · rw [ite_of_neg h5] at hr0
                have hpair :
                    let p :=
                      if oldset == 0#64 then (s.mem, 0#64)
                      else if !decide (oldset.toNat + 8 ≤ 2 ^ 64) || !s.mem.canWrite oldset 8 then
                        (s.mem, EFAULT_RET)
                      else (s.mem.writeBytes oldset (leBytes64 s.os.sigMask), 0#64)
                    p.1.cells a ≠ s.mem.cells a →
                    p.2 = 0#64 ∧ s.readReg64 Reg.x2 ≠ 0#64 ∧ InSpan (s.readReg64 Reg.x2) 8 a := by
                  dsimp only
                  by_cases hold0 : (oldset == 0#64) = true
                  · rw [ite_of_pos hold0]; intro hne; exact absurd rfl hne
                  · rw [ite_of_neg hold0]
                    by_cases hcw : (!decide (oldset.toNat + 8 ≤ 2 ^ 64) || !s.mem.canWrite oldset 8) = true
                    · rw [ite_of_pos hcw]; intro hne; exact absurd rfl hne
                    · rw [ite_of_neg hcw]
                      intro hne
                      have hsp := writeBytes_cells_diff_inSpan hne
                      rw [leBytes64_length] at hsp
                      exact ⟨rfl, fun heq => hold0 (by simp [oldset, heq]), hsp⟩
                let os1 := if set == 0#64 then s.os else
                  s.os.setSigMask ((if how == 0#32 then s.os.sigMask ||| s.mem.read64 set
                    else if how == 1#32 then s.os.sigMask &&& ~~~s.mem.read64 set
                    else s.mem.read64 set) &&& ~~~SIG_UNBLOCKABLE_MASK)
                let deliverable := os1.sigPending &&& ~~~os1.sigMask
                by_cases hd0 : (deliverable == 0#64) = true
                · rw [ite_of_pos hd0] at hr0; subst hr0
                  have ⟨hret, hne, hsp⟩ := hpair hd
                  exact ⟨hret, rfl, hne, hsp⟩
                · rw [ite_of_neg hd0] at hr0
                  by_cases habrt : (deliverable == SIGABRT_MASK) = true
                  · rw [ite_of_pos habrt] at hr0
                    let os2 := os1.setSigPending (os1.sigPending &&& ~~~SIGABRT_MASK)
                    let disp := (os2.getSigAction LINUX_SIGABRT).handler
                    by_cases hdfl : (disp == SIG_DFL) = true
                    · rw [ite_of_pos hdfl] at hr0; subst hr0; cases hr0st
                    · rw [ite_of_neg hdfl] at hr0
                      by_cases hign : (disp == SIG_IGN) = true
                      · rw [ite_of_pos hign] at hr0; subst hr0
                        have ⟨hret, hne, hsp⟩ := hpair hd
                        exact ⟨hret, rfl, hne, hsp⟩
                      · rw [ite_of_neg hign] at hr0; subst hr0; cases hr0st
                  · rw [ite_of_neg habrt] at hr0; subst hr0; cases hr0st
    have ⟨hret, hwr, hne, hsp⟩ := haux r hr_eq.symm hrst hdiff
    have hst' : (applySyscallResult s r).status = .Running := by
      rw [applySyscallResult_status_running hrun, hrst]
    have hx0' : (applySyscallResult s r).readReg64 Reg.x0 = 0#64 := by
      rw [applySyscallResult_readReg64_x0 hwr, hret]
    have hbne : (s.readReg64 Reg.x2 != 0#64) = true := bne_iff_ne.mpr hne
    refine ⟨s.readReg64 Reg.x2, 8, ?_, hsp⟩
    unfold linuxSvcEffects at hnovt ⊢
    rw [hst', hnr, hx0'] at hnovt ⊢
    simp only [SYS_RT_SIGPROCMASK, BitVec.toNat_ofNat, hbne, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hnovt ⊢
    by_cases ha1 : (s.readReg64 Reg.x1 == 0#64) = true
    · rw [ite_of_pos ha1]; simp
    · rw [ite_of_neg ha1] at hnovt ⊢
      by_cases hcr : s.mem.canRead (s.readReg64 Reg.x1) 8 = true
      · rw [ite_of_pos hcr]; simp
      · rw [ite_of_neg hcr] at hnovt; simp at hnovt
  | _ =>
    have hst' : (applySyscallResult s r).status = r.status := applySyscallResult_status_running hrun
    rw [hrst] at hst'
    unfold linuxSvcEffects at hnovt
    rw [hst', hnr] at hnovt
    simp [SYS_RT_SIGPROCMASK] at hnovt

private theorem execGetrandomRel_write_footprint {s s' : State} (hrun : s.status = .Running)
    (hnr : s.readReg64 Reg.x8 = SYS_GETRANDOM) (h : execGetrandomRel s s') :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  intro a hdiff
  unfold execGetrandomRel AsmCore.execGetrandomRel at h
  dsimp only at h
  by_cases h1 : ((((s.readReg64 Reg.x2).truncate 32) &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (((s.readReg64 Reg.x2).truncate 32) &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = true
  · rw [ite_of_pos h1] at h; rw [h] at hdiff; exact absurd rfl hdiff
  · rw [ite_of_neg h1] at h
    by_cases h2 : (s.readReg64 Reg.x1).toNat > MAX_RW_COUNT
    · rw [ite_of_pos h2] at h; rw [h] at hdiff; exact absurd rfl hdiff
    · rw [ite_of_neg h2] at h
      by_cases h3 : ((s.readReg64 Reg.x1) == 0#64) = true
      · rw [ite_of_pos h3] at h
        by_cases h4 : (!decide ((s.readReg64 Reg.x0).toNat ≤ arm64Abi.userVaLimit.toNat)) = true
        · rw [ite_of_pos h4] at h; rw [h] at hdiff; exact absurd rfl hdiff
        · rw [ite_of_neg h4] at h; rw [h] at hdiff; exact absurd rfl hdiff
      · rw [ite_of_neg h3] at h
        by_cases h4 : (!s.mem.canWrite (s.readReg64 Reg.x0) (s.readReg64 Reg.x1).toNat) = true
        · rw [ite_of_pos h4] at h
          by_cases h5 : (!s.mem.canWrite (s.readReg64 Reg.x0) 1) = true
          · rw [ite_of_pos h5] at h; rw [h] at hdiff; exact absurd rfl hdiff
          · rw [ite_of_neg h5] at h; rw [h] at hdiff; exact absurd rfl hdiff
        · rw [ite_of_neg h4] at h
          rcases h with ⟨bytes, hlen, hs'⟩
          subst hs'
          have hsp := writeBytes_cells_diff_inSpan hdiff
          rw [hlen] at hsp
          have hlt63 : (s.readReg64 Reg.x1).toNat < 2 ^ 63 :=
            Nat.lt_of_le_of_lt (by omega) max_rw_count_lt_2_63
          have hslt : (s.readReg64 Reg.x1).slt 0#64 = false := slt_false_of_toNat_lt hlt63
          have hpos : (s.readReg64 Reg.x1).toNat > 0 := by rcases hsp with ⟨i, hi, _⟩; omega
          have hst' : (applySyscallResult s (AsmCore.SyscallResult.retVal
              (s.mem.writeBytes (s.readReg64 Reg.x0) bytes) s.os (s.readReg64 Reg.x1))).status = .Running :=
            applySyscallResult_status_running hrun
          have hx0' : (applySyscallResult s (AsmCore.SyscallResult.retVal
              (s.mem.writeBytes (s.readReg64 Reg.x0) bytes) s.os (s.readReg64 Reg.x1))).readReg64 Reg.x0 = s.readReg64 Reg.x1 :=
            applySyscallResult_retVal_x0 s _ _ _
          refine ⟨s.readReg64 Reg.x0, (s.readReg64 Reg.x1).toNat, ?_, hsp⟩
          unfold linuxSvcEffects
          rw [hst', hnr, hx0']
          simp [SYS_GETRANDOM, hslt, hpos]

/-- **Non-VM Write-Footprint Completeness** for `Arm64.linuxSvcEffects` vs `Syscall.standard`:
    for every non-VM syscall (all 26 modeled non-VM syscalls plus all unmodeled syscall numbers)
    whose `linuxSvcEffects` is `.varTime`-free (`(ctTrace? _).isSome = true`), every memory cell
    modified by `Syscall.standard` (`s'.mem.cells a ≠ s.mem.cells a`) lies inside some
    `Effect.memWrite ea n ∈ linuxSvcEffects s s'`. -/
theorem syscall_standard_nonVm_write_footprint {s s' : State}
    (hrun : s.status = .Running)
    (hstd : Syscall.standard s s')
    (hnonVm : isVmSyscall (s.readReg64 Reg.x8) = false)
    (hct : (ctTrace? (linuxSvcEffects s s')).isSome = true) :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  have hnovt : Effect.varTime ∉ linuxSvcEffects s s' :=
    (ctTrace?_isSome_iff_not_mem_varTime _).mp hct
  cases standard_to_case hstd with
  | read hnr h => subst h; exact execRead_write_footprint s hrun hnr hnovt
  | write hnr h =>
    subst h; intro a hdiff; exact absurd (congrArg (fun m => m.cells a) (execWrite_mem_eq _ _ _)) hdiff
  | readv hnr h => subst h; exact execReadv_write_footprint s hrun hnr hnovt
  | writev hnr h =>
    subst h; intro a hdiff; exact absurd (congrArg (fun m => m.cells a) (execWritev_mem_eq _ _ _)) hdiff
  | exit hnr h => subst h; intro a hdiff; exact absurd rfl hdiff
  | exitGroup hnr h => subst h; intro a hdiff; exact absurd rfl hdiff
  | fcntl hnr h =>
    subst h; intro a hdiff; exact absurd (congrArg (fun m => m.cells a) (execFcntl_mem_eq _ _ _)) hdiff
  | ioctl hnr h => subst h; exact execIoctl_write_footprint s hrun hnr
  | openat hnr h =>
    subst h; intro a hdiff; exact absurd (congrArg (fun m => m.cells a) (execOpenat_mem_eq _ _ _)) hdiff
  | close hnr h =>
    subst h; intro a hdiff; exact absurd (congrArg (fun m => m.cells a) (execClose_mem_eq _ _ _)) hdiff
  | lseek hnr h =>
    subst h; intro a hdiff; exact absurd (congrArg (fun m => m.cells a) (execLseek_mem_eq _ _ _)) hdiff
  | pread64 hnr h => subst h; exact execPread64_write_footprint s hrun hnr hnovt
  | fstat hnr h => subst h; exact execFstat_write_footprint s hrun hnr
  | ppoll hnr _ =>
    exfalso; unfold linuxSvcEffects at hnovt; rw [hnr] at hnovt
    cases hst : s'.status <;> simp [hst, SYS_PPOLL] at hnovt
  | brk hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_BRK] at hnonVm
  | munmap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_MUNMAP] at hnonVm
  | mremap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_MREMAP] at hnonVm
  | mmap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_MMAP] at hnonVm
  | mprotect hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_MPROTECT] at hnonVm
  | madvise hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_MADVISE] at hnonVm
  | tkill hnr h =>
    subst h; intro a hdiff; exact absurd (congrArg (fun m => m.cells a) (execTkill_mem_eq _ _ _)) hdiff
  | tgkill hnr h =>
    subst h; intro a hdiff; exact absurd (congrArg (fun m => m.cells a) (execTgkill_mem_eq _ _ _)) hdiff
  | sigaltstack hnr h => subst h; exact execSigaltstack_write_footprint s hrun hnr hnovt
  | rtSigaction hnr h => subst h; exact execRtSigaction_write_footprint s hrun hnr hnovt
  | rtSigprocmask hnr h => subst h; exact execRtSigprocmask_write_footprint s hrun hnr hnovt
  | clockGettime hnr h => exact execClockGettimeRel_write_footprint hrun hnr h
  | getrandom hnr h => exact execGetrandomRel_write_footprint hrun hnr h
  | setTidAddress hnr h => subst h; intro a hdiff; exact absurd rfl hdiff
  | futex hnr h =>
    subst h; intro a hdiff; exact absurd (congrArg (fun m => m.cells a) (execFutex_mem_eq _ _ _)) hdiff
  | schedGetaffinity hnr h => exact execSchedGetaffinityRel_write_footprint hrun hnr h
  | getpid hnr h => subst h; intro a hdiff; exact absurd rfl hdiff
  | gettid hnr h => subst h; intro a hdiff; exact absurd rfl hdiff
  | unmodeled _ _ h => subst h; intro a hdiff; exact absurd rfl hdiff

/-- Byte-value corollary of `syscall_standard_nonVm_write_footprint`. -/
theorem syscall_standard_nonVm_read8_write_footprint {s s' : State}
    (hrun : s.status = .Running)
    (hstd : Syscall.standard s s')
    (hnonVm : isVmSyscall (s.readReg64 Reg.x8) = false)
    (hct : (ctTrace? (linuxSvcEffects s s')).isSome = true) :
    ∀ a, s'.mem.read8 a ≠ s.mem.read8 a → InWriteFootprint (linuxSvcEffects s s') a := by
  intro a hdiff
  apply syscall_standard_nonVm_write_footprint hrun hstd hnonVm hct a
  intro hcell
  apply hdiff
  simp [AsmCore.Mem.read8, hcell]

/-- `evalSvcRel` / `wrapSvcState` corollary: frozen-byte wrapping preserves `linuxSvcEffects` and
    only shrinks the set of modified addresses, so non-VM write-footprint completeness lifts
    directly to `Step Program.linux` / `Step Program.pureMem`. -/
theorem evalSvcRel_standard_nonVm_write_footprint {s s' : State}
    (hrun : s.status = .Running)
    (heval : evalSvcRel Syscall.standard s s')
    (hnonVm : isVmSyscall (s.readReg64 Reg.x8) = false)
    (hct : (ctTrace? (linuxSvcEffects s s')).isSome = true) :
    ∀ a, s'.mem.cells a ≠ s.mem.cells a → InWriteFootprint (linuxSvcEffects s s') a := by
  rcases heval with ⟨sRaw, sve', hstd, _, rfl⟩
  have heff_sve : linuxSvcEffects s { wrapSvcState s sRaw with sve := sve' } =
      linuxSvcEffects s (wrapSvcState s sRaw) := rfl
  rw [heff_sve, linuxSvcEffects_wrapSvcState] at hct ⊢
  intro a hdiff
  apply syscall_standard_nonVm_write_footprint hrun hstd hnonVm hct a
  intro hcell
  apply hdiff
  dsimp only [wrapSvcState]
  split
  · rfl
  · exact hcell

/-! ## 6. VM Syscall Memory-Range & `.svcObs` Argument Completeness -/

private theorem unmapNonFrozen_cells_diff {m : Memory} {base a : BitVec 64} {len : Nat}
    (h : (m.unmapNonFrozen base len).cells a ≠ m.cells a) : InSpan base len a := by
  dsimp only [AsmCore.Mem.unmapNonFrozen] at h
  by_cases hc : ((a - base).toNat < len && !(m.perm a).frozen) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact inSpan_of_sub_lt hc.1
  · rw [ite_of_neg hc] at h; exact absurd rfl h

private theorem mapZero_cells_diff {m : Memory} {base a : BitVec 64} {len : Nat}
    (h : (m.mapZero base len).cells a ≠ m.cells a) : InSpan base len a := by
  dsimp only [AsmCore.Mem.mapZero] at h
  by_cases hc : ((a - base).toNat < len && !(m.perm a).mapped) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact inSpan_of_sub_lt hc.1
  · rw [ite_of_neg hc] at h; exact absurd rfl h

private theorem setPermNonFrozen_cells_diff {m : Memory} {base a : BitVec 64} {len : Nat} {p : Perm}
    (h : (m.setPermNonFrozen base len p).cells a ≠ m.cells a) : InSpan base len a := by
  dsimp only [AsmCore.Mem.setPermNonFrozen] at h
  by_cases hc : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact inSpan_of_sub_lt hc.1.1
  · rw [ite_of_neg hc] at h; exact absurd rfl h

private theorem setPermNonFrozen_read8 (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm)
    (a : BitVec 64) : (m.setPermNonFrozen base len p).read8 a = m.read8 a := by
  dsimp only [AsmCore.Mem.read8, AsmCore.Mem.setPermNonFrozen]
  by_cases hc : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · rw [ite_of_pos hc]
  · rw [ite_of_neg hc]

private theorem zeroNonFrozen_cells_diff {m : Memory} {base a : BitVec 64} {len : Nat}
    (h : (m.zeroNonFrozen base len).cells a ≠ m.cells a) : InSpan base len a := by
  dsimp only [AsmCore.Mem.zeroNonFrozen] at h
  by_cases hc : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact inSpan_of_sub_lt hc.1.1
  · rw [ite_of_neg hc] at h; exact absurd rfl h

private theorem madvFreeNonFrozen_cells_diff {m : Memory} {base a : BitVec 64} {len : Nat}
    (h : (m.madvFreeNonFrozen base len).cells a ≠ m.cells a) : InSpan base len a := by
  dsimp only [AsmCore.Mem.madvFreeNonFrozen] at h
  by_cases hc : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact inSpan_of_sub_lt hc.1.1
  · rw [ite_of_neg hc] at h; exact absurd rfl h

private theorem remapRw_cells_diff {m : Memory} {oldBase newBase a : BitVec 64} {oldSize newSize : Nat}
    (h : (m.remapRw oldBase oldSize newBase newSize).cells a ≠ m.cells a) :
    InSpan newBase newSize a ∨ InSpan oldBase oldSize a := by
  dsimp only [AsmCore.Mem.remapRw] at h
  by_cases hf : (m.perm a).frozen = true
  · rw [ite_of_pos hf] at h; exact absurd rfl h
  · rw [ite_of_neg hf] at h
    by_cases hn : (a - newBase).toNat < newSize
    · exact Or.inl (inSpan_of_sub_lt hn)
    · rw [ite_of_neg hn] at h
      by_cases ho : (a - oldBase).toNat < oldSize
      · exact Or.inr (inSpan_of_sub_lt ho)
      · rw [ite_of_neg ho] at h; exact absurd rfl h

private theorem execMmapAt_props (mem : Memory) (os : LinuxOsState) (base : BitVec 64)
    (size : Nat) (prot : BitVec 64) (baseMem : Memory) (reclaimed : Nat := 0)
    (oldMapped : Nat := 0) (oldData : Nat := 0) :
    let r := AsmCore.execMmapAt mem os base size prot baseMem reclaimed oldMapped oldData
    ∀ a, r.mem.cells a ≠ mem.cells a →
      r.ret = base ∧ r.writeRet = true ∧ (baseMem.cells a ≠ mem.cells a ∨ InSpan base size a) := by
  unfold AsmCore.execMmapAt
  dsimp only
  intro a hdiff
  by_cases hp : (prot == AsmCore.MMAP_PROT_NONE) = true
  · rw [ite_of_pos hp] at hdiff ⊢
    by_cases hlim : (decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) = true
    · rw [ite_of_pos hlim] at hdiff; exact absurd rfl hdiff
    · rw [ite_of_neg hlim] at hdiff ⊢
      refine ⟨rfl, rfl, ?_⟩
      dsimp only [AsmCore.SyscallResult.retVal] at hdiff
      by_cases h1 : (baseMem.mapZero base size).cells a = baseMem.cells a
      · by_cases h2 : ((baseMem.mapZero base size).setPermNonFrozen base size Perm.protNone).cells a =
            (baseMem.mapZero base size).cells a
        · left; intro heq; apply hdiff; rw [h2, h1, heq]
        · exact Or.inr (setPermNonFrozen_cells_diff h2)
      · exact Or.inr (mapZero_cells_diff h1)
  · rw [ite_of_neg hp] at hdiff ⊢
    by_cases hlim : ((decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) ||
        (decide (oldData < size) && os.rlimitDataExceeded (size - oldData))) = true
    · rw [ite_of_pos hlim] at hdiff; exact absurd rfl hdiff
    · rw [ite_of_neg hlim] at hdiff ⊢
      by_cases hoom : (!decide (size ≤ os.physMemAvail + reclaimed)) = true
      · rw [ite_of_pos hoom] at hdiff; exact absurd rfl hdiff
      · rw [ite_of_neg hoom] at hdiff ⊢
        refine ⟨rfl, rfl, ?_⟩
        dsimp only [AsmCore.SyscallResult.retVal] at hdiff
        by_cases h1 : (baseMem.mapZero base size).cells a = baseMem.cells a
        · left; intro heq; apply hdiff; rw [h1, heq]
        · exact Or.inr (mapZero_cells_diff h1)

/-- Exact modified-cell address range specification for the 6 VM syscalls (`brk`, `munmap`,
    `mremap`, `mmap`, `mprotect`, `madvise`), expressed purely in terms of the arguments and
    return value emitted in `.svcObs` (plus `s.os.brk` for `brk`). -/
def VmModifiedRange (s s' : State) (a : BitVec 64) : Prop :=
  let nr := s.readReg64 Reg.x8
  let a0 := s.readReg64 Reg.x0
  let a1 := s.readReg64 Reg.x1
  let a2 := s.readReg64 Reg.x2
  let ret := s'.readReg64 Reg.x0
  if nr = SYS_BRK then
    ret = a0 ∧
    ((pageAlignUp a0.toNat < pageAlignUp s.os.brk.toNat ∧
        InSpan (BitVec.ofNat 64 (pageAlignUp a0.toNat)) (pageAlignUp s.os.brk.toNat - pageAlignUp a0.toNat) a) ∨
     (pageAlignUp s.os.brk.toNat < pageAlignUp a0.toNat ∧
        InSpan (BitVec.ofNat 64 (pageAlignUp s.os.brk.toNat)) (pageAlignUp a0.toNat - pageAlignUp s.os.brk.toNat) a))
  else if nr = SYS_MUNMAP then
    ret = 0#64 ∧ InSpan (untaggedAddr a0) (pageAlignUp a1.toNat) a
  else if nr = SYS_MREMAP then
    InSpan ret (pageAlignUp a2.toNat) a ∨ InSpan (untaggedAddr a0) (pageAlignUp a1.toNat) a
  else if nr = SYS_MMAP then
    InSpan ret (pageAlignUp a1.toNat) a
  else if nr = SYS_MPROTECT then
    ret = 0#64 ∧ InSpan (untaggedAddr a0) (pageAlignUp a1.toNat) a
  else if nr = SYS_MADVISE then
    ret = 0#64 ∧ InSpan (untaggedAddr a0) (pageAlignUp a1.toNat) a
  else
    False

/-- Exact `.svcObs` trace shape emitted by `linuxSvcEffects` for each of the 6 VM syscalls. -/
def VmSvcObsExact (s s' : State) : Prop :=
  let nr := s.readReg64 Reg.x8
  let a0 := s.readReg64 Reg.x0
  let a1 := s.readReg64 Reg.x1
  let a2 := s.readReg64 Reg.x2
  let a3 := s.readReg64 Reg.x3
  let a4 := s.readReg64 Reg.x4
  let a5 := s.readReg64 Reg.x5
  let ret := s'.readReg64 Reg.x0
  (nr = SYS_BRK      → linuxSvcEffects s s' = [.svcObs SYS_BRK [a0, ret]]) ∧
  (nr = SYS_MUNMAP   → linuxSvcEffects s s' = [.svcObs SYS_MUNMAP [a0, a1, ret]]) ∧
  (nr = SYS_MREMAP   → linuxSvcEffects s s' =
      [.svcObs SYS_MREMAP [a0, a1, a2, a3, if (a3 &&& 2#64) != 0#64 then a4 else 0#64, ret]]) ∧
  (nr = SYS_MMAP     → linuxSvcEffects s s' =
      [.svcObs SYS_MMAP [a0, a1, a2, a3, if (a3 &&& 0x20#64) == 0#64 then a4 else 0#64, a5, ret]]) ∧
  (nr = SYS_MPROTECT → linuxSvcEffects s s' = [.svcObs SYS_MPROTECT [a0, a1, a2, ret]]) ∧
  (nr = SYS_MADVISE  → linuxSvcEffects s s' = [.svcObs SYS_MADVISE [a0, a1, a2, ret]])

/-- `mprotect` never changes any byte value (`read8`). -/
theorem execMprotect_preserves_read8 (s : State) (a : BitVec 64) :
    (execMprotect s).mem.read8 a = s.mem.read8 a := by
  have haux : ∀ r, r = AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os →
      r.mem.read8 a = s.mem.read8 a := by
    intro r hr
    unfold AsmCore.execMprotect at hr; dsimp only at hr
    let addr := arm64Abi.untagAddr (s.readReg64 Reg.x0)
    let len := (s.readReg64 Reg.x1).toNat
    let prot := s.readReg64 Reg.x2
    let size := pageAlignUp len
    by_cases h1 : (prot != AsmCore.MMAP_PROT_NONE && prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_RX) = true
    · rw [ite_of_pos h1] at hr; subst hr; rfl
    · rw [ite_of_neg h1] at hr
      by_cases h2 : (addr.toNat % PAGE_SIZE != 0) = true
      · rw [ite_of_pos h2] at hr; subst hr; rfl
      · rw [ite_of_neg h2] at hr
        by_cases h3 : (len == 0) = true
        · rw [ite_of_pos h3] at hr; subst hr; rfl
        · rw [ite_of_neg h3] at hr
          by_cases h4 : (!decide (len ≤ 2 ^ 64 - PAGE_SIZE) || !decide (addr.toNat + size < 2 ^ 64)) = true
          · rw [ite_of_pos h4] at hr; subst hr; rfl
          · rw [ite_of_neg h4] at hr
            by_cases h5 : (!decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat)) = true
            · rw [ite_of_pos h5] at hr; subst hr; rfl
            · rw [ite_of_neg h5] at hr
              by_cases h6 : (prot == AsmCore.MMAP_PROT_RX) = true
              · rw [ite_of_pos h6] at hr
                by_cases h6a : s.mem.allPerm (· == some Perm.rx) addr size = true
                · rw [ite_of_pos h6a] at hr; subst hr; rfl
                · rw [ite_of_neg h6a] at hr
                  by_cases h6b : s.mem.canMap addr size = true
                  · rw [ite_of_pos h6b] at hr; subst hr; rfl
                  · rw [ite_of_neg h6b] at hr
                    by_cases h6c : (!s.mem.allPerm (·.mapped) addr size) = true
                    · rw [ite_of_pos h6c] at hr; subst hr; rfl
                    · rw [ite_of_neg h6c] at hr; subst hr; rfl
              · rw [ite_of_neg h6] at hr
                by_cases h7 : (!s.mem.allPerm (fun p => !p.frozen) addr size) = true
                · rw [ite_of_pos h7] at hr; subst hr; rfl
                · rw [ite_of_neg h7] at hr
                  by_cases h8 : (!s.mem.allPerm (·.mapped) addr size) = true
                  · rw [ite_of_pos h8] at hr
                    by_cases h8a : s.mem.canMap addr size = true
                    · rw [ite_of_pos h8a] at hr; subst hr; rfl
                    · rw [ite_of_neg h8a] at hr; subst hr; rfl
                  · rw [ite_of_neg h8] at hr
                    by_cases h9 : (prot == AsmCore.MMAP_PROT_NONE) = true
                    · rw [ite_of_pos h9] at hr; subst hr; exact setPermNonFrozen_read8 _ _ _ _ _
                    · rw [ite_of_neg h9] at hr
                      let dataGrow := s.mem.countDataMapped s.os.isStackByte addr size -
                        s.mem.countDataRw s.os.isStackByte addr size
                      by_cases hlim : (decide (dataGrow > 0) && s.os.rlimitDataExceeded dataGrow) = true
                      · rw [ite_of_pos hlim] at hr; subst hr; rfl
                      · rw [ite_of_neg hlim] at hr
                        by_cases h10 : (!decide (size - s.mem.countRw addr size ≤ s.os.physMemAvail)) = true
                        · rw [ite_of_pos h10] at hr; subst hr; rfl
                        · rw [ite_of_neg h10] at hr; subst hr; exact setPermNonFrozen_read8 _ _ _ _ _
  exact haux _ rfl

private theorem vm_running_of_not_varTime {s s' : State}
    (hvm : isVmSyscall (s.readReg64 Reg.x8) = true)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s s') :
    s'.status = .Running := by
  have hnot_exit : s.readReg64 Reg.x8 ≠ 93#64 ∧ s.readReg64 Reg.x8 ≠ 94#64 := by
    simp only [isVmSyscall, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE,
      Bool.or_eq_true, beq_iff_eq] at hvm
    rcases hvm with (((((h | h) | h) | h) | h) | h) <;> rw [h] <;> decide
  have hnot_sig : s.readReg64 Reg.x8 ≠ 130#64 ∧ s.readReg64 Reg.x8 ≠ 131#64 := by
    simp only [isVmSyscall, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE,
      Bool.or_eq_true, beq_iff_eq] at hvm
    rcases hvm with (((((h | h) | h) | h) | h) | h) <;> rw [h] <;> decide
  unfold linuxSvcEffects at hnovt
  cases hst : s'.status with
  | Running => rfl
  | Exited code =>
    rw [hst] at hnovt; dsimp only at hnovt
    have hne93 : (s.readReg64 Reg.x8).toNat ≠ 93 := fun h =>
      hnot_exit.1 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hne94 : (s.readReg64 Reg.x8).toNat ≠ 94 := fun h =>
      hnot_exit.2 (BitVec.eq_of_toNat_eq (by simpa using h))
    split at hnovt
    · exact absurd ‹_› hne93
    · exact absurd ‹_› hne94
    · simp at hnovt
  | Signaled sig =>
    rw [hst] at hnovt; dsimp only at hnovt
    have hne130 : (s.readReg64 Reg.x8).toNat ≠ 130 := fun h =>
      hnot_sig.1 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hne131 : (s.readReg64 Reg.x8).toNat ≠ 131 := fun h =>
      hnot_sig.2 (BitVec.eq_of_toNat_eq (by simpa using h))
    split at hnovt
    · exact absurd ‹_› hne130
    · exact absurd ‹_› hne131
    · simp at hnovt
    · simp at hnovt
  | Halted => rw [hst] at hnovt; simp at hnovt
  | Panicked => rw [hst] at hnovt; simp at hnovt
  | OutOfMemory => rw [hst] at hnovt; simp at hnovt
  | Exception _ => rw [hst] at hnovt; simp at hnovt

/-- **VM Syscall Memory-Range & `.svcObs` Completeness**: for all 6 modeled VM syscalls
    (`brk`, `munmap`, `mremap`, `mmap`, `mprotect`, `madvise`), whenever `linuxSvcEffects` is
    `.varTime`-free (`(ctTrace? _).isSome = true`), `s'` is `.Running`, `linuxSvcEffects s s'`
    equals the exact `.svcObs` event containing all syscall arguments and the return value, and
    every modified memory cell (`s'.mem.cells a ≠ s.mem.cells a`) lies inside the exact
    page-aligned range determined by those `.svcObs` values. -/
theorem syscall_standard_vm_footprint_and_svcObs {s s' : State}
    (_hrun : s.status = .Running)
    (hstd : Syscall.standard s s')
    (hvm : isVmSyscall (s.readReg64 Reg.x8) = true)
    (hct : (ctTrace? (linuxSvcEffects s s')).isSome = true) :
    s'.status = .Running ∧
    VmSvcObsExact s s' ∧
    (∀ a, s'.mem.cells a ≠ s.mem.cells a → VmModifiedRange s s' a) := by
  have hnovt : Effect.varTime ∉ linuxSvcEffects s s' :=
    (ctTrace?_isSome_iff_not_mem_varTime _).mp hct
  have hst' : s'.status = .Running := vm_running_of_not_varTime hvm hnovt
  have hobs : VmSvcObsExact s s' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hnr <;>
      (unfold linuxSvcEffects; rw [hst', hnr]; simp [SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE])
  refine ⟨hst', hobs, fun a hdiff => ?_⟩
  cases standard_to_case hstd with
  | brk hnr h =>
    subst h
    have haux : ∀ r, r = AsmCore.execBrk arm64Abi (arm64Args s) s.mem s.os →
        r.mem.cells a ≠ s.mem.cells a →
        r.ret = s.readReg64 Reg.x0 ∧ r.writeRet = true ∧
        ((pageAlignUp (s.readReg64 Reg.x0).toNat < pageAlignUp s.os.brk.toNat ∧
            InSpan (BitVec.ofNat 64 (pageAlignUp (s.readReg64 Reg.x0).toNat))
              (pageAlignUp s.os.brk.toNat - pageAlignUp (s.readReg64 Reg.x0).toNat) a) ∨
         (pageAlignUp s.os.brk.toNat < pageAlignUp (s.readReg64 Reg.x0).toNat ∧
            InSpan (BitVec.ofNat 64 (pageAlignUp s.os.brk.toNat))
              (pageAlignUp (s.readReg64 Reg.x0).toNat - pageAlignUp s.os.brk.toNat) a)) := by
      intro r hr hd
      unfold AsmCore.execBrk at hr; dsimp only at hr
      by_cases h1 : (s.readReg64 Reg.x0 == 0#64 || (s.readReg64 Reg.x0).ult s.os.brkStart) = true
      · rw [ite_of_pos h1] at hr; subst hr; exact absurd rfl hd
      · rw [ite_of_neg h1] at hr
        by_cases hrl0 : s.os.checkBrkDataRlimit (s.readReg64 Reg.x0) = true
        · rw [ite_of_pos hrl0] at hr; subst hr; exact absurd rfl hd
        · rw [ite_of_neg hrl0] at hr
          let oldPage := pageAlignUp s.os.brk.toNat
          let newPage := pageAlignUp (s.readReg64 Reg.x0).toNat
          by_cases h2 : (newPage == oldPage) = true
          · rw [ite_of_pos h2] at hr; subst hr; exact absurd rfl hd
          · rw [ite_of_neg h2] at hr
            by_cases h3 : newPage < oldPage
            · rw [ite_of_pos h3] at hr
              by_cases h4 : s.mem.canMap (BitVec.ofNat 64 newPage) (oldPage - newPage) = true
              · rw [ite_of_pos h4] at hr; subst hr; exact absurd rfl hd
              · rw [ite_of_neg h4] at hr
                by_cases h5 : (!s.mem.allPerm (fun p => !p.frozen) (BitVec.ofNat 64 newPage) (oldPage - newPage)) = true
                · rw [ite_of_pos h5] at hr; subst hr; exact absurd rfl hd
                · rw [ite_of_neg h5] at hr; subst hr
                  exact ⟨rfl, rfl, Or.inl ⟨h3, unmapNonFrozen_cells_diff hd⟩⟩
            · rw [ite_of_neg h3] at hr
              have hgt : oldPage < newPage := by
                have hne : newPage ≠ oldPage := fun heq => h2 (by simp [heq])
                omega
              by_cases h4 : (!decide (newPage + AsmCore.BRK_GUARD_GAP ≤ arm64Abi.userVaLimit.toNat) ||
                  !s.mem.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + AsmCore.BRK_GUARD_GAP)) = true
              · rw [ite_of_pos h4] at hr; subst hr; exact absurd rfl hd
              · rw [ite_of_neg h4] at hr
                by_cases hrl1 : (s.os.rlimitAsExceeded (newPage - oldPage) || s.os.rlimitDataExceeded (newPage - oldPage)) = true
                · rw [ite_of_pos hrl1] at hr; subst hr; exact absurd rfl hd
                · rw [ite_of_neg hrl1] at hr
                  by_cases h5 : (!decide (newPage - oldPage ≤ s.os.physMemAvail)) = true
                  · rw [ite_of_pos h5] at hr; subst hr; exact absurd rfl hd
                  · rw [ite_of_neg h5] at hr; subst hr
                    exact ⟨rfl, rfl, Or.inr ⟨hgt, mapZero_cells_diff hd⟩⟩
    have ⟨hret, hwr, hspan⟩ := haux _ rfl hdiff
    unfold VmModifiedRange
    rw [hnr, ite_of_pos rfl]
    refine ⟨?_, hspan⟩
    dsimp only [execBrk]
    rw [applySyscallResult_readReg64_x0 hwr, hret]
  | munmap hnr h =>
    subst h
    have haux : ∀ r, r = AsmCore.execMunmap arm64Abi (arm64Args s) s.mem s.os →
        r.mem.cells a ≠ s.mem.cells a →
        r.ret = 0#64 ∧ r.writeRet = true ∧
        InSpan (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat) a := by
      intro r hr hd
      unfold AsmCore.execMunmap at hr; dsimp only at hr
      let addr := untaggedAddr (s.readReg64 Reg.x0)
      let len := (s.readReg64 Reg.x1).toNat
      let size := pageAlignUp len
      by_cases h1 : (addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat)) = true
      · rw [ite_of_pos h1] at hr; subst hr; exact absurd rfl hd
      · rw [ite_of_neg h1] at hr
        by_cases h2 : (!s.mem.allPerm (fun p => !p.frozen) addr size) = true
        · rw [ite_of_pos h2] at hr; subst hr; exact absurd rfl hd
        · rw [ite_of_neg h2] at hr; subst hr
          exact ⟨rfl, rfl, unmapNonFrozen_cells_diff hd⟩
    have ⟨hret, hwr, hspan⟩ := haux _ rfl hdiff
    unfold VmModifiedRange
    rw [hnr, ite_of_neg (by decide), ite_of_pos rfl]
    refine ⟨?_, hspan⟩
    dsimp only [execMunmap]
    rw [applySyscallResult_readReg64_x0 hwr, hret]
  | mremap hnr h =>
    unfold VmModifiedRange
    rw [hnr, ite_of_neg (by decide), ite_of_neg (by decide), ite_of_pos rfl]
    unfold execMremapRel AsmCore.execMremapRel at h; dsimp only at h
    let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
    let oldLen := (s.readReg64 Reg.x1).toNat
    let newLen := (s.readReg64 Reg.x2).toNat
    let flags := s.readReg64 Reg.x3
    by_cases h1 : (flags != 0#64 && flags != MREMAP_MAYMOVE) = true
    · rw [ite_of_pos h1] at h; rw [h] at hdiff; exact absurd rfl hdiff
    · rw [ite_of_neg h1] at h
      by_cases h2 : (oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ arm64Abi.userVaLimit.toNat)) = true
      · rw [ite_of_pos h2] at h; rw [h] at hdiff; exact absurd rfl hdiff
      · rw [ite_of_neg h2] at h
        by_cases h3 : (oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE)) = true
        · rw [ite_of_pos h3] at h; rw [h] at hdiff; exact absurd rfl hdiff
        · rw [ite_of_neg h3] at h
          rcases h with henomem | h
          · rw [henomem] at hdiff; exact absurd rfl hdiff
          · let oldAligned := pageAlignUp oldLen
            let newAligned := pageAlignUp newLen
            by_cases h4 : (!decide (oldAddr.toNat + oldAligned ≤ arm64Abi.userVaLimit.toNat)) = true
            · rw [ite_of_pos h4] at h
              by_cases h4a : (!decide (oldAddr.toNat < arm64Abi.userVaLimit.toNat) || s.mem.canMap oldAddr PAGE_SIZE) = true
              · rw [ite_of_pos h4a] at h; rw [h] at hdiff; exact absurd rfl hdiff
              · rw [ite_of_neg h4a] at h
                by_cases h4b : (newAligned == oldAligned) = true
                · rw [ite_of_pos h4b] at h; rw [h] at hdiff; exact absurd rfl hdiff
                · rw [ite_of_neg h4b] at h
                  by_cases h4c : decide (newAligned < oldAligned) = true
                  · rw [ite_of_pos h4c] at h; rw [h] at hdiff; exact absurd rfl hdiff
                  · rw [ite_of_neg h4c] at h; rw [h] at hdiff; exact absurd rfl hdiff
            · rw [ite_of_neg h4] at h
              by_cases h5 : (!s.mem.allPerm (fun p => !p.frozen) oldAddr oldAligned) = true
              · rw [ite_of_pos h5] at h; rw [h] at hdiff; exact absurd rfl hdiff
              · rw [ite_of_neg h5] at h
                by_cases h6 : s.mem.canMap oldAddr oldAligned = true
                · rw [ite_of_pos h6] at h; rw [h] at hdiff; exact absurd rfl hdiff
                · rw [ite_of_neg h6] at h
                  by_cases h7 : (!s.mem.allPerm (· == some Perm.rw) oldAddr oldAligned) = true
                  · rw [ite_of_pos h7] at h; rw [h] at hdiff; exact absurd rfl hdiff
                  · rw [ite_of_neg h7] at h
                    by_cases h8 : (!s.mem.allAnon oldAddr oldAligned) = true
                    · rw [ite_of_pos h8] at h; rw [h] at hdiff; exact absurd rfl hdiff
                    · rw [ite_of_neg h8] at h
                      rcases h with hefault | h
                      · rw [hefault] at hdiff; exact absurd rfl hdiff
                      · by_cases hf0 : (flags == 0#64) = true
                        · rw [ite_of_pos hf0] at h
                          by_cases hle : decide (newAligned ≤ oldAligned) = true
                          · rw [ite_of_pos hle] at h; subst h
                            rw [applySyscallResult_retVal_x0]
                            exact remapRw_cells_diff hdiff
                          · rw [ite_of_neg hle] at h
                            by_cases hfit : (!decide (oldAddr.toNat + newAligned ≤ arm64Abi.userVaLimit.toNat) ||
                                !s.mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned)) = true
                            · rw [ite_of_pos hfit] at h; rw [h] at hdiff; exact absurd rfl hdiff
                            · rw [ite_of_neg hfit] at h
                              by_cases hrl : (s.os.rlimitAsExceeded (newAligned - oldAligned) ||
                                  (!s.os.isStackByte oldAddr && s.os.rlimitDataExceeded (newAligned - oldAligned))) = true
                              · rw [ite_of_pos hrl] at h; rw [h] at hdiff; exact absurd rfl hdiff
                              · rw [ite_of_neg hrl] at h
                                by_cases hoom : (!decide (newAligned ≤ s.os.physMemAvail + oldAligned)) = true
                                · rw [ite_of_pos hoom] at h; rw [h] at hdiff; exact absurd rfl hdiff
                                · rw [ite_of_neg hoom] at h; subst h
                                  rw [applySyscallResult_retVal_x0]
                                  exact remapRw_cells_diff hdiff
                        · rw [ite_of_neg hf0] at h
                          by_cases hrl : (decide (oldAligned < newAligned) &&
                              (s.os.rlimitAsExceeded (newAligned - oldAligned) ||
                                (!s.os.isStackByte oldAddr && s.os.rlimitDataExceeded (newAligned - oldAligned)))) = true
                          · rw [ite_of_pos hrl] at h; rw [h] at hdiff; exact absurd rfl hdiff
                          · rw [ite_of_neg hrl] at h
                            rcases h with ⟨newBase, _, h⟩ | ⟨_, h⟩
                            · by_cases hoom : (!decide (newAligned ≤ s.os.physMemAvail + oldAligned)) = true
                              · rw [ite_of_pos hoom] at h; rw [h] at hdiff; exact absurd rfl hdiff
                              · rw [ite_of_neg hoom] at h; subst h
                                rw [applySyscallResult_retVal_x0]
                                exact remapRw_cells_diff hdiff
                            · rw [h] at hdiff; exact absurd rfl hdiff
  | mmap hnr h =>
    unfold VmModifiedRange
    rw [hnr, ite_of_neg (by decide), ite_of_neg (by decide), ite_of_neg (by decide), ite_of_pos rfl]
    unfold execMmapRel AsmCore.execMmapRel at h; dsimp only at h
    let len := (s.readReg64 Reg.x1).toNat
    let prot := s.readReg64 Reg.x2
    let flags := s.readReg64 Reg.x3
    by_cases h1 : ((prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE) ||
        (flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON && flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
          flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) || s.readReg64 Reg.x5 != 0#64) = true
    · rw [ite_of_pos h1] at h; rw [h] at hdiff; exact absurd rfl hdiff
    · rw [ite_of_neg h1] at h
      by_cases h2 : (len == 0) = true
      · rw [ite_of_pos h2] at h; rw [h] at hdiff; exact absurd rfl hdiff
      · rw [ite_of_neg h2] at h
        by_cases hfix : (flags == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
        · rw [ite_of_pos hfix] at h
          let addr := s.readReg64 Reg.x0
          let size := pageAlignUp len
          by_cases h3 : (addr.toNat % PAGE_SIZE != 0 || decide (addr.toNat < AsmCore.MMAP_MIN_ADDR) ||
              !decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat)) = true
          · rw [ite_of_pos h3] at h; rw [h] at hdiff; exact absurd rfl hdiff
          · rw [ite_of_neg h3] at h
            by_cases h4 : (!s.mem.allPerm (fun p => !p.frozen) addr size) = true
            · rw [ite_of_pos h4] at h; rw [h] at hdiff; exact absurd rfl hdiff
            · rw [ite_of_neg h4] at h; subst h
              have ⟨hret, hwr, hspan⟩ := execMmapAt_props s.mem s.os addr size prot
                (s.mem.unmapNonFrozen addr size) (s.mem.countRw addr size)
                (s.mem.countPerm (·.mapped) addr size) (s.mem.countDataRw s.os.isStackByte addr size) a hdiff
              rw [applySyscallResult_readReg64_x0 hwr, hret]
              rcases hspan with hu | hs
              · exact unmapNonFrozen_cells_diff hu
              · exact hs
        · rw [ite_of_neg hfix] at h
          let size := pageAlignUp len
          rcases h with ⟨base, _, hs'⟩ | ⟨_, hs'⟩
          · subst hs'
            have ⟨hret, hwr, hspan⟩ := execMmapAt_props s.mem s.os base size prot s.mem 0 0 0 a hdiff
            rw [applySyscallResult_readReg64_x0 hwr, hret]
            rcases hspan with hu | hs
            · exact absurd rfl hu
            · exact hs
          · rw [hs'] at hdiff; exact absurd rfl hdiff
  | mprotect hnr h =>
    subst h
    have haux : ∀ r, r = AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os →
        r.mem.cells a ≠ s.mem.cells a →
        r.ret = 0#64 ∧ r.writeRet = true ∧
        InSpan (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat) a := by
      intro r hr hd
      unfold AsmCore.execMprotect at hr; dsimp only at hr
      let addr := untaggedAddr (s.readReg64 Reg.x0)
      let len := (s.readReg64 Reg.x1).toNat
      let prot := s.readReg64 Reg.x2
      let size := pageAlignUp len
      by_cases h1 : (prot != AsmCore.MMAP_PROT_NONE && prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_RX) = true
      · rw [ite_of_pos h1] at hr; subst hr; exact absurd rfl hd
      · rw [ite_of_neg h1] at hr
        by_cases h2 : (addr.toNat % PAGE_SIZE != 0) = true
        · rw [ite_of_pos h2] at hr; subst hr; exact absurd rfl hd
        · rw [ite_of_neg h2] at hr
          by_cases h3 : (len == 0) = true
          · rw [ite_of_pos h3] at hr; subst hr; exact absurd rfl hd
          · rw [ite_of_neg h3] at hr
            by_cases h4 : (!decide (len ≤ 2 ^ 64 - PAGE_SIZE) || !decide (addr.toNat + size < 2 ^ 64)) = true
            · rw [ite_of_pos h4] at hr; subst hr; exact absurd rfl hd
            · rw [ite_of_neg h4] at hr
              by_cases h5 : (!decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat)) = true
              · rw [ite_of_pos h5] at hr; subst hr; exact absurd rfl hd
              · rw [ite_of_neg h5] at hr
                by_cases h6 : (prot == AsmCore.MMAP_PROT_RX) = true
                · rw [ite_of_pos h6] at hr
                  by_cases h6a : s.mem.allPerm (· == some Perm.rx) addr size = true
                  · rw [ite_of_pos h6a] at hr; subst hr; exact absurd rfl hd
                  · rw [ite_of_neg h6a] at hr
                    by_cases h6b : s.mem.canMap addr size = true
                    · rw [ite_of_pos h6b] at hr; subst hr; exact absurd rfl hd
                    · rw [ite_of_neg h6b] at hr
                      by_cases h6c : (!s.mem.allPerm (·.mapped) addr size) = true
                      · rw [ite_of_pos h6c] at hr; subst hr; exact absurd rfl hd
                      · rw [ite_of_neg h6c] at hr; subst hr; exact absurd rfl hd
                · rw [ite_of_neg h6] at hr
                  by_cases h7 : (!s.mem.allPerm (fun p => !p.frozen) addr size) = true
                  · rw [ite_of_pos h7] at hr; subst hr; exact absurd rfl hd
                  · rw [ite_of_neg h7] at hr
                    by_cases h8 : (!s.mem.allPerm (·.mapped) addr size) = true
                    · rw [ite_of_pos h8] at hr
                      by_cases h8a : s.mem.canMap addr size = true
                      · rw [ite_of_pos h8a] at hr; subst hr; exact absurd rfl hd
                      · rw [ite_of_neg h8a] at hr; subst hr; exact absurd rfl hd
                    · rw [ite_of_neg h8] at hr
                      by_cases h9 : (prot == AsmCore.MMAP_PROT_NONE) = true
                      · rw [ite_of_pos h9] at hr; subst hr; exact ⟨rfl, rfl, setPermNonFrozen_cells_diff hd⟩
                      · rw [ite_of_neg h9] at hr
                        let dataGrow := s.mem.countDataMapped s.os.isStackByte addr size -
                          s.mem.countDataRw s.os.isStackByte addr size
                        by_cases hlim : (decide (dataGrow > 0) && s.os.rlimitDataExceeded dataGrow) = true
                        · rw [ite_of_pos hlim] at hr; subst hr; exact absurd rfl hd
                        · rw [ite_of_neg hlim] at hr
                          by_cases h10 : (!decide (size - s.mem.countRw addr size ≤ s.os.physMemAvail)) = true
                          · rw [ite_of_pos h10] at hr; subst hr; exact absurd rfl hd
                          · rw [ite_of_neg h10] at hr; subst hr; exact ⟨rfl, rfl, setPermNonFrozen_cells_diff hd⟩
    have ⟨hret, hwr, hspan⟩ := haux _ rfl hdiff
    unfold VmModifiedRange
    rw [hnr, ite_of_neg (by decide), ite_of_neg (by decide), ite_of_neg (by decide), ite_of_neg (by decide), ite_of_pos rfl]
    refine ⟨?_, hspan⟩
    dsimp only [execMprotect]
    rw [applySyscallResult_readReg64_x0 hwr, hret]
  | madvise hnr h =>
    subst h
    have haux : ∀ r, r = AsmCore.execMadvise arm64Abi (arm64Args s) s.mem s.os →
        r.mem.cells a ≠ s.mem.cells a →
        r.ret = 0#64 ∧ r.writeRet = true ∧
        InSpan (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat) a := by
      intro r hr hd
      unfold AsmCore.execMadvise at hr; dsimp only at hr
      let rawStart := s.readReg64 Reg.x0
      let addr := untaggedAddr rawStart
      let len := (s.readReg64 Reg.x1).toNat
      let advice := ((s.readReg64 Reg.x2).truncate 32).signExtend 64
      let size := pageAlignUp len
      let isBehaviorValid :=
        BitVec.ult advice 5#64 ||
        (!BitVec.ult advice 8#64 && BitVec.ult advice 26#64) ||
        (!BitVec.ult advice 100#64 && BitVec.ult advice 104#64)
      let isNoopHint :=
        advice == AsmCore.MADV_NORMAL || advice == AsmCore.MADV_RANDOM || advice == AsmCore.MADV_SEQUENTIAL ||
        advice == AsmCore.MADV_WILLNEED || advice == AsmCore.MADV_HUGEPAGE || advice == AsmCore.MADV_NOHUGEPAGE ||
        advice == AsmCore.MADV_DONTDUMP || advice == AsmCore.MADV_DODUMP || advice == AsmCore.MADV_KEEPONFORK
      by_cases h1 : (!isBehaviorValid) = true
      · rw [ite_of_pos h1] at hr; subst hr; exact absurd rfl hd
      · rw [ite_of_neg h1] at hr
        by_cases h2 : (advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
            advice != AsmCore.MADV_WIPEONFORK && !isNoopHint) = true
        · rw [ite_of_pos h2] at hr; subst hr; exact absurd rfl hd
        · rw [ite_of_neg h2] at hr
          by_cases h3 : (rawStart.toNat % PAGE_SIZE != 0 || !decide (len ≤ 2 ^ 64 - PAGE_SIZE) ||
              !decide (rawStart.toNat + size < 2 ^ 64)) = true
          · rw [ite_of_pos h3] at hr; subst hr; exact absurd rfl hd
          · rw [ite_of_neg h3] at hr
            by_cases h4 : (len == 0) = true
            · rw [ite_of_pos h4] at hr; subst hr; exact absurd rfl hd
            · rw [ite_of_neg h4] at hr
              by_cases h5 : (!decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat)) = true
              · rw [ite_of_pos h5] at hr; subst hr; exact absurd rfl hd
              · rw [ite_of_neg h5] at hr
                by_cases h6 : (!s.mem.allPerm (fun p => !p.frozen) addr size) = true
                · rw [ite_of_pos h6] at hr; subst hr; exact absurd rfl hd
                · rw [ite_of_neg h6] at hr
                  by_cases h7 : (!s.mem.allPerm (·.mapped) addr size) = true
                  · rw [ite_of_pos h7] at hr
                    by_cases h7a : s.mem.canMap addr size = true
                    · rw [ite_of_pos h7a] at hr; subst hr; exact absurd rfl hd
                    · rw [ite_of_neg h7a] at hr; subst hr; exact absurd rfl hd
                  · rw [ite_of_neg h7] at hr
                    by_cases h8 : ((advice == AsmCore.MADV_DONTNEED || advice == AsmCore.MADV_FREE) && !s.mem.allAnon addr size) = true
                    · rw [ite_of_pos h8] at hr; subst hr; exact absurd rfl hd
                    · rw [ite_of_neg h8] at hr
                      by_cases h9 : (advice == AsmCore.MADV_WIPEONFORK && !s.mem.allAnon addr size) = true
                      · rw [ite_of_pos h9] at hr; subst hr; exact absurd rfl hd
                      · rw [ite_of_neg h9] at hr
                        by_cases h10 : (advice == AsmCore.MADV_DONTNEED) = true
                        · rw [ite_of_pos h10] at hr; subst hr; exact ⟨rfl, rfl, zeroNonFrozen_cells_diff hd⟩
                        · rw [ite_of_neg h10] at hr
                          by_cases h11 : (advice == AsmCore.MADV_FREE) = true
                          · rw [ite_of_pos h11] at hr; subst hr; exact ⟨rfl, rfl, madvFreeNonFrozen_cells_diff hd⟩
                          · rw [ite_of_neg h11] at hr; subst hr; exact absurd rfl hd
    have ⟨hret, hwr, hspan⟩ := haux _ rfl hdiff
    unfold VmModifiedRange
    rw [hnr, ite_of_neg (by decide), ite_of_neg (by decide), ite_of_neg (by decide), ite_of_neg (by decide), ite_of_neg (by decide), ite_of_pos rfl]
    refine ⟨?_, hspan⟩
    dsimp only [execMadvise]
    rw [applySyscallResult_readReg64_x0 hwr, hret]
  | read hnr _ | write hnr _ | readv hnr _ | writev hnr _ | exit hnr _ | exitGroup hnr _
  | fcntl hnr _ | ioctl hnr _ | openat hnr _ | close hnr _ | lseek hnr _ | pread64 hnr _
  | fstat hnr _ | ppoll hnr _ | tkill hnr _ | tgkill hnr _ | sigaltstack hnr _
  | rtSigaction hnr _ | rtSigprocmask hnr _ | clockGettime hnr _ | getrandom hnr _
  | setTidAddress hnr _ | futex hnr _ | schedGetaffinity hnr _ | getpid hnr _ | gettid hnr _ =>
    rw [hnr] at hvm
    simp [isVmSyscall, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE,
      SYS_READ, SYS_WRITE, SYS_READV, SYS_WRITEV, SYS_EXIT, SYS_EXIT_GROUP, SYS_FCNTL,
      SYS_IOCTL, SYS_OPENAT, SYS_CLOSE, SYS_LSEEK, SYS_PREAD64, SYS_FSTAT, SYS_PPOLL,
      SYS_TKILL, SYS_TGKILL, SYS_SIGALTSTACK, SYS_RT_SIGACTION, SYS_RT_SIGPROCMASK,
      SYS_CLOCK_GETTIME, SYS_GETRANDOM, SYS_SET_TID_ADDRESS, SYS_FUTEX,
      SYS_SCHED_GETAFFINITY, SYS_GETPID, SYS_GETTID] at hvm
  | unmodeled _ _ h => subst h; exact absurd rfl hdiff

/-! ## 7. Memory Read-Footprint Completeness (All 32 Modeled Syscalls) -/

private theorem standard_of_find? {s s' : State} {nr : BitVec 64} {rel : Syscall.SyscallRel}
    (hnr : s.readReg64 Reg.x8 = nr)
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, rel))
    (hs : rel s s') : Syscall.standard s s' := by
  simp only [Syscall.standard, Syscall.dispatch, hnr, hfind]
  exact hs

private theorem sameNonMem_of_sameResultNonMem {s : State} {m₂ : Memory} {r₁ r₂ : SyscallResult}
    (h : SameResultNonMem r₁ r₂) :
    SameNonMem (applySyscallResult s r₁) (applySyscallResult (s.setMem m₂) r₂) :=
  applySyscallResult_sameNonMem h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

private theorem execFcntl_read_indep (args : SyscallArgs) (m₁ m₂ : Memory) (os : LinuxOsState) :
    SameResultNonMem (AsmCore.execFcntl arm64Abi args m₁ os) (AsmCore.execFcntl arm64Abi args m₂ os) := by
  unfold AsmCore.execFcntl; dsimp only
  apply sameResultNonMem_dite
  · intro _; exact sameResultNonMem_retVal rfl rfl
  · intro _
    cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
    | none =>
      dsimp only; apply sameResultNonMem_dite <;> intro _
      · exact sameResultNonMem_trap rfl
      · exact sameResultNonMem_retVal rfl rfl
    | some desc =>
      dsimp only
      apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_trap rfl
      intro _
      apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_retVal rfl rfl
      intro _
      apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_retVal rfl rfl
      intro _
      apply sameResultNonMem_dite
      · intro _
        apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_trap rfl
        intro _
        apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_retVal rfl rfl
        intro _
        cases os.fs.allocFdFrom (args.a2.truncate 32).toNat <;> exact sameResultNonMem_retVal rfl rfl
      · intro _
        apply sameResultNonMem_dite
        · intro _; exact sameResultNonMem_retVal rfl rfl
        · intro _; exact sameResultNonMem_trap rfl

private theorem execClose_read_indep (args : SyscallArgs) (m₁ m₂ : Memory) (os : LinuxOsState) :
    SameResultNonMem (AsmCore.execClose arm64Abi args m₁ os) (AsmCore.execClose arm64Abi args m₂ os) := by
  unfold AsmCore.execClose; dsimp only
  apply sameResultNonMem_dite
  · intro _; exact sameResultNonMem_retVal rfl rfl
  · intro _
    cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
    | none =>
      dsimp only; apply sameResultNonMem_dite <;> intro _
      · exact sameResultNonMem_trap rfl
      · exact sameResultNonMem_retVal rfl rfl
    | some desc =>
      dsimp only
      apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_retVal rfl rfl
      intro _
      apply sameResultNonMem_dite <;> intro _
      · exact sameResultNonMem_trap rfl
      · exact sameResultNonMem_retVal rfl rfl

private theorem execLseek_read_indep (args : SyscallArgs) (m₁ m₂ : Memory) (os : LinuxOsState) :
    SameResultNonMem (AsmCore.execLseek arm64Abi args m₁ os) (AsmCore.execLseek arm64Abi args m₂ os) := by
  unfold AsmCore.execLseek; dsimp only
  apply sameResultNonMem_dite
  · intro _; exact sameResultNonMem_retVal rfl rfl
  · intro _
    cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
    | none =>
      dsimp only; apply sameResultNonMem_dite <;> intro _
      · exact sameResultNonMem_trap rfl
      · exact sameResultNonMem_retVal rfl rfl
    | some desc =>
      dsimp only
      apply sameResultNonMem_dite
      · intro _
        cases os.fs.stdioKindOf ((args.a0.truncate 32).zeroExtend 64) desc with
        | pipe | tty => exact sameResultNonMem_retVal rfl rfl
        | regFile =>
          dsimp only
          apply sameResultNonMem_dite
          · intro _; apply sameResultNonMem_dite <;> intro _
            · exact sameResultNonMem_retVal rfl rfl
            · exact sameResultNonMem_trap rfl
          · intro _
            cases (if args.a2.truncate 32 == 0#32 then some (0 : Int)
              else if args.a2.truncate 32 == 1#32 then some (Int.ofNat os.fs.stdinPos)
              else if args.a2.truncate 32 == 2#32 then some (os.fs.allStdin.length : Int)
              else none) with
            | none => exact sameResultNonMem_retVal rfl rfl
            | some base =>
              dsimp only
              apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_retVal rfl rfl
              intro _
              apply sameResultNonMem_dite <;> intro _
              · exact sameResultNonMem_trap rfl
              · exact sameResultNonMem_retVal rfl rfl
      · intro _
        apply sameResultNonMem_dite
        · intro _
          apply sameResultNonMem_dite
          · intro _
            apply sameResultNonMem_dite <;> intro _ <;> exact sameResultNonMem_retVal rfl rfl
          · intro _
            apply sameResultNonMem_dite <;> intro _
            · exact sameResultNonMem_trap rfl
            · exact sameResultNonMem_retVal rfl rfl
        · intro _
          apply sameResultNonMem_dite
          · intro _; exact sameResultNonMem_trap rfl
          · intro _
            apply sameResultNonMem_dite
            · intro _; apply sameResultNonMem_dite <;> intro _
              · exact sameResultNonMem_retVal rfl rfl
              · exact sameResultNonMem_trap rfl
            · intro _
              let sz : Int := match os.fs.files desc.path with | some (.file bs) => (bs.length : Int) | _ => 0
              let base? : Option Int :=
                if args.a2.truncate 32 == 0#32 then some 0
                else if args.a2.truncate 32 == 1#32 then some (Int.ofNat desc.offset)
                else if args.a2.truncate 32 == 2#32 then some sz
                else none
              have hbase_step : ∀ b : Option Int, SameResultNonMem
                  (match b with
                   | none => AsmCore.SyscallResult.retVal m₁ os (-EINVAL)
                   | some base =>
                     if (decide (base + args.a1.toInt < 0) || decide (base + args.a1.toInt ≥ 2 ^ 63)) = true then
                       AsmCore.SyscallResult.retVal m₁ os (-EINVAL)
                     else if decide (base + args.a1.toInt ≥ Int.ofNat AsmCore.FS_SAFE_MAX_FILESIZE) = true then
                       AsmCore.SyscallResult.trap m₁ os "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE"
                     else AsmCore.SyscallResult.retVal m₁
                       (os.setFs (os.fs.setFd ((args.a0.truncate 32).zeroExtend 64)
                         (some { desc with offset := (base + args.a1.toInt).toNat })))
                       (BitVec.ofNat 64 (base + args.a1.toInt).toNat))
                  (match b with
                   | none => AsmCore.SyscallResult.retVal m₂ os (-EINVAL)
                   | some base =>
                     if (decide (base + args.a1.toInt < 0) || decide (base + args.a1.toInt ≥ 2 ^ 63)) = true then
                       AsmCore.SyscallResult.retVal m₂ os (-EINVAL)
                     else if decide (base + args.a1.toInt ≥ Int.ofNat AsmCore.FS_SAFE_MAX_FILESIZE) = true then
                       AsmCore.SyscallResult.trap m₂ os "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE"
                     else AsmCore.SyscallResult.retVal m₂
                       (os.setFs (os.fs.setFd ((args.a0.truncate 32).zeroExtend 64)
                         (some { desc with offset := (base + args.a1.toInt).toNat })))
                       (BitVec.ofNat 64 (base + args.a1.toInt).toNat)) := by
                intro b; cases b with
                | none => exact sameResultNonMem_retVal rfl rfl
                | some base =>
                  dsimp only
                  apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_retVal rfl rfl
                  intro _
                  apply sameResultNonMem_dite <;> intro _
                  · exact sameResultNonMem_trap rfl
                  · exact sameResultNonMem_retVal rfl rfl
              exact hbase_step base?

private theorem execTkill_read_indep (args : SyscallArgs) (m₁ m₂ : Memory) (os : LinuxOsState) :
    SameResultNonMem (AsmCore.execTkill arm64Abi args m₁ os) (AsmCore.execTkill arm64Abi args m₂ os) := by
  unfold AsmCore.execTkill; dsimp only
  by_cases h1 : (args.a0.truncate 32).sle 0#32 = true
  · simp only [ite_of_pos h1]; exact sameResultNonMem_retVal rfl rfl
  · simp only [ite_of_neg h1]
    by_cases h2 : (args.a0.truncate 32 != 1#32) = true
    · simp only [ite_of_pos h2]
      by_cases h3 : (args.a0.truncate 32).toNat > PID_MAX_LIMIT
      · simp only [ite_of_pos h3]; exact sameResultNonMem_retVal rfl rfl
      · simp only [ite_of_neg h3]; exact sameResultNonMem_trap rfl
    · simp only [ite_of_neg h2]
      by_cases h3 : ((args.a1.truncate 32).slt 0#32 || decide ((args.a1.truncate 32).toNat > 64)) = true
      · simp only [ite_of_pos h3]; exact sameResultNonMem_retVal rfl rfl
      · simp only [ite_of_neg h3]
        by_cases h4 : (args.a1.truncate 32 == 0#32) = true
        · simp only [ite_of_pos h4]; exact sameResultNonMem_retVal rfl rfl
        · simp only [ite_of_neg h4]
          by_cases h5 : (args.a1.truncate 32 == LINUX_SIGABRT) = true
          · simp only [ite_of_pos h5]
            by_cases h6 : ((os.sigMask &&& SIGABRT_MASK) != 0#64) = true
            · simp only [ite_of_pos h6]; exact sameResultNonMem_retVal rfl rfl
            · simp only [ite_of_neg h6]
              by_cases h7 : ((os.getSigAction LINUX_SIGABRT).handler == SIG_DFL) = true
              · simp only [ite_of_pos h7]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · simp only [ite_of_neg h7]
                by_cases h8 : ((os.getSigAction LINUX_SIGABRT).handler == SIG_IGN) = true
                · simp only [ite_of_pos h8]; exact sameResultNonMem_retVal rfl rfl
                · simp only [ite_of_neg h8]; exact sameResultNonMem_trap rfl
          · simp only [ite_of_neg h5]; exact sameResultNonMem_trap rfl

private theorem execTgkill_read_indep (args : SyscallArgs) (m₁ m₂ : Memory) (os : LinuxOsState) :
    SameResultNonMem (AsmCore.execTgkill arm64Abi args m₁ os) (AsmCore.execTgkill arm64Abi args m₂ os) := by
  unfold AsmCore.execTgkill; dsimp only
  by_cases h1 : ((args.a1.truncate 32).sle 0#32 || (args.a0.truncate 32).sle 0#32) = true
  · simp only [ite_of_pos h1]; exact sameResultNonMem_retVal rfl rfl
  · simp only [ite_of_neg h1]
    by_cases h2 : (args.a1.truncate 32 != 1#32) = true
    · simp only [ite_of_pos h2]
      by_cases h3 : (args.a1.truncate 32).toNat > PID_MAX_LIMIT
      · simp only [ite_of_pos h3]; exact sameResultNonMem_retVal rfl rfl
      · simp only [ite_of_neg h3]; exact sameResultNonMem_trap rfl
    · simp only [ite_of_neg h2]
      by_cases h2b : (args.a0.truncate 32 != 1#32) = true
      · simp only [ite_of_pos h2b]; exact sameResultNonMem_retVal rfl rfl
      · simp only [ite_of_neg h2b]
        by_cases h3 : ((args.a2.truncate 32).slt 0#32 || decide ((args.a2.truncate 32).toNat > 64)) = true
        · simp only [ite_of_pos h3]; exact sameResultNonMem_retVal rfl rfl
        · simp only [ite_of_neg h3]
          by_cases h4 : (args.a2.truncate 32 == 0#32) = true
          · simp only [ite_of_pos h4]; exact sameResultNonMem_retVal rfl rfl
          · simp only [ite_of_neg h4]
            by_cases h5 : (args.a2.truncate 32 == LINUX_SIGABRT) = true
            · simp only [ite_of_pos h5]
              by_cases h6 : ((os.sigMask &&& SIGABRT_MASK) != 0#64) = true
              · simp only [ite_of_pos h6]; exact sameResultNonMem_retVal rfl rfl
              · simp only [ite_of_neg h6]
                by_cases h7 : ((os.getSigAction LINUX_SIGABRT).handler == SIG_DFL) = true
                · simp only [ite_of_pos h7]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                · simp only [ite_of_neg h7]
                  by_cases h8 : ((os.getSigAction LINUX_SIGABRT).handler == SIG_IGN) = true
                  · simp only [ite_of_pos h8]; exact sameResultNonMem_retVal rfl rfl
                  · simp only [ite_of_neg h8]; exact sameResultNonMem_trap rfl
            · simp only [ite_of_neg h5]; exact sameResultNonMem_trap rfl

private theorem execIoctl_read_indep (args : SyscallArgs) {m₁ m₂ : Memory}
    (hp : SameMemPerms m₁ m₂) (os : LinuxOsState) :
    SameResultNonMem (AsmCore.execIoctl arm64Abi args m₁ os) (AsmCore.execIoctl arm64Abi args m₂ os) := by
  unfold AsmCore.execIoctl; dsimp only
  apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_retVal rfl rfl
  intro _
  cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
  | none =>
    dsimp only; apply sameResultNonMem_dite <;> intro _
    · exact sameResultNonMem_trap rfl
    · exact sameResultNonMem_retVal rfl rfl
  | some desc =>
    dsimp only
    apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_retVal rfl rfl
    intro _
    apply sameResultNonMem_dite
    · intro _
      apply sameResultNonMem_dite
      · intro _
        cases os.fs.stdioKindOf ((args.a0.truncate 32).zeroExtend 64) desc with
        | pipe | regFile => exact sameResultNonMem_retVal rfl rfl
        | tty =>
          dsimp only
          apply sameResultNonMem_dite
          · intro _
            rw [canWrite_eq_of_samePerms hp args.a2 8]
            apply sameResultNonMem_dite <;> intro _ <;> exact sameResultNonMem_retVal rfl rfl
          · intro _
            apply sameResultNonMem_dite
            · intro _
              rw [canWrite_eq_of_samePerms hp args.a2 36]
              apply sameResultNonMem_dite <;> intro _ <;> exact sameResultNonMem_retVal rfl rfl
            · intro _; exact sameResultNonMem_trap rfl
      · intro _; exact sameResultNonMem_trap rfl
    · intro _
      apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_trap rfl
      intro _
      apply sameResultNonMem_dite
      · intro _
        rw [canWrite_eq_of_samePerms hp args.a2 4]
        apply sameResultNonMem_dite <;> intro _ <;> exact sameResultNonMem_retVal rfl rfl
      · intro _
        apply sameResultNonMem_dite <;> intro _
        · exact sameResultNonMem_retVal rfl rfl
        · exact sameResultNonMem_trap rfl

private theorem execFstat_read_indep (args : SyscallArgs) {m₁ m₂ : Memory}
    (hp : SameMemPerms m₁ m₂) (os : LinuxOsState) :
    SameResultNonMem (AsmCore.execFstat arm64Abi args m₁ os) (AsmCore.execFstat arm64Abi args m₂ os) := by
  unfold AsmCore.execFstat; dsimp only
  apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_retVal rfl rfl
  intro _
  cases os.fs.fds ((args.a0.truncate 32).zeroExtend 64) with
  | none =>
    dsimp only; apply sameResultNonMem_dite <;> intro _
    · exact sameResultNonMem_trap rfl
    · exact sameResultNonMem_retVal rfl rfl
  | some desc =>
    dsimp only
    apply sameResultNonMem_dite
    · intro _
      rw [canWrite_eq_of_samePerms hp]
      apply sameResultNonMem_dite <;> intro _ <;> exact sameResultNonMem_retVal rfl rfl
    · intro _
      apply sameResultNonMem_dite; · intro _; exact sameResultNonMem_trap rfl
      intro _
      rw [canWrite_eq_of_samePerms hp]
      apply sameResultNonMem_dite <;> intro _ <;> exact sameResultNonMem_retVal rfl rfl

private theorem execClockGettimeRel_read_indep {s s' : State} {m₂ : Memory}
    (hp : SameMemPerms s.mem m₂) (h : execClockGettimeRel s s') :
    ∃ s₂', execClockGettimeRel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  change ∃ s₂', AsmCore.execClockGettimeRel arm64Abi (arm64Args s) m₂ s.os (fun r => s₂' = applySyscallResult (s.setMem m₂) r) ∧ SameNonMem s' s₂'
  unfold execClockGettimeRel AsmCore.execClockGettimeRel at h
  unfold AsmCore.execClockGettimeRel
  dsimp only at h ⊢
  rw [canWrite_eq_of_samePerms hp] at h
  by_cases h1 : ((s.readReg64 Reg.x0).truncate 32).toNat > 7
  · rw [ite_of_pos h1] at h; subst h
    exact ⟨_, by rw [ite_of_pos h1], sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
  · rw [ite_of_neg h1] at h
    by_cases h2 : (!m₂.canWrite (s.readReg64 Reg.x1) 16) = true
    · rw [ite_of_pos h2] at h; subst h
      exact ⟨_, by rw [ite_of_neg h1, ite_of_pos h2], sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
    · rw [ite_of_neg h2] at h
      rcases h with ⟨ts, rfl⟩
      exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2]; exact ⟨ts, rfl⟩,
        sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩

private theorem execSchedGetaffinityRel_read_indep {s s' : State} {m₂ : Memory}
    (hp : SameMemPerms s.mem m₂) (h : execSchedGetaffinityRel s s') :
    ∃ s₂', execSchedGetaffinityRel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  change ∃ s₂', AsmCore.execSchedGetaffinityRel arm64Abi (arm64Args s) m₂ s.os (fun r => s₂' = applySyscallResult (s.setMem m₂) r) ∧ SameNonMem s' s₂'
  unfold execSchedGetaffinityRel AsmCore.execSchedGetaffinityRel at h
  unfold AsmCore.execSchedGetaffinityRel
  dsimp only at h ⊢
  by_cases h1 : (((s.readReg64 Reg.x1).truncate 32 * 8#32) == 0#32 || ((s.readReg64 Reg.x1).truncate 32 &&& 7#32) != 0#32) = true
  · rw [ite_of_pos h1] at h; subst h
    exact ⟨_, by rw [ite_of_pos h1], sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
  · rw [ite_of_neg h1] at h
    simp only [ite_of_neg h1]
    rcases h with ⟨nrCpuIds, hge1, hle8192, h⟩
    by_cases h2 : (((s.readReg64 Reg.x1).truncate 32 * 8#32).toNat < nrCpuIds)
    · rw [ite_of_pos h2] at h; subst h
      exact ⟨_, ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_pos h2]⟩,
        sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
    · rw [ite_of_neg h2] at h
      rcases h with rfl | h
      · exact ⟨_, ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; exact Or.inl rfl⟩,
          sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
      · by_cases h3 : ((s.readReg64 Reg.x0).truncate 32).slt 0#32 = true
        · rw [ite_of_pos h3] at h; subst h
          exact ⟨_, ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; right; rw [ite_of_pos h3]⟩,
            sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
        · rw [ite_of_neg h3] at h
          by_cases h4 : ((s.readReg64 Reg.x0).truncate 32 != 0#32 && (s.readReg64 Reg.x0).truncate 32 != 1#32) = true
          · rw [ite_of_pos h4] at h; subst h
            exact ⟨_, ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; right; rw [ite_of_neg h3, ite_of_pos h4]⟩,
              sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
          · rw [ite_of_neg h4] at h
            rcases h with rfl | h
            · exact ⟨_, ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; right; rw [ite_of_neg h3, ite_of_neg h4]; exact Or.inl rfl⟩,
                sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
            · let retlen := min ((s.readReg64 Reg.x1).truncate 32).toNat (((nrCpuIds + 63) / 64) * 8)
              rw [canWrite_eq_of_samePerms hp (s.readReg64 Reg.x2) retlen,
                  canWrite_eq_of_samePerms hp (s.readReg64 Reg.x2) 1] at h
              by_cases h5 : (!decide ((s.readReg64 Reg.x2).toNat + retlen ≤ arm64Abi.userVaLimit.toNat) || !m₂.canWrite (s.readReg64 Reg.x2) retlen) = true
              · rw [ite_of_pos h5] at h
                by_cases h6 : (!decide ((s.readReg64 Reg.x2).toNat + retlen ≤ arm64Abi.userVaLimit.toNat) || !m₂.canWrite (s.readReg64 Reg.x2) 1) = true
                · rw [ite_of_pos h6] at h; subst h
                  exact ⟨_, ⟨nrCpuIds, hge1, hle8192, by
                    rw [ite_of_neg h2]; right; rw [ite_of_neg h3, ite_of_neg h4]; right
                    rw [ite_of_pos h5, ite_of_pos h6]⟩,
                    sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                · rw [ite_of_neg h6] at h; subst h
                  exact ⟨_, ⟨nrCpuIds, hge1, hle8192, by
                    rw [ite_of_neg h2]; right; rw [ite_of_neg h3, ite_of_neg h4]; right
                    rw [ite_of_pos h5, ite_of_neg h6]⟩,
                    sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
              · rw [ite_of_neg h5] at h
                rcases h with ⟨words, rfl⟩
                exact ⟨_, ⟨nrCpuIds, hge1, hle8192, by
                  rw [ite_of_neg h2]; right; rw [ite_of_neg h3, ite_of_neg h4]; right
                  rw [ite_of_neg h5]; exact ⟨words, rfl⟩⟩,
                  sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩

private theorem execGetrandomRel_read_indep {s s' : State} {m₂ : Memory}
    (hp : SameMemPerms s.mem m₂) (h : execGetrandomRel s s') :
    ∃ s₂', execGetrandomRel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  change ∃ s₂', AsmCore.execGetrandomRel arm64Abi (arm64Args s) m₂ s.os (fun r => s₂' = applySyscallResult (s.setMem m₂) r) ∧ SameNonMem s' s₂'
  unfold execGetrandomRel AsmCore.execGetrandomRel at h
  unfold AsmCore.execGetrandomRel
  dsimp only at h ⊢
  rw [canWrite_eq_of_samePerms hp (s.readReg64 Reg.x0) (s.readReg64 Reg.x1).toNat,
      canWrite_eq_of_samePerms hp (s.readReg64 Reg.x0) 1] at h
  by_cases h1 : ((((s.readReg64 Reg.x2).truncate 32) &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (((s.readReg64 Reg.x2).truncate 32) &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = true
  · rw [ite_of_pos h1] at h; subst h
    exact ⟨_, by rw [ite_of_pos h1], sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
  · rw [ite_of_neg h1] at h
    by_cases h2 : (s.readReg64 Reg.x1).toNat > MAX_RW_COUNT
    · rw [ite_of_pos h2] at h; subst h
      exact ⟨_, by rw [ite_of_neg h1, ite_of_pos h2], sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
    · rw [ite_of_neg h2] at h
      by_cases h3 : (s.readReg64 Reg.x1 == 0#64) = true
      · rw [ite_of_pos h3] at h
        by_cases h4 : (!decide ((s.readReg64 Reg.x0).toNat ≤ arm64Abi.userVaLimit.toNat)) = true
        · rw [ite_of_pos h4] at h; subst h
          exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos h3, ite_of_pos h4],
            sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
        · rw [ite_of_neg h4] at h; subst h
          exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos h3, ite_of_neg h4],
            sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
      · rw [ite_of_neg h3] at h
        by_cases h4 : (!m₂.canWrite (s.readReg64 Reg.x0) (s.readReg64 Reg.x1).toNat) = true
        · rw [ite_of_pos h4] at h
          by_cases h5 : (!m₂.canWrite (s.readReg64 Reg.x0) 1) = true
          · rw [ite_of_pos h5] at h; subst h
            exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3, ite_of_pos h4, ite_of_pos h5],
              sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
          · rw [ite_of_neg h5] at h; subst h
            exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3, ite_of_pos h4, ite_of_neg h5],
              sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
        · rw [ite_of_neg h4] at h
          rcases h with ⟨bytes, hlen, rfl⟩
          exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3, ite_of_neg h4]; exact ⟨bytes, hlen, rfl⟩,
            sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩

private theorem applyOpenVerdict_read_indep (m₁ m₂ : Memory) (os : LinuxOsState)
    (v : AsmCore.OpenVerdict) :
    SameResultNonMem (AsmCore.applyOpenVerdict m₁ os v) (AsmCore.applyOpenVerdict m₂ os v) := by
  cases v with
  | opened fd fs' ch =>
    cases ch <;> exact sameResultNonMem_retVal rfl rfl
  | errno _ => exact sameResultNonMem_retVal rfl rfl
  | trap _ => exact sameResultNonMem_trap rfl

private theorem execWrite_writeRet_of_running (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (r : SyscallResult) (hr : r = AsmCore.execWrite arm64Abi args mem os) (hrun : r.status = .Running) :
    r.writeRet = true := by
  unfold AsmCore.execWrite at hr; dsimp only at hr
  by_cases hneg : (args.a0.truncate 32).slt 0#32 = true
  · rw [ite_of_pos hneg] at hr; subst hr; rfl
  · rw [ite_of_neg hneg] at hr
    let fd32 := (args.a0.truncate 32).zeroExtend 64
    cases hfd : os.fs.fds fd32 with
    | none =>
      rw [hfd] at hr; dsimp only at hr
      by_cases h3 : (decide (fd32 < 3#64) && !os.fs.isStdioClosed fd32) = true
      · rw [ite_of_pos h3] at hr; subst hr; cases hrun
      · rw [ite_of_neg h3] at hr; subst hr; rfl
    | some desc =>
      rw [hfd] at hr; dsimp only at hr
      by_cases hstd : ((fd32 == 1#64 || fd32 == 2#64) && desc.kind == .stdio) = true
      · rw [ite_of_pos hstd] at hr
        by_cases hwr : (!desc.accMode.canWrite) = true
        · rw [ite_of_pos hwr] at hr; subst hr; rfl
        · rw [ite_of_neg hwr] at hr
          by_cases hcl : os.fs.isStdioClosed fd32 = true
          · rw [ite_of_pos hcl] at hr; subst hr; cases hrun
          · rw [ite_of_neg hcl] at hr
            by_cases h1 : decide (args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat) = true
            · rw [ite_of_pos h1] at hr; subst hr; rfl
            · rw [ite_of_neg h1] at hr
              by_cases h2 : (args.a2 == 0#64) = true
              · rw [ite_of_pos h2] at hr; subst hr; rfl
              · rw [ite_of_neg h2] at hr
                let count' := min args.a2.toNat MAX_RW_COUNT
                by_cases h3 : mem.canRead args.a1 count' = true
                · rw [ite_of_pos h3] at hr; subst hr; rfl
                · rw [ite_of_neg h3] at hr
                  by_cases h4 : (!mem.allPerm (·.r) args.a1 1) = true
                  · rw [ite_of_pos h4] at hr; subst hr; rfl
                  · rw [ite_of_neg h4] at hr
                    by_cases h5 : (!mem.allPerm (·.r) args.a1 count') = true
                    · rw [ite_of_pos h5] at hr; subst hr; cases hrun
                    · rw [ite_of_neg h5] at hr; subst hr; cases hrun
      · rw [ite_of_neg hstd] at hr
        by_cases hdir : (desc.kind == .localDir) = true
        · rw [ite_of_pos hdir] at hr; subst hr; rfl
        · rw [ite_of_neg hdir] at hr
          by_cases hf : (desc.kind != .localFile) = true
          · rw [ite_of_pos hf] at hr; subst hr; cases hrun
          · rw [ite_of_neg hf] at hr
            by_cases hwr : (!desc.accMode.canWrite) = true
            · rw [ite_of_pos hwr] at hr; subst hr; rfl
            · rw [ite_of_neg hwr] at hr
              by_cases h1 : decide (args.a1.toNat + args.a2.toNat > arm64Abi.userVaLimit.toNat) = true
              · rw [ite_of_pos h1] at hr; subst hr; rfl
              · rw [ite_of_neg h1] at hr
                by_cases h2 : desc.offset + args.a2.toNat > MAX_LFS_FILESIZE
                · rw [ite_of_pos h2] at hr; subst hr; rfl
                · rw [ite_of_neg h2] at hr
                  by_cases h3 : (args.a2 == 0#64) = true
                  · rw [ite_of_pos h3] at hr; subst hr; rfl
                  · rw [ite_of_neg h3] at hr
                    let count' := min args.a2.toNat MAX_RW_COUNT
                    let pos := os.fs.writePos desc
                    suffices ∀ (count'' : Nat),
                        r = (if pos + count'' > MAX_LFS_FILESIZE then
                              AsmCore.SyscallResult.trap mem os "append write exceeds MAX_LFS_FILESIZE"
                            else if decide (pos + count'' > AsmCore.FS_SAFE_MAX_FILESIZE) then
                              AsmCore.SyscallResult.trap mem os "unmodeled file write past FS_SAFE_MAX_FILESIZE"
                            else if mem.canRead args.a1 count'' then
                              let data := mem.readBytes args.a1 count''
                              let newBytes := AsmCore.writeFileBytes (os.fs.fileBytes desc.path) pos data
                              let fs' := (os.fs.setFile desc.path (some (.file newBytes))).setFd fd32
                                (some { desc with offset := pos + count'' })
                              let events := TraceEvent.ofBytes (AsmCore.OutputStream.fd fd32) data
                              AsmCore.SyscallResult.retVal mem ((os.setFs fs').appendTrace events) (BitVec.ofNat 64 count'')
                            else if !mem.allPerm (·.r) args.a1 1 then
                              AsmCore.SyscallResult.retVal mem os AsmCore.EFAULT_RET
                            else if !mem.allPerm (·.r) args.a1 count'' then
                              AsmCore.SyscallResult.trap mem os "unmodeled partial-fault short write"
                            else
                              AsmCore.SyscallResult.trap mem os "write from lazy-free memory") →
                        r.writeRet = true by
                      cases hrl : os.rlimits.rlimFsize with
                      | none => rw [hrl] at hr; dsimp only at hr; exact this count' hr
                      | some lim =>
                        rw [hrl] at hr; dsimp only at hr
                        by_cases hge : decide (pos ≥ lim) = true
                        · rw [ite_of_pos hge] at hr; dsimp only at hr
                          unfold AsmCore.fsizeExceededResult at hr; dsimp only at hr
                          split at hr
                          · subst hr; rfl
                          · split at hr <;> (subst hr; cases hrun)
                        · rw [ite_of_neg hge] at hr; dsimp only at hr; exact this (min count' (lim - pos)) hr
                    intro count'' hr
                    by_cases h4 : pos + count'' > MAX_LFS_FILESIZE
                    · rw [ite_of_pos h4] at hr; subst hr; cases hrun
                    · rw [ite_of_neg h4] at hr
                      by_cases h5 : decide (pos + count'' > AsmCore.FS_SAFE_MAX_FILESIZE) = true
                      · rw [ite_of_pos h5] at hr; subst hr; cases hrun
                      · rw [ite_of_neg h5] at hr
                        by_cases h6 : mem.canRead args.a1 count'' = true
                        · rw [ite_of_pos h6] at hr; subst hr; rfl
                        · rw [ite_of_neg h6] at hr
                          by_cases h7 : (!mem.allPerm (·.r) args.a1 1) = true
                          · rw [ite_of_pos h7] at hr; subst hr; rfl
                          · rw [ite_of_neg h7] at hr
                            by_cases h8 : (!mem.allPerm (·.r) args.a1 count'') = true
                            · rw [ite_of_pos h8] at hr; subst hr; cases hrun
                            · rw [ite_of_neg h8] at hr; subst hr; cases hrun

private theorem nonVm_running_of_not_varTime_not_exit_sig {s s' : State}
    (hne93 : s.readReg64 Reg.x8 ≠ 93#64) (hne94 : s.readReg64 Reg.x8 ≠ 94#64)
    (hne130 : s.readReg64 Reg.x8 ≠ 130#64) (hne131 : s.readReg64 Reg.x8 ≠ 131#64)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s s') : s'.status = .Running := by
  unfold linuxSvcEffects at hnovt
  cases hst : s'.status with
  | Running => rfl
  | Exited code =>
    rw [hst] at hnovt; dsimp only at hnovt
    split at hnovt
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using ‹_›)) hne93
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using ‹_›)) hne94
    · simp at hnovt
  | Signaled sig =>
    rw [hst] at hnovt; dsimp only at hnovt
    split at hnovt
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using ‹_›)) hne130
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using ‹_›)) hne131
    · simp at hnovt
    · simp at hnovt
  | Halted => rw [hst] at hnovt; simp at hnovt
  | Panicked => rw [hst] at hnovt; simp at hnovt
  | OutOfMemory => rw [hst] at hnovt; simp at hnovt
  | Exception _ => rw [hst] at hnovt; simp at hnovt

private theorem execOpenat_read_footprint {s : State} {m₂ : Memory}
    (_hrun : s.status = .Running) (hnr : s.readReg64 Reg.x8 = SYS_OPENAT)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execOpenat s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (execOpenat s)) a → s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execOpenat s) (execOpenat (s.setMem m₂)) := by
  have hst' : (execOpenat s).status = .Running :=
    nonVm_running_of_not_varTime_not_exit_sig (by rw [hnr]; decide) (by rw [hnr]; decide)
      (by rw [hnr]; decide) (by rw [hnr]; decide) hnovt
  cases hcs : readLogicalCStringAux s.mem (s.readReg64 Reg.x1) 4096 [] with
  | none =>
    unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt
    simp [SYS_OPENAT, hcs] at hnovt
  | some path =>
    have hmem_rd : Effect.memRead (s.readReg64 Reg.x1) (path.length + 1) ∈ linuxSvcEffects s (execOpenat s) := by
      unfold linuxSvcEffects; rw [hst', hnr]; simp [SYS_OPENAT, hcs]
    have hcs2 : readLogicalCStringAux m₂ (s.readReg64 Reg.x1) 4096 [] = some path := by
      apply readLogicalCStringAux_eq_of_agree hp _ 4096 [] path hcs
      intro a ha
      exact hag a ⟨s.readReg64 Reg.x1, path.length + 1, hmem_rd, by simpa using ha⟩
    have hrc1 : AsmCore.readCString s.mem (s.readReg64 Reg.x1) = .ok path :=
      readLogicalCStringAux_to_readCStringAux s.mem _ 4096 [] path hcs
    have hrc2 : AsmCore.readCString m₂ (s.readReg64 Reg.x1) = .ok path :=
      readLogicalCStringAux_to_readCStringAux m₂ _ 4096 [] path hcs2
    apply sameNonMem_of_sameResultNonMem
    change SameResultNonMem (AsmCore.execOpenat arm64Abi (arm64Args s) s.mem s.os)
      (AsmCore.execOpenat arm64Abi (arm64Args s) m₂ s.os)
    unfold AsmCore.execOpenat; dsimp only
    cases AsmCore.checkOpenFlags arm64Abi ((s.readReg64 Reg.x2).truncate 32) with
    | some v => exact applyOpenVerdict_read_indep s.mem m₂ s.os v
    | none =>
      dsimp only
      apply sameResultNonMem_dite
      · intro _; exact sameResultNonMem_trap rfl
      · intro _
        rw [hrc1, hrc2]
        exact applyOpenVerdict_read_indep s.mem m₂ s.os _

private theorem execWrite_read_footprint {s : State} {m₂ : Memory}
    (hrun : s.status = .Running) (hnr : s.readReg64 Reg.x8 = SYS_WRITE)
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (execWrite s)) a → s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execWrite s) (execWrite (s.setMem m₂)) := by
  apply sameNonMem_of_sameResultNonMem
  apply execWrite_read_indep (arm64Args s) hp s.os
  intro hrrun hnslt hpos a hsp
  have hwr := execWrite_writeRet_of_running (arm64Args s) s.mem s.os _ rfl hrrun
  have hst' : (execWrite s).status = .Running := by
    dsimp only [execWrite, applySyscallResult]; rw [hrrun, hrun]
  have hx0' : (execWrite s).readReg64 Reg.x0 = (AsmCore.execWrite arm64Abi (arm64Args s) s.mem s.os).ret :=
    applySyscallResult_readReg64_x0 hwr
  have hslt : (AsmCore.execWrite arm64Abi (arm64Args s) s.mem s.os).ret.slt 0#64 = false := by
    simpa using hnslt
  have hmem_rd : Effect.memRead (s.readReg64 Reg.x1) (AsmCore.execWrite arm64Abi (arm64Args s) s.mem s.os).ret.toNat ∈
      linuxSvcEffects s (execWrite s) := by
    unfold linuxSvcEffects; rw [hst', hnr, hx0']
    simp only [SYS_WRITE, BitVec.toNat_ofNat, hslt, Bool.not_false, Bool.true_and, decide_eq_true_eq, hpos, ↓reduceIte]
    simp
  exact hag a ⟨s.readReg64 Reg.x1, _, hmem_rd, hsp⟩

private theorem execReadv_read_footprint {s : State} {m₂ : Memory}
    (_hrun : s.status = .Running) (hnr : s.readReg64 Reg.x8 = SYS_READV)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execReadv s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (execReadv s)) a → s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execReadv s) (execReadv (s.setMem m₂)) := by
  have hst' : (execReadv s).status = .Running :=
    nonVm_running_of_not_varTime_not_exit_sig (by rw [hnr]; decide) (by rw [hnr]; decide)
      (by rw [hnr]; decide) (by rw [hnr]; decide) hnovt
  have hle1024 : ¬ (s.readReg32 Reg.x2).toNat > 1024 := by
    intro hgt; unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [SYS_READV, hgt] at hnovt
  cases hiov : readLogicalIovecsAux s.mem (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat with
  | none =>
    unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [SYS_READV, hle1024, hiov] at hnovt
  | some iovs =>
    have hiov2 : readLogicalIovecsAux m₂ (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat = some iovs := by
      apply readLogicalIovecsAux_eq_of_agree hp _ _ iovs hiov
      intro a ha
      have hpos : (s.readReg32 Reg.x2).toNat > 0 := by rcases ha with ⟨i, hi, _⟩; omega
      have hmem_rd : Effect.memRead (s.readReg64 Reg.x1) (16 * (s.readReg32 Reg.x2).toNat) ∈
          linuxSvcEffects s (execReadv s) := by
        unfold linuxSvcEffects; rw [hst', hnr]
        simp only [SYS_READV, hle1024, ↓reduceIte, hiov, hpos]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (by simp)))
      exact hag a ⟨s.readReg64 Reg.x1, 16 * (s.readReg32 Reg.x2).toNat, hmem_rd, ha⟩
    have hri1 : AsmCore.readIovecs s.mem s.os (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat = .ok iovs :=
      readLogicalIovecsAux_to_readIovecs s.mem s.os _ _ iovs hiov
    have hri2 : AsmCore.readIovecs m₂ s.os (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat = .ok iovs :=
      readLogicalIovecsAux_to_readIovecs m₂ s.os _ _ iovs hiov2
    apply sameNonMem_of_sameResultNonMem
    have haux : ∀ (r₁ r₂ : SyscallResult),
        r₁ = AsmCore.execReadv arm64Abi (arm64Args s) s.mem s.os →
        r₂ = AsmCore.execReadv arm64Abi (arm64Args s) m₂ s.os →
        SameResultNonMem r₁ r₂ := by
      intro r₁ r₂ hr₁ hr₂
      unfold AsmCore.execReadv AsmCore.execRwvCommon at hr₁ hr₂; dsimp only at hr₁ hr₂
      have hprobe : SameResultNonMem
          (AsmCore.execRead arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os)
          (AsmCore.execRead arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } m₂ s.os) :=
        (execReadCommon_read_indep { arm64Args s with a1 := 0#64, a2 := 0#64 } hp s.os false).1
      rcases hprobe with ⟨_, hpst, hpret, _, _⟩
      dsimp only [arm64Args] at hpst hpret
      rw [← hpst, ← hpret] at hr₂
      cases hps : (AsmCore.execRead arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).status with
      | Running =>
        rw [hps] at hr₁ hr₂; dsimp only at hr₁ hr₂
        by_cases h1 : ((AsmCore.execRead arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).ret.slt 0#64 &&
            !(true && (AsmCore.execRead arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).ret == -EISDIR)) = true
        · rw [ite_of_pos h1] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
        · rw [ite_of_neg h1] at hr₁ hr₂
          by_cases h2 : ((s.readReg64 Reg.x2).truncate 32).toNat > UIO_MAXIOV
          · rw [ite_of_pos h2] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg h2] at hr₁ hr₂
            by_cases h3 : ((s.readReg64 Reg.x2).truncate 32).toNat = 0
            · rw [ite_of_pos h3] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
            · rw [ite_of_neg h3] at hr₁ hr₂
              by_cases h4 : (s.readReg64 Reg.x1).toNat + 16 * ((s.readReg64 Reg.x2).truncate 32).toNat > arm64Abi.userVaLimit.toNat
              · rw [ite_of_pos h4] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
              · rw [ite_of_neg h4] at hr₁ hr₂
                have hri1' : AsmCore.readIovecs s.mem s.os (s.readReg64 Reg.x1) ((s.readReg64 Reg.x2).truncate 32).toNat = .ok iovs := hri1
                have hri2' : AsmCore.readIovecs m₂ s.os (s.readReg64 Reg.x1) ((s.readReg64 Reg.x2).truncate 32).toNat = .ok iovs := hri2
                rw [hri1'] at hr₁; rw [hri2'] at hr₂; dsimp only at hr₁ hr₂
                by_cases h5 : (iovs.map fun p => p.2.toNat).sum > MAX_RW_COUNT
                · rw [ite_of_pos h5] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
                · rw [ite_of_neg h5] at hr₁ hr₂
                  by_cases h6 : (iovs.any fun p => decide (p.1.toNat + p.2.toNat > arm64Abi.userVaLimit.toNat)) = true
                  · rw [ite_of_pos h6] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                  · rw [ite_of_neg h6] at hr₁ hr₂
                    by_cases h7 : (iovs.map fun p => p.2.toNat).sum = 0
                    · rw [ite_of_pos h7] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                    · rw [ite_of_neg h7] at hr₁ hr₂
                      cases hfd : s.os.fs.fds (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) with
                      | none =>
                        rw [hfd] at hr₁ hr₂; dsimp only at hr₁ hr₂; subst hr₁ hr₂
                        exact execIovLoop_read_indep (arm64Args s) iovs hp s.os 0
                      | some desc =>
                        rw [hfd] at hr₁ hr₂; dsimp only at hr₁ hr₂
                        by_cases h8 : ((desc.kind == .localFile || (true && desc.kind == .localDir)) && decide (desc.offset + (iovs.map fun p => p.2.toNat).sum > MAX_LFS_FILESIZE)) = true
                        · rw [ite_of_pos h8] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                        · rw [ite_of_neg h8] at hr₁ hr₂; subst hr₁ hr₂
                          exact execIovLoop_read_indep (arm64Args s) iovs hp s.os 0
      | _ => rw [hps] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact haux _ _ rfl rfl

private theorem execWritev_read_footprint {s : State} {m₂ : Memory}
    (hrun : s.status = .Running) (hnr : s.readReg64 Reg.x8 = SYS_WRITEV)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execWritev s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (execWritev s)) a → s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execWritev s) (execWritev (s.setMem m₂)) := by
  have hst' : (execWritev s).status = .Running :=
    nonVm_running_of_not_varTime_not_exit_sig (by rw [hnr]; decide) (by rw [hnr]; decide)
      (by rw [hnr]; decide) (by rw [hnr]; decide) hnovt
  have hle1024 : ¬ (s.readReg32 Reg.x2).toNat > 1024 := by
    intro hgt; unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [SYS_WRITEV, hgt] at hnovt
  cases hiov : readLogicalIovecsAux s.mem (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat with
  | none =>
    unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt; simp [SYS_WRITEV, hle1024, hiov] at hnovt
  | some iovs =>
    have hiov2 : readLogicalIovecsAux m₂ (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat = some iovs := by
      apply readLogicalIovecsAux_eq_of_agree hp _ _ iovs hiov
      intro a ha
      have hpos : (s.readReg32 Reg.x2).toNat > 0 := by rcases ha with ⟨i, hi, _⟩; omega
      have hmem_rd : Effect.memRead (s.readReg64 Reg.x1) (16 * (s.readReg32 Reg.x2).toNat) ∈
          linuxSvcEffects s (execWritev s) := by
        unfold linuxSvcEffects; rw [hst', hnr]
        simp only [SYS_WRITEV, hle1024, ↓reduceIte, hiov, hpos]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (by simp)))
      exact hag a ⟨s.readReg64 Reg.x1, 16 * (s.readReg32 Reg.x2).toNat, hmem_rd, ha⟩
    have hri1 : AsmCore.readIovecs s.mem s.os (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat = .ok iovs :=
      readLogicalIovecsAux_to_readIovecs s.mem s.os _ _ iovs hiov
    have hri2 : AsmCore.readIovecs m₂ s.os (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat = .ok iovs :=
      readLogicalIovecsAux_to_readIovecs m₂ s.os _ _ iovs hiov2
    have hprobe : SameResultNonMem
        (AsmCore.execWrite arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os)
        (AsmCore.execWrite arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } m₂ s.os) := by
      apply execWrite_read_indep _ hp s.os
      intro hprun hnslt hpos
      have h0 := execWrite_props_aux { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os _ rfl hprun (by simpa using hnslt)
      have h0le : (AsmCore.execWrite arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).ret.toNat ≤ 0 := by
        simpa using h0
      omega
    have hrst_full : (AsmCore.execWritev arm64Abi (arm64Args s) s.mem s.os).status = .Running := by
      rw [← applySyscallResult_status_running hrun]; exact hst'
    apply sameNonMem_of_sameResultNonMem
    have haux : ∀ (r₁ r₂ : SyscallResult),
        r₁ = AsmCore.execWritev arm64Abi (arm64Args s) s.mem s.os →
        r₁ = AsmCore.execWritev arm64Abi (arm64Args s) s.mem s.os →
        r₂ = AsmCore.execWritev arm64Abi (arm64Args s) m₂ s.os →
        SameResultNonMem r₁ r₂ := by
      intro r₁ r₂ hr₁_orig hr₁ hr₂
      unfold AsmCore.execWritev AsmCore.execRwvCommon at hr₁ hr₂; dsimp only at hr₁ hr₂
      rcases hprobe with ⟨_, hpst, hpret, _, _⟩
      dsimp only [arm64Args] at hpst hpret
      rw [← hpst, ← hpret] at hr₂
      cases hps : (AsmCore.execWrite arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).status with
      | Running =>
        rw [hps] at hr₁ hr₂; dsimp only at hr₁ hr₂
        by_cases h1 : ((AsmCore.execWrite arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).ret.slt 0#64 &&
            !(false && (AsmCore.execWrite arm64Abi { arm64Args s with a1 := 0#64, a2 := 0#64 } s.mem s.os).ret == -EISDIR)) = true
        · rw [ite_of_pos h1] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
        · rw [ite_of_neg h1] at hr₁ hr₂
          by_cases h2 : ((s.readReg64 Reg.x2).truncate 32).toNat > UIO_MAXIOV
          · rw [ite_of_pos h2] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg h2] at hr₁ hr₂
            by_cases h3 : ((s.readReg64 Reg.x2).truncate 32).toNat = 0
            · rw [ite_of_pos h3] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
            · rw [ite_of_neg h3] at hr₁ hr₂
              by_cases h4 : (s.readReg64 Reg.x1).toNat + 16 * ((s.readReg64 Reg.x2).truncate 32).toNat > arm64Abi.userVaLimit.toNat
              · rw [ite_of_pos h4] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
              · rw [ite_of_neg h4] at hr₁ hr₂
                have hri1' : AsmCore.readIovecs s.mem s.os (s.readReg64 Reg.x1) ((s.readReg64 Reg.x2).truncate 32).toNat = .ok iovs := hri1
                have hri2' : AsmCore.readIovecs m₂ s.os (s.readReg64 Reg.x1) ((s.readReg64 Reg.x2).truncate 32).toNat = .ok iovs := hri2
                rw [hri1'] at hr₁; rw [hri2'] at hr₂; dsimp only at hr₁ hr₂
                by_cases h5 : (iovs.map fun p => p.2.toNat).sum > MAX_RW_COUNT
                · rw [ite_of_pos h5] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_trap rfl
                · rw [ite_of_neg h5] at hr₁ hr₂
                  by_cases h6 : (iovs.any fun p => decide (p.1.toNat + p.2.toNat > arm64Abi.userVaLimit.toNat)) = true
                  · rw [ite_of_pos h6] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                  · rw [ite_of_neg h6] at hr₁ hr₂
                    by_cases h7 : (iovs.map fun p => p.2.toNat).sum = 0
                    · rw [ite_of_pos h7] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                    · rw [ite_of_neg h7] at hr₁ hr₂
                      have hrun_loop : ∀ (segs' : List (BitVec 64 × BitVec 64)),
                          (segs'.map fun p => p.2.toNat).sum ≤ MAX_RW_COUNT →
                          (∀ k a, InReadFootprint (iovTransferEvents (DivW := RegWidth) false segs' k) a →
                            InReadFootprint (iovTransferEvents (DivW := RegWidth) false iovs k) a) →
                          r₁ = execIovLoop AsmCore.execWrite arm64Abi (arm64Args s) s.mem s.os 0 segs' →
                          r₂ = execIovLoop AsmCore.execWrite arm64Abi (arm64Args s) m₂ s.os 0 segs' →
                          SameResultNonMem r₁ r₂ := by
                        intro segs' hsum' hsub hr1_l hr2_l
                        have hloop_eq : AsmCore.execWritev arm64Abi (arm64Args s) s.mem s.os =
                            execIovLoop AsmCore.execWrite arm64Abi (arm64Args s) s.mem s.os 0 segs' :=
                          hr₁_orig.symm.trans hr1_l
                        have hloop_run : (execIovLoop AsmCore.execWrite arm64Abi (arm64Args s) s.mem s.os 0 segs').status = .Running :=
                          hloop_eq ▸ hrst_full
                        have hwr : (execIovLoop AsmCore.execWrite arm64Abi (arm64Args s) s.mem s.os 0 segs').writeRet = true :=
                          execIovLoop_writeRet_of_running AsmCore.execWrite (arm64Args s) segs' s.mem s.os 0 hloop_run
                        have hx0' : (execWritev s).readReg64 Reg.x0 =
                            (execIovLoop AsmCore.execWrite arm64Abi (arm64Args s) s.mem s.os 0 segs').ret := by
                          dsimp only [execWritev]; rw [hloop_eq]; exact applySyscallResult_readReg64_x0 hwr
                        subst hr1_l hr2_l
                        apply execIovLoop_write_read_indep (arm64Args s) segs' hp s.os 0 (by omega) hloop_run
                        intro a ha
                        simp only [Nat.sub_zero] at ha
                        rcases hsub _ a ha with ⟨ea, n, hmem_ev, hsp⟩
                        apply hag a ⟨ea, n, ?_, hsp⟩
                        unfold linuxSvcEffects; rw [hst', hnr, hx0']
                        simp only [SYS_WRITEV, hle1024, ↓reduceIte, hiov]
                        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hmem_ev))
                      have htrunc_sum : ∀ (l : List (BitVec 64 × BitVec 64)) (rem : Nat),
                          ((AsmCore.truncateIovecs l rem).map fun p => p.2.toNat).sum ≤ (l.map fun p => p.2.toNat).sum := by
                        intro l
                        induction l with
                        | nil => intro rem; cases rem <;> simp [AsmCore.truncateIovecs]
                        | cons hd tl ih =>
                          intro rem; cases rem with
                          | zero => simp only [AsmCore.truncateIovecs, List.map_nil, List.sum_nil]; exact Nat.zero_le _
                          | succ r' =>
                            rcases hd with ⟨b, len⟩
                            simp only [AsmCore.truncateIovecs]
                            split
                            · simp only [List.map_cons, List.sum_cons]; have := ih (r' + 1 - len.toNat); omega
                            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
                              have hlt64 : r' + 1 < 2 ^ 64 := Nat.lt_trans (by omega) len.isLt
                              rw [ofNat_toNat_of_lt hlt64]; omega
                      have htrunc_fp : ∀ (l : List (BitVec 64 × BitVec 64)) (rem k : Nat) (a : BitVec 64),
                          InReadFootprint (iovTransferEvents (DivW := RegWidth) false (AsmCore.truncateIovecs l rem) k) a →
                          InReadFootprint (iovTransferEvents (DivW := RegWidth) false l k) a := by
                        intro l
                        induction l with
                        | nil => intro rem k a h; cases rem <;> exact h
                        | cons hd tl ih =>
                          intro rem k a h
                          rcases hd with ⟨b, len⟩
                          cases rem with
                          | zero =>
                            rcases h with ⟨_, _, hm, _⟩; cases k <;> simp [AsmCore.truncateIovecs, iovTransferEvents] at hm
                          | succ r' =>
                            simp only [AsmCore.truncateIovecs] at h
                            split at h
                            · cases k with
                              | zero => rcases h with ⟨_, _, hm, _⟩; simp [iovTransferEvents] at hm
                              | succ k' =>
                                rcases h with ⟨ea, n, hm, hsp⟩
                                simp only [iovTransferEvents, List.mem_append] at hm
                                rcases hm with hm1 | hm2
                                · exact ⟨ea, n, by simp only [iovTransferEvents, List.mem_append]; exact Or.inl hm1, hsp⟩
                                · have ⟨ea', n', hm', hsp'⟩ := ih _ _ a ⟨ea, n, hm2, hsp⟩
                                  exact ⟨ea', n', by simp only [iovTransferEvents, List.mem_append]; exact Or.inr hm', hsp'⟩
                            · rename_i hgt
                              have hlt64 : r' + 1 < 2 ^ 64 := Nat.lt_trans (by omega) len.isLt
                              have hto : (BitVec.ofNat 64 (r' + 1)).toNat = r' + 1 := ofNat_toNat_of_lt hlt64
                              cases k with
                              | zero => rcases h with ⟨_, _, hm, _⟩; simp [iovTransferEvents] at hm
                              | succ k' =>
                                rcases h with ⟨ea, n, hm, hsp⟩
                                have hpos : min (r' + 1) (k' + 1) > 0 := by omega
                                have hpos2 : min len.toNat (k' + 1) > 0 := by omega
                                simp only [iovTransferEvents, hto, hpos, ↓reduceIte] at hm
                                have hnil : iovTransferEvents (DivW := RegWidth) false [] (k' + 1 - min (r' + 1) (k' + 1)) = [] := by
                                  cases (k' + 1 - min (r' + 1) (k' + 1)) <;> rfl
                                rw [hnil, List.append_nil, List.mem_singleton] at hm
                                injection hm with hea hn
                                rw [hea, hn] at hsp
                                refine ⟨b, min len.toNat (k' + 1), ?_, ?_⟩
                                · simp [iovTransferEvents, hpos2]
                                · rcases hsp with ⟨i, hi, ha⟩
                                  exact ⟨i, by omega, ha⟩
                      cases hfd : s.os.fs.fds (((s.readReg64 Reg.x0).truncate 32).zeroExtend 64) with
                      | none =>
                        rw [hfd] at hr₁ hr₂; dsimp only at hr₁ hr₂
                        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hr₁ hr₂
                        cases hrl : s.os.rlimits.rlimFsize with
                        | none =>
                          rw [hrl] at hr₁ hr₂; dsimp only at hr₁ hr₂
                          exact hrun_loop iovs (by omega) (fun _ _ h => h) hr₁ hr₂
                        | some _ =>
                          rw [hrl] at hr₁ hr₂; dsimp only at hr₁ hr₂
                          exact hrun_loop iovs (by omega) (fun _ _ h => h) hr₁ hr₂
                      | some desc =>
                        rw [hfd] at hr₁ hr₂; dsimp only at hr₁ hr₂
                        by_cases h8 : ((desc.kind == .localFile || (false && desc.kind == .localDir)) && decide (desc.offset + (iovs.map fun p => p.2.toNat).sum > MAX_LFS_FILESIZE)) = true
                        · rw [ite_of_pos h8] at hr₁ hr₂; subst hr₁ hr₂; exact sameResultNonMem_retVal rfl rfl
                        · rw [ite_of_neg h8] at hr₁ hr₂
                          simp only [Bool.not_false, ↓reduceIte] at hr₁ hr₂
                          cases hrl : s.os.rlimits.rlimFsize with
                          | none =>
                            rw [hrl] at hr₁ hr₂; dsimp only at hr₁ hr₂
                            exact hrun_loop iovs (by omega) (fun _ _ h => h) hr₁ hr₂
                          | some lim =>
                            rw [hrl] at hr₁ hr₂; dsimp only at hr₁ hr₂
                            by_cases hloc : (desc.kind == .localFile) = true
                            · rw [ite_of_pos hloc] at hr₁ hr₂
                              by_cases hge : decide (s.os.fs.writePos desc ≥ lim) = true
                              · rw [ite_of_pos hge] at hr₁ hr₂; subst hr₁ hr₂
                                unfold AsmCore.fsizeExceededResult; dsimp only
                                split
                                · exact sameResultNonMem_retVal rfl rfl
                                · split
                                  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                                  · exact sameResultNonMem_trap rfl
                              · rw [ite_of_neg hge] at hr₁ hr₂
                                exact hrun_loop (AsmCore.truncateIovecs iovs (lim - s.os.fs.writePos desc))
                                  (Nat.le_trans (htrunc_sum iovs _) (by omega))
                                  (fun k a h => htrunc_fp iovs _ k a h) hr₁ hr₂
                            · rw [ite_of_neg hloc] at hr₁ hr₂
                              exact hrun_loop iovs (by omega) (fun _ _ h => h) hr₁ hr₂
      | _ => rw [hps] at hr₁ hr₂; subst hr₁ hr₂; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact haux _ _ rfl rfl rfl

private theorem execSigaltstack_read_footprint {s : State} {m₂ : Memory}
    (_hrun : s.status = .Running) (hnr : s.readReg64 Reg.x8 = SYS_SIGALTSTACK)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execSigaltstack s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (execSigaltstack s)) a → s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execSigaltstack s) (execSigaltstack (s.setMem m₂)) := by
  have hst' : (execSigaltstack s).status = .Running :=
    nonVm_running_of_not_varTime_not_exit_sig (by rw [hnr]; decide) (by rw [hnr]; decide)
      (by rw [hnr]; decide) (by rw [hnr]; decide) hnovt
  apply sameNonMem_of_sameResultNonMem
  change SameResultNonMem (AsmCore.execSigaltstack arm64Abi (arm64Args s) s.mem s.os)
    (AsmCore.execSigaltstack arm64Abi (arm64Args s) m₂ s.os)
  unfold AsmCore.execSigaltstack; dsimp only
  rw [allPerm_eq_of_samePerms hp, canRead_eq_of_samePerms hp, canWrite_eq_of_samePerms hp]
  by_cases ha0 : (s.readReg64 Reg.x0 == 0#64) = true
  · have ha0eq : s.readReg64 Reg.x0 = 0#64 := by simpa using ha0
    simp only [ha0eq, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    by_cases huoss0 : (s.readReg64 Reg.x1 == 0#64) = true
    · simp only [ite_of_pos huoss0]; exact sameResultNonMem_retVal rfl rfl
    · simp only [ite_of_neg huoss0]
      by_cases hcw : (!decide ((s.readReg64 Reg.x1).toNat + 24 ≤ 2 ^ 64) || !m₂.canWrite (s.readReg64 Reg.x1) 24) = true
      · simp only [ite_of_pos hcw]; exact sameResultNonMem_retVal rfl rfl
      · simp only [ite_of_neg hcw]; exact sameResultNonMem_retVal rfl rfl
  · have hcr : s.mem.canRead (s.readReg64 Reg.x0) 24 = true := Classical.byContradiction fun hncr => by
      unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt
      simp only [SYS_SIGALTSTACK, BitVec.toNat_ofNat] at hnovt
      rw [ite_of_neg ha0, ite_of_neg hncr] at hnovt; simp at hnovt
    have hmem_rd : Effect.memRead (s.readReg64 Reg.x0) 24 ∈ linuxSvcEffects s (execSigaltstack s) := by
      unfold linuxSvcEffects; rw [hst', hnr]
      simp only [SYS_SIGALTSTACK, BitVec.toNat_ofNat]
      rw [ite_of_neg ha0, ite_of_pos hcr]; simp
    have hsp_eq : s.mem.read64 (s.readReg64 Reg.x0) = m₂.read64 (s.readReg64 Reg.x0) :=
      read64_eq_of_agree (fun a ha => hag a ⟨s.readReg64 Reg.x0, 24, hmem_rd, inSpan_mono (by omega) ha⟩)
    have hfl_eq : s.mem.read32 (s.readReg64 Reg.x0 + 8#64) = m₂.read32 (s.readReg64 Reg.x0 + 8#64) :=
      read32_eq_of_agree (fun a ha => hag a ⟨s.readReg64 Reg.x0, 24, hmem_rd, inSpan_shift (off := 8) (by omega) ha⟩)
    have hsz_eq : s.mem.read64 (s.readReg64 Reg.x0 + 16#64) = m₂.read64 (s.readReg64 Reg.x0 + 16#64) :=
      read64_eq_of_agree (fun a ha => hag a ⟨s.readReg64 Reg.x0, 24, hmem_rd, inSpan_shift (off := 16) (by omega) ha⟩)
    rw [hsp_eq, hfl_eq, hsz_eq]
    by_cases h1 : (s.readReg64 Reg.x0 != 0#64 && (!decide ((s.readReg64 Reg.x0).toNat + 24 ≤ 2 ^ 64) || !m₂.allPerm (·.r) (s.readReg64 Reg.x0) 24)) = true
    · simp only [ite_of_pos h1]; exact sameResultNonMem_retVal rfl rfl
    · simp only [ite_of_neg h1]
      by_cases h2 : (s.readReg64 Reg.x0 != 0#64 && !m₂.canRead (s.readReg64 Reg.x0) 24) = true
      · simp only [ite_of_pos h2]; exact sameResultNonMem_trap rfl
      · simp only [ite_of_neg h2]
        by_cases h3 : (s.readReg64 Reg.x0 != 0#64 && s.os.sigAltStack.onSigStack s.sp) = true
        · simp only [ite_of_pos h3]; exact sameResultNonMem_retVal rfl rfl
        · simp only [ite_of_neg h3]
          let ssMode := m₂.read32 (s.readReg64 Reg.x0 + 8#64) &&& ~~~SS_AUTODISARM
          by_cases h4 : (s.readReg64 Reg.x0 != 0#64 && ssMode != SS_DISABLE && ssMode != SS_ONSTACK && ssMode != 0#32) = true
          · rw [ite_of_pos h4, ite_of_pos h4]; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg h4, ite_of_neg h4]
            by_cases h5 : (s.readReg64 Reg.x0 != 0#64 && ssMode != SS_DISABLE &&
                decide ((m₂.read64 (s.readReg64 Reg.x0 + 16#64)).toNat < arm64Abi.minSigStkSz.toNat) &&
                s.os.sigAltStack != AsmCore.SigAltStack.mk (m₂.read64 (s.readReg64 Reg.x0))
                  (m₂.read64 (s.readReg64 Reg.x0 + 16#64))
                  (m₂.read32 (s.readReg64 Reg.x0 + 8#64))) = true
            · rw [ite_of_pos h5, ite_of_pos h5]; exact sameResultNonMem_retVal rfl rfl
            · rw [ite_of_neg h5, ite_of_neg h5]
              by_cases huoss0 : (s.readReg64 Reg.x1 == 0#64) = true
              · rw [ite_of_pos huoss0, ite_of_pos huoss0]; exact sameResultNonMem_retVal rfl rfl
              · rw [ite_of_neg huoss0, ite_of_neg huoss0]
                by_cases hcw : (!decide ((s.readReg64 Reg.x1).toNat + 24 ≤ 2 ^ 64) || !m₂.canWrite (s.readReg64 Reg.x1) 24) = true
                · rw [ite_of_pos hcw, ite_of_pos hcw]; exact sameResultNonMem_retVal rfl rfl
                · rw [ite_of_neg hcw, ite_of_neg hcw]; exact sameResultNonMem_retVal rfl rfl

private theorem execRtSigaction_read_footprint {s : State} {m₂ : Memory}
    (_hrun : s.status = .Running) (hnr : s.readReg64 Reg.x8 = SYS_RT_SIGACTION)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execRtSigaction s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (execRtSigaction s)) a → s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execRtSigaction s) (execRtSigaction (s.setMem m₂)) := by
  have hst' : (execRtSigaction s).status = .Running :=
    nonVm_running_of_not_varTime_not_exit_sig (by rw [hnr]; decide) (by rw [hnr]; decide)
      (by rw [hnr]; decide) (by rw [hnr]; decide) hnovt
  apply sameNonMem_of_sameResultNonMem
  change SameResultNonMem (AsmCore.execRtSigaction arm64Abi (arm64Args s) s.mem s.os)
    (AsmCore.execRtSigaction arm64Abi (arm64Args s) m₂ s.os)
  unfold AsmCore.execRtSigaction; dsimp only
  rw [allPerm_eq_of_samePerms hp, canRead_eq_of_samePerms hp, canWrite_eq_of_samePerms hp]
  by_cases ha1 : (s.readReg64 Reg.x1 == 0#64) = true
  · have ha1eq : s.readReg64 Reg.x1 = 0#64 := by simpa using ha1
    simp only [ha1eq, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    by_cases h1 : (s.readReg64 Reg.x3 != 8#64) = true
    · simp only [ite_of_pos h1]; exact sameResultNonMem_retVal rfl rfl
    · simp only [ite_of_neg h1]
      by_cases h4 : (((s.readReg64 Reg.x0).truncate 32).sle 0#32 || decide (((s.readReg64 Reg.x0).truncate 32).toNat > 64)) = true
      · simp only [ite_of_pos h4]; exact sameResultNonMem_retVal rfl rfl
      · simp only [ite_of_neg h4]
        by_cases hold0 : (s.readReg64 Reg.x2 == 0#64) = true
        · simp only [ite_of_pos hold0]; exact sameResultNonMem_retVal rfl rfl
        · simp only [ite_of_neg hold0]
          by_cases hcw : (!decide ((s.readReg64 Reg.x2).toNat + 32 ≤ 2 ^ 64) || !m₂.canWrite (s.readReg64 Reg.x2) 32) = true
          · simp only [ite_of_pos hcw]; exact sameResultNonMem_retVal rfl rfl
          · simp only [ite_of_neg hcw]; exact sameResultNonMem_retVal rfl rfl
  · have hcr : s.mem.canRead (s.readReg64 Reg.x1) 32 = true := Classical.byContradiction fun hncr => by
      unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt
      simp only [SYS_RT_SIGACTION, BitVec.toNat_ofNat] at hnovt
      rw [ite_of_neg ha1, ite_of_neg hncr] at hnovt; simp at hnovt
    have hmem_rd : Effect.memRead (s.readReg64 Reg.x1) 32 ∈ linuxSvcEffects s (execRtSigaction s) := by
      unfold linuxSvcEffects; rw [hst', hnr]
      simp only [SYS_RT_SIGACTION, BitVec.toNat_ofNat]
      rw [ite_of_neg ha1, ite_of_pos hcr]; simp
    have h0_eq : s.mem.read64 (s.readReg64 Reg.x1) = m₂.read64 (s.readReg64 Reg.x1) :=
      read64_eq_of_agree (fun a ha => hag a ⟨s.readReg64 Reg.x1, 32, hmem_rd, inSpan_mono (by omega) ha⟩)
    have h8_eq : s.mem.read64 (s.readReg64 Reg.x1 + 8#64) = m₂.read64 (s.readReg64 Reg.x1 + 8#64) :=
      read64_eq_of_agree (fun a ha => hag a ⟨s.readReg64 Reg.x1, 32, hmem_rd, inSpan_shift (off := 8) (by omega) ha⟩)
    have h16_eq : s.mem.read64 (s.readReg64 Reg.x1 + 16#64) = m₂.read64 (s.readReg64 Reg.x1 + 16#64) :=
      read64_eq_of_agree (fun a ha => hag a ⟨s.readReg64 Reg.x1, 32, hmem_rd, inSpan_shift (off := 16) (by omega) ha⟩)
    have h24_eq : s.mem.read64 (s.readReg64 Reg.x1 + 24#64) = m₂.read64 (s.readReg64 Reg.x1 + 24#64) :=
      read64_eq_of_agree (fun a ha => hag a ⟨s.readReg64 Reg.x1, 32, hmem_rd, inSpan_shift (off := 24) (by omega) ha⟩)
    rw [h0_eq, h8_eq, h16_eq, h24_eq]
    by_cases h1 : (s.readReg64 Reg.x3 != 8#64) = true
    · simp only [ite_of_pos h1]; exact sameResultNonMem_retVal rfl rfl
    · simp only [ite_of_neg h1]
      by_cases h2 : (s.readReg64 Reg.x1 != 0#64 && (!decide ((s.readReg64 Reg.x1).toNat + 32 ≤ 2 ^ 64) || !m₂.allPerm (·.r) (s.readReg64 Reg.x1) 32)) = true
      · simp only [ite_of_pos h2]; exact sameResultNonMem_retVal rfl rfl
      · simp only [ite_of_neg h2]
        by_cases h3 : (s.readReg64 Reg.x1 != 0#64 && !m₂.canRead (s.readReg64 Reg.x1) 32) = true
        · simp only [ite_of_pos h3]; exact sameResultNonMem_trap rfl
        · simp only [ite_of_neg h3]
          by_cases h4 : (((s.readReg64 Reg.x0).truncate 32).sle 0#32 || decide (((s.readReg64 Reg.x0).truncate 32).toNat > 64)) = true
          · simp only [ite_of_pos h4]; exact sameResultNonMem_retVal rfl rfl
          · simp only [ite_of_neg h4]
            by_cases h5 : (s.readReg64 Reg.x1 != 0#64 && ((s.readReg64 Reg.x0).truncate 32 == LINUX_SIGKILL || (s.readReg64 Reg.x0).truncate 32 == LINUX_SIGSTOP)) = true
            · simp only [ite_of_pos h5]; exact sameResultNonMem_retVal rfl rfl
            · simp only [ite_of_neg h5]
              by_cases h6 : (s.readReg64 Reg.x1 != 0#64 && m₂.read64 (s.readReg64 Reg.x1) != SIG_DFL && m₂.read64 (s.readReg64 Reg.x1) != SIG_IGN &&
                  (s.readReg64 Reg.x0).truncate 32 != LINUX_SIGSEGV && (s.readReg64 Reg.x0).truncate 32 != LINUX_SIGBUS) = true
              · simp only [ite_of_pos h6]; exact sameResultNonMem_trap rfl
              · simp only [ite_of_neg h6]
                by_cases hold0 : (s.readReg64 Reg.x2 == 0#64) = true
                · simp only [ite_of_pos hold0]; exact sameResultNonMem_retVal rfl rfl
                · simp only [ite_of_neg hold0]
                  by_cases hcw : (!decide ((s.readReg64 Reg.x2).toNat + 32 ≤ 2 ^ 64) || !m₂.canWrite (s.readReg64 Reg.x2) 32) = true
                  · simp only [ite_of_pos hcw]; exact sameResultNonMem_retVal rfl rfl
                  · simp only [ite_of_neg hcw]; exact sameResultNonMem_retVal rfl rfl

private theorem execRtSigprocmask_read_footprint {s : State} {m₂ : Memory}
    (_hrun : s.status = .Running) (hnr : s.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK)
    (hnovt : Effect.varTime ∉ linuxSvcEffects s (execRtSigprocmask s))
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s (execRtSigprocmask s)) a → s.mem.read8 a = m₂.read8 a) :
    SameNonMem (execRtSigprocmask s) (execRtSigprocmask (s.setMem m₂)) := by
  have hst' : (execRtSigprocmask s).status = .Running :=
    nonVm_running_of_not_varTime_not_exit_sig (by rw [hnr]; decide) (by rw [hnr]; decide)
      (by rw [hnr]; decide) (by rw [hnr]; decide) hnovt
  apply sameNonMem_of_sameResultNonMem
  change SameResultNonMem (AsmCore.execRtSigprocmask arm64Abi (arm64Args s) s.mem s.os)
    (AsmCore.execRtSigprocmask arm64Abi (arm64Args s) m₂ s.os)
  unfold AsmCore.execRtSigprocmask; dsimp only
  rw [allPerm_eq_of_samePerms hp, canRead_eq_of_samePerms hp, canWrite_eq_of_samePerms hp]
  let how := (s.readReg64 Reg.x0).truncate 32
  let setPtr := s.readReg64 Reg.x1
  let oldset := s.readReg64 Reg.x2
  let sigsetsize := s.readReg64 Reg.x3
  have hret2_eq :
      (if oldset == 0#64 then (s.mem, 0#64)
       else if !decide (oldset.toNat + 8 ≤ 2 ^ 64) || !m₂.canWrite oldset 8 then (s.mem, EFAULT_RET)
       else (s.mem.writeBytes oldset (leBytes64 s.os.sigMask), 0#64)).2 =
      (if oldset == 0#64 then (m₂, 0#64)
       else if !decide (oldset.toNat + 8 ≤ 2 ^ 64) || !m₂.canWrite oldset 8 then (m₂, EFAULT_RET)
       else (m₂.writeBytes oldset (leBytes64 s.os.sigMask), 0#64)).2 := by
    by_cases hold0 : (oldset == 0#64) = true
    · simp only [ite_of_pos hold0]
    · simp only [ite_of_neg hold0]
      by_cases hcw : (!decide (oldset.toNat + 8 ≤ 2 ^ 64) || !m₂.canWrite oldset 8) = true
      · simp only [ite_of_pos hcw]
      · simp only [ite_of_neg hcw]
  have hset_read : (setPtr == 0#64) = false → s.mem.read64 setPtr = m₂.read64 setPtr := by
    intro hne
    have hnf : ¬ (setPtr == 0#64) = true := by rw [hne]; decide
    have hcr : s.mem.canRead setPtr 8 = true := Classical.byContradiction fun hncr => by
      unfold linuxSvcEffects at hnovt; rw [hst', hnr] at hnovt
      simp only [SYS_RT_SIGPROCMASK, BitVec.toNat_ofNat] at hnovt
      rw [ite_of_neg hnf, ite_of_neg hncr] at hnovt; simp at hnovt
    have hmem_rd : Effect.memRead setPtr 8 ∈ linuxSvcEffects s (execRtSigprocmask s) := by
      unfold linuxSvcEffects; rw [hst', hnr]
      simp only [SYS_RT_SIGPROCMASK, BitVec.toNat_ofNat]
      rw [ite_of_neg hnf, ite_of_pos hcr]; simp [setPtr]
    exact read64_eq_of_agree (fun a ha => hag a ⟨setPtr, 8, hmem_rd, ha⟩)
  have hos1_eq :
      (if setPtr == 0#64 then s.os else
        s.os.setSigMask ((if how == 0#32 then s.os.sigMask ||| s.mem.read64 setPtr
          else if how == 1#32 then s.os.sigMask &&& ~~~s.mem.read64 setPtr
          else s.mem.read64 setPtr) &&& ~~~SIG_UNBLOCKABLE_MASK)) =
      (if setPtr == 0#64 then s.os else
        s.os.setSigMask ((if how == 0#32 then s.os.sigMask ||| m₂.read64 setPtr
          else if how == 1#32 then s.os.sigMask &&& ~~~m₂.read64 setPtr
          else m₂.read64 setPtr) &&& ~~~SIG_UNBLOCKABLE_MASK)) := by
    cases hset0 : (setPtr == 0#64) with
    | true => simp
    | false => simp [hset_read hset0]
  by_cases h1 : (sigsetsize != 8#64) = true
  · rw [ite_of_pos h1, ite_of_pos h1]; exact sameResultNonMem_retVal rfl rfl
  · rw [ite_of_neg h1, ite_of_neg h1]
    by_cases h2 : (setPtr != 0#64 && !decide (setPtr.toNat + 8 ≤ 2 ^ 64)) = true
    · rw [ite_of_pos h2, ite_of_pos h2]; exact sameResultNonMem_retVal rfl rfl
    · rw [ite_of_neg h2, ite_of_neg h2]
      by_cases h3 : (setPtr != 0#64 && !m₂.allPerm (·.r) setPtr 8) = true
      · rw [ite_of_pos h3, ite_of_pos h3]; exact sameResultNonMem_retVal rfl rfl
      · rw [ite_of_neg h3, ite_of_neg h3]
        by_cases h4 : (setPtr != 0#64 && !m₂.canRead setPtr 8) = true
        · rw [ite_of_pos h4, ite_of_pos h4]; exact sameResultNonMem_trap rfl
        · rw [ite_of_neg h4, ite_of_neg h4]
          by_cases h5 : (setPtr != 0#64 && how != 0#32 && how != 1#32 && how != 2#32) = true
          · rw [ite_of_pos h5, ite_of_pos h5]; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg h5, ite_of_neg h5]
            rw [hos1_eq]
            let os1 := if setPtr == 0#64 then s.os else
              s.os.setSigMask ((if how == 0#32 then s.os.sigMask ||| m₂.read64 setPtr
                else if how == 1#32 then s.os.sigMask &&& ~~~m₂.read64 setPtr
                else m₂.read64 setPtr) &&& ~~~SIG_UNBLOCKABLE_MASK)
            let deliverable := os1.sigPending &&& ~~~os1.sigMask
            by_cases hd0 : (deliverable == 0#64) = true
            · rw [ite_of_pos hd0, ite_of_pos hd0]
              exact sameResultNonMem_retVal rfl hret2_eq
            · rw [ite_of_neg hd0, ite_of_neg hd0]
              by_cases habrt : (deliverable == SIGABRT_MASK) = true
              · rw [ite_of_pos habrt, ite_of_pos habrt]
                let os2 := os1.setSigPending (os1.sigPending &&& ~~~SIGABRT_MASK)
                let disp := (os2.getSigAction LINUX_SIGABRT).handler
                by_cases hdfl : (disp == SIG_DFL) = true
                · rw [ite_of_pos hdfl, ite_of_pos hdfl]; exact ⟨rfl, rfl, hret2_eq, rfl, rfl⟩
                · rw [ite_of_neg hdfl, ite_of_neg hdfl]
                  by_cases hign : (disp == SIG_IGN) = true
                  · rw [ite_of_pos hign, ite_of_pos hign]; exact sameResultNonMem_retVal rfl hret2_eq
                  · rw [ite_of_neg hign, ite_of_neg hign]; exact ⟨rfl, rfl, hret2_eq, rfl, rfl⟩
              · rw [ite_of_neg habrt, ite_of_neg habrt]; exact ⟨rfl, rfl, hret2_eq, rfl, rfl⟩

/-- **Non-VM Memory Read-Footprint Completeness** for `Arm64.linuxSvcEffects` vs `Syscall.standard`:
    for every non-VM syscall (all 26 non-VM modeled syscalls plus all unmodeled numbers) whose
    `linuxSvcEffects` is `.varTime`-free, if an alternate memory `m₂` has the same permissions and
    `metaReadable` flags (`SameMemPerms s.mem m₂`) and agrees with `s.mem` on every byte covered by
    `InReadFootprint (linuxSvcEffects s s')`, then `Syscall.standard` admits a post-state `s₂'`
    from `s.setMem m₂` with identical non-memory state (`SameNonMem s' s₂'`). -/
theorem syscall_standard_nonVm_read_footprint {s s' : State} {m₂ : Memory}
    (hrun : s.status = .Running)
    (hstd : Syscall.standard s s')
    (hnonVm : isVmSyscall (s.readReg64 Reg.x8) = false)
    (hct : (ctTrace? (linuxSvcEffects s s')).isSome = true)
    (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InReadFootprint (linuxSvcEffects s s') a → s.mem.read8 a = m₂.read8 a) :
    ∃ s₂', Syscall.standard (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  have hnovt : Effect.varTime ∉ linuxSvcEffects s s' :=
    (ctTrace?_isSome_iff_not_mem_varTime _).mp hct
  cases standard_to_case hstd with
  | read hnr h =>
    subst h
    refine ⟨execRead (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (execReadCommon_read_indep _ hp s.os false).1⟩
  | write hnr h =>
    subst h
    exact ⟨execWrite (s.setMem m₂), standard_of_find? hnr rfl rfl,
      execWrite_read_footprint hrun hnr hp hag⟩
  | readv hnr h =>
    subst h
    exact ⟨execReadv (s.setMem m₂), standard_of_find? hnr rfl rfl,
      execReadv_read_footprint hrun hnr hnovt hp hag⟩
  | writev hnr h =>
    subst h
    exact ⟨execWritev (s.setMem m₂), standard_of_find? hnr rfl rfl,
      execWritev_read_footprint hrun hnr hnovt hp hag⟩
  | exit hnr h =>
    subst h
    exact ⟨execExit (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | exitGroup hnr h =>
    subst h
    exact ⟨execExit (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | fcntl hnr h =>
    subst h
    exact ⟨execFcntl (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (execFcntl_read_indep _ s.mem m₂ s.os)⟩
  | ioctl hnr h =>
    subst h
    exact ⟨execIoctl (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (execIoctl_read_indep _ hp s.os)⟩
  | openat hnr h =>
    subst h
    exact ⟨execOpenat (s.setMem m₂), standard_of_find? hnr rfl rfl,
      execOpenat_read_footprint hrun hnr hnovt hp hag⟩
  | close hnr h =>
    subst h
    exact ⟨execClose (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (execClose_read_indep _ s.mem m₂ s.os)⟩
  | lseek hnr h =>
    subst h
    exact ⟨execLseek (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (execLseek_read_indep _ s.mem m₂ s.os)⟩
  | pread64 hnr h =>
    subst h
    exact ⟨execPread64 (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (execReadCommon_read_indep _ hp s.os true).1⟩
  | fstat hnr h =>
    subst h
    exact ⟨execFstat (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (execFstat_read_indep _ hp s.os)⟩
  | ppoll hnr _ =>
    exfalso; unfold linuxSvcEffects at hnovt; rw [hnr] at hnovt
    cases hst : s'.status <;> simp [hst, SYS_PPOLL] at hnovt
  | brk hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_BRK] at hnonVm
  | munmap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_MUNMAP] at hnonVm
  | mremap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_MREMAP] at hnonVm
  | mmap hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_MMAP] at hnonVm
  | mprotect hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_MPROTECT] at hnonVm
  | madvise hnr _ => rw [hnr] at hnonVm; simp [isVmSyscall, SYS_MADVISE] at hnonVm
  | tkill hnr h =>
    subst h
    exact ⟨execTkill (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (execTkill_read_indep _ s.mem m₂ s.os)⟩
  | tgkill hnr h =>
    subst h
    exact ⟨execTgkill (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (execTgkill_read_indep _ s.mem m₂ s.os)⟩
  | sigaltstack hnr h =>
    subst h
    exact ⟨execSigaltstack (s.setMem m₂), standard_of_find? hnr rfl rfl,
      execSigaltstack_read_footprint hrun hnr hnovt hp hag⟩
  | rtSigaction hnr h =>
    subst h
    exact ⟨execRtSigaction (s.setMem m₂), standard_of_find? hnr rfl rfl,
      execRtSigaction_read_footprint hrun hnr hnovt hp hag⟩
  | rtSigprocmask hnr h =>
    subst h
    exact ⟨execRtSigprocmask (s.setMem m₂), standard_of_find? hnr rfl rfl,
      execRtSigprocmask_read_footprint hrun hnr hnovt hp hag⟩
  | clockGettime hnr h =>
    rcases execClockGettimeRel_read_indep hp h with ⟨s₂', hrel, hsame⟩
    exact ⟨s₂', standard_of_find? hnr rfl hrel, hsame⟩
  | getrandom hnr h =>
    rcases execGetrandomRel_read_indep hp h with ⟨s₂', hrel, hsame⟩
    exact ⟨s₂', standard_of_find? hnr rfl hrel, hsame⟩
  | setTidAddress hnr h =>
    subst h
    exact ⟨execSetTidAddress (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
  | futex hnr _ =>
    exfalso; unfold linuxSvcEffects at hnovt; rw [hnr] at hnovt
    cases hst : s'.status <;> simp [hst, SYS_FUTEX] at hnovt
  | schedGetaffinity hnr h =>
    rcases execSchedGetaffinityRel_read_indep hp h with ⟨s₂', hrel, hsame⟩
    exact ⟨s₂', standard_of_find? hnr rfl hrel, hsame⟩
  | getpid hnr h =>
    subst h
    exact ⟨execGetpid (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
  | gettid hnr h =>
    subst h
    exact ⟨execGetpid (s.setMem m₂), standard_of_find? hnr rfl rfl,
      sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
  | unmodeled _ _ h =>
    subst h; exfalso; simp [linuxSvcEffects, CpuState.setStatus] at hnovt

private theorem validMmapAddr_iff_of_samePerms {vaLim : Nat} {m₁ m₂ : Memory}
    (hp : SameMemPerms m₁ m₂) {base : BitVec 64} {size : Nat} :
    AsmCore.ValidMmapAddr vaLim m₁ base size ↔ AsmCore.ValidMmapAddr vaLim m₂ base size := by
  simp only [AsmCore.ValidMmapAddr, canMap_eq_of_samePerms hp]

private theorem countDataRw_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (isStack : BitVec 64 → Bool) (addr : BitVec 64) (n : Nat) :
    m₁.countDataRw isStack addr n = m₂.countDataRw isStack addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => simp only [AsmCore.Mem.countDataRw, hp.1 addr, ih]

private theorem countDataMapped_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (isStack : BitVec 64 → Bool) (addr : BitVec 64) (n : Nat) :
    m₁.countDataMapped isStack addr n = m₂.countDataMapped isStack addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => simp only [AsmCore.Mem.countDataMapped, hp.1 addr, ih]

private theorem execMmapAt_read_indep (m₁ m₂ b₁ b₂ : Memory) (os : LinuxOsState)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64) (reclaimed : Nat := 0)
    (oldMapped : Nat := 0) (oldData : Nat := 0) :
    SameResultNonMem
      (AsmCore.execMmapAt m₁ os base size prot b₁ reclaimed oldMapped oldData)
      (AsmCore.execMmapAt m₂ os base size prot b₂ reclaimed oldMapped oldData) := by
  unfold AsmCore.execMmapAt; dsimp only
  by_cases h1 : (prot == AsmCore.MMAP_PROT_NONE) = true
  · simp only [ite_of_pos h1]
    by_cases hlim : (decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) = true
    · simp only [ite_of_pos hlim]; exact sameResultNonMem_retVal rfl rfl
    · simp only [ite_of_neg hlim]; exact sameResultNonMem_retVal rfl rfl
  · simp only [ite_of_neg h1]
    by_cases hlim : ((decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) ||
        (decide (oldData < size) && os.rlimitDataExceeded (size - oldData))) = true
    · simp only [ite_of_pos hlim]; exact sameResultNonMem_retVal rfl rfl
    · simp only [ite_of_neg hlim]
      by_cases h2 : (!decide (size ≤ os.physMemAvail + reclaimed)) = true
      · simp only [ite_of_pos h2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [ite_of_neg h2]; exact sameResultNonMem_retVal rfl rfl

/-- **VM Memory Read-Footprint Completeness**: none of the 6 VM syscalls (`brk`, `munmap`,
    `mremap`, `mmap`, `mprotect`, `madvise`) depend on memory byte contents; under
    `SameVmPerms s.mem m₂` (same `perm`, `metaReadable`, and `isAnon`), `Syscall.standard` admits
    a post-state `s₂'` from `s.setMem m₂` with identical non-memory state (`SameNonMem s' s₂'`). -/
theorem syscall_standard_vm_read_footprint {s s' : State} {m₂ : Memory}
    (hstd : Syscall.standard s s')
    (hvm : isVmSyscall (s.readReg64 Reg.x8) = true)
    (hp : SameVmPerms s.mem m₂) :
    ∃ s₂', Syscall.standard (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' := by
  cases standard_to_case hstd with
  | brk hnr h =>
    subst h
    refine ⟨execBrk (s.setMem m₂), standard_of_find? hnr rfl rfl, sameNonMem_of_sameResultNonMem ?_⟩
    change SameResultNonMem (AsmCore.execBrk arm64Abi (arm64Args s) s.mem s.os)
      (AsmCore.execBrk arm64Abi (arm64Args s) m₂ s.os)
    unfold AsmCore.execBrk; dsimp only
    let oldPage := pageAlignUp s.os.brk.toNat
    let newPage := pageAlignUp (s.readReg64 Reg.x0).toNat
    rw [canMap_eq_of_samePerms hp.1 (BitVec.ofNat 64 newPage) (oldPage - newPage),
        canMap_eq_of_samePerms hp.1 (BitVec.ofNat 64 oldPage) (newPage - oldPage + AsmCore.BRK_GUARD_GAP),
        allPerm_eq_of_samePerms hp.1, countRw_eq_of_samePerms hp.1,
        countPerm_eq_of_samePerms hp.1, countDataRw_eq_of_samePerms hp.1]
    by_cases h1 : (s.readReg64 Reg.x0 == 0#64 || (s.readReg64 Reg.x0).ult s.os.brkStart) = true
    · simp only [ite_of_pos h1]; exact sameResultNonMem_retVal rfl rfl
    · simp only [ite_of_neg h1]
      by_cases hrl0 : s.os.checkBrkDataRlimit (s.readReg64 Reg.x0) = true
      · rw [ite_of_pos hrl0, ite_of_pos hrl0]; exact sameResultNonMem_retVal rfl rfl
      · rw [ite_of_neg hrl0, ite_of_neg hrl0]
        by_cases h2 : (newPage == oldPage) = true
        · rw [ite_of_pos h2, ite_of_pos h2]; exact sameResultNonMem_retVal rfl rfl
        · rw [ite_of_neg h2, ite_of_neg h2]
          by_cases h3 : newPage < oldPage
          · rw [ite_of_pos h3, ite_of_pos h3]
            by_cases h4 : m₂.canMap (BitVec.ofNat 64 newPage) (oldPage - newPage) = true
            · rw [ite_of_pos h4, ite_of_pos h4]; exact sameResultNonMem_retVal rfl rfl
            · rw [ite_of_neg h4, ite_of_neg h4]
              by_cases h5 : (!m₂.allPerm (fun p => !p.frozen) (BitVec.ofNat 64 newPage) (oldPage - newPage)) = true
              · rw [ite_of_pos h5, ite_of_pos h5]; exact sameResultNonMem_trap rfl
              · rw [ite_of_neg h5, ite_of_neg h5]; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg h3, ite_of_neg h3]
            by_cases h4 : (!decide (newPage + AsmCore.BRK_GUARD_GAP ≤ arm64Abi.userVaLimit.toNat) ||
                !m₂.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + AsmCore.BRK_GUARD_GAP)) = true
            · rw [ite_of_pos h4, ite_of_pos h4]; exact sameResultNonMem_retVal rfl rfl
            · rw [ite_of_neg h4, ite_of_neg h4]
              by_cases hrl1 : (s.os.rlimitAsExceeded (newPage - oldPage) || s.os.rlimitDataExceeded (newPage - oldPage)) = true
              · rw [ite_of_pos hrl1, ite_of_pos hrl1]; exact sameResultNonMem_retVal rfl rfl
              · rw [ite_of_neg hrl1, ite_of_neg hrl1]
                by_cases h5 : (!decide (newPage - oldPage ≤ s.os.physMemAvail)) = true
                · rw [ite_of_pos h5, ite_of_pos h5]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                · rw [ite_of_neg h5, ite_of_neg h5]; exact sameResultNonMem_retVal rfl rfl
  | munmap hnr h =>
    subst h
    refine ⟨execMunmap (s.setMem m₂), standard_of_find? hnr rfl rfl, sameNonMem_of_sameResultNonMem ?_⟩
    change SameResultNonMem (AsmCore.execMunmap arm64Abi (arm64Args s) s.mem s.os)
      (AsmCore.execMunmap arm64Abi (arm64Args s) m₂ s.os)
    unfold AsmCore.execMunmap; dsimp only
    rw [allPerm_eq_of_samePerms hp.1, countRw_eq_of_samePerms hp.1,
        countPerm_eq_of_samePerms hp.1, countDataRw_eq_of_samePerms hp.1]
    let addr := untaggedAddr (s.readReg64 Reg.x0)
    let len := (s.readReg64 Reg.x1).toNat
    let size := pageAlignUp len
    by_cases h1 : (addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat)) = true
    · rw [ite_of_pos h1, ite_of_pos h1]; exact sameResultNonMem_retVal rfl rfl
    · rw [ite_of_neg h1, ite_of_neg h1]
      by_cases h2 : (!m₂.allPerm (fun p => !p.frozen) addr size) = true
      · rw [ite_of_pos h2, ite_of_pos h2]; exact sameResultNonMem_trap rfl
      · rw [ite_of_neg h2, ite_of_neg h2]; exact sameResultNonMem_retVal rfl rfl
  | mremap hnr h =>
    suffices hrel : ∃ s₂', execMremapRel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' by
      rcases hrel with ⟨s₂', hr, hs⟩; exact ⟨s₂', standard_of_find? hnr rfl hr, hs⟩
    change ∃ s₂', AsmCore.execMremapRel arm64Abi (arm64Args s) m₂ s.os (fun r => s₂' = applySyscallResult (s.setMem m₂) r) ∧ SameNonMem s' s₂'
    unfold execMremapRel AsmCore.execMremapRel at h; unfold AsmCore.execMremapRel; dsimp only at h ⊢
    let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
    let oldLen := (s.readReg64 Reg.x1).toNat
    let newLen := (s.readReg64 Reg.x2).toNat
    let flags := s.readReg64 Reg.x3
    let oldAligned := pageAlignUp oldLen
    let newAligned := pageAlignUp newLen
    rw [canMap_eq_of_samePerms hp.1 oldAddr PAGE_SIZE,
        canMap_eq_of_samePerms hp.1 oldAddr oldAligned,
        allPerm_eq_of_samePerms hp.1 (fun p => !p.frozen),
        allPerm_eq_of_samePerms hp.1 (· == some Perm.rw),
        allAnon_eq_of_sameVmPerms hp] at h
    by_cases h1 : (flags != 0#64 && flags != MREMAP_MAYMOVE) = true
    · rw [ite_of_pos h1] at h; subst h
      exact ⟨_, by rw [ite_of_pos h1], sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
    · rw [ite_of_neg h1] at h
      by_cases h2 : (oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ arm64Abi.userVaLimit.toNat)) = true
      · rw [ite_of_pos h2] at h; subst h
        exact ⟨_, by rw [ite_of_neg h1, ite_of_pos h2], sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
      · rw [ite_of_neg h2] at h
        by_cases h3 : (oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE)) = true
        · rw [ite_of_pos h3] at h; subst h
          exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos h3], sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
        · rw [ite_of_neg h3] at h
          dsimp only [flags, oldAddr, oldLen, newLen] at h1 h2 h3
          simp only [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]
          rcases h with rfl | h
          · exact ⟨_, Or.inl rfl, sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
          · by_cases h4 : (!decide (oldAddr.toNat + oldAligned ≤ arm64Abi.userVaLimit.toNat)) = true
            · rw [ite_of_pos h4] at h
              by_cases h4a : (!decide (oldAddr.toNat < arm64Abi.userVaLimit.toNat) || m₂.canMap oldAddr PAGE_SIZE) = true
              · rw [ite_of_pos h4a] at h; subst h
                exact ⟨_, Or.inr (by rw [ite_of_pos h4, ite_of_pos h4a]), sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
              · rw [ite_of_neg h4a] at h
                by_cases h4b : (newAligned == oldAligned) = true
                · rw [ite_of_pos h4b] at h; subst h
                  exact ⟨_, Or.inr (by rw [ite_of_pos h4, ite_of_neg h4a, ite_of_pos h4b]), sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                · rw [ite_of_neg h4b] at h
                  by_cases h4c : decide (newAligned < oldAligned) = true
                  · rw [ite_of_pos h4c] at h; subst h
                    exact ⟨_, Or.inr (by rw [ite_of_pos h4, ite_of_neg h4a, ite_of_neg h4b, ite_of_pos h4c]), sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                  · rw [ite_of_neg h4c] at h; subst h
                    exact ⟨_, Or.inr (by rw [ite_of_pos h4, ite_of_neg h4a, ite_of_neg h4b, ite_of_neg h4c]), sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
            · rw [ite_of_neg h4] at h
              by_cases h5 : (!m₂.allPerm (fun p => !p.frozen) oldAddr oldAligned) = true
              · rw [ite_of_pos h5] at h; subst h
                exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_pos h5]), sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
              · rw [ite_of_neg h5] at h
                by_cases h6 : m₂.canMap oldAddr oldAligned = true
                · rw [ite_of_pos h6] at h; subst h
                  exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_pos h6]), sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                · rw [ite_of_neg h6] at h
                  by_cases h7 : (!m₂.allPerm (· == some Perm.rw) oldAddr oldAligned) = true
                  · rw [ite_of_pos h7] at h; subst h
                    exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_pos h7]), sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
                  · rw [ite_of_neg h7] at h
                    by_cases h8 : (!m₂.allAnon oldAddr oldAligned) = true
                    · rw [ite_of_pos h8] at h; subst h
                      exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_pos h8]), sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
                    · rw [ite_of_neg h8] at h
                      rcases h with rfl | h
                      · exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; exact Or.inl rfl),
                          sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                      · by_cases hf0 : (flags == 0#64) = true
                        · rw [ite_of_pos hf0] at h
                          by_cases hle : decide (newAligned ≤ oldAligned) = true
                          · rw [ite_of_pos hle] at h; subst h
                            rw [countDataRw_eq_of_samePerms hp.1]
                            exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_pos hle]),
                              sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                          · rw [ite_of_neg hle] at h
                            rw [canMap_eq_of_samePerms hp.1] at h
                            by_cases hfit : (!decide (oldAddr.toNat + newAligned ≤ arm64Abi.userVaLimit.toNat) ||
                                !m₂.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned)) = true
                            · rw [ite_of_pos hfit] at h; subst h
                              exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_pos hfit]),
                                sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                            · rw [ite_of_neg hfit] at h
                              by_cases hrl : (s.os.rlimitAsExceeded (newAligned - oldAligned) ||
                                  (!s.os.isStackByte oldAddr && s.os.rlimitDataExceeded (newAligned - oldAligned))) = true
                              · rw [ite_of_pos hrl] at h; subst h
                                exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_neg hfit, ite_of_pos hrl]),
                                  sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                              · rw [ite_of_neg hrl] at h
                                by_cases hoom : (!decide (newAligned ≤ s.os.physMemAvail + oldAligned)) = true
                                · rw [ite_of_pos hoom] at h; subst h
                                  exact ⟨applySyscallResult (s.setMem m₂) (AsmCore.SyscallResult.oom m₂ s.os),
                                    Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_neg hfit, ite_of_neg hrl, ite_of_pos hoom]),
                                    sameNonMem_of_sameResultNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
                                · rw [ite_of_neg hoom] at h; subst h
                                  exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_neg hfit, ite_of_neg hrl, ite_of_neg hoom]),
                                    sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                        · rw [ite_of_neg hf0] at h
                          by_cases hrl : (decide (oldAligned < newAligned) &&
                              (s.os.rlimitAsExceeded (newAligned - oldAligned) ||
                                (!s.os.isStackByte oldAddr && s.os.rlimitDataExceeded (newAligned - oldAligned)))) = true
                          · rw [ite_of_pos hrl] at h; subst h
                            exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_neg hf0, ite_of_pos hrl]),
                              sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                          · rw [ite_of_neg hrl] at h
                            have hu := unmapNonFrozen_samePerms hp.1 oldAddr oldAligned
                            rcases h with ⟨newBase, hv, h⟩ | ⟨hno, rfl⟩
                            · have hv2 : AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat (m₂.unmapNonFrozen oldAddr oldAligned) newBase newAligned :=
                                (validMmapAddr_iff_of_samePerms hu).mp hv
                              by_cases hoom : (!decide (newAligned ≤ s.os.physMemAvail + oldAligned)) = true
                              · rw [ite_of_pos hoom] at h; subst h
                                exact ⟨applySyscallResult (s.setMem m₂) (AsmCore.SyscallResult.oom m₂ s.os),
                                  Or.inr (by
                                    rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right
                                    rw [ite_of_neg hf0, ite_of_neg hrl]; left; exact ⟨newBase, hv2, by rw [ite_of_pos hoom]⟩),
                                  sameNonMem_of_sameResultNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
                              · rw [ite_of_neg hoom] at h; subst h
                                rw [countDataRw_eq_of_samePerms hp.1]
                                exact ⟨_, Or.inr (by
                                  rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right
                                  rw [ite_of_neg hf0, ite_of_neg hrl]; left; exact ⟨newBase, hv2, by rw [ite_of_neg hoom]⟩),
                                  sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
                            · have hno2 : ¬ ∃ newBase, AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat (m₂.unmapNonFrozen oldAddr oldAligned) newBase newAligned :=
                                fun ⟨nb, hv2⟩ => hno ⟨nb, (validMmapAddr_iff_of_samePerms hu).mpr hv2⟩
                              exact ⟨_, Or.inr (by
                                rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right
                                rw [ite_of_neg hf0, ite_of_neg hrl]; right; exact ⟨hno2, rfl⟩),
                                sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
  | mmap hnr h =>
    suffices hrel : ∃ s₂', execMmapRel (s.setMem m₂) s₂' ∧ SameNonMem s' s₂' by
      rcases hrel with ⟨s₂', hr, hs⟩; exact ⟨s₂', standard_of_find? hnr rfl hr, hs⟩
    change ∃ s₂', AsmCore.execMmapRel arm64Abi (arm64Args s) m₂ s.os (fun r => s₂' = applySyscallResult (s.setMem m₂) r) ∧ SameNonMem s' s₂'
    unfold execMmapRel AsmCore.execMmapRel at h; unfold AsmCore.execMmapRel; dsimp only at h ⊢
    let len := (s.readReg64 Reg.x1).toNat
    let prot := s.readReg64 Reg.x2
    let flags := s.readReg64 Reg.x3
    by_cases h1 : ((prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE) ||
        (flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON && flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
          flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) || s.readReg64 Reg.x5 != 0#64) = true
    · rw [ite_of_pos h1] at h; subst h
      exact ⟨_, by rw [ite_of_pos h1], sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
    · rw [ite_of_neg h1] at h
      by_cases h2 : (len == 0) = true
      · rw [ite_of_pos h2] at h; subst h
        exact ⟨_, by rw [ite_of_neg h1, ite_of_pos h2], sameNonMem_of_sameResultNonMem (sameResultNonMem_retVal rfl rfl)⟩
      · rw [ite_of_neg h2] at h
        by_cases hfix : (flags == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
        · rw [ite_of_pos hfix] at h
          let addr := s.readReg64 Reg.x0
          let size := pageAlignUp len
          rw [allPerm_eq_of_samePerms hp.1, countRw_eq_of_samePerms hp.1,
              countPerm_eq_of_samePerms hp.1, countDataRw_eq_of_samePerms hp.1] at h
          by_cases h3 : (addr.toNat % PAGE_SIZE != 0 || decide (addr.toNat < AsmCore.MMAP_MIN_ADDR) ||
              !decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat)) = true
          · rw [ite_of_pos h3] at h; subst h
            exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos hfix, ite_of_pos h3],
              sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
          · rw [ite_of_neg h3] at h
            by_cases h4 : (!m₂.allPerm (fun p => !p.frozen) addr size) = true
            · rw [ite_of_pos h4] at h; subst h
              exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos hfix, ite_of_neg h3, ite_of_pos h4],
                sameNonMem_of_sameResultNonMem (sameResultNonMem_trap rfl)⟩
            · rw [ite_of_neg h4] at h; subst h
              exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos hfix, ite_of_neg h3, ite_of_neg h4],
                sameNonMem_of_sameResultNonMem (execMmapAt_read_indep _ _ _ _ _ _ _ _ _ _ _)⟩
        · rw [ite_of_neg hfix] at h
          let size := pageAlignUp len
          rcases h with ⟨base, hv, rfl⟩ | ⟨hno, rfl⟩
          · exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg hfix]; exact Or.inl ⟨base, (validMmapAddr_iff_of_samePerms hp.1).mp hv, rfl⟩,
              sameNonMem_of_sameResultNonMem (execMmapAt_read_indep _ _ _ _ _ _ _ _ 0 0 0)⟩
          · exact ⟨applySyscallResult (s.setMem m₂) (AsmCore.SyscallResult.oom m₂ s.os),
              by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg hfix]; exact Or.inr ⟨fun ⟨b, hv2⟩ => hno ⟨b, (validMmapAddr_iff_of_samePerms hp.1).mpr hv2⟩, rfl⟩,
              sameNonMem_of_sameResultNonMem ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | mprotect hnr h =>
    subst h
    refine ⟨execMprotect (s.setMem m₂), standard_of_find? hnr rfl rfl, sameNonMem_of_sameResultNonMem ?_⟩
    change SameResultNonMem (AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os)
      (AsmCore.execMprotect arm64Abi (arm64Args s) m₂ s.os)
    unfold AsmCore.execMprotect; dsimp only
    let addr := untaggedAddr (s.readReg64 Reg.x0)
    let len := (s.readReg64 Reg.x1).toNat
    let prot := s.readReg64 Reg.x2
    let size := pageAlignUp len
    rw [allPerm_eq_of_samePerms hp.1 (· == some Perm.rx),
        allPerm_eq_of_samePerms hp.1 (fun p => !p.frozen),
        allPerm_eq_of_samePerms hp.1 (·.mapped),
        canMap_eq_of_samePerms hp.1, countRw_eq_of_samePerms hp.1,
        countDataRw_eq_of_samePerms hp.1, countDataMapped_eq_of_samePerms hp.1]
    by_cases h1 : (prot != AsmCore.MMAP_PROT_NONE && prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_RX) = true
    · rw [ite_of_pos h1, ite_of_pos h1]; exact sameResultNonMem_trap rfl
    · rw [ite_of_neg h1, ite_of_neg h1]
      by_cases h2 : (addr.toNat % PAGE_SIZE != 0) = true
      · rw [ite_of_pos h2, ite_of_pos h2]; exact sameResultNonMem_retVal rfl rfl
      · rw [ite_of_neg h2, ite_of_neg h2]
        by_cases h3 : (len == 0) = true
        · rw [ite_of_pos h3, ite_of_pos h3]; exact sameResultNonMem_retVal rfl rfl
        · rw [ite_of_neg h3, ite_of_neg h3]
          by_cases h4 : (!decide (len ≤ 2 ^ 64 - PAGE_SIZE) || !decide (addr.toNat + size < 2 ^ 64)) = true
          · rw [ite_of_pos h4, ite_of_pos h4]; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg h4, ite_of_neg h4]
            by_cases h5 : (!decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat)) = true
            · rw [ite_of_pos h5, ite_of_pos h5]; exact sameResultNonMem_trap rfl
            · rw [ite_of_neg h5, ite_of_neg h5]
              by_cases h6 : (prot == AsmCore.MMAP_PROT_RX) = true
              · rw [ite_of_pos h6, ite_of_pos h6]
                by_cases h6a : m₂.allPerm (· == some Perm.rx) addr size = true
                · rw [ite_of_pos h6a, ite_of_pos h6a]; exact sameResultNonMem_retVal rfl rfl
                · rw [ite_of_neg h6a, ite_of_neg h6a]
                  by_cases h6b : m₂.canMap addr size = true
                  · rw [ite_of_pos h6b, ite_of_pos h6b]; exact sameResultNonMem_retVal rfl rfl
                  · rw [ite_of_neg h6b, ite_of_neg h6b]
                    by_cases h6c : (!m₂.allPerm (·.mapped) addr size) = true
                    · rw [ite_of_pos h6c, ite_of_pos h6c]; exact sameResultNonMem_trap rfl
                    · rw [ite_of_neg h6c, ite_of_neg h6c]; exact sameResultNonMem_trap rfl
              · rw [ite_of_neg h6, ite_of_neg h6]
                by_cases h7 : (!m₂.allPerm (fun p => !p.frozen) addr size) = true
                · rw [ite_of_pos h7, ite_of_pos h7]; exact sameResultNonMem_trap rfl
                · rw [ite_of_neg h7, ite_of_neg h7]
                  by_cases h8 : (!m₂.allPerm (·.mapped) addr size) = true
                  · rw [ite_of_pos h8, ite_of_pos h8]
                    by_cases h8a : m₂.canMap addr size = true
                    · rw [ite_of_pos h8a, ite_of_pos h8a]; exact sameResultNonMem_retVal rfl rfl
                    · rw [ite_of_neg h8a, ite_of_neg h8a]; exact sameResultNonMem_trap rfl
                  · rw [ite_of_neg h8, ite_of_neg h8]
                    by_cases h9 : (prot == AsmCore.MMAP_PROT_NONE) = true
                    · rw [ite_of_pos h9, ite_of_pos h9]; exact sameResultNonMem_retVal rfl rfl
                    · rw [ite_of_neg h9, ite_of_neg h9]
                      let dataGrow := m₂.countDataMapped s.os.isStackByte addr size -
                        m₂.countDataRw s.os.isStackByte addr size
                      by_cases hlim : (decide (dataGrow > 0) && s.os.rlimitDataExceeded dataGrow) = true
                      · rw [ite_of_pos hlim, ite_of_pos hlim]; exact sameResultNonMem_retVal rfl rfl
                      · rw [ite_of_neg hlim, ite_of_neg hlim]
                        by_cases h10 : (!decide (size - m₂.countRw addr size ≤ s.os.physMemAvail)) = true
                        · rw [ite_of_pos h10, ite_of_pos h10]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                        · rw [ite_of_neg h10, ite_of_neg h10]; exact sameResultNonMem_retVal rfl rfl
  | madvise hnr h =>
    subst h
    refine ⟨execMadvise (s.setMem m₂), standard_of_find? hnr rfl rfl, sameNonMem_of_sameResultNonMem ?_⟩
    change SameResultNonMem (AsmCore.execMadvise arm64Abi (arm64Args s) s.mem s.os)
      (AsmCore.execMadvise arm64Abi (arm64Args s) m₂ s.os)
    unfold AsmCore.execMadvise; dsimp only
    let rawStart := s.readReg64 Reg.x0
    let addr := untaggedAddr rawStart
    let len := (s.readReg64 Reg.x1).toNat
    let advice := ((s.readReg64 Reg.x2).truncate 32).signExtend 64
    let size := pageAlignUp len
    let isBehaviorValid :=
      BitVec.ult advice 5#64 ||
      (!BitVec.ult advice 8#64 && BitVec.ult advice 26#64) ||
      (!BitVec.ult advice 100#64 && BitVec.ult advice 104#64)
    let isNoopHint :=
      advice == AsmCore.MADV_NORMAL || advice == AsmCore.MADV_RANDOM || advice == AsmCore.MADV_SEQUENTIAL ||
      advice == AsmCore.MADV_WILLNEED || advice == AsmCore.MADV_HUGEPAGE || advice == AsmCore.MADV_NOHUGEPAGE ||
      advice == AsmCore.MADV_DONTDUMP || advice == AsmCore.MADV_DODUMP || advice == AsmCore.MADV_KEEPONFORK
    rw [allPerm_eq_of_samePerms hp.1 (fun p => !p.frozen),
        allPerm_eq_of_samePerms hp.1 (·.mapped),
        canMap_eq_of_samePerms hp.1, allAnon_eq_of_sameVmPerms hp]
    by_cases h1 : (!isBehaviorValid) = true
    · rw [ite_of_pos h1, ite_of_pos h1]; exact sameResultNonMem_retVal rfl rfl
    · rw [ite_of_neg h1, ite_of_neg h1]
      by_cases h2 : (advice != AsmCore.MADV_DONTNEED && advice != AsmCore.MADV_FREE &&
          advice != AsmCore.MADV_WIPEONFORK && !isNoopHint) = true
      · rw [ite_of_pos h2, ite_of_pos h2]; exact sameResultNonMem_trap rfl
      · rw [ite_of_neg h2, ite_of_neg h2]
        by_cases h3 : (rawStart.toNat % PAGE_SIZE != 0 || !decide (len ≤ 2 ^ 64 - PAGE_SIZE) ||
            !decide (rawStart.toNat + size < 2 ^ 64)) = true
        · rw [ite_of_pos h3, ite_of_pos h3]; exact sameResultNonMem_retVal rfl rfl
        · rw [ite_of_neg h3, ite_of_neg h3]
          by_cases h4 : (len == 0) = true
          · rw [ite_of_pos h4, ite_of_pos h4]; exact sameResultNonMem_retVal rfl rfl
          · rw [ite_of_neg h4, ite_of_neg h4]
            by_cases h5 : (!decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat)) = true
            · rw [ite_of_pos h5, ite_of_pos h5]; exact sameResultNonMem_trap rfl
            · rw [ite_of_neg h5, ite_of_neg h5]
              by_cases h6 : (!m₂.allPerm (fun p => !p.frozen) addr size) = true
              · rw [ite_of_pos h6, ite_of_pos h6]; exact sameResultNonMem_trap rfl
              · rw [ite_of_neg h6, ite_of_neg h6]
                by_cases h7 : (!m₂.allPerm (·.mapped) addr size) = true
                · rw [ite_of_pos h7, ite_of_pos h7]
                  by_cases h7a : m₂.canMap addr size = true
                  · rw [ite_of_pos h7a, ite_of_pos h7a]; exact sameResultNonMem_retVal rfl rfl
                  · rw [ite_of_neg h7a, ite_of_neg h7a]; exact sameResultNonMem_trap rfl
                · rw [ite_of_neg h7, ite_of_neg h7]
                  by_cases h8 : ((advice == AsmCore.MADV_DONTNEED || advice == AsmCore.MADV_FREE) && !m₂.allAnon addr size) = true
                  · rw [ite_of_pos h8, ite_of_pos h8]; exact sameResultNonMem_trap rfl
                  · rw [ite_of_neg h8, ite_of_neg h8]
                    by_cases h9 : (advice == AsmCore.MADV_WIPEONFORK && !m₂.allAnon addr size) = true
                    · rw [ite_of_pos h9, ite_of_pos h9]; exact sameResultNonMem_retVal rfl rfl
                    · rw [ite_of_neg h9, ite_of_neg h9]
                      by_cases h10 : (advice == AsmCore.MADV_DONTNEED) = true
                      · rw [ite_of_pos h10, ite_of_pos h10]; exact sameResultNonMem_retVal rfl rfl
                      · rw [ite_of_neg h10, ite_of_neg h10]
                        by_cases h11 : (advice == AsmCore.MADV_FREE) = true
                        · rw [ite_of_pos h11, ite_of_pos h11]; exact sameResultNonMem_retVal rfl rfl
                        · rw [ite_of_neg h11, ite_of_neg h11]; exact sameResultNonMem_retVal rfl rfl
  | read hnr _ | write hnr _ | readv hnr _ | writev hnr _ | exit hnr _ | exitGroup hnr _
  | fcntl hnr _ | ioctl hnr _ | openat hnr _ | close hnr _ | lseek hnr _ | pread64 hnr _
  | fstat hnr _ | ppoll hnr _ | tkill hnr _ | tgkill hnr _ | sigaltstack hnr _
  | rtSigaction hnr _ | rtSigprocmask hnr _ | clockGettime hnr _ | getrandom hnr _
  | setTidAddress hnr _ | futex hnr _ | schedGetaffinity hnr _ | getpid hnr _ | gettid hnr _ =>
    rw [hnr] at hvm
    simp [isVmSyscall, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE,
      SYS_READ, SYS_WRITE, SYS_READV, SYS_WRITEV, SYS_EXIT, SYS_EXIT_GROUP, SYS_FCNTL,
      SYS_IOCTL, SYS_OPENAT, SYS_CLOSE, SYS_LSEEK, SYS_PREAD64, SYS_FSTAT, SYS_PPOLL,
      SYS_TKILL, SYS_TGKILL, SYS_SIGALTSTACK, SYS_RT_SIGACTION, SYS_RT_SIGPROCMASK,
      SYS_CLOCK_GETTIME, SYS_GETRANDOM, SYS_SET_TID_ADDRESS, SYS_FUTEX,
      SYS_SCHED_GETAFFINITY, SYS_GETPID, SYS_GETTID] at hvm
  | unmodeled hnotVm _ _ =>
    rw [hnotVm] at hvm; cases hvm

/-! ## 8. `ctEffect?` Soundness, Register/Argument Completeness, `AllocQuery` Adequacy, & Audit Counterexamples -/

/-! ### 8.1 `ctEffect?` & `ctTraceEquiv` Projection Soundness -/

theorem ctEffect?_non_write_eq (e : Effect)
    (hne_vt : e ≠ .varTime)
    (hne_wr : ∀ fd bs ret, e ≠ .syscall (.write fd (some bs) ret)) :
    ctEffect? e = some e := by
  cases e with
  | varTime => exact absurd rfl hne_vt
  | syscall ev =>
    cases ev with
    | write fd data ret =>
      cases data with
      | none => rfl
      | some bs => exact absurd rfl (hne_wr fd bs ret)
    | _ => rfl
  | _ => rfl

/-- `ctEffect?` erases secret byte values on `write`/`writev` `.syscall` events while preserving
    file descriptor, byte count, and return value. -/
theorem ctEffect?_write_erases_secret_bytes (fd : BitVec 32)
    (bs₁ bs₂ : List (BitVec 8)) (ret : BitVec 64) (hlen : bs₁.length = bs₂.length) :
    ctEffect? (Effect.syscall (.write fd (some bs₁) ret)) =
      ctEffect? (Effect.syscall (.write fd (some bs₂) ret)) ∧
    ctEffectEquiv (Effect.syscall (.write fd (some bs₁) ret))
      (Effect.syscall (.write fd (some bs₂) ret)) := by
  refine ⟨?_, ?_⟩
  · simp [ctEffect?, hlen]
  · exact ⟨Effect.syscall (.write fd (some (List.replicate bs₁.length 0#8)) ret),
      rfl, by simp [ctEffect?, hlen]⟩

/-- Two `.syscall (.write _ (some _) _)` events are CT-equivalent iff their `fd`, byte length, and
    return code agree (independent of the payload byte values). -/
theorem ctEffectEquiv_write_iff (fd₁ fd₂ : BitVec 32)
    (bs₁ bs₂ : List (BitVec 8)) (ret₁ ret₂ : BitVec 64) :
    ctEffectEquiv (Effect.syscall (.write fd₁ (some bs₁) ret₁))
      (Effect.syscall (.write fd₂ (some bs₂) ret₂)) ↔
    fd₁ = fd₂ ∧ bs₁.length = bs₂.length ∧ ret₁ = ret₂ := by
  constructor
  · rintro ⟨e, h1, h2⟩
    simp only [ctEffect?, Option.some.injEq] at h1 h2
    have heq := h1.trans h2.symm
    injection heq with hev
    injection hev with hfd hdata hret
    injection hdata with hrep
    have hlen : bs₁.length = bs₂.length := by
      have := congrArg List.length hrep
      simpa using this
    exact ⟨hfd, hlen, hret⟩
  · rintro ⟨rfl, hlen, rfl⟩
    exact (ctEffect?_write_erases_secret_bytes fd₁ bs₁ bs₂ ret₁ hlen).2

private theorem ctEffectEquiv_svcObs_iff (nr₁ nr₂ : BitVec 64) (vs₁ vs₂ : List (BitVec 64)) :
    ctEffectEquiv (Effect.svcObs nr₁ vs₁) (Effect.svcObs nr₂ vs₂) ↔ nr₁ = nr₂ ∧ vs₁ = vs₂ := by
  constructor
  · rintro ⟨e, h1, h2⟩
    simp only [ctEffect?, Option.some.injEq] at h1 h2
    have heq := h1.trans h2.symm
    injection heq with hnr hvs
    exact ⟨hnr, hvs⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨Effect.svcObs nr₁ vs₁, rfl, rfl⟩

private theorem ctTrace?_cons_iff (e : Effect) (es t : List Effect) :
    ctTrace? (e :: es) = some t ↔
    ∃ e' es', ctEffect? e = some e' ∧ ctTrace? es = some es' ∧ t = e' :: es' := by
  simp only [ctTrace?, List.mapM_cons]
  constructor
  · intro h
    cases he : ctEffect? e with
    | none => rw [he] at h; simp at h
    | some e' =>
      rw [he] at h
      cases hes : es.mapM ctEffect? with
      | none => rw [hes] at h; simp at h
      | some es' =>
        rw [hes] at h
        change some (e' :: es') = some t at h
        injection h with h'
        exact ⟨e', es', rfl, rfl, h'.symm⟩
  · rintro ⟨e', es', he, hes, rfl⟩
    rw [he, hes]; rfl

private theorem ctTraceEquiv_cons_iff (e₁ e₂ : Effect) (es₁ es₂ : List Effect) :
    ctTraceEquiv (e₁ :: es₁) (e₂ :: es₂) ↔
    ctEffectEquiv e₁ e₂ ∧ ctTraceEquiv es₁ es₂ := by
  constructor
  · rintro ⟨t, h1, h2⟩
    rcases (ctTrace?_cons_iff e₁ es₁ t).mp h1 with ⟨e₁', es₁', he1, hes1, ht1⟩
    rcases (ctTrace?_cons_iff e₂ es₂ t).mp h2 with ⟨e₂', es₂', he2, hes2, ht2⟩
    have hcons := ht1.symm.trans ht2
    injection hcons with heq_e heq_es
    subst heq_e; subst heq_es
    exact ⟨⟨e₁', he1, he2⟩, ⟨es₁', hes1, hes2⟩⟩
  · rintro ⟨⟨e', he1, he2⟩, ⟨es', hes1, hes2⟩⟩
    exact ⟨e' :: es', (ctTrace?_cons_iff e₁ es₁ _).mpr ⟨e', es', he1, hes1, rfl⟩,
      (ctTrace?_cons_iff e₂ es₂ _).mpr ⟨e', es', he2, hes2, rfl⟩⟩

private theorem ctTrace?_append (xs ys : List Effect) :
    ctTrace? (xs ++ ys) =
      match ctTrace? xs, ctTrace? ys with
      | some tx, some ty => some (tx ++ ty)
      | _, _ => none := by
  induction xs with
  | nil =>
    have hnil : ctTrace? ([] : List Effect) = some [] := rfl
    simp only [List.nil_append, hnil]
    cases ctTrace? ys <;> rfl
  | cons x rest ih =>
    simp only [List.cons_append]
    cases hx : ctEffect? x with
    | none =>
      have h1 : ctTrace? (x :: (rest ++ ys)) = none := by
        simp [ctTrace?, List.mapM_cons, hx]
      have h2 : ctTrace? (x :: rest) = none := by
        simp [ctTrace?, List.mapM_cons, hx]
      rw [h1, h2]
    | some x' =>
      cases hrest : ctTrace? rest with
      | none =>
        have h2 : ctTrace? (x :: rest) = none := by
          simp only [ctTrace?, List.mapM_cons, hx]; simp only [ctTrace?] at hrest; rw [hrest]; rfl
        have h1 : ctTrace? (x :: (rest ++ ys)) = none := by
          simp only [ctTrace?, List.mapM_cons, hx]
          have : ctTrace? (rest ++ ys) = none := by rw [ih, hrest]
          simp only [ctTrace?] at this; rw [this]; rfl
        rw [h1, h2]
      | some tx =>
        have h2 : ctTrace? (x :: rest) = some (x' :: tx) :=
          (ctTrace?_cons_iff x rest (x' :: tx)).mpr ⟨x', tx, hx, hrest, rfl⟩
        rw [h2]
        cases hy : ctTrace? ys with
        | none =>
          have h1 : ctTrace? (x :: (rest ++ ys)) = none := by
            simp only [ctTrace?, List.mapM_cons, hx]
            have : ctTrace? (rest ++ ys) = none := by rw [ih, hrest, hy]
            simp only [ctTrace?] at this; rw [this]; rfl
          rw [h1]
        | some ty =>
          have h1 : ctTrace? (x :: (rest ++ ys)) = some (x' :: (tx ++ ty)) :=
            (ctTrace?_cons_iff x (rest ++ ys) _).mpr ⟨x', tx ++ ty, hx, by rw [ih, hrest, hy], rfl⟩
          rw [h1]; rfl

private theorem ctTraceEquiv_last {xs₁ xs₂ : List Effect} {y₁ y₂ : Effect}
    (h : ctTraceEquiv (xs₁ ++ [y₁]) (xs₂ ++ [y₂])) :
    ctEffectEquiv y₁ y₂ := by
  rcases h with ⟨t, h1, h2⟩
  rw [ctTrace?_append] at h1 h2
  cases hx1 : ctTrace? xs₁ with
  | none => rw [hx1] at h1; cases h1
  | some tx1 =>
    rw [hx1] at h1
    cases hy1 : ctTrace? [y₁] with
    | none => rw [hy1] at h1; cases h1
    | some ty1 =>
      rw [hy1] at h1
      cases hx2 : ctTrace? xs₂ with
      | none => rw [hx2] at h2; cases h2
      | some tx2 =>
        rw [hx2] at h2
        cases hy2 : ctTrace? [y₂] with
        | none => rw [hy2] at h2; cases h2
        | some ty2 =>
          rw [hy2] at h2
          rcases (ctTrace?_cons_iff y₁ [] ty1).mp hy1 with ⟨e1', es1', he1, hes1, rfl⟩
          rcases (ctTrace?_cons_iff y₂ [] ty2).mp hy2 with ⟨e2', es2', he2, hes2, rfl⟩
          have hnil : ctTrace? ([] : List Effect) = some [] := rfl
          rw [hnil] at hes1 hes2
          injection hes1 with hes1'; injection hes2 with hes2'
          subst hes1'; subst hes2'
          simp only [Option.some.injEq] at h1 h2
          have happ := h1.trans h2.symm
          have hlast := congrArg List.getLast? happ
          have hgl : ∀ (xs : List Effect) (y : Effect), (xs ++ [y]).getLast? = some y := by
            intro xs y
            induction xs with
            | nil => rfl
            | cons _ xs ih =>
              cases xs with
              | nil => rfl
              | cons _ _ => exact ih
          rw [hgl, hgl] at hlast
          injection hlast with hlast
          subst hlast
          exact ⟨e1', he1, he2⟩

private theorem ctTraceEquiv_cons_append_last {a₁ a₂ y₁ y₂ : Effect} {m₁ m₂ : List Effect}
    (h : ctTraceEquiv (a₁ :: (m₁ ++ [y₁])) (a₂ :: (m₂ ++ [y₂]))) :
    ctEffectEquiv y₁ y₂ :=
  ctTraceEquiv_last (xs₁ := a₁ :: m₁) (xs₂ := a₂ :: m₂) h

private theorem ctEffectEquiv_write_ret_eq {fd₁ fd₂ : BitVec 32}
    {d₁ d₂ : Option (List (BitVec 8))} {r₁ r₂ : BitVec 64}
    (h : ctEffectEquiv (Effect.syscall (.write fd₁ d₁ r₁) : Effect)
                       (Effect.syscall (.write fd₂ d₂ r₂) : Effect)) :
    r₁ = r₂ := by
  rcases h with ⟨e, h1, h2⟩
  cases d₁ <;> cases d₂ <;> simp only [ctEffect?, Option.some.injEq] at h1 h2
  · cases (h1.trans h2.symm); rfl
  · cases (h1.trans h2.symm)
  · cases (h1.trans h2.symm)
  · have heq := h1.trans h2.symm; injection heq with hse; injection hse with _ _ hret

private theorem ctTrace?_mem_of_mem_eq {tr t : List Effect} {e : Effect}
    (ht : ctTrace? tr = some t) (hmem : e ∈ tr) (hct : ctEffect? e = some e) :
    e ∈ t := by
  induction tr generalizing t with
  | nil => cases hmem
  | cons x xs ih =>
    rcases (ctTrace?_cons_iff x xs t).mp ht with ⟨x', xs', hx, hxs, rfl⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hct] at hx; injection hx with hx'; subst hx'; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hxs hmem')

private theorem ctTrace?_mem_iff_of_fixed {tr t : List Effect} {e : Effect}
    (ht : ctTrace? tr = some t)
    (hpre : ∀ x, ctEffect? x = some e → x = e) :
    e ∈ t → e ∈ tr := by
  induction tr generalizing t with
  | nil =>
    have hnil : ctTrace? ([] : List Effect) = some [] := rfl
    rw [hnil] at ht; injection ht with ht'; subst ht'; intro h; cases h
  | cons x xs ih =>
    rcases (ctTrace?_cons_iff x xs t).mp ht with ⟨x', xs', hx, hxs, rfl⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hpre x hx]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hxs hmem')

private theorem ctEffect?_eq_some_exit_iff {x : Effect} {c : BitVec 64} :
    ctEffect? x = some (.syscall (.exit c)) → x = .syscall (.exit c) := by
  cases x with
  | varTime => simp [ctEffect?]
  | syscall ev =>
    cases ev with
    | write fd data ret => cases data <;> simp [ctEffect?]
    | _ => simp [ctEffect?]
  | _ => simp [ctEffect?]

private theorem ctEffect?_eq_some_signaled_iff {x : Effect} {sig : BitVec 7} :
    ctEffect? x = some (.syscall (.signaled sig)) → x = .syscall (.signaled sig) := by
  cases x with
  | varTime => simp [ctEffect?]
  | syscall ev =>
    cases ev with
    | write fd data ret => cases data <;> simp [ctEffect?]
    | _ => simp [ctEffect?]
  | _ => simp [ctEffect?]

/-- Under `ctTraceEquiv`, two `.Running` `openat` transitions dereference the exact same pathname
    string and agree on `(a0, a1, a2, a3, ret)`. -/
theorem ctTraceEquiv_openat_same_path {s₁ s₁' s₂ s₂' : State}
    (hnr₁ : s₁.readReg64 Reg.x8 = SYS_OPENAT)
    (hnr₂ : s₂.readReg64 Reg.x8 = SYS_OPENAT)
    (hst₁ : s₁'.status = .Running)
    (hst₂ : s₂'.status = .Running)
    (hct : ctTraceEquiv (linuxSvcEffects s₁ s₁') (linuxSvcEffects s₂ s₂')) :
    ∃ path,
      readLogicalCStringAux s₁.mem (s₁.readReg64 Reg.x1) 4096 [] = some path ∧
      readLogicalCStringAux s₂.mem (s₂.readReg64 Reg.x1) 4096 [] = some path ∧
      s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧
      s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
      s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 ∧
      s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 ∧
      s₁'.readReg64 Reg.x0 = s₂'.readReg64 Reg.x0 := by
  have ⟨hnovt₁, hnovt₂⟩ := ctTraceEquiv_not_mem_varTime hct
  unfold linuxSvcEffects at hct hnovt₁ hnovt₂
  rw [hst₁, hnr₁, hst₂, hnr₂] at hct
  rw [hst₁, hnr₁] at hnovt₁
  rw [hst₂, hnr₂] at hnovt₂
  simp only [SYS_OPENAT, BitVec.toNat_ofNat] at hct hnovt₁ hnovt₂
  cases hcs₁ : readLogicalCStringAux s₁.mem (s₁.readReg64 Reg.x1) 4096 [] with
  | none => simp [hcs₁] at hnovt₁
  | some p₁ =>
    cases hcs₂ : readLogicalCStringAux s₂.mem (s₂.readReg64 Reg.x1) 4096 [] with
    | none => simp [hcs₂] at hnovt₂
    | some p₂ =>
      simp only [hcs₁, hcs₂] at hct
      rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct with ⟨hobs, hrest⟩
      rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvals⟩
      simp only [List.cons.injEq, and_true] at hvals
      rcases hvals with ⟨ha0, ha1, ha2, ha3⟩
      rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hrest with ⟨_, hsys⟩
      rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hsys with ⟨hev, _⟩
      rcases hev with ⟨e, he1, he2⟩
      simp only [ctEffect?, Option.some.injEq] at he1 he2
      have heq := he1.trans he2.symm
      injection heq with hse
      injection hse with _ hp _ _ hret
      injection hp with hp'
      subst hp'
      exact ⟨p₁, rfl, rfl, ha0, ha1, ha2, ha3, hret⟩

/-! ### 8.2 Register & Argument Observability Completeness -/

/-- Exact register/SP inputs read by `Syscall.standard` for each non-`.varTime` Linux AArch64
    syscall number. Note `nr = 132` (`sigaltstack`) genuinely reads `s.sp` (via
    `os.sigAltStack.onSigStack args.sp` and `os.sigAltStack.toBytes args.sp`), whereas
    `nr = 216` (`mremap`) ignores `x4`/`x5` and `nr = 222` (`mmap`) ignores `x4`. -/
def SameSyscallReadArgs (nr : BitVec 64) (s₁ s₂ : State) : Prop :=
  match nr.toNat with
  | 25 | 29 | 62 | 63 | 64 | 65 | 66 | 123 | 131 | 226 | 233 | 278 =>
      s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧
      s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
      s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2
  | 56 | 67 | 134 | 135 =>
      s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧
      s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
      s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 ∧
      s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3
  | 57 | 93 | 94 | 96 | 214 =>
      s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0
  | 80 | 113 | 130 | 215 =>
      s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧
      s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1
  | 132 =>
      s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧
      s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
      s₁.sp = s₂.sp
  | 172 | 178 => True
  | 216 =>
      s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧
      s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
      s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 ∧
      s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3
  | 222 =>
      s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧
      s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
      s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 ∧
      s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 ∧
      s₁.readReg64 Reg.x5 = s₂.readReg64 Reg.x5
  | _ => False

private theorem iovTransferEvents_not_exit_sig (isWrite : Bool)
    (iovs : List (BitVec 64 × BitVec 64)) (rem : Nat) :
    (∀ c, Effect.syscall (.exit c) ∉ iovTransferEvents isWrite iovs rem) ∧
    (∀ sig, Effect.syscall (.signaled sig) ∉ iovTransferEvents isWrite iovs rem) := by
  induction iovs generalizing rem with
  | nil => cases rem <;> simp [iovTransferEvents, AsmCore.iovTransferEvents]
  | cons seg rest ih =>
    cases rem with
    | zero => simp [iovTransferEvents, AsmCore.iovTransferEvents]
    | succ r =>
      rcases seg with ⟨b, l⟩
      have hrest := ih (r + 1 - min l.toNat (r + 1))
      simp only [iovTransferEvents, AsmCore.iovTransferEvents, List.mem_append, not_or]
      constructor
      · intro c; refine ⟨?_, hrest.1 c⟩
        split
        · split <;> simp
        · simp
      · intro sig; refine ⟨?_, hrest.2 sig⟩
        split
        · split <;> simp
        · simp

private theorem linuxSvcEffects_shape_of_not_varTime {s s' : State}
    (hnovt : Effect.varTime ∉ linuxSvcEffects s s') :
    (∃ code, s'.status = .Exited code ∧
      ((s.readReg64 Reg.x8).toNat = 93 ∨ (s.readReg64 Reg.x8).toNat = 94) ∧
      linuxSvcEffects s s' = [.svcObs (s.readReg64 Reg.x8) [s.readReg64 Reg.x0], .syscall (.exit code)]) ∨
    (∃ sig, s'.status = .Signaled sig ∧
      (((s.readReg64 Reg.x8).toNat = 130 ∧
        linuxSvcEffects s s' = [.svcObs (s.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1], .syscall (.signaled sig)]) ∨
       ((s.readReg64 Reg.x8).toNat = 131 ∧
        linuxSvcEffects s s' = [.svcObs (s.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2], .syscall (.signaled sig)]))) ∨
    (s'.status = .Running ∧
      ∃ vals rest, linuxSvcEffects s s' = .svcObs (s.readReg64 Reg.x8) vals :: rest ∧
        (∀ c, Effect.syscall (.exit c) ∉ rest) ∧
        (∀ sig, Effect.syscall (.signaled sig) ∉ rest)) := by
  cases hst : s'.status with
  | Exited code =>
    left
    unfold linuxSvcEffects at hnovt ⊢
    rw [hst] at hnovt ⊢
    dsimp only at hnovt ⊢
    split at hnovt
    · exact ⟨code, rfl, Or.inl (by assumption), by simp_all⟩
    · exact ⟨code, rfl, Or.inr (by assumption), by simp_all⟩
    · simp at hnovt
  | Signaled sig =>
    right; left
    unfold linuxSvcEffects at hnovt ⊢
    rw [hst] at hnovt ⊢
    dsimp only at hnovt ⊢
    split at hnovt
    · exact ⟨sig, rfl, Or.inl ⟨by assumption, by simp_all⟩⟩
    · exact ⟨sig, rfl, Or.inr ⟨by assumption, by simp_all⟩⟩
    · simp at hnovt
    · simp at hnovt
  | Halted | Panicked | OutOfMemory | Exception _ =>
    unfold linuxSvcEffects at hnovt; rw [hst] at hnovt; simp at hnovt
  | Running =>
    right; right
    refine ⟨rfl, ?_⟩
    unfold linuxSvcEffects at hnovt ⊢
    rw [hst] at hnovt ⊢
    dsimp only at hnovt ⊢
    generalize hnr : (s.readReg64 Reg.x8).toNat = n at hnovt ⊢
    split at hnovt
    · -- 25
      split at hnovt
      · rename_i hc; rw [ite_of_pos hc]; exact ⟨_, _, rfl, by simp, by simp⟩
      · simp at hnovt
    · -- 29
      split at hnovt
      · rename_i hc; rw [ite_of_pos hc]; exact ⟨_, _, rfl, by simp, by simp⟩
      · rename_i hc; rw [ite_of_neg hc]
        split at hnovt
        · rename_i hc2; rw [ite_of_pos hc2]
          refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
        · rename_i hc2; rw [ite_of_neg hc2]
          split at hnovt
          · rename_i hc3; rw [ite_of_pos hc3]
            refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
          · rename_i hc3; rw [ite_of_neg hc3]
            split at hnovt
            · rename_i hc4; rw [ite_of_pos hc4]
              refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
            · rename_i hc4; rw [ite_of_neg hc4]
              split at hnovt
              · rename_i hc5; rw [ite_of_pos hc5]; exact ⟨_, _, rfl, by simp, by simp⟩
              · simp at hnovt
    · -- 56
      cases hcs : readLogicalCStringAux s.mem (s.readReg64 Reg.x1) 4096 [] with
      | none => simp [hcs] at hnovt
      | some path => exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 57
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 62
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 63
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
    · -- 64
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
    · -- 65
      cases hi : (if (s.readReg32 Reg.x2).toNat > 1024 then none else readLogicalIovecsAux s.mem (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat) with
      | none => simp [hi] at hnovt
      | some iovs =>
        dsimp only
        have htr := iovTransferEvents_not_exit_sig true iovs (if !(s'.readReg64 Reg.x0).slt 0#64 then (s'.readReg64 Reg.x0).toNat else 0)
        refine ⟨_, _, rfl, ?_, ?_⟩
        · intro c; simp only [List.append_eq, List.mem_append, List.mem_singleton, not_or]
          exact ⟨⟨by split <;> simp, htr.1 c⟩, by simp⟩
        · intro sig; simp only [List.append_eq, List.mem_append, List.mem_singleton, not_or]
          exact ⟨⟨by split <;> simp, htr.2 sig⟩, by simp⟩
    · -- 66
      cases hi : (if (s.readReg32 Reg.x2).toNat > 1024 then none else readLogicalIovecsAux s.mem (s.readReg64 Reg.x1) (s.readReg32 Reg.x2).toNat) with
      | none => simp [hi] at hnovt
      | some iovs =>
        dsimp only
        have htr := iovTransferEvents_not_exit_sig false iovs (if !(s'.readReg64 Reg.x0).slt 0#64 then (s'.readReg64 Reg.x0).toNat else 0)
        refine ⟨_, _, rfl, ?_, ?_⟩
        · intro c; simp only [List.append_eq, List.mem_append, List.mem_singleton, not_or]
          exact ⟨⟨by split <;> simp, htr.1 c⟩, by simp⟩
        · intro sig; simp only [List.append_eq, List.mem_append, List.mem_singleton, not_or]
          exact ⟨⟨by split <;> simp, htr.2 sig⟩, by simp⟩
    · -- 67
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
    · -- 73
      simp at hnovt
    · -- 80
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
    · -- 96
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 98
      simp at hnovt
    · -- 113
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
    · -- 123
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
    · -- 130
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 131
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 132
      by_cases h0 : (s.readReg64 Reg.x0 == 0#64) = true
      · rw [ite_of_pos h0]; refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
      · rw [ite_of_neg h0] at hnovt ⊢
        by_cases hcr : s.mem.canRead (s.readReg64 Reg.x0) 24 = true
        · rw [ite_of_pos hcr]; refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; simp only [List.mem_cons, not_or]; refine ⟨by simp, ?_⟩; split <;> simp)
        · rw [ite_of_neg hcr] at hnovt; simp at hnovt
    · -- 134
      by_cases h0 : (s.readReg64 Reg.x1 == 0#64) = true
      · rw [ite_of_pos h0]; refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
      · rw [ite_of_neg h0] at hnovt ⊢
        by_cases hcr : s.mem.canRead (s.readReg64 Reg.x1) 32 = true
        · rw [ite_of_pos hcr]; refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; simp only [List.mem_cons, not_or]; refine ⟨by simp, ?_⟩; split <;> simp)
        · rw [ite_of_neg hcr] at hnovt; simp at hnovt
    · -- 135
      by_cases h0 : (s.readReg64 Reg.x1 == 0#64) = true
      · rw [ite_of_pos h0]; refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
      · rw [ite_of_neg h0] at hnovt ⊢
        by_cases hcr : s.mem.canRead (s.readReg64 Reg.x1) 8 = true
        · rw [ite_of_pos hcr]; refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; simp only [List.mem_cons, not_or]; refine ⟨by simp, ?_⟩; split <;> simp)
        · rw [ite_of_neg hcr] at hnovt; simp at hnovt
    · -- 172 | 178
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 178
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 214
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 215
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 216
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 222
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 226
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 233
      exact ⟨_, _, rfl, by simp, by simp⟩
    · -- 278
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> (intro _; split <;> simp)
    · -- _
      simp at hnovt

/-- `ctTraceEquiv` on `linuxSvcEffects` implies identical syscall number (`x8`), identical
    post-execution `status`, and (when `.Running`) identical return value (`x0`) and exact
    handler-read register arguments (`SameSyscallReadArgs`, including `s.sp` on `sigaltstack`). -/
theorem ctTraceEquiv_linuxSvcEffects_same_nr_status_ret_and_args {s₁ s₁' s₂ s₂' : State}
    (hct : ctTraceEquiv (linuxSvcEffects s₁ s₁') (linuxSvcEffects s₂ s₂')) :
    s₁.readReg64 Reg.x8 = s₂.readReg64 Reg.x8 ∧
    s₁'.status = s₂'.status ∧
    (s₁'.status = .Running → s₁'.readReg64 Reg.x0 = s₂'.readReg64 Reg.x0) ∧
    SameSyscallReadArgs (s₁.readReg64 Reg.x8) s₁ s₂ := by
  have ⟨hnovt₁, hnovt₂⟩ := ctTraceEquiv_not_mem_varTime hct
  have hsh₁ := linuxSvcEffects_shape_of_not_varTime hnovt₁
  have hsh₂ := linuxSvcEffects_shape_of_not_varTime hnovt₂
  rcases hct with ⟨t, ht1, ht2⟩
  have hct_orig : ctTraceEquiv (linuxSvcEffects s₁ s₁') (linuxSvcEffects s₂ s₂') := ⟨t, ht1, ht2⟩
  rcases hsh₁ with ⟨c₁, hst₁, hnr₁, heff₁⟩ | ⟨sig₁, hst₁, hsig₁⟩ | ⟨hst₁, vals₁, rest₁, heff₁, hne₁, hns₁⟩
  · -- s₁' exited
    rcases hsh₂ with ⟨c₂, hst₂, _, heff₂⟩ | ⟨sig₂, _, hsig₂⟩ | ⟨_, vals₂, rest₂, heff₂, hne₂, _⟩
    · rw [heff₁, heff₂] at hct_orig
      rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, hrest⟩
      rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨hnr, hvs⟩
      injection hvs with ha0 _
      rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hrest with ⟨hex, _⟩
      rcases hex with ⟨e, he1, he2⟩
      simp only [ctEffect?, Option.some.injEq] at he1 he2
      have heq := he1.trans he2.symm; injection heq with hse; injection hse with hc
      subst hc
      refine ⟨hnr, (by rw [hst₁, hst₂]), (fun h => by rw [hst₁] at h; cases h), ?_⟩
      unfold SameSyscallReadArgs
      rcases hnr₁ with h93 | h94
      · simp [h93, ha0]
      · simp [h94, ha0]
    · exfalso
      have hmem : Effect.syscall (.exit c₁) ∈ t :=
        ctTrace?_mem_of_mem_eq ht1 (by rw [heff₁]; simp) rfl
      have hmem2 : Effect.syscall (.exit c₁) ∈ linuxSvcEffects s₂ s₂' :=
        ctTrace?_mem_iff_of_fixed ht2 (fun _ => ctEffect?_eq_some_exit_iff) hmem
      rcases hsig₂ with ⟨_, heff₂⟩ | ⟨_, heff₂⟩ <;> (rw [heff₂] at hmem2; simp at hmem2)
    · exfalso
      have hmem : Effect.syscall (.exit c₁) ∈ t :=
        ctTrace?_mem_of_mem_eq ht1 (by rw [heff₁]; simp) rfl
      have hmem2 : Effect.syscall (.exit c₁) ∈ linuxSvcEffects s₂ s₂' :=
        ctTrace?_mem_iff_of_fixed ht2 (fun _ => ctEffect?_eq_some_exit_iff) hmem
      rw [heff₂] at hmem2
      rcases List.mem_cons.mp hmem2 with h0 | h1
      · cases h0
      · exact hne₂ c₁ h1
  · -- s₁' signaled
    rcases hsh₂ with ⟨c₂, _, _, heff₂⟩ | ⟨sig₂, hst₂, hsig₂⟩ | ⟨_, vals₂, rest₂, heff₂, _, hns₂⟩
    · exfalso
      have hmem : Effect.syscall (.signaled sig₁) ∈ t := by
        apply ctTrace?_mem_of_mem_eq ht1 _ rfl
        rcases hsig₁ with ⟨_, heff₁⟩ | ⟨_, heff₁⟩ <;> (rw [heff₁]; simp)
      have hmem2 : Effect.syscall (.signaled sig₁) ∈ linuxSvcEffects s₂ s₂' :=
        ctTrace?_mem_iff_of_fixed ht2 (fun _ => ctEffect?_eq_some_signaled_iff) hmem
      rw [heff₂] at hmem2; simp at hmem2
    · rcases hsig₁ with ⟨hnr₁, heff₁⟩ | ⟨hnr₁, heff₁⟩ <;>
      rcases hsig₂ with ⟨hnr₂, heff₂⟩ | ⟨hnr₂, heff₂⟩
      · rw [heff₁, heff₂] at hct_orig
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, hrest⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨hnr, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hrest with ⟨hsg, _⟩
        rcases hsg with ⟨e, he1, he2⟩
        simp only [ctEffect?, Option.some.injEq] at he1 he2
        have heq := he1.trans he2.symm; injection heq with hse; injection hse with hsig
        subst hsig
        exact ⟨hnr, (by rw [hst₁, hst₂]), (fun h => by rw [hst₁] at h; cases h),
          (by unfold SameSyscallReadArgs; simp [hnr₁, hvs.1, hvs.2])⟩
      · rw [heff₁, heff₂] at hct_orig
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨hnr, _⟩
        have := congrArg BitVec.toNat hnr; omega
      · rw [heff₁, heff₂] at hct_orig
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨hnr, _⟩
        have := congrArg BitVec.toNat hnr; omega
      · rw [heff₁, heff₂] at hct_orig
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, hrest⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨hnr, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hrest with ⟨hsg, _⟩
        rcases hsg with ⟨e, he1, he2⟩
        simp only [ctEffect?, Option.some.injEq] at he1 he2
        have heq := he1.trans he2.symm; injection heq with hse; injection hse with hsig
        subst hsig
        exact ⟨hnr, (by rw [hst₁, hst₂]), (fun h => by rw [hst₁] at h; cases h),
          (by unfold SameSyscallReadArgs; simp [hnr₁, hvs.1, hvs.2.1, hvs.2.2])⟩
    · exfalso
      have hmem : Effect.syscall (.signaled sig₁) ∈ t := by
        apply ctTrace?_mem_of_mem_eq ht1 _ rfl
        rcases hsig₁ with ⟨_, heff₁⟩ | ⟨_, heff₁⟩ <;> (rw [heff₁]; simp)
      have hmem2 : Effect.syscall (.signaled sig₁) ∈ linuxSvcEffects s₂ s₂' :=
        ctTrace?_mem_iff_of_fixed ht2 (fun _ => ctEffect?_eq_some_signaled_iff) hmem
      rw [heff₂] at hmem2
      rcases List.mem_cons.mp hmem2 with h0 | h1
      · cases h0
      · exact hns₂ sig₁ h1
  · -- s₁' running
    rcases hsh₂ with ⟨c₂, _, _, heff₂⟩ | ⟨sig₂, _, hsig₂⟩ | ⟨hst₂, vals₂, rest₂, heff₂, _, _⟩
    · exfalso
      have hmem : Effect.syscall (.exit c₂) ∈ t :=
        ctTrace?_mem_of_mem_eq ht2 (by rw [heff₂]; simp) rfl
      have hmem1 : Effect.syscall (.exit c₂) ∈ linuxSvcEffects s₁ s₁' :=
        ctTrace?_mem_iff_of_fixed ht1 (fun _ => ctEffect?_eq_some_exit_iff) hmem
      rw [heff₁] at hmem1
      rcases List.mem_cons.mp hmem1 with h0 | h1
      · cases h0
      · exact hne₁ c₂ h1
    · exfalso
      have hmem : Effect.syscall (.signaled sig₂) ∈ t := by
        apply ctTrace?_mem_of_mem_eq ht2 _ rfl
        rcases hsig₂ with ⟨_, heff₂⟩ | ⟨_, heff₂⟩ <;> (rw [heff₂]; simp)
      have hmem1 : Effect.syscall (.signaled sig₂) ∈ linuxSvcEffects s₁ s₁' :=
        ctTrace?_mem_iff_of_fixed ht1 (fun _ => ctEffect?_eq_some_signaled_iff) hmem
      rw [heff₁] at hmem1
      rcases List.mem_cons.mp hmem1 with h0 | h1
      · cases h0
      · exact hns₁ sig₂ h1
    · -- Both Running!
      have hnr : s₁.readReg64 Reg.x8 = s₂.readReg64 Reg.x8 := by
        rw [heff₁, heff₂] at hct_orig
        exact ((ctEffectEquiv_svcObs_iff _ _ _ _).mp ((ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig).1).1
      refine ⟨hnr, by rw [hst₁, hst₂], ?_⟩
      unfold linuxSvcEffects at hct_orig hnovt₁ hnovt₂
      rw [hst₁, hst₂, ← hnr] at hct_orig
      rw [hst₁] at hnovt₁
      rw [hst₂, ← hnr] at hnovt₂
      dsimp only at hct_orig hnovt₁ hnovt₂
      generalize hnr_nat : (s₁.readReg64 Reg.x8).toNat = n at hct_orig hnovt₁ hnovt₂
      split at hnovt₁
      · -- 25
        simp only at hct_orig hnovt₂
        split at hnovt₁
        · rename_i hc1; rw [ite_of_pos hc1] at hct_orig
          split at hnovt₂
          · rename_i hc2; rw [ite_of_pos hc2] at hct_orig
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, hrest⟩
            rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
            simp only [List.cons.injEq, and_true] at hvs
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hrest with ⟨hsy, _⟩
            rcases hsy with ⟨e, he1, he2⟩
            simp only [ctEffect?, Option.some.injEq] at he1 he2
            have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ hret
            exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2])⟩
          · simp at hnovt₂
        · simp at hnovt₁
      · -- 29
        have hobs_and_ret :
            (s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧
             s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
             s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2) ∧
            s₁'.readReg64 Reg.x0 = s₂'.readReg64 Reg.x0 := by
          have hshape : ∀ (s s' : State),
              (Effect.varTime ∉
                (if (s.readReg32 Reg.x1 == 0x5450#32 || s.readReg32 Reg.x1 == 0x5451#32) = true then
                  [Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2],
                   Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]
                else if (s.readReg32 Reg.x1 == 0x541B#32) = true then
                  Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2] ::
                    (if (s'.readReg64 Reg.x0 == 0#64) = true then [Effect.memWrite (s.readReg64 Reg.x2) 4] else []) ++
                    [Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]
                else if (s.readReg32 Reg.x1 == 0x5413#32) = true then
                  Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2] ::
                    (if (s'.readReg64 Reg.x0 == 0#64) = true then [Effect.memWrite (s.readReg64 Reg.x2) 8] else []) ++
                    [Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]
                else if (s.readReg32 Reg.x1 == 0x5401#32) = true then
                  Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2] ::
                    (if (s'.readReg64 Reg.x0 == 0#64) = true then [Effect.memWrite (s.readReg64 Reg.x2) 36] else []) ++
                    [Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]
                else if (isTtyOnlyIoctlCmd (s.readReg32 Reg.x1) && (s'.readReg64 Reg.x0).slt 0#64) = true then
                  [Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2],
                   Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]
                else [Effect.varTime, Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))])) →
              ∃ (mid : List Effect),
                (if (s.readReg32 Reg.x1 == 0x5450#32 || s.readReg32 Reg.x1 == 0x5451#32) = true then
                  [Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2],
                   Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]
                else if (s.readReg32 Reg.x1 == 0x541B#32) = true then
                  Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2] ::
                    (if (s'.readReg64 Reg.x0 == 0#64) = true then [Effect.memWrite (s.readReg64 Reg.x2) 4] else []) ++
                    [Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]
                else if (s.readReg32 Reg.x1 == 0x5413#32) = true then
                  Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2] ::
                    (if (s'.readReg64 Reg.x0 == 0#64) = true then [Effect.memWrite (s.readReg64 Reg.x2) 8] else []) ++
                    [Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]
                else if (s.readReg32 Reg.x1 == 0x5401#32) = true then
                  Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2] ::
                    (if (s'.readReg64 Reg.x0 == 0#64) = true then [Effect.memWrite (s.readReg64 Reg.x2) 36] else []) ++
                    [Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]
                else if (isTtyOnlyIoctlCmd (s.readReg32 Reg.x1) && (s'.readReg64 Reg.x0).slt 0#64) = true then
                  [Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2],
                   Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]
                else [Effect.varTime, Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))]) =
                (Effect.svcObs (s₁.readReg64 Reg.x8) [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2] :: mid) ++
                  [Effect.syscall (.other (s₁.readReg64 Reg.x8) (s'.readReg64 Reg.x0))] := by
            intro s s' hnv
            split at hnv
            · rename_i h; rw [ite_of_pos h]; exact ⟨[], rfl⟩
            · rename_i h; rw [ite_of_neg h]
              split at hnv
              · rename_i h2; rw [ite_of_pos h2]; exact ⟨_, rfl⟩
              · rename_i h2; rw [ite_of_neg h2]
                split at hnv
                · rename_i h3; rw [ite_of_pos h3]; exact ⟨_, rfl⟩
                · rename_i h3; rw [ite_of_neg h3]
                  split at hnv
                  · rename_i h4; rw [ite_of_pos h4]; exact ⟨_, rfl⟩
                  · rename_i h4; rw [ite_of_neg h4]
                    split at hnv
                    · rename_i h5; rw [ite_of_pos h5]; exact ⟨[], rfl⟩
                    · simp at hnv
          rcases hshape s₁ s₁' hnovt₁ with ⟨m₁, hm₁⟩
          rcases hshape s₂ s₂' hnovt₂ with ⟨m₂, hm₂⟩
          rw [hm₁, hm₂] at hct_orig
          have hlast := ctTraceEquiv_last hct_orig
          rcases hlast with ⟨e, he1, he2⟩
          simp only [ctEffect?, Option.some.injEq] at he1 he2
          have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ hret
          simp only [List.cons_append] at hct_orig
          rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
          rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
          simp only [List.cons.injEq, and_true] at hvs
          exact ⟨hvs, hret⟩
        exact ⟨fun _ => hobs_and_ret.2,
          (by unfold SameSyscallReadArgs; simp [hnr_nat, hobs_and_ret.1.1, hobs_and_ret.1.2.1, hobs_and_ret.1.2.2])⟩
      · -- 56
        cases hcs₁ : readLogicalCStringAux s₁.mem (s₁.readReg64 Reg.x1) 4096 [] with
        | none => simp [hcs₁] at hnovt₁
        | some p₁ =>
          cases hcs₂ : readLogicalCStringAux s₂.mem (s₂.readReg64 Reg.x1) 4096 [] with
          | none => simp [hcs₂] at hnovt₂
          | some p₂ =>
            simp only [hcs₁, hcs₂] at hct_orig
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, hrest⟩
            rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
            simp only [List.cons.injEq, and_true] at hvs
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hrest with ⟨_, hsys⟩
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hsys with ⟨hev, _⟩
            rcases hev with ⟨e, he1, he2⟩
            simp only [ctEffect?, Option.some.injEq] at he1 he2
            have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ _ _ _ hret
            exact ⟨fun _ => hret,
              (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2])⟩
      · -- 57
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, hrest⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hrest with ⟨hev, _⟩
        rcases hev with ⟨e, he1, he2⟩
        simp only [ctEffect?, Option.some.injEq] at he1 he2
        have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ hret
        exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs])⟩
      · -- 62
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, hrest⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hrest with ⟨hev, _⟩
        rcases hev with ⟨e, he1, he2⟩
        simp only [ctEffect?, Option.some.injEq] at he1 he2
        have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ _ _ hret
        exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2])⟩
      · -- 63
        have hlast := ctTraceEquiv_cons_append_last hct_orig
        rcases hlast with ⟨e, he1, he2⟩
        simp only [ctEffect?, Option.some.injEq] at he1 he2
        have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ _ hret
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2])⟩
      · -- 64
        have hlast := ctTraceEquiv_cons_append_last hct_orig
        have hret : s₁'.readReg64 Reg.x0 = s₂'.readReg64 Reg.x0 := ctEffectEquiv_write_ret_eq hlast
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2])⟩
      · -- 65
        cases hi₁ : (if (s₁.readReg32 Reg.x2).toNat > 1024 then none else readLogicalIovecsAux s₁.mem (s₁.readReg64 Reg.x1) (s₁.readReg32 Reg.x2).toNat) with
        | none => simp [hi₁] at hnovt₁
        | some iovs₁ =>
          cases hi₂ : (if (s₂.readReg32 Reg.x2).toNat > 1024 then none else readLogicalIovecsAux s₂.mem (s₂.readReg64 Reg.x1) (s₂.readReg32 Reg.x2).toNat) with
          | none => simp [hi₂] at hnovt₂
          | some iovs₂ =>
            simp only [hi₁, hi₂] at hct_orig
            have hlast := ctTraceEquiv_last hct_orig
            rcases hlast with ⟨e, he1, he2⟩
            simp only [ctEffect?, Option.some.injEq] at he1 he2
            have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ _ hret
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
            rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
            simp only [List.cons.injEq] at hvs
            exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1])⟩
      · -- 66
        cases hi₁ : (if (s₁.readReg32 Reg.x2).toNat > 1024 then none else readLogicalIovecsAux s₁.mem (s₁.readReg64 Reg.x1) (s₁.readReg32 Reg.x2).toNat) with
        | none => simp [hi₁] at hnovt₁
        | some iovs₁ =>
          cases hi₂ : (if (s₂.readReg32 Reg.x2).toNat > 1024 then none else readLogicalIovecsAux s₂.mem (s₂.readReg64 Reg.x1) (s₂.readReg32 Reg.x2).toNat) with
          | none => simp [hi₂] at hnovt₂
          | some iovs₂ =>
            simp only [hi₁, hi₂] at hct_orig
            have hlast := ctTraceEquiv_last hct_orig
            have hret : s₁'.readReg64 Reg.x0 = s₂'.readReg64 Reg.x0 := ctEffectEquiv_write_ret_eq hlast
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
            rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
            simp only [List.cons.injEq] at hvs
            exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1])⟩
      · -- 67
        have hlast := ctTraceEquiv_cons_append_last hct_orig
        rcases hlast with ⟨e, he1, he2⟩
        simp only [ctEffect?, Option.some.injEq] at he1 he2
        have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ _ _ hret
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2])⟩
      · -- 73
        simp at hnovt₁
      · -- 80
        have hlast := ctTraceEquiv_cons_append_last hct_orig
        rcases hlast with ⟨e, he1, he2⟩
        simp only [ctEffect?, Option.some.injEq] at he1 he2
        have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ hret
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2])⟩
      · -- 96
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1])⟩
      · -- 98
        simp at hnovt₁
      · -- 113
        have hlast := ctTraceEquiv_cons_append_last hct_orig
        rcases hlast with ⟨e, he1, he2⟩
        simp only [ctEffect?, Option.some.injEq] at he1 he2
        have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ hret
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2])⟩
      · -- 123
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs.2.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1])⟩
      · -- 130
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1])⟩
      · -- 131
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs.2.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1])⟩
      · -- 132
        by_cases h1 : (s₁.readReg64 Reg.x0 == 0#64) = true <;>
        by_cases h2 : (s₂.readReg64 Reg.x0 == 0#64) = true
        · rw [ite_of_pos h1, ite_of_pos h2] at hct_orig
          rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
          rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
          simp only [List.cons.injEq, and_true] at hvs
          exact ⟨fun _ => hvs.2.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1])⟩
        · rw [ite_of_pos h1, ite_of_neg h2] at hct_orig
          rw [ite_of_neg h2] at hnovt₂
          by_cases hcr2 : s₂.mem.canRead (s₂.readReg64 Reg.x0) 24 = true
          · rw [ite_of_pos hcr2] at hct_orig
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
            rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
            have := congrArg List.length hvs; simp at this
          · rw [ite_of_neg hcr2] at hnovt₂; simp at hnovt₂
        · rw [ite_of_neg h1, ite_of_pos h2] at hct_orig
          rw [ite_of_neg h1] at hnovt₁
          by_cases hcr1 : s₁.mem.canRead (s₁.readReg64 Reg.x0) 24 = true
          · rw [ite_of_pos hcr1] at hct_orig
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
            rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
            have := congrArg List.length hvs; simp at this
          · rw [ite_of_neg hcr1] at hnovt₁; simp at hnovt₁
        · rw [ite_of_neg h1, ite_of_neg h2] at hct_orig
          rw [ite_of_neg h1] at hnovt₁; rw [ite_of_neg h2] at hnovt₂
          by_cases hcr1 : s₁.mem.canRead (s₁.readReg64 Reg.x0) 24 = true
          · by_cases hcr2 : s₂.mem.canRead (s₂.readReg64 Reg.x0) 24 = true
            · rw [ite_of_pos hcr1, ite_of_pos hcr2] at hct_orig
              rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
              rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
              simp only [List.cons.injEq, and_true] at hvs
              exact ⟨fun _ => hvs.2.2.2.1, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1])⟩
            · rw [ite_of_neg hcr2] at hnovt₂; simp at hnovt₂
          · rw [ite_of_neg hcr1] at hnovt₁; simp at hnovt₁
      · -- 134
        by_cases h1 : (s₁.readReg64 Reg.x1 == 0#64) = true <;>
        by_cases h2 : (s₂.readReg64 Reg.x1 == 0#64) = true
        · rw [ite_of_pos h1, ite_of_pos h2] at hct_orig
          rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
          rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
          simp only [List.cons.injEq, and_true] at hvs
          exact ⟨fun _ => hvs.2.2.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2.1])⟩
        · rw [ite_of_pos h1, ite_of_neg h2] at hct_orig; rw [ite_of_neg h2] at hnovt₂
          by_cases hcr2 : s₂.mem.canRead (s₂.readReg64 Reg.x1) 32 = true
          · rw [ite_of_pos hcr2] at hct_orig
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
            rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
            have := congrArg List.length hvs; simp at this
          · rw [ite_of_neg hcr2] at hnovt₂; simp at hnovt₂
        · rw [ite_of_neg h1, ite_of_pos h2] at hct_orig; rw [ite_of_neg h1] at hnovt₁
          by_cases hcr1 : s₁.mem.canRead (s₁.readReg64 Reg.x1) 32 = true
          · rw [ite_of_pos hcr1] at hct_orig
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
            rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
            have := congrArg List.length hvs; simp at this
          · rw [ite_of_neg hcr1] at hnovt₁; simp at hnovt₁
        · rw [ite_of_neg h1, ite_of_neg h2] at hct_orig
          rw [ite_of_neg h1] at hnovt₁; rw [ite_of_neg h2] at hnovt₂
          by_cases hcr1 : s₁.mem.canRead (s₁.readReg64 Reg.x1) 32 = true
          · by_cases hcr2 : s₂.mem.canRead (s₂.readReg64 Reg.x1) 32 = true
            · rw [ite_of_pos hcr1, ite_of_pos hcr2] at hct_orig
              rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
              rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
              simp only [List.cons.injEq, and_true] at hvs
              exact ⟨fun _ => hvs.2.2.2.2.1, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2.1])⟩
            · rw [ite_of_neg hcr2] at hnovt₂; simp at hnovt₂
          · rw [ite_of_neg hcr1] at hnovt₁; simp at hnovt₁
      · -- 135
        simp only at hct_orig hnovt₂
        by_cases h1 : (s₁.readReg64 Reg.x1 == 0#64) = true <;>
        by_cases h2 : (s₂.readReg64 Reg.x1 == 0#64) = true
        · rw [ite_of_pos h1, ite_of_pos h2] at hct_orig
          rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
          rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
          simp only [List.cons.injEq, and_true] at hvs
          exact ⟨fun _ => hvs.2.2.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2.1])⟩
        · rw [ite_of_pos h1, ite_of_neg h2] at hct_orig; rw [ite_of_neg h2] at hnovt₂
          by_cases hcr2 : s₂.mem.canRead (s₂.readReg64 Reg.x1) 8 = true
          · rw [ite_of_pos hcr2] at hct_orig
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
            rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
            have := congrArg List.length hvs; simp at this
          · rw [ite_of_neg hcr2] at hnovt₂; simp at hnovt₂
        · rw [ite_of_neg h1, ite_of_pos h2] at hct_orig; rw [ite_of_neg h1] at hnovt₁
          by_cases hcr1 : s₁.mem.canRead (s₁.readReg64 Reg.x1) 8 = true
          · rw [ite_of_pos hcr1] at hct_orig
            rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
            rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
            have := congrArg List.length hvs; simp at this
          · rw [ite_of_neg hcr1] at hnovt₁; simp at hnovt₁
        · rw [ite_of_neg h1, ite_of_neg h2] at hct_orig
          rw [ite_of_neg h1] at hnovt₁; rw [ite_of_neg h2] at hnovt₂
          by_cases hcr1 : s₁.mem.canRead (s₁.readReg64 Reg.x1) 8 = true
          · by_cases hcr2 : s₂.mem.canRead (s₂.readReg64 Reg.x1) 8 = true
            · rw [ite_of_pos hcr1, ite_of_pos hcr2] at hct_orig
              rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
              rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
              simp only [List.cons.injEq, and_true] at hvs
              exact ⟨fun _ => hvs.2.2.2.2.1, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2.1])⟩
            · rw [ite_of_neg hcr2] at hnovt₂; simp at hnovt₂
          · rw [ite_of_neg hcr1] at hnovt₁; simp at hnovt₁
      · -- 172
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs, (by unfold SameSyscallReadArgs; simp [hnr_nat])⟩
      · -- 178
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs, (by unfold SameSyscallReadArgs; simp [hnr_nat])⟩
      · -- 214
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1])⟩
      · -- 215
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1])⟩
      · -- 216
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs.2.2.2.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2.1])⟩
      · -- 222
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs.2.2.2.2.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2.1, hvs.2.2.2.2.2.1])⟩
      · -- 226
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs.2.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1])⟩
      · -- 233
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hvs.2.2.2, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2.1])⟩
      · -- 278
        have hlast := ctTraceEquiv_cons_append_last hct_orig
        rcases hlast with ⟨e, he1, he2⟩
        simp only [ctEffect?, Option.some.injEq] at he1 he2
        have heq := he1.trans he2.symm; injection heq with hse; injection hse with _ _ hret
        rcases (ctTraceEquiv_cons_iff _ _ _ _).mp hct_orig with ⟨hobs, _⟩
        rcases (ctEffectEquiv_svcObs_iff _ _ _ _).mp hobs with ⟨_, hvs⟩
        simp only [List.cons.injEq, and_true] at hvs
        exact ⟨fun _ => hret, (by unfold SameSyscallReadArgs; simp [hnr_nat, hvs.1, hvs.2.1, hvs.2.2])⟩
      · -- _
        simp at hnovt₁

private theorem execRead_args_eq {args₁ args₂ : SyscallArgs}
    (ha0 : args₁.a0 = args₂.a0) (ha1 : args₁.a1 = args₂.a1) (ha2 : args₁.a2 = args₂.a2)
    (mem : Memory) (os : LinuxOsState) :
    AsmCore.execRead arm64Abi args₁ mem os = AsmCore.execRead arm64Abi args₂ mem os := by
  unfold AsmCore.execRead AsmCore.execReadCommon
  dsimp only
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ha0, ha1, ha2]

private theorem execWrite_args_eq {args₁ args₂ : SyscallArgs}
    (ha0 : args₁.a0 = args₂.a0) (ha1 : args₁.a1 = args₂.a1) (ha2 : args₁.a2 = args₂.a2)
    (mem : Memory) (os : LinuxOsState) :
    AsmCore.execWrite arm64Abi args₁ mem os = AsmCore.execWrite arm64Abi args₂ mem os := by
  unfold AsmCore.execWrite
  simp only [ha0, ha1, ha2]

private theorem execIovLoop_args_eq {step : SyscallHandler}
    (hstep : ∀ args₁ args₂ m os, args₁.a0 = args₂.a0 → args₁.a1 = args₂.a1 → args₁.a2 = args₂.a2 →
      step arm64Abi args₁ m os = step arm64Abi args₂ m os)
    {args₁ args₂ : SyscallArgs} (ha0 : args₁.a0 = args₂.a0)
    (segs : List (BitVec 64 × BitVec 64)) (mem : Memory) (os : LinuxOsState) (acc : Nat) :
    execIovLoop step arm64Abi args₁ mem os acc segs =
    execIovLoop step arm64Abi args₂ mem os acc segs := by
  induction segs generalizing mem os acc with
  | nil => rfl
  | cons seg rest ih =>
    rcases seg with ⟨base, len⟩
    dsimp only [execIovLoop, AsmCore.execIovLoop]
    rw [hstep { args₁ with a1 := base, a2 := len } { args₂ with a1 := base, a2 := len } mem os ha0 rfl rfl]
    cases (step arm64Abi { args₂ with a1 := base, a2 := len } mem os).status with
    | Running =>
      dsimp only
      split
      · rfl
      · split
        · rfl
        · exact ih _ _ _
    | _ => rfl

private theorem execMremapRel_extract {abi : SyscallAbi} {args : SyscallArgs} {mem : Memory}
    {os : LinuxOsState} {P : SyscallResult → Prop}
    (h : AsmCore.execMremapRel abi args mem os P) :
    ∃ r, P r ∧ ∀ (Q : SyscallResult → Prop), Q r → AsmCore.execMremapRel abi args mem os Q := by
  unfold AsmCore.execMremapRel at h ⊢; dsimp only at h ⊢
  by_cases h1 : (args.a3 != 0#64 && args.a3 != MREMAP_MAYMOVE) = true
  · rw [ite_of_pos h1] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_pos h1]; exact hQ⟩
  · rw [ite_of_neg h1] at h
    by_cases h2 : ((abi.untagAddr args.a0).toNat % PAGE_SIZE != 0 || args.a2.toNat == 0 ||
        !decide (args.a2.toNat ≤ abi.userVaLimit.toNat)) = true
    · rw [ite_of_pos h2] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_pos h2]; exact hQ⟩
    · rw [ite_of_neg h2] at h
      by_cases h3 : (args.a1.toNat == 0 || !decide (args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE)) = true
      · rw [ite_of_pos h3] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos h3]; exact hQ⟩
      · rw [ite_of_neg h3] at h
        rcases h with h | h
        · exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; exact Or.inl hQ⟩
        · let oldAddr := abi.untagAddr args.a0
          let oldAligned := pageAlignUp args.a1.toNat
          let newAligned := pageAlignUp args.a2.toNat
          by_cases h4 : (!decide (oldAddr.toNat + oldAligned ≤ abi.userVaLimit.toNat)) = true
          · rw [ite_of_pos h4] at h
            by_cases h4a : (!decide (oldAddr.toNat < abi.userVaLimit.toNat) || mem.canMap oldAddr PAGE_SIZE) = true
            · rw [ite_of_pos h4a] at h
              exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_pos h4, ite_of_pos h4a]; exact hQ⟩
            · rw [ite_of_neg h4a] at h
              by_cases h4b : (newAligned == oldAligned) = true
              · rw [ite_of_pos h4b] at h
                exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_pos h4, ite_of_neg h4a, ite_of_pos h4b]; exact hQ⟩
              · rw [ite_of_neg h4b] at h
                by_cases h4c : decide (newAligned < oldAligned) = true
                · rw [ite_of_pos h4c] at h
                  exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_pos h4, ite_of_neg h4a, ite_of_neg h4b, ite_of_pos h4c]; exact hQ⟩
                · rw [ite_of_neg h4c] at h
                  exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_pos h4, ite_of_neg h4a, ite_of_neg h4b, ite_of_neg h4c]; exact hQ⟩
          · rw [ite_of_neg h4] at h
            by_cases h5 : (!mem.allPerm (fun p => !p.frozen) oldAddr oldAligned) = true
            · rw [ite_of_pos h5] at h
              exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_pos h5]; exact hQ⟩
            · rw [ite_of_neg h5] at h
              by_cases h6 : mem.canMap oldAddr oldAligned = true
              · rw [ite_of_pos h6] at h
                exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_pos h6]; exact hQ⟩
              · rw [ite_of_neg h6] at h
                by_cases h7 : (!mem.allPerm (· == some Perm.rw) oldAddr oldAligned) = true
                · rw [ite_of_pos h7] at h
                  exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_pos h7]; exact hQ⟩
                · rw [ite_of_neg h7] at h
                  by_cases h8 : (!mem.allAnon oldAddr oldAligned) = true
                  · rw [ite_of_pos h8] at h
                    exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_pos h8]; exact hQ⟩
                  · rw [ite_of_neg h8] at h
                    rcases h with h | h
                    · exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; exact Or.inl hQ⟩
                    · by_cases hf0 : (args.a3 == 0#64) = true
                      · rw [ite_of_pos hf0] at h
                        by_cases hle : decide (newAligned ≤ oldAligned) = true
                        · rw [ite_of_pos hle] at h
                          exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_pos hle]; exact hQ⟩
                        · rw [ite_of_neg hle] at h
                          by_cases hfit : (!decide (oldAddr.toNat + newAligned ≤ abi.userVaLimit.toNat) ||
                              !mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned)) = true
                          · rw [ite_of_pos hfit] at h
                            exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_pos hfit]; exact hQ⟩
                          · rw [ite_of_neg hfit] at h
                            by_cases hrl : (os.rlimitAsExceeded (newAligned - oldAligned) ||
                                (!os.isStackByte oldAddr && os.rlimitDataExceeded (newAligned - oldAligned))) = true
                            · rw [ite_of_pos hrl] at h
                              exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_neg hfit, ite_of_pos hrl]; exact hQ⟩
                            · rw [ite_of_neg hrl] at h
                              by_cases hoom : (!decide (newAligned ≤ os.physMemAvail + oldAligned)) = true
                              · rw [ite_of_pos hoom] at h
                                exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_neg hfit, ite_of_neg hrl, ite_of_pos hoom]; exact hQ⟩
                              · rw [ite_of_neg hoom] at h
                                exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_neg hfit, ite_of_neg hrl, ite_of_neg hoom]; exact hQ⟩
                      · rw [ite_of_neg hf0] at h
                        by_cases hrl : (decide (oldAligned < newAligned) &&
                            (os.rlimitAsExceeded (newAligned - oldAligned) ||
                              (!os.isStackByte oldAddr && os.rlimitDataExceeded (newAligned - oldAligned)))) = true
                        · rw [ite_of_pos hrl] at h
                          exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_neg hf0, ite_of_pos hrl]; exact hQ⟩
                        · rw [ite_of_neg hrl] at h
                          rcases h with ⟨nb, hv, h⟩ | ⟨hno, h⟩
                          · exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_neg hf0, ite_of_neg hrl]; exact Or.inl ⟨nb, hv, hQ⟩⟩
                          · exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]; right; rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_neg hf0, ite_of_neg hrl]; exact Or.inr ⟨hno, hQ⟩⟩

private theorem execMmapRel_extract {abi : SyscallAbi} {args : SyscallArgs} {mem : Memory}
    {os : LinuxOsState} {P : SyscallResult → Prop}
    (h : AsmCore.execMmapRel abi args mem os P) :
    ∃ r, P r ∧ ∀ (Q : SyscallResult → Prop), Q r → AsmCore.execMmapRel abi args mem os Q := by
  unfold AsmCore.execMmapRel at h ⊢; dsimp only at h ⊢
  by_cases h1 : ((args.a2 != AsmCore.MMAP_PROT_RW && args.a2 != AsmCore.MMAP_PROT_NONE) ||
      (args.a3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON && args.a3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
        args.a3 != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) || args.a5 != 0#64) = true
  · rw [ite_of_pos h1] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_pos h1]; exact hQ⟩
  · rw [ite_of_neg h1] at h
    by_cases h2 : (args.a1.toNat == 0) = true
    · rw [ite_of_pos h2] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_pos h2]; exact hQ⟩
    · rw [ite_of_neg h2] at h
      by_cases hfix : (args.a3 == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
      · rw [ite_of_pos hfix] at h
        let size := pageAlignUp args.a1.toNat
        by_cases h3 : (args.a0.toNat % PAGE_SIZE != 0 || decide (args.a0.toNat < AsmCore.MMAP_MIN_ADDR) ||
            !decide (args.a0.toNat + size ≤ abi.userVaLimit.toNat)) = true
        · rw [ite_of_pos h3] at h
          exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos hfix, ite_of_pos h3]; exact hQ⟩
        · rw [ite_of_neg h3] at h
          by_cases h4 : (!mem.allPerm (fun p => !p.frozen) args.a0 size) = true
          · rw [ite_of_pos h4] at h
            exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos hfix, ite_of_neg h3, ite_of_pos h4]; exact hQ⟩
          · rw [ite_of_neg h4] at h
            exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos hfix, ite_of_neg h3, ite_of_neg h4]; exact hQ⟩
      · rw [ite_of_neg hfix] at h
        rcases h with ⟨base, hv, h⟩ | ⟨hno, h⟩
        · exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg hfix]; exact Or.inl ⟨base, hv, hQ⟩⟩
        · exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg hfix]; exact Or.inr ⟨hno, hQ⟩⟩

private theorem execClockGettimeRel_extract {abi : SyscallAbi} {args : SyscallArgs} {mem : Memory}
    {os : LinuxOsState} {P : SyscallResult → Prop}
    (h : AsmCore.execClockGettimeRel abi args mem os P) :
    ∃ r, P r ∧ ∀ (Q : SyscallResult → Prop), Q r → AsmCore.execClockGettimeRel abi args mem os Q := by
  unfold AsmCore.execClockGettimeRel at h ⊢; dsimp only at h ⊢
  by_cases h1 : (args.a0.truncate 32).toNat > 7
  · rw [ite_of_pos h1] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_pos h1]; exact hQ⟩
  · rw [ite_of_neg h1] at h
    by_cases h2 : (!mem.canWrite args.a1 16) = true
    · rw [ite_of_pos h2] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_pos h2]; exact hQ⟩
    · rw [ite_of_neg h2] at h
      rcases h with ⟨ts, h⟩
      exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2]; exact ⟨ts, hQ⟩⟩

private theorem execSchedGetaffinityRel_extract {abi : SyscallAbi} {args : SyscallArgs}
    {mem : Memory} {os : LinuxOsState} {P : SyscallResult → Prop}
    (h : AsmCore.execSchedGetaffinityRel abi args mem os P) :
    ∃ r, P r ∧ ∀ (Q : SyscallResult → Prop), Q r → AsmCore.execSchedGetaffinityRel abi args mem os Q := by
  unfold AsmCore.execSchedGetaffinityRel at h ⊢; dsimp only at h ⊢
  by_cases h1 : (((args.a1.truncate 32 * 8#32) == 0#32) || ((args.a1.truncate 32 &&& 7#32) != 0#32)) = true
  · rw [ite_of_pos h1] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_pos h1]; exact hQ⟩
  · rw [ite_of_neg h1] at h
    rcases h with ⟨nrCpuIds, hge1, hle8192, h⟩
    by_cases h2 : (args.a1.truncate 32 * 8#32).toNat < nrCpuIds
    · rw [ite_of_pos h2] at h
      exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1]; exact ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_pos h2]; exact hQ⟩⟩
    · rw [ite_of_neg h2] at h
      rcases h with h | h
      · exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1]; exact ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; exact Or.inl hQ⟩⟩
      · by_cases h3 : (args.a0.truncate 32).slt 0#32 = true
        · rw [ite_of_pos h3] at h
          exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1]; exact ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; right; rw [ite_of_pos h3]; exact hQ⟩⟩
        · rw [ite_of_neg h3] at h
          by_cases h4 : (args.a0.truncate 32 != 0#32 && args.a0.truncate 32 != 1#32) = true
          · rw [ite_of_pos h4] at h
            exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1]; exact ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; right; rw [ite_of_neg h3, ite_of_pos h4]; exact hQ⟩⟩
          · rw [ite_of_neg h4] at h
            rcases h with h | h
            · exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1]; exact ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; right; rw [ite_of_neg h3, ite_of_neg h4]; exact Or.inl hQ⟩⟩
            · let retlen := min (args.a1.truncate 32).toNat (((nrCpuIds + 63) / 64) * 8)
              by_cases h5 : (!decide (args.a2.toNat + retlen ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a2 retlen) = true
              · rw [ite_of_pos h5] at h
                by_cases h6 : (!decide (args.a2.toNat + retlen ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a2 1) = true
                · rw [ite_of_pos h6] at h
                  exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1]; exact ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; right; rw [ite_of_neg h3, ite_of_neg h4]; right; rw [ite_of_pos h5, ite_of_pos h6]; exact hQ⟩⟩
                · rw [ite_of_neg h6] at h
                  exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1]; exact ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; right; rw [ite_of_neg h3, ite_of_neg h4]; right; rw [ite_of_pos h5, ite_of_neg h6]; exact hQ⟩⟩
              · rw [ite_of_neg h5] at h
                rcases h with ⟨words, h⟩
                exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1]; exact ⟨nrCpuIds, hge1, hle8192, by rw [ite_of_neg h2]; right; rw [ite_of_neg h3, ite_of_neg h4]; right; rw [ite_of_neg h5]; exact ⟨words, hQ⟩⟩⟩

private theorem execGetrandomRel_extract {abi : SyscallAbi} {args : SyscallArgs} {mem : Memory}
    {os : LinuxOsState} {P : SyscallResult → Prop}
    (h : AsmCore.execGetrandomRel abi args mem os P) :
    ∃ r, P r ∧ ∀ (Q : SyscallResult → Prop), Q r → AsmCore.execGetrandomRel abi args mem os Q := by
  unfold AsmCore.execGetrandomRel at h ⊢; dsimp only at h ⊢
  by_cases h1 : (((args.a2.truncate 32) &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      ((args.a2.truncate 32) &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = true
  · rw [ite_of_pos h1] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_pos h1]; exact hQ⟩
  · rw [ite_of_neg h1] at h
    by_cases h2 : args.a1.toNat > MAX_RW_COUNT
    · rw [ite_of_pos h2] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_pos h2]; exact hQ⟩
    · rw [ite_of_neg h2] at h
      by_cases h3 : (args.a1 == 0#64) = true
      · rw [ite_of_pos h3] at h
        by_cases h4 : (!decide (args.a0.toNat ≤ abi.userVaLimit.toNat)) = true
        · rw [ite_of_pos h4] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos h3, ite_of_pos h4]; exact hQ⟩
        · rw [ite_of_neg h4] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos h3, ite_of_neg h4]; exact hQ⟩
      · rw [ite_of_neg h3] at h
        by_cases h4 : (!mem.canWrite args.a0 args.a1.toNat) = true
        · rw [ite_of_pos h4] at h
          by_cases h5 : (!mem.canWrite args.a0 1) = true
          · rw [ite_of_pos h5] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3, ite_of_pos h4, ite_of_pos h5]; exact hQ⟩
          · rw [ite_of_neg h5] at h; exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3, ite_of_pos h4, ite_of_neg h5]; exact hQ⟩
        · rw [ite_of_neg h4] at h
          rcases h with ⟨bytes, hlen, h⟩
          exact ⟨_, h, fun _ hQ => by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3, ite_of_neg h4]; exact ⟨bytes, hlen, hQ⟩⟩

/-- **Handler Register-Argument Sufficiency**: for every non-`.varTime` syscall number, the
    registers listed in `SameSyscallReadArgs` (together with `mem` and `os`) completely determine
    the exact `SyscallResult` relation of `Syscall.standard`. -/
theorem syscall_standard_determined_by_read_args {s₁ s₁' s₂ : State}
    (hmem : s₁.mem = s₂.mem)
    (hos : s₁.os = s₂.os)
    (hnr : s₁.readReg64 Reg.x8 = s₂.readReg64 Reg.x8)
    (hargs : SameSyscallReadArgs (s₁.readReg64 Reg.x8) s₁ s₂)
    (hstd₁ : Syscall.standard s₁ s₁') :
    ∃ r : SyscallResult, s₁' = applySyscallResult s₁ r ∧ Syscall.standard s₂ (applySyscallResult s₂ r) := by
  cases standard_to_case hstd₁ with
  | read hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_READ := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_READ, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execRead arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execRead arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; exact execRead_args_eq hargs.1 hargs.2.1 hargs.2.2 _ _
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execRead]; rw [heq])⟩
  | write hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_WRITE := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_WRITE, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execWrite arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execWrite arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; exact execWrite_args_eq hargs.1 hargs.2.1 hargs.2.2 _ _
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execWrite]; rw [heq])⟩
  | readv hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_READV := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_READV, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execReadv arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execReadv arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]
      unfold AsmCore.execReadv AsmCore.execRwvCommon
      rw [execRead_args_eq (args₁ := { arm64Args s₁ with a1 := 0#64, a2 := 0#64 })
            (args₂ := { arm64Args s₂ with a1 := 0#64, a2 := 0#64 }) hargs.1 rfl rfl]
      generalize AsmCore.execRead arm64Abi { arm64Args s₂ with a1 := 0#64, a2 := 0#64 } s₂.mem s₂.os = probe
      dsimp only [arm64Args]
      simp only [hargs.1, hargs.2.1, hargs.2.2]
      cases probe.status with
      | Running =>
        dsimp only
        by_cases h0 : (probe.ret.slt 0#64 && !(true && probe.ret == -AsmCore.EISDIR)) = true
        · rw [ite_of_pos h0, ite_of_pos h0]
        · rw [ite_of_neg h0, ite_of_neg h0]
          by_cases h2 : ((s₂.readReg64 Reg.x2).truncate 32).toNat > AsmCore.UIO_MAXIOV
          · rw [ite_of_pos h2, ite_of_pos h2]
          · rw [ite_of_neg h2, ite_of_neg h2]
            by_cases h3 : ((s₂.readReg64 Reg.x2).truncate 32).toNat = 0
            · rw [ite_of_pos h3, ite_of_pos h3]
            · rw [ite_of_neg h3, ite_of_neg h3]
              by_cases h4 : (s₂.readReg64 Reg.x1).toNat + 16 * ((s₂.readReg64 Reg.x2).truncate 32).toNat > arm64Abi.userVaLimit.toNat
              · rw [ite_of_pos h4, ite_of_pos h4]
              · rw [ite_of_neg h4, ite_of_neg h4]
                cases AsmCore.readIovecs s₂.mem s₂.os (s₂.readReg64 Reg.x1) ((s₂.readReg64 Reg.x2).truncate 32).toNat with
                | error _ => rfl
                | ok segs =>
                  dsimp only
                  by_cases h5 : (segs.map fun p => p.2.toNat).sum > MAX_RW_COUNT
                  · rw [ite_of_pos h5, ite_of_pos h5]
                  · rw [ite_of_neg h5, ite_of_neg h5]
                    by_cases h6 : (segs.any fun p => decide (p.1.toNat + p.2.toNat > arm64Abi.userVaLimit.toNat)) = true
                    · rw [ite_of_pos h6, ite_of_pos h6]
                    · rw [ite_of_neg h6, ite_of_neg h6]
                      by_cases h7 : (segs.map fun p => p.2.toNat).sum = 0
                      · rw [ite_of_pos h7, ite_of_pos h7]
                      · rw [ite_of_neg h7, ite_of_neg h7]
                        cases s₂.os.fs.fds (BitVec.zeroExtend 64 (BitVec.truncate 32 (s₂.readReg64 Reg.x0))) with
                        | none =>
                          dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
                          apply execIovLoop_args_eq (fun _ _ m os h0 h1 h2 => execRead_args_eq h0 h1 h2 m os)
                          rfl
                        | some desc =>
                          dsimp only
                          by_cases h8 : ((desc.kind == .localFile || (true && desc.kind == .localDir)) && decide (desc.offset + (segs.map fun p => p.2.toNat).sum > MAX_LFS_FILESIZE)) = true
                          · rw [ite_of_pos h8, ite_of_pos h8]
                          · rw [ite_of_neg h8, ite_of_neg h8]
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            apply execIovLoop_args_eq (fun _ _ m os h0 h1 h2 => execRead_args_eq h0 h1 h2 m os)
                            rfl
      | _ => rfl
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execReadv]; rw [heq])⟩
  | writev hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_WRITEV := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_WRITEV, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execWritev arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execWritev arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]
      unfold AsmCore.execWritev AsmCore.execRwvCommon
      rw [execWrite_args_eq (args₁ := { arm64Args s₁ with a1 := 0#64, a2 := 0#64 })
            (args₂ := { arm64Args s₂ with a1 := 0#64, a2 := 0#64 }) hargs.1 rfl rfl]
      generalize AsmCore.execWrite arm64Abi { arm64Args s₂ with a1 := 0#64, a2 := 0#64 } s₂.mem s₂.os = probe
      dsimp only [arm64Args]
      simp only [hargs.1, hargs.2.1, hargs.2.2]
      cases probe.status with
      | Running =>
        dsimp only
        by_cases h0 : (probe.ret.slt 0#64 && !(false && probe.ret == -AsmCore.EISDIR)) = true
        · rw [ite_of_pos h0, ite_of_pos h0]
        · rw [ite_of_neg h0, ite_of_neg h0]
          by_cases h2 : ((s₂.readReg64 Reg.x2).truncate 32).toNat > AsmCore.UIO_MAXIOV
          · rw [ite_of_pos h2, ite_of_pos h2]
          · rw [ite_of_neg h2, ite_of_neg h2]
            by_cases h3 : ((s₂.readReg64 Reg.x2).truncate 32).toNat = 0
            · rw [ite_of_pos h3, ite_of_pos h3]
            · rw [ite_of_neg h3, ite_of_neg h3]
              by_cases h4 : (s₂.readReg64 Reg.x1).toNat + 16 * ((s₂.readReg64 Reg.x2).truncate 32).toNat > arm64Abi.userVaLimit.toNat
              · rw [ite_of_pos h4, ite_of_pos h4]
              · rw [ite_of_neg h4, ite_of_neg h4]
                cases AsmCore.readIovecs s₂.mem s₂.os (s₂.readReg64 Reg.x1) ((s₂.readReg64 Reg.x2).truncate 32).toNat with
                | error _ => rfl
                | ok segs =>
                  dsimp only
                  by_cases h5 : (segs.map fun p => p.2.toNat).sum > MAX_RW_COUNT
                  · rw [ite_of_pos h5, ite_of_pos h5]
                  · rw [ite_of_neg h5, ite_of_neg h5]
                    by_cases h6 : (segs.any fun p => decide (p.1.toNat + p.2.toNat > arm64Abi.userVaLimit.toNat)) = true
                    · rw [ite_of_pos h6, ite_of_pos h6]
                    · rw [ite_of_neg h6, ite_of_neg h6]
                      by_cases h7 : (segs.map fun p => p.2.toNat).sum = 0
                      · rw [ite_of_pos h7, ite_of_pos h7]
                      · rw [ite_of_neg h7, ite_of_neg h7]
                        cases s₂.os.fs.fds (BitVec.zeroExtend 64 (BitVec.truncate 32 (s₂.readReg64 Reg.x0))) with
                        | none =>
                          dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                          cases s₂.os.rlimits.rlimFsize <;>
                            (apply execIovLoop_args_eq (fun _ _ m os h0 h1 h2 => execWrite_args_eq h0 h1 h2 m os); rfl)
                        | some desc =>
                          dsimp only
                          by_cases h8 : ((desc.kind == .localFile || (false && desc.kind == .localDir)) && decide (desc.offset + (segs.map fun p => p.2.toNat).sum > MAX_LFS_FILESIZE)) = true
                          · rw [ite_of_pos h8, ite_of_pos h8]
                          · rw [ite_of_neg h8, ite_of_neg h8]
                            simp only [Bool.not_false, ↓reduceIte]
                            cases s₂.os.rlimits.rlimFsize with
                            | none =>
                              apply execIovLoop_args_eq (fun _ _ m os h0 h1 h2 => execWrite_args_eq h0 h1 h2 m os); rfl
                            | some lim =>
                              dsimp only
                              by_cases hloc : (desc.kind == .localFile) = true
                              · rw [ite_of_pos hloc, ite_of_pos hloc]
                                by_cases hge : decide (s₂.os.fs.writePos desc ≥ lim) = true
                                · rw [ite_of_pos hge, ite_of_pos hge]
                                · rw [ite_of_neg hge, ite_of_neg hge]
                                  apply execIovLoop_args_eq (fun _ _ m os h0 h1 h2 => execWrite_args_eq h0 h1 h2 m os); rfl
                              · rw [ite_of_neg hloc, ite_of_neg hloc]
                                apply execIovLoop_args_eq (fun _ _ m os h0 h1 h2 => execWrite_args_eq h0 h1 h2 m os); rfl
      | _ => rfl
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execWritev]; rw [heq])⟩
  | exit hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_EXIT := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_EXIT, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execExit arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execExit arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execExit; simp only [hargs]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execExit]; rw [heq])⟩
  | exitGroup hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_EXIT_GROUP := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_EXIT_GROUP, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execExit arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execExit arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execExit; simp only [hargs]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execExit]; rw [heq])⟩
  | fcntl hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_FCNTL := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_FCNTL, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execFcntl arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execFcntl arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execFcntl; simp only [hargs.1, hargs.2.1, hargs.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execFcntl]; rw [heq])⟩
  | ioctl hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_IOCTL := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_IOCTL, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execIoctl arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execIoctl arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execIoctl; simp only [hargs.1, hargs.2.1, hargs.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execIoctl]; rw [heq])⟩
  | openat hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_OPENAT := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_OPENAT, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execOpenat arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execOpenat arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execOpenat; simp only [hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execOpenat]; rw [heq])⟩
  | close hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_CLOSE := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_CLOSE, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execClose arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execClose arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execClose; simp only [hargs]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execClose]; rw [heq])⟩
  | lseek hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_LSEEK := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_LSEEK, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execLseek arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execLseek arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execLseek; simp only [hargs.1, hargs.2.1, hargs.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execLseek]; rw [heq])⟩
  | pread64 hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_PREAD64 := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_PREAD64, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execPread64 arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execPread64 arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execPread64 AsmCore.execReadCommon
      simp only [hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execPread64]; rw [heq])⟩
  | fstat hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_FSTAT := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_FSTAT, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execFstat arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execFstat arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execFstat; simp only [hargs.1, hargs.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execFstat]; rw [heq])⟩
  | ppoll hnr1 _ =>
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp [SYS_PPOLL] at hargs
  | brk hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_BRK := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_BRK, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execBrk arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execBrk arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execBrk; simp only [hargs]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execBrk]; rw [heq])⟩
  | munmap hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_MUNMAP := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_MUNMAP, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execMunmap arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execMunmap arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execMunmap; simp only [hargs.1, hargs.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execMunmap]; rw [heq])⟩
  | mremap hnr1 h =>
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_MREMAP := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_MREMAP, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execMremapRel arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execMremapRel arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; funext P; unfold AsmCore.execMremapRel
      simp only [hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2]
    unfold execMremapRel at h; rw [heq] at h
    rcases execMremapRel_extract h with ⟨r, hr, hrel⟩
    exact ⟨r, hr, standard_of_find? hnr2 rfl (hrel _ rfl)⟩
  | mmap hnr1 h =>
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_MMAP := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_MMAP, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execMmapRel arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execMmapRel arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; funext P; unfold AsmCore.execMmapRel
      simp only [hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1, hargs.2.2.2.2]
    unfold execMmapRel at h; rw [heq] at h
    rcases execMmapRel_extract h with ⟨r, hr, hrel⟩
    exact ⟨r, hr, standard_of_find? hnr2 rfl (hrel _ rfl)⟩
  | mprotect hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_MPROTECT := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_MPROTECT, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execMprotect arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execMprotect arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execMprotect; simp only [hargs.1, hargs.2.1, hargs.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execMprotect]; rw [heq])⟩
  | madvise hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_MADVISE := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_MADVISE, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execMadvise arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execMadvise arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execMadvise; simp only [hargs.1, hargs.2.1, hargs.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execMadvise]; rw [heq])⟩
  | tkill hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_TKILL := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_TKILL, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execTkill arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execTkill arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execTkill; simp only [hargs.1, hargs.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execTkill]; rw [heq])⟩
  | tgkill hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_TGKILL := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_TGKILL, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execTgkill arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execTgkill arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execTgkill; simp only [hargs.1, hargs.2.1, hargs.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execTgkill]; rw [heq])⟩
  | sigaltstack hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_SIGALTSTACK := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_SIGALTSTACK, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execSigaltstack arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execSigaltstack arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execSigaltstack; simp only [hargs.1, hargs.2.1, hargs.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execSigaltstack]; rw [heq])⟩
  | rtSigaction hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_RT_SIGACTION := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_RT_SIGACTION, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execRtSigaction arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execRtSigaction arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execRtSigaction; simp only [hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execRtSigaction]; rw [heq])⟩
  | rtSigprocmask hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_RT_SIGPROCMASK, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execRtSigprocmask arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execRtSigprocmask arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execRtSigprocmask; simp only [hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2]
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execRtSigprocmask]; rw [heq])⟩
  | clockGettime hnr1 h =>
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_CLOCK_GETTIME := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_CLOCK_GETTIME, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execClockGettimeRel arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execClockGettimeRel arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; funext P; unfold AsmCore.execClockGettimeRel; simp only [hargs.1, hargs.2]
    unfold execClockGettimeRel at h; rw [heq] at h
    rcases execClockGettimeRel_extract h with ⟨r, hr, hrel⟩
    exact ⟨r, hr, standard_of_find? hnr2 rfl (hrel _ rfl)⟩
  | getrandom hnr1 h =>
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_GETRANDOM := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_GETRANDOM, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execGetrandomRel arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execGetrandomRel arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; funext P; unfold AsmCore.execGetrandomRel; simp only [hargs.1, hargs.2.1, hargs.2.2]
    unfold execGetrandomRel at h; rw [heq] at h
    rcases execGetrandomRel_extract h with ⟨r, hr, hrel⟩
    exact ⟨r, hr, standard_of_find? hnr2 rfl (hrel _ rfl)⟩
  | setTidAddress hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_SET_TID_ADDRESS := hnr.symm.trans hnr1
    have heq : AsmCore.execSetTidAddress arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execSetTidAddress arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execSetTidAddress; rfl
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execSetTidAddress]; rw [heq])⟩
  | futex hnr1 _ =>
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp [SYS_FUTEX] at hargs
  | schedGetaffinity hnr1 h =>
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_SCHED_GETAFFINITY := hnr.symm.trans hnr1
    rw [hnr1] at hargs; unfold SameSyscallReadArgs at hargs; simp only [SYS_SCHED_GETAFFINITY, BitVec.toNat_ofNat] at hargs
    have heq : AsmCore.execSchedGetaffinityRel arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execSchedGetaffinityRel arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; funext P; unfold AsmCore.execSchedGetaffinityRel; simp only [hargs.1, hargs.2.1, hargs.2.2]
    unfold execSchedGetaffinityRel at h; rw [heq] at h
    rcases execSchedGetaffinityRel_extract h with ⟨r, hr, hrel⟩
    exact ⟨r, hr, standard_of_find? hnr2 rfl (hrel _ rfl)⟩
  | getpid hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_GETPID := hnr.symm.trans hnr1
    have heq : AsmCore.execGetpid arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execGetpid arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execGetpid; rfl
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execGetpid]; rw [heq])⟩
  | gettid hnr1 h =>
    subst h
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_GETTID := hnr.symm.trans hnr1
    have heq : AsmCore.execGetpid arm64Abi (arm64Args s₁) s₁.mem s₁.os =
        AsmCore.execGetpid arm64Abi (arm64Args s₂) s₂.mem s₂.os := by
      rw [hmem, hos]; unfold AsmCore.execGetpid; rfl
    exact ⟨_, rfl, standard_of_find? hnr2 rfl (by dsimp only [SvcRel.ofFn, execGetpid]; rw [heq])⟩
  | unmodeled _ hnone _ =>
    exfalso
    have hmem_false : ∀ {n : Nat}, (s₁.readReg64 Reg.x8).toNat = n →
        (Syscall.standardTable.find? (·.1 == BitVec.ofNat 64 n)).isSome = true → False := by
      intro n hnat hn
      have heq : s₁.readReg64 Reg.x8 = BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq
        rw [hnat, BitVec.toNat_ofNat]
        have hlt : n < 2^64 := by rw [← hnat]; exact (s₁.readReg64 Reg.x8).isLt
        exact (Nat.mod_eq_of_lt hlt).symm
      rw [heq] at hnone; rw [hnone] at hn; cases hn
    unfold SameSyscallReadArgs at hargs
    split at hargs
    all_goals first | exact hargs | (rename_i hnat; exact hmem_false hnat (by decide))

/-- **Unconditional Register/Argument Completeness under `ctTraceEquiv`**: across all 32 modeled
    Linux syscalls (including `sigaltstack` `s.sp`), whenever `s₁` and `s₂` agree on `mem` and `os`
    and emit CT-equivalent `linuxSvcEffects`, every handler-read argument agrees and
    `Syscall.standard` admits the exact same `SyscallResult` on `s₂` as taken by `s₁`. -/
theorem syscall_standard_ctTraceEquiv_args_complete {s₁ s₁' s₂ s₂' : State}
    (hmem : s₁.mem = s₂.mem)
    (hos : s₁.os = s₂.os)
    (hstd₁ : Syscall.standard s₁ s₁')
    (hct : ctTraceEquiv (linuxSvcEffects s₁ s₁') (linuxSvcEffects s₂ s₂')) :
    s₁.readReg64 Reg.x8 = s₂.readReg64 Reg.x8 ∧
    s₁'.status = s₂'.status ∧
    (s₁'.status = .Running → s₁'.readReg64 Reg.x0 = s₂'.readReg64 Reg.x0) ∧
    SameSyscallReadArgs (s₁.readReg64 Reg.x8) s₁ s₂ ∧
    ∃ r : SyscallResult, s₁' = applySyscallResult s₁ r ∧ Syscall.standard s₂ (applySyscallResult s₂ r) := by
  have ⟨hnr, hst, hret, hargs⟩ := ctTraceEquiv_linuxSvcEffects_same_nr_status_ret_and_args hct
  exact ⟨hnr, hst, hret, hargs, syscall_standard_determined_by_read_args hmem hos hnr hargs hstd₁⟩

/-! ### 8.3 `AllocQuery` Outcome-Enabledness Sufficiency -/

private theorem applySyscallResult_matches_of_same_sr {s₁ s₂ : State} {r₁ r₂ : SyscallResult}
    {o : Specs.Dsl.AllocOutcome}
    (hrun₁ : s₁.status = .Running) (hrun₂ : s₂.status = .Running)
    (hm : o.Matches (applySyscallResult s₁ r₁))
    (hst : r₁.status = r₂.status) (hret : r₁.ret = r₂.ret) (hwr : r₁.writeRet = r₂.writeRet)
    (hwr_run : r₁.status = .Running → r₁.writeRet = true) :
    o.Matches (applySyscallResult s₂ r₂) := by
  cases o with
  | ret x0 =>
    rcases hm with ⟨hs1, hx1⟩
    rw [applySyscallResult_status_running hrun₁] at hs1
    have hwr1 : r₁.writeRet = true := hwr_run hs1
    have hwr2 : r₂.writeRet = true := hwr ▸ hwr1
    rw [applySyscallResult_readReg64_x0 hwr1] at hx1
    refine ⟨?_, ?_⟩
    · rw [applySyscallResult_status_running hrun₂, ← hst, hs1]
    · rw [applySyscallResult_readReg64_x0 hwr2, ← hret, hx1]
  | oom =>
    dsimp only [Specs.Dsl.AllocOutcome.Matches, applySyscallResult] at hm ⊢
    rw [hrun₁] at hm; rw [hrun₂, ← hst]; exact hm
  | trap =>
    rcases hm with ⟨msg, hm⟩
    refine ⟨msg, ?_⟩
    dsimp only [applySyscallResult] at hm ⊢
    rw [hrun₁] at hm; rw [hrun₂, ← hst]; exact hm

private theorem rlimitAsExceeded_eq_of_fields {os₁ os₂ : LinuxOsState}
    (hrlim : os₁.rlimits = os₂.rlimits) (htot : os₁.totalVm = os₂.totalVm) (n : Nat) :
    os₁.rlimitAsExceeded n = os₂.rlimitAsExceeded n := by
  simp only [AsmCore.LinuxOsState.rlimitAsExceeded, hrlim, htot]

private theorem rlimitDataExceeded_eq_of_fields {os₁ os₂ : LinuxOsState}
    (hrlim : os₁.rlimits = os₂.rlimits) (hdata : os₁.dataVm = os₂.dataVm) (n : Nat) :
    os₁.rlimitDataExceeded n = os₂.rlimitDataExceeded n := by
  simp only [AsmCore.LinuxOsState.rlimitDataExceeded, hrlim, hdata]

private theorem countDataRw_eq_of_samePerms_stack {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    {st₁ st₂ : BitVec 64 → Bool} (hst : ∀ a, st₁ a = st₂ a) (addr : BitVec 64) (n : Nat) :
    m₁.countDataRw st₁ addr n = m₂.countDataRw st₂ addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => simp only [AsmCore.Mem.countDataRw, hp.1 addr, hst addr, ih]

private theorem execMmapAt_matches_same {s₁ s₂ : State} {m₁ m₂ bm₁ bm₂ : Memory}
    {os₁ os₂ : LinuxOsState} {base : BitVec 64} {size : Nat} {prot : BitVec 64}
    {reclaimed oldMapped oldData : Nat} {o : Specs.Dsl.AllocOutcome}
    (hrun₁ : s₁.status = .Running) (hrun₂ : s₂.status = .Running)
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm)
    (hm : o.Matches (applySyscallResult s₁ (AsmCore.execMmapAt m₁ os₁ base size prot bm₁ reclaimed oldMapped oldData))) :
    o.Matches (applySyscallResult s₂ (AsmCore.execMmapAt m₂ os₂ base size prot bm₂ reclaimed oldMapped oldData)) := by
  unfold AsmCore.execMmapAt at hm ⊢
  rw [rlimitAsExceeded_eq_of_fields hrlim htot, rlimitDataExceeded_eq_of_fields hrlim hdata] at hm
  by_cases hp : (prot == AsmCore.MMAP_PROT_NONE) = true
  · rw [ite_of_pos hp] at hm ⊢
    by_cases hlim : (decide (oldMapped < size) && os₂.rlimitAsExceeded (size - oldMapped)) = true
    · rw [ite_of_pos hlim] at hm ⊢
      exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm rfl rfl rfl (fun _ => rfl)
    · rw [ite_of_neg hlim] at hm ⊢
      exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm rfl rfl rfl (fun _ => rfl)
  · rw [ite_of_neg hp] at hm ⊢
    by_cases hlim : ((decide (oldMapped < size) && os₂.rlimitAsExceeded (size - oldMapped)) ||
        (decide (oldData < size) && os₂.rlimitDataExceeded (size - oldData))) = true
    · rw [ite_of_pos hlim] at hm ⊢
      exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm rfl rfl rfl (fun _ => rfl)
    · rw [ite_of_neg hlim] at hm ⊢
      rw [hphys] at hm
      by_cases ho : (!decide (size ≤ os₂.physMemAvail + reclaimed)) = true
      · rw [ite_of_pos ho] at hm ⊢
        exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm rfl rfl rfl (fun h => by cases h)
      · rw [ite_of_neg ho] at hm ⊢
        exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm rfl rfl rfl (fun _ => rfl)

private theorem allocQuery_enabled_outcomes_dir {s₁ s₂ : State} {o : Specs.Dsl.AllocOutcome}
    (hrun₁ : s₁.status = .Running) (hrun₂ : s₂.status = .Running)
    (hp : SameVmPerms s₁.mem s₂.mem)
    (hphys : s₁.os.physMemAvail = s₂.os.physMemAvail)
    (hrlim : s₁.os.rlimits = s₂.os.rlimits)
    (htot : s₁.os.totalVm = s₂.os.totalVm)
    (hdata : s₁.os.dataVm = s₂.os.dataVm)
    (hstack : ∀ a, s₁.os.isStackByte a = s₂.os.isStackByte a)
    (hargs :
      (s₁.readReg64 Reg.x8 = SYS_MMAP ∧ s₂.readReg64 Reg.x8 = SYS_MMAP ∧
       s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧ s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
       s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 ∧ s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 ∧
       s₁.readReg64 Reg.x5 = s₂.readReg64 Reg.x5) ∨
      (s₁.readReg64 Reg.x8 = SYS_MREMAP ∧ s₂.readReg64 Reg.x8 = SYS_MREMAP ∧
       s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧ s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
       s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 ∧ s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3))
    (h : ∃ s₁', Syscall.standard s₁ s₁' ∧ o.Matches s₁') :
    ∃ s₂', Syscall.standard s₂ s₂' ∧ o.Matches s₂' := by
  rcases h with ⟨s₁', hstd₁, hm₁⟩
  rcases hargs with ⟨hnr₁, hnr₂, ha0, ha1, ha2, ha3, ha5⟩ | ⟨hnr₁, hnr₂, ha0, ha1, ha2, ha3⟩
  · -- SYS_MMAP
    have hrel₁ : execMmapRel s₁ s₁' := by
      simp only [Syscall.standard, Syscall.dispatch, hnr₁] at hstd₁
      exact hstd₁
    suffices hex : ∃ s₂', execMmapRel s₂ s₂' ∧ o.Matches s₂' by
      rcases hex with ⟨s₂', hrel₂, hm₂⟩
      exact ⟨s₂', standard_of_find? hnr₂ rfl hrel₂, hm₂⟩
    unfold execMmapRel AsmCore.execMmapRel at hrel₁ ⊢
    simp only [ha0, ha1, ha2, ha3, ha5] at hrel₁
    let len := (s₂.readReg64 Reg.x1).toNat
    let prot := s₂.readReg64 Reg.x2
    let flags := s₂.readReg64 Reg.x3
    by_cases h1 : ((prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE) ||
        (flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON && flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
          flags != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) || s₂.readReg64 Reg.x5 != 0#64) = true
    · rw [ite_of_pos h1] at hrel₁; subst hrel₁
      exact ⟨_, by rw [ite_of_pos h1], by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
    · rw [ite_of_neg h1] at hrel₁
      by_cases h2 : (len == 0) = true
      · rw [ite_of_pos h2] at hrel₁; subst hrel₁
        exact ⟨_, by rw [ite_of_neg h1, ite_of_pos h2], by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
      · rw [ite_of_neg h2] at hrel₁
        by_cases hfix : (flags == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
        · rw [ite_of_pos hfix] at hrel₁
          let addr := s₂.readReg64 Reg.x0
          let size := pageAlignUp len
          rw [allPerm_eq_of_samePerms hp.1, countRw_eq_of_samePerms hp.1,
              countPerm_eq_of_samePerms hp.1, countDataRw_eq_of_samePerms_stack hp.1 hstack] at hrel₁
          by_cases h3 : (addr.toNat % PAGE_SIZE != 0 || decide (addr.toNat < AsmCore.MMAP_MIN_ADDR) ||
              !decide (addr.toNat + size ≤ arm64Abi.userVaLimit.toNat)) = true
          · rw [ite_of_pos h3] at hrel₁; subst hrel₁
            exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos hfix, ite_of_pos h3],
              by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
          · rw [ite_of_neg h3] at hrel₁
            by_cases h4 : (!s₂.mem.allPerm (fun p => !p.frozen) addr size) = true
            · rw [ite_of_pos h4] at hrel₁; subst hrel₁
              exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos hfix, ite_of_neg h3, ite_of_pos h4],
                by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
            · rw [ite_of_neg h4] at hrel₁; subst hrel₁
              exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos hfix, ite_of_neg h3, ite_of_neg h4],
                by exact execMmapAt_matches_same hrun₁ hrun₂ hphys hrlim htot hdata hm₁⟩
        · rw [ite_of_neg hfix] at hrel₁
          rcases hrel₁ with ⟨base, hv, rfl⟩ | ⟨hno, rfl⟩
          · exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg hfix]; exact Or.inl ⟨base, (validMmapAddr_iff_of_samePerms hp.1).mp hv, rfl⟩,
              by exact execMmapAt_matches_same hrun₁ hrun₂ hphys hrlim htot hdata hm₁⟩
          · exact ⟨applySyscallResult s₂ (AsmCore.SyscallResult.oom s₂.mem s₂.os),
              by rw [ite_of_neg h1, ite_of_neg h2, ite_of_neg hfix]; exact Or.inr ⟨fun ⟨b, hv2⟩ => hno ⟨b, (validMmapAddr_iff_of_samePerms hp.1).mpr hv2⟩, rfl⟩,
              by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
  · -- SYS_MREMAP
    have hrel₁ : execMremapRel s₁ s₁' := by
      simp only [Syscall.standard, Syscall.dispatch, hnr₁] at hstd₁
      exact hstd₁
    suffices hex : ∃ s₂', execMremapRel s₂ s₂' ∧ o.Matches s₂' by
      rcases hex with ⟨s₂', hrel₂, hm₂⟩
      exact ⟨s₂', standard_of_find? hnr₂ rfl hrel₂, hm₂⟩
    unfold execMremapRel AsmCore.execMremapRel at hrel₁ ⊢
    simp only [ha0, ha1, ha2, ha3] at hrel₁
    let oldAddr := untaggedAddr (s₂.readReg64 Reg.x0)
    let oldLen := (s₂.readReg64 Reg.x1).toNat
    let newLen := (s₂.readReg64 Reg.x2).toNat
    let flags := s₂.readReg64 Reg.x3
    let oldAligned := pageAlignUp oldLen
    let newAligned := pageAlignUp newLen
    rw [canMap_eq_of_samePerms hp.1 oldAddr PAGE_SIZE,
        canMap_eq_of_samePerms hp.1 oldAddr oldAligned,
        allPerm_eq_of_samePerms hp.1 (fun p => !p.frozen),
        allPerm_eq_of_samePerms hp.1 (· == some Perm.rw),
        allAnon_eq_of_sameVmPerms hp] at hrel₁
    by_cases h1 : (flags != 0#64 && flags != MREMAP_MAYMOVE) = true
    · rw [ite_of_pos h1] at hrel₁; subst hrel₁
      exact ⟨_, by rw [ite_of_pos h1], by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
    · rw [ite_of_neg h1] at hrel₁
      by_cases h2 : (oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ arm64Abi.userVaLimit.toNat)) = true
      · rw [ite_of_pos h2] at hrel₁; subst hrel₁
        exact ⟨_, by rw [ite_of_neg h1, ite_of_pos h2], by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
      · rw [ite_of_neg h2] at hrel₁
        by_cases h3 : (oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE)) = true
        · rw [ite_of_pos h3] at hrel₁; subst hrel₁
          exact ⟨_, by rw [ite_of_neg h1, ite_of_neg h2, ite_of_pos h3], by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
        · rw [ite_of_neg h3] at hrel₁
          dsimp only [flags, oldAddr, oldLen, newLen] at h1 h2 h3
          simp only [ite_of_neg h1, ite_of_neg h2, ite_of_neg h3]
          rcases hrel₁ with rfl | hrel₁
          · exact ⟨_, Or.inl rfl, by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
          · by_cases h4 : (!decide (oldAddr.toNat + oldAligned ≤ arm64Abi.userVaLimit.toNat)) = true
            · rw [ite_of_pos h4] at hrel₁
              by_cases h4a : (!decide (oldAddr.toNat < arm64Abi.userVaLimit.toNat) || s₂.mem.canMap oldAddr PAGE_SIZE) = true
              · rw [ite_of_pos h4a] at hrel₁; subst hrel₁
                exact ⟨_, Or.inr (by rw [ite_of_pos h4, ite_of_pos h4a]), by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
              · rw [ite_of_neg h4a] at hrel₁
                by_cases h4b : (newAligned == oldAligned) = true
                · rw [ite_of_pos h4b] at hrel₁; subst hrel₁
                  exact ⟨_, Or.inr (by rw [ite_of_pos h4, ite_of_neg h4a, ite_of_pos h4b]), by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
                · rw [ite_of_neg h4b] at hrel₁
                  by_cases h4c : decide (newAligned < oldAligned) = true
                  · rw [ite_of_pos h4c] at hrel₁; subst hrel₁
                    exact ⟨_, Or.inr (by rw [ite_of_pos h4, ite_of_neg h4a, ite_of_neg h4b, ite_of_pos h4c]), by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
                  · rw [ite_of_neg h4c] at hrel₁; subst hrel₁
                    exact ⟨_, Or.inr (by rw [ite_of_pos h4, ite_of_neg h4a, ite_of_neg h4b, ite_of_neg h4c]), by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
            · rw [ite_of_neg h4] at hrel₁
              by_cases h5 : (!s₂.mem.allPerm (fun p => !p.frozen) oldAddr oldAligned) = true
              · rw [ite_of_pos h5] at hrel₁; subst hrel₁
                exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_pos h5]), by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
              · rw [ite_of_neg h5] at hrel₁
                by_cases h6 : s₂.mem.canMap oldAddr oldAligned = true
                · rw [ite_of_pos h6] at hrel₁; subst hrel₁
                  exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_pos h6]), by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
                · rw [ite_of_neg h6] at hrel₁
                  by_cases h7 : (!s₂.mem.allPerm (· == some Perm.rw) oldAddr oldAligned) = true
                  · rw [ite_of_pos h7] at hrel₁; subst hrel₁
                    exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_pos h7]), by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
                  · rw [ite_of_neg h7] at hrel₁
                    by_cases h8 : (!s₂.mem.allAnon oldAddr oldAligned) = true
                    · rw [ite_of_pos h8] at hrel₁; subst hrel₁
                      exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_pos h8]), by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
                    · rw [ite_of_neg h8] at hrel₁
                      rcases hrel₁ with rfl | hrel₁
                      · exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; exact Or.inl rfl),
                          by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
                      · by_cases hf0 : (flags == 0#64) = true
                        · rw [ite_of_pos hf0] at hrel₁
                          by_cases hle : decide (newAligned ≤ oldAligned) = true
                          · rw [ite_of_pos hle] at hrel₁; subst hrel₁
                            exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_pos hle]),
                              by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
                          · rw [ite_of_neg hle] at hrel₁
                            rw [canMap_eq_of_samePerms hp.1, hphys] at hrel₁
                            by_cases hfit : (!decide (oldAddr.toNat + newAligned ≤ arm64Abi.userVaLimit.toNat) ||
                                !s₂.mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned)) = true
                            · rw [ite_of_pos hfit] at hrel₁; subst hrel₁
                              exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_pos hfit]),
                                by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
                            · rw [ite_of_neg hfit] at hrel₁
                              rw [rlimitAsExceeded_eq_of_fields hrlim htot,
                                  rlimitDataExceeded_eq_of_fields hrlim hdata, hstack] at hrel₁
                              by_cases hrl : (s₂.os.rlimitAsExceeded (newAligned - oldAligned) ||
                                  (!s₂.os.isStackByte oldAddr && s₂.os.rlimitDataExceeded (newAligned - oldAligned))) = true
                              · rw [ite_of_pos hrl] at hrel₁; subst hrel₁
                                exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_neg hfit, ite_of_pos hrl]),
                                  by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
                              · rw [ite_of_neg hrl] at hrel₁
                                by_cases hoom : (!decide (newAligned ≤ s₂.os.physMemAvail + oldAligned)) = true
                                · rw [ite_of_pos hoom] at hrel₁; subst hrel₁
                                  exact ⟨applySyscallResult s₂ (AsmCore.SyscallResult.oom s₂.mem s₂.os),
                                    Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_neg hfit, ite_of_neg hrl, ite_of_pos hoom]),
                                    by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
                                · rw [ite_of_neg hoom] at hrel₁; subst hrel₁
                                  exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_pos hf0, ite_of_neg hle, ite_of_neg hfit, ite_of_neg hrl, ite_of_neg hoom]),
                                    by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
                        · rw [ite_of_neg hf0] at hrel₁
                          rw [rlimitAsExceeded_eq_of_fields hrlim htot,
                              rlimitDataExceeded_eq_of_fields hrlim hdata, hstack] at hrel₁
                          by_cases hrl : (decide (oldAligned < newAligned) &&
                              (s₂.os.rlimitAsExceeded (newAligned - oldAligned) ||
                                (!s₂.os.isStackByte oldAddr && s₂.os.rlimitDataExceeded (newAligned - oldAligned)))) = true
                          · rw [ite_of_pos hrl] at hrel₁; subst hrel₁
                            exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_neg hf0, ite_of_pos hrl]),
                              by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
                          · rw [ite_of_neg hrl] at hrel₁
                            have hu := unmapNonFrozen_samePerms hp.1 oldAddr oldAligned
                            rcases hrel₁ with ⟨nb, hv, hrel₁⟩ | ⟨hno, rfl⟩
                            · have hv2 : AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat (s₂.mem.unmapNonFrozen oldAddr oldAligned) nb newAligned :=
                                (validMmapAddr_iff_of_samePerms hu).mp hv
                              rw [hphys] at hrel₁
                              by_cases hoom : (!decide (newAligned ≤ s₂.os.physMemAvail + oldAligned)) = true
                              · rw [ite_of_pos hoom] at hrel₁; subst hrel₁
                                exact ⟨applySyscallResult s₂ (AsmCore.SyscallResult.oom s₂.mem s₂.os),
                                  Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_neg hf0, ite_of_neg hrl]; exact Or.inl ⟨nb, hv2, by rw [ite_of_pos hoom]⟩),
                                  by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun h => by cases h)⟩
                              · rw [ite_of_neg hoom] at hrel₁; subst hrel₁
                                exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_neg hf0, ite_of_neg hrl]; exact Or.inl ⟨nb, hv2, by rw [ite_of_neg hoom]⟩),
                                  by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩
                            · have hno2 : ¬ ∃ nb, AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat (s₂.mem.unmapNonFrozen oldAddr oldAligned) nb newAligned :=
                                fun ⟨nb, hv2⟩ => hno ⟨nb, (validMmapAddr_iff_of_samePerms hu).mpr hv2⟩
                              exact ⟨_, Or.inr (by rw [ite_of_neg h4, ite_of_neg h5, ite_of_neg h6, ite_of_neg h7, ite_of_neg h8]; right; rw [ite_of_neg hf0, ite_of_neg hrl]; exact Or.inr ⟨hno2, rfl⟩),
                                by exact applySyscallResult_matches_of_same_sr hrun₁ hrun₂ hm₁ rfl rfl rfl (fun _ => rfl)⟩

/-- **`AllocQuery` Outcome-Enabledness Sufficiency**: the set of `Specs.Dsl.AllocOutcome`s enabled
    by `Syscall.standard` at `SYS_MMAP` or `SYS_MREMAP` depends solely on `SameVmPerms`,
    `physMemAvail`, `rlimits`, `totalVm`, `dataVm`, `isStackByte`, and `(a0, a1, a2, a3, a5)` for
    `SYS_MMAP` (ignoring `a4`) or `(a0, a1, a2, a3)` for `SYS_MREMAP` (ignoring `a4` and `a5`). -/
theorem allocQuery_enabled_outcomes_sufficient {s₁ s₂ : State}
    (hrun₁ : s₁.status = .Running) (hrun₂ : s₂.status = .Running)
    (hp : SameVmPerms s₁.mem s₂.mem)
    (hphys : s₁.os.physMemAvail = s₂.os.physMemAvail)
    (hrlim : s₁.os.rlimits = s₂.os.rlimits)
    (htot : s₁.os.totalVm = s₂.os.totalVm)
    (hdata : s₁.os.dataVm = s₂.os.dataVm)
    (hstack : ∀ a, s₁.os.isStackByte a = s₂.os.isStackByte a)
    (hargs :
      (s₁.readReg64 Reg.x8 = SYS_MMAP ∧ s₂.readReg64 Reg.x8 = SYS_MMAP ∧
       s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧ s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
       s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 ∧ s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 ∧
       s₁.readReg64 Reg.x5 = s₂.readReg64 Reg.x5) ∨
      (s₁.readReg64 Reg.x8 = SYS_MREMAP ∧ s₂.readReg64 Reg.x8 = SYS_MREMAP ∧
       s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 ∧ s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 ∧
       s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 ∧ s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3)) :
    ∀ o : Specs.Dsl.AllocOutcome,
      (∃ s₁', Syscall.standard s₁ s₁' ∧ o.Matches s₁') ↔
      (∃ s₂', Syscall.standard s₂ s₂' ∧ o.Matches s₂') := by
  intro o
  have hp_sym : SameVmPerms s₂.mem s₁.mem :=
    ⟨⟨fun a => (hp.1.1 a).symm, fun a => (hp.1.2 a).symm⟩, fun a => (hp.2 a).symm⟩
  have hargs_sym :
      (s₂.readReg64 Reg.x8 = SYS_MMAP ∧ s₁.readReg64 Reg.x8 = SYS_MMAP ∧
       s₂.readReg64 Reg.x0 = s₁.readReg64 Reg.x0 ∧ s₂.readReg64 Reg.x1 = s₁.readReg64 Reg.x1 ∧
       s₂.readReg64 Reg.x2 = s₁.readReg64 Reg.x2 ∧ s₂.readReg64 Reg.x3 = s₁.readReg64 Reg.x3 ∧
       s₂.readReg64 Reg.x5 = s₁.readReg64 Reg.x5) ∨
      (s₂.readReg64 Reg.x8 = SYS_MREMAP ∧ s₁.readReg64 Reg.x8 = SYS_MREMAP ∧
       s₂.readReg64 Reg.x0 = s₁.readReg64 Reg.x0 ∧ s₂.readReg64 Reg.x1 = s₁.readReg64 Reg.x1 ∧
       s₂.readReg64 Reg.x2 = s₁.readReg64 Reg.x2 ∧ s₂.readReg64 Reg.x3 = s₁.readReg64 Reg.x3) := by
    rcases hargs with ⟨h1, h2, a0, a1, a2, a3, a5⟩ | ⟨h1, h2, a0, a1, a2, a3⟩
    · exact Or.inl ⟨h2, h1, a0.symm, a1.symm, a2.symm, a3.symm, a5.symm⟩
    · exact Or.inr ⟨h2, h1, a0.symm, a1.symm, a2.symm, a3.symm⟩
  exact ⟨allocQuery_enabled_outcomes_dir hrun₁ hrun₂ hp hphys hrlim htot hdata hstack hargs,
         allocQuery_enabled_outcomes_dir hrun₂ hrun₁ hp_sym hphys.symm hrlim.symm htot.symm hdata.symm
           (fun a => (hstack a).symm) hargs_sym⟩

/-! ### 8.4 Mechanized Audit Counterexamples -/

private theorem allPerm_of_forall {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → p (m.perm (addr + BitVec.ofNat 64 i)) = true) :
    m.allPerm p addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (fun i hi => ?_)⟩
    have h1 := h (i + 1) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have heq : (1 : Nat) + i = i + 1 := by omega
    rw [heq]; exact h1

private theorem allMetaReadable_of_forall {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.metaReadable (addr + BitVec.ofNat 64 i) = true) :
    m.allMetaReadable addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.allMetaReadable, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (fun i hi => ?_)⟩
    have h1 := h (i + 1) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have heq : (1 : Nat) + i = i + 1 := by omega
    rw [heq]; exact h1

private theorem allAnon_of_forall {m : Memory} {addr : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → m.isAnon (addr + BitVec.ofNat 64 i) = true) :
    m.allAnon addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    simp only [AsmCore.Mem.allAnon, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (fun i hi => ?_)⟩
    have h1 := h (i + 1) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have heq : (1 : Nat) + i = i + 1 := by omega
    rw [heq]; exact h1

private theorem canMap_false_of_head {m : Memory} {addr : BitVec 64} {n : Nat}
    (hn : n > 0) (hmapped : (m.perm addr).mapped = true) :
    m.canMap addr n = false := by
  cases n with
  | zero => omega
  | succ k => simp [AsmCore.Mem.canMap, AsmCore.Mem.allPerm, hmapped]

private theorem writeBytes_read8 (m : Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (i : Nat) (hi : i < bs.length) (hno : bs.length < 2 ^ 64) :
    (m.writeBytes base bs).read8 (base + BitVec.ofNat 64 i) = bs[i]'hi := by
  induction bs generalizing m base i with
  | nil => cases hi
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [AsmCore.Mem.writeBytes, BitVec.add_zero]
      have hout : ¬ InSpan (base + 1#64) rest.length base := by
        rintro ⟨j, hj, heq⟩
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
        have hb := base.isLt
        simp only [List.length_cons] at hno
        omega
      have hcell := writeBytes_cells_outside (m.write8 base b) (base + 1#64) base rest hout
      unfold AsmCore.Mem.read8
      rw [hcell]
      simp only [AsmCore.Mem.write8, ↓reduceIte]
      rfl
    | succ k =>
      simp only [AsmCore.Mem.writeBytes]
      have haddr : base + BitVec.ofNat 64 (k + 1) = (base + 1#64) + BitVec.ofNat 64 k := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [haddr]
      simp only [List.length_cons] at hi hno
      exact ih (m.write8 base b) (base + 1#64) k (by omega) (by omega)

/-- Lightweight anonymous read-write region `[base, base + len)` for concrete counterexamples. -/
private def pageRwMem (base : BitVec 64) (len : Nat) (bytes : BitVec 64 → BitVec 8 := fun _ => 0#8) : Memory :=
  ⟨fun a => if (a - base).toNat < len then some (some (Perm.rw, {}), bytes a) else none⟩

private theorem pageRwMem_perm (base a : BitVec 64) (len : Nat) (bytes : BitVec 64 → BitVec 8) :
    (pageRwMem base len bytes).perm a = if (a - base).toNat < len then some Perm.rw else none := by
  unfold pageRwMem AsmCore.Mem.perm; dsimp only
  by_cases hc : (a - base).toNat < len
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]

private theorem pageRwMem_metaReadable (base a : BitVec 64) (len : Nat) (bytes : BitVec 64 → BitVec 8) :
    (pageRwMem base len bytes).metaReadable a = true := by
  unfold pageRwMem AsmCore.Mem.metaReadable; dsimp only
  by_cases hc : (a - base).toNat < len
  · simp only [hc, ↓reduceIte]; rfl
  · simp only [hc, ↓reduceIte]

private theorem pageRwMem_isAnon (base a : BitVec 64) (len : Nat) (bytes : BitVec 64 → BitVec 8) :
    (pageRwMem base len bytes).isAnon a = decide ((a - base).toNat < len) := by
  unfold pageRwMem AsmCore.Mem.isAnon; dsimp only
  by_cases hc : (a - base).toNat < len
  · simp only [hc, ↓reduceIte, decide_true]
  · simp only [hc, ↓reduceIte, decide_false]

private theorem perm_unmapNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.unmapNonFrozen base len).perm a =
    if (decide ((a - base).toNat < len) && !(m.perm a).frozen) = true then none else m.perm a := by
  have hcells : (m.unmapNonFrozen base len).cells a =
      if (decide ((a - base).toNat < len) && !(m.perm a).frozen) = true then none else m.cells a := rfl
  by_cases hc : (decide ((a - base).toNat < len) && !(m.perm a).frozen) = true
  · rw [ite_of_pos hc] at hcells ⊢
    unfold AsmCore.Mem.perm; rw [hcells]
  · rw [ite_of_neg hc] at hcells ⊢
    unfold AsmCore.Mem.perm; rw [hcells]

private theorem sub_add_ofNat_toNat (base : BitVec 64) {i : Nat} (hi : i < 2 ^ 64) :
    (base + BitVec.ofNat 64 i - base).toNat = i := by
  have heq : base + BitVec.ofNat 64 i - base = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := base.isLt
    omega
  rw [heq]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

/-- Regression witness (`sigaltstack`, `nr = 132`): `Arm64.linuxSvcEffects` includes `s.sp` in
    `.svcObs`, so two states differing in `s.sp` (which produce `SS_ONSTACK` vs `0#32` in
    `uoss + 8`) are distinguished by `ctTraceEquiv`. -/
theorem sigaltstack_exposes_sp :
    ∃ s₁ s₂ s₁' s₂' : State,
      s₁.status = .Running ∧ s₂.status = .Running ∧
      s₁.regs = s₂.regs ∧ s₁.mem = s₂.mem ∧ s₁.os = s₂.os ∧
      s₁.readReg64 Reg.x8 = SYS_SIGALTSTACK ∧
      Syscall.standard s₁ s₁' ∧ Syscall.standard s₂ s₂' ∧
      s₁'.mem.read32 (0x10000#64 + 8#64) = AsmCore.SS_ONSTACK ∧
      s₂'.mem.read32 (0x10000#64 + 8#64) = 0#32 ∧
      ¬ ctTraceEquiv (linuxSvcEffects s₁ s₁') (linuxSvcEffects s₂ s₂') := by
  let m : Memory := pageRwMem 0x10000#64 24
  let os : LinuxOsState := { sigAltStack := { sp := 0x2000#64, size := 0x2000#64, ssFlags := 0#32 } }
  let rf : RegFile := ((RegFile.empty.write 8#5 SYS_SIGALTSTACK).write 0#5 0#64).write 1#5 0x10000#64
  let s₁ : State := { regs := rf, sp := 0x3000#64, mem := m, status := .Running, os := os }
  let s₂ : State := { regs := rf, sp := 0x8000#64, mem := m, status := .Running, os := os }
  have hcw : m.canWrite 0x10000#64 24 = true := by
    unfold AsmCore.Mem.canWrite
    apply allPerm_of_forall
    intro i hi
    rw [pageRwMem_perm, sub_add_ofNat_toNat 0x10000#64 (by omega)]
    simp [hi, Perm.rw]
  have hr1 : AsmCore.execSigaltstack arm64Abi (arm64Args s₁) s₁.mem s₁.os =
      AsmCore.SyscallResult.retVal (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x3000#64)) os 0#64 := by
    unfold AsmCore.execSigaltstack
    have h0 : s₁.readReg64 Reg.x0 = 0#64 := rfl
    have h1 : s₁.readReg64 Reg.x1 = 0x10000#64 := rfl
    have hsp : s₁.sp = 0x3000#64 := rfl
    dsimp only [arm64Args]
    simp only [h0, h1, hsp]
    change (if false = true then _ else if false = true then _ else if false = true then _ else
      if false = true then _ else if false = true then _ else
      if (0x10000#64 == 0#64) = true then _ else
      if (!decide ((0x10000#64 : BitVec 64).toNat + 24 ≤ 2 ^ 64) || !m.canWrite 0x10000#64 24) = true then _ else
      AsmCore.SyscallResult.retVal (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x3000#64)) os 0#64) = _
    rw [hcw]; rfl
  have hr2 : AsmCore.execSigaltstack arm64Abi (arm64Args s₂) s₂.mem s₂.os =
      AsmCore.SyscallResult.retVal (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x8000#64)) os 0#64 := by
    unfold AsmCore.execSigaltstack
    have h0 : s₂.readReg64 Reg.x0 = 0#64 := rfl
    have h1 : s₂.readReg64 Reg.x1 = 0x10000#64 := rfl
    have hsp : s₂.sp = 0x8000#64 := rfl
    dsimp only [arm64Args]
    simp only [h0, h1, hsp]
    change (if false = true then _ else if false = true then _ else if false = true then _ else
      if false = true then _ else if false = true then _ else
      if (0x10000#64 == 0#64) = true then _ else
      if (!decide ((0x10000#64 : BitVec 64).toNat + 24 ≤ 2 ^ 64) || !m.canWrite 0x10000#64 24) = true then _ else
      AsmCore.SyscallResult.retVal (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x8000#64)) os 0#64) = _
    rw [hcw]; rfl
  let s₁' := execSigaltstack s₁
  let s₂' := execSigaltstack s₂
  have hs1' : s₁' = applySyscallResult s₁ (AsmCore.SyscallResult.retVal (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x3000#64)) os 0#64) := by
    dsimp only [s₁', execSigaltstack]; rw [hr1]
  have hs2' : s₂' = applySyscallResult s₂ (AsmCore.SyscallResult.retVal (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x8000#64)) os 0#64) := by
    dsimp only [s₂', execSigaltstack]; rw [hr2]
  have heff1 : linuxSvcEffects s₁ s₁' = [.svcObs SYS_SIGALTSTACK [0#64, 0x10000#64, 0x3000#64, 0#64], .memWrite 0x10000#64 24] := by
    rw [hs1']; rfl
  have heff2 : linuxSvcEffects s₂ s₂' = [.svcObs SYS_SIGALTSTACK [0#64, 0x10000#64, 0x8000#64, 0#64], .memWrite 0x10000#64 24] := by
    rw [hs2']; rfl
  have hobs1 : s₁'.mem.read32 (0x10000#64 + 8#64) = AsmCore.SS_ONSTACK := by
    rw [hs1']; dsimp only [applySyscallResult, AsmCore.SyscallResult.retVal, AsmCore.Mem.read32]
    have h8  : (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x3000#64)).read8 (0x10000#64 + 8#64 + 0#64) = (os.sigAltStack.toBytes 0x3000#64)[8]'(by decide) :=
      writeBytes_read8 m 0x10000#64 _ 8 (by decide) (by decide)
    have h9  : (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x3000#64)).read8 (0x10000#64 + 8#64 + 1#64) = (os.sigAltStack.toBytes 0x3000#64)[9]'(by decide) :=
      writeBytes_read8 m 0x10000#64 _ 9 (by decide) (by decide)
    have h10 : (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x3000#64)).read8 (0x10000#64 + 8#64 + 2#64) = (os.sigAltStack.toBytes 0x3000#64)[10]'(by decide) :=
      writeBytes_read8 m 0x10000#64 _ 10 (by decide) (by decide)
    have h11 : (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x3000#64)).read8 (0x10000#64 + 8#64 + 3#64) = (os.sigAltStack.toBytes 0x3000#64)[11]'(by decide) :=
      writeBytes_read8 m 0x10000#64 _ 11 (by decide) (by decide)
    rw [h8, h9, h10, h11]; decide
  have hobs2 : s₂'.mem.read32 (0x10000#64 + 8#64) = 0#32 := by
    rw [hs2']; dsimp only [applySyscallResult, AsmCore.SyscallResult.retVal, AsmCore.Mem.read32]
    have h8  : (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x8000#64)).read8 (0x10000#64 + 8#64 + 0#64) = (os.sigAltStack.toBytes 0x8000#64)[8]'(by decide) :=
      writeBytes_read8 m 0x10000#64 _ 8 (by decide) (by decide)
    have h9  : (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x8000#64)).read8 (0x10000#64 + 8#64 + 1#64) = (os.sigAltStack.toBytes 0x8000#64)[9]'(by decide) :=
      writeBytes_read8 m 0x10000#64 _ 9 (by decide) (by decide)
    have h10 : (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x8000#64)).read8 (0x10000#64 + 8#64 + 2#64) = (os.sigAltStack.toBytes 0x8000#64)[10]'(by decide) :=
      writeBytes_read8 m 0x10000#64 _ 10 (by decide) (by decide)
    have h11 : (m.writeBytes 0x10000#64 (os.sigAltStack.toBytes 0x8000#64)).read8 (0x10000#64 + 8#64 + 3#64) = (os.sigAltStack.toBytes 0x8000#64)[11]'(by decide) :=
      writeBytes_read8 m 0x10000#64 _ 11 (by decide) (by decide)
    rw [h8, h9, h10, h11]; decide
  refine ⟨s₁, s₂, s₁', s₂', rfl, rfl, rfl, rfl, rfl, rfl,
    standard_of_find? (nr := SYS_SIGALTSTACK) rfl rfl rfl,
    standard_of_find? (nr := SYS_SIGALTSTACK) rfl rfl rfl,
    hobs1, hobs2, ?_⟩
  intro hct
  rw [heff1, heff2] at hct
  have hvs := ((ctEffectEquiv_svcObs_iff _ _ _ _).mp ((ctTraceEquiv_cons_iff _ _ _ _).mp hct).1).2
  simp at hvs

/-- Regression witness (`Specs.Dsl.AllocQuery` masks unused `X4`/`X5` on non-fixed `SYS_MREMAP`):
    two `mremap` calls with `flags = MREMAP_MAYMOVE` differing in `X4` and `X5` produce the exact
    same `AllocQuery` and CT-equivalent `linuxSvcEffects` for identical outcomes. -/
theorem allocQuery_mremap_masks_unused_x4_x5 :
    let os : LinuxOsState := { physMemAvail := 8192 }
    let rfBase : RegFile :=
      ((((RegFile.empty.write 8#5 SYS_MREMAP).write 0#5 0x10000#64).write 1#5 4096#64).write 2#5 4096#64).write 3#5 MREMAP_MAYMOVE
    let s₁ : State := { regs := (rfBase.write 4#5 0#64).write 5#5 0#64, mem := Mem.empty, status := .Running, os := os }
    let s₂ : State := { regs := (rfBase.write 4#5 0xaa#64).write 5#5 0xbb#64, mem := Mem.empty, status := .Running, os := os }
    Specs.Dsl.AllocQuery.ofState [] s₁ = Specs.Dsl.AllocQuery.ofState [] s₂ ∧
    linuxSvcEffects s₁ s₁ = linuxSvcEffects s₂ s₂ := by
  intro os rfBase s₁ s₂
  refine ⟨?_, ?_⟩
  · dsimp only [Specs.Dsl.AllocQuery.ofState]
    have hnr1 : s₁.readReg64 Reg.x8 = SYS_MREMAP := rfl
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_MREMAP := rfl
    have ha01 : s₁.readReg64 Reg.x0 = 0x10000#64 := rfl
    have ha02 : s₂.readReg64 Reg.x0 = 0x10000#64 := rfl
    have ha11 : s₁.readReg64 Reg.x1 = 4096#64 := rfl
    have ha12 : s₂.readReg64 Reg.x1 = 4096#64 := rfl
    have ha21 : s₁.readReg64 Reg.x2 = 4096#64 := rfl
    have ha22 : s₂.readReg64 Reg.x2 = 4096#64 := rfl
    have ha31 : s₁.readReg64 Reg.x3 = MREMAP_MAYMOVE := rfl
    have ha32 : s₂.readReg64 Reg.x3 = MREMAP_MAYMOVE := rfl
    have h4a : ((SYS_MREMAP == SYS_MMAP && (MREMAP_MAYMOVE &&& 0x20#64) == 0#64) ||
                (SYS_MREMAP == SYS_MREMAP && (MREMAP_MAYMOVE &&& 2#64) != 0#64)) = false := by decide
    have h5a : (SYS_MREMAP == SYS_MMAP) = false := by decide
    simp only [hnr1, hnr2, ha01, ha02, ha11, ha12, ha21, ha22, ha31, ha32]
    rw [h4a, h5a]; rfl
  · decide

/-- Regression witness (unused `X4` masked on anonymous `SYS_MMAP` in both `AllocQuery` and
    `.svcObs`): two anonymous `mmap` calls differing only in `X4` produce identical `AllocQuery`s
    and CT-equivalent `linuxSvcEffects` when taking the same placement `0x20000#64`. -/
theorem allocQuery_and_svcObs_mask_unused_x4_anon_mmap :
    ∃ s₁ s₂ s₁' s₂' : State,
      s₁.status = .Running ∧ s₂.status = .Running ∧
      s₁.mem = s₂.mem ∧ s₁.os = s₂.os ∧
      s₁.readReg64 Reg.x8 = SYS_MMAP ∧ s₂.readReg64 Reg.x8 = SYS_MMAP ∧
      s₁.readReg64 Reg.x4 = 0#64 ∧ s₂.readReg64 Reg.x4 = 1#64 ∧
      Specs.Dsl.AllocQuery.ofState [] s₁ = Specs.Dsl.AllocQuery.ofState [] s₂ ∧
      Syscall.standard s₁ s₁' ∧ Syscall.standard s₂ s₂' ∧
      ctTraceEquiv (linuxSvcEffects s₁ s₁') (linuxSvcEffects s₂ s₂') := by
  let os : LinuxOsState := { physMemAvail := 8192 }
  let rfBase : RegFile :=
    ((((RegFile.empty.write 8#5 SYS_MMAP).write 0#5 0#64).write 1#5 4096#64).write 2#5 AsmCore.MMAP_PROT_RW).write 3#5 AsmCore.MMAP_FLAGS_PRIVATE_ANON
  let s₁ : State := { regs := rfBase.write 4#5 0#64, mem := Mem.empty, status := .Running, os := os }
  let s₂ : State := { regs := rfBase.write 4#5 1#64, mem := Mem.empty, status := .Running, os := os }
  have hv : AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat Mem.empty 0x20000#64 4096 := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    unfold AsmCore.Mem.canMap; apply allPerm_of_forall; intro _ _; rfl
  let r := AsmCore.execMmapAt Mem.empty os 0x20000#64 4096 AsmCore.MMAP_PROT_RW
  let s₁' := applySyscallResult s₁ r
  let s₂' := applySyscallResult s₂ r
  refine ⟨s₁, s₂, s₁', s₂', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [Specs.Dsl.AllocQuery.ofState]
    have hnr1 : s₁.readReg64 Reg.x8 = SYS_MMAP := rfl
    have hnr2 : s₂.readReg64 Reg.x8 = SYS_MMAP := rfl
    have ha01 : s₁.readReg64 Reg.x0 = 0#64 := rfl
    have ha02 : s₂.readReg64 Reg.x0 = 0#64 := rfl
    have ha11 : s₁.readReg64 Reg.x1 = 4096#64 := rfl
    have ha12 : s₂.readReg64 Reg.x1 = 4096#64 := rfl
    have ha21 : s₁.readReg64 Reg.x2 = AsmCore.MMAP_PROT_RW := rfl
    have ha22 : s₂.readReg64 Reg.x2 = AsmCore.MMAP_PROT_RW := rfl
    have ha31 : s₁.readReg64 Reg.x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON := rfl
    have ha32 : s₂.readReg64 Reg.x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON := rfl
    have ha51 : s₁.readReg64 Reg.x5 = 0#64 := rfl
    have ha52 : s₂.readReg64 Reg.x5 = 0#64 := rfl
    have h4a : ((SYS_MMAP == SYS_MMAP && (AsmCore.MMAP_FLAGS_PRIVATE_ANON &&& 0x20#64) == 0#64) ||
                (SYS_MMAP == SYS_MREMAP && (AsmCore.MMAP_FLAGS_PRIVATE_ANON &&& 2#64) != 0#64)) = false := by decide
    simp only [hnr1, hnr2, ha01, ha02, ha11, ha12, ha21, ha22, ha31, ha32, ha51, ha52, h4a,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  · exact standard_of_find? (nr := SYS_MMAP) rfl rfl (by
      unfold execMmapRel AsmCore.execMmapRel
      have h1 : s₁.readReg64 Reg.x1 = 4096#64 := rfl
      have h2 : s₁.readReg64 Reg.x2 = AsmCore.MMAP_PROT_RW := rfl
      have h3 : s₁.readReg64 Reg.x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON := rfl
      have h5 : s₁.readReg64 Reg.x5 = 0#64 := rfl
      have hpa : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
      simp only [h1, h2, h3, h5, hpa]
      have hc1 : ¬ ((AsmCore.MMAP_PROT_RW != AsmCore.MMAP_PROT_RW && AsmCore.MMAP_PROT_RW != AsmCore.MMAP_PROT_NONE) ||
          (AsmCore.MMAP_FLAGS_PRIVATE_ANON != AsmCore.MMAP_FLAGS_PRIVATE_ANON &&
            AsmCore.MMAP_FLAGS_PRIVATE_ANON != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
            AsmCore.MMAP_FLAGS_PRIVATE_ANON != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) || (0#64 : BitVec 64) != 0#64) = true := by decide
      have hc2 : ¬ ((4096#64 : BitVec 64).toNat == 0) = true := by decide
      have hc3 : ¬ (AsmCore.MMAP_FLAGS_PRIVATE_ANON == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) = true := by decide
      rw [ite_of_neg hc1, ite_of_neg hc2, ite_of_neg hc3]
      left; exact ⟨0x20000#64, hv, rfl⟩)
  · exact standard_of_find? (nr := SYS_MMAP) rfl rfl (by
      unfold execMmapRel AsmCore.execMmapRel
      have h1 : s₂.readReg64 Reg.x1 = 4096#64 := rfl
      have h2 : s₂.readReg64 Reg.x2 = AsmCore.MMAP_PROT_RW := rfl
      have h3 : s₂.readReg64 Reg.x3 = AsmCore.MMAP_FLAGS_PRIVATE_ANON := rfl
      have h5 : s₂.readReg64 Reg.x5 = 0#64 := rfl
      have hpa : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
      simp only [h1, h2, h3, h5, hpa]
      have hc1 : ¬ ((AsmCore.MMAP_PROT_RW != AsmCore.MMAP_PROT_RW && AsmCore.MMAP_PROT_RW != AsmCore.MMAP_PROT_NONE) ||
          (AsmCore.MMAP_FLAGS_PRIVATE_ANON != AsmCore.MMAP_FLAGS_PRIVATE_ANON &&
            AsmCore.MMAP_FLAGS_PRIVATE_ANON != AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK &&
            AsmCore.MMAP_FLAGS_PRIVATE_ANON != AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) || (0#64 : BitVec 64) != 0#64) = true := by decide
      have hc2 : ¬ ((4096#64 : BitVec 64).toNat == 0) = true := by decide
      have hc3 : ¬ (AsmCore.MMAP_FLAGS_PRIVATE_ANON == AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED) = true := by decide
      rw [ite_of_neg hc1, ite_of_neg hc2, ite_of_neg hc3]
      left; exact ⟨0x20000#64, hv, rfl⟩)
  · exact ⟨[.svcObs SYS_MMAP [0#64, 4096#64, AsmCore.MMAP_PROT_RW, AsmCore.MMAP_FLAGS_PRIVATE_ANON, 0#64, 0#64, 0x20000#64]],
      by decide, by decide⟩

/-- Regression witness (`sigaltstack` reads 4-byte `ss_flags` without padding bytes):
    two states differing only in `struct stack_t` padding byte `+12` have identical kernel behavior
    and satisfy `ctTraceEquiv`. -/
theorem sigaltstack_ignores_padding_bytes :
    ∃ s₁ s₂ : State,
      s₁.status = .Running ∧ s₂.status = .Running ∧
      s₁.regs = s₂.regs ∧ s₁.sp = s₂.sp ∧ s₁.os = s₂.os ∧
      s₁.readReg64 Reg.x8 = SYS_SIGALTSTACK ∧
      Syscall.standard s₁ (execSigaltstack s₁) ∧
      Syscall.standard s₂ (execSigaltstack s₂) ∧
      SameNonMem (execSigaltstack s₁) (execSigaltstack s₂) ∧
      ctTraceEquiv (linuxSvcEffects s₁ (execSigaltstack s₁)) (linuxSvcEffects s₂ (execSigaltstack s₂)) := by
  let b1 : BitVec 64 → BitVec 8 := fun a => if a = 0x10000#64 + 8#64 then 2#8 else 0#8
  let b2 : BitVec 64 → BitVec 8 := fun a =>
    if a = 0x10000#64 + 8#64 then 2#8 else if a = 0x10000#64 + 12#64 then 1#8 else 0#8
  let m₁ : Memory := pageRwMem 0x10000#64 24 b1
  let m₂ : Memory := pageRwMem 0x10000#64 24 b2
  let rf : RegFile := ((RegFile.empty.write 8#5 SYS_SIGALTSTACK).write 0#5 0x10000#64).write 1#5 0#64
  let s₁ : State := { regs := rf, mem := m₁, status := .Running, os := {} }
  let s₂ : State := { regs := rf, mem := m₂, status := .Running, os := {} }
  have hallr₁ : m₁.allPerm (·.r) 0x10000#64 24 = true := by
    apply allPerm_of_forall; intro i hi
    rw [pageRwMem_perm, sub_add_ofNat_toNat 0x10000#64 (by omega)]; simp [hi, Perm.rw]
  have hallr₂ : m₂.allPerm (·.r) 0x10000#64 24 = true := by
    apply allPerm_of_forall; intro i hi
    rw [pageRwMem_perm, sub_add_ofNat_toNat 0x10000#64 (by omega)]; simp [hi, Perm.rw]
  have hcr₁ : m₁.canRead 0x10000#64 24 = true := by
    unfold AsmCore.Mem.canRead
    rw [hallr₁, allMetaReadable_of_forall (fun i _ => pageRwMem_metaReadable _ _ _ _)]; rfl
  have hcr₂ : m₂.canRead 0x10000#64 24 = true := by
    unfold AsmCore.Mem.canRead
    rw [hallr₂, allMetaReadable_of_forall (fun i _ => pageRwMem_metaReadable _ _ _ _)]; rfl
  have hr1 : AsmCore.execSigaltstack arm64Abi (arm64Args s₁) s₁.mem s₁.os =
      AsmCore.SyscallResult.retVal m₁ (({} : LinuxOsState).setSigAltStack { sp := 0#64, size := 0#64, ssFlags := 2#32 }) 0#64 := by
    unfold AsmCore.execSigaltstack
    have hsp : m₁.read64 0x10000#64 = 0#64 := by decide
    have hfl : m₁.read32 (0x10000#64 + 8#64) = 2#32 := by decide
    have hsz : m₁.read64 (0x10000#64 + 16#64) = 0#64 := by decide
    dsimp only [arm64Args]
    change (if (0x10000#64 != 0#64 && (!decide ((0x10000#64 : BitVec 64).toNat + 24 ≤ 2 ^ 64) || !m₁.allPerm (·.r) 0x10000#64 24)) = true then _
      else if (0x10000#64 != 0#64 && !m₁.canRead 0x10000#64 24) = true then _
      else if (0x10000#64 != 0#64 && ({} : LinuxOsState).sigAltStack.onSigStack 0#64) = true then _
      else if (0x10000#64 != 0#64 && (m₁.read32 (0x10000#64 + 8#64) &&& ~~~AsmCore.SS_AUTODISARM) != AsmCore.SS_DISABLE &&
          (m₁.read32 (0x10000#64 + 8#64) &&& ~~~AsmCore.SS_AUTODISARM) != AsmCore.SS_ONSTACK &&
          (m₁.read32 (0x10000#64 + 8#64) &&& ~~~AsmCore.SS_AUTODISARM) != 0#32) = true then _
      else if (0x10000#64 != 0#64 && (m₁.read32 (0x10000#64 + 8#64) &&& ~~~AsmCore.SS_AUTODISARM) != AsmCore.SS_DISABLE &&
          decide ((m₁.read64 (0x10000#64 + 16#64)).toNat < arm64Abi.minSigStkSz.toNat) &&
          ({} : LinuxOsState).sigAltStack != AsmCore.SigAltStack.mk (m₁.read64 0x10000#64) (m₁.read64 (0x10000#64 + 16#64)) (m₁.read32 (0x10000#64 + 8#64))) = true then _
      else if (0#64 == 0#64) = true then
        AsmCore.SyscallResult.retVal m₁
          (if (0x10000#64 == 0#64) = true then {}
           else if ((m₁.read32 (0x10000#64 + 8#64) &&& ~~~AsmCore.SS_AUTODISARM) == AsmCore.SS_DISABLE) = true then
             ({} : LinuxOsState).setSigAltStack { sp := 0#64, size := 0#64, ssFlags := m₁.read32 (0x10000#64 + 8#64) }
           else ({} : LinuxOsState).setSigAltStack { sp := m₁.read64 0x10000#64, size := m₁.read64 (0x10000#64 + 16#64), ssFlags := m₁.read32 (0x10000#64 + 8#64) }) 0#64
      else _) = _
    rw [hallr₁, hcr₁, hsp, hfl, hsz]; rfl
  have hr2 : AsmCore.execSigaltstack arm64Abi (arm64Args s₂) s₂.mem s₂.os =
      AsmCore.SyscallResult.retVal m₂ (({} : LinuxOsState).setSigAltStack { sp := 0#64, size := 0#64, ssFlags := 2#32 }) 0#64 := by
    unfold AsmCore.execSigaltstack
    have hsp : m₂.read64 0x10000#64 = 0#64 := by decide
    have hfl : m₂.read32 (0x10000#64 + 8#64) = 2#32 := by decide
    have hsz : m₂.read64 (0x10000#64 + 16#64) = 0#64 := by decide
    dsimp only [arm64Args]
    change (if (0x10000#64 != 0#64 && (!decide ((0x10000#64 : BitVec 64).toNat + 24 ≤ 2 ^ 64) || !m₂.allPerm (·.r) 0x10000#64 24)) = true then _
      else if (0x10000#64 != 0#64 && !m₂.canRead 0x10000#64 24) = true then _
      else if (0x10000#64 != 0#64 && ({} : LinuxOsState).sigAltStack.onSigStack 0#64) = true then _
      else if (0x10000#64 != 0#64 && (m₂.read32 (0x10000#64 + 8#64) &&& ~~~AsmCore.SS_AUTODISARM) != AsmCore.SS_DISABLE &&
          (m₂.read32 (0x10000#64 + 8#64) &&& ~~~AsmCore.SS_AUTODISARM) != AsmCore.SS_ONSTACK &&
          (m₂.read32 (0x10000#64 + 8#64) &&& ~~~AsmCore.SS_AUTODISARM) != 0#32) = true then _
      else if (0x10000#64 != 0#64 && (m₂.read32 (0x10000#64 + 8#64) &&& ~~~AsmCore.SS_AUTODISARM) != AsmCore.SS_DISABLE &&
          decide ((m₂.read64 (0x10000#64 + 16#64)).toNat < arm64Abi.minSigStkSz.toNat) &&
          ({} : LinuxOsState).sigAltStack != AsmCore.SigAltStack.mk (m₂.read64 0x10000#64) (m₂.read64 (0x10000#64 + 16#64)) (m₂.read32 (0x10000#64 + 8#64))) = true then _
      else if (0#64 == 0#64) = true then
        AsmCore.SyscallResult.retVal m₂
          (if (0x10000#64 == 0#64) = true then {}
           else if ((m₂.read32 (0x10000#64 + 8#64) &&& ~~~AsmCore.SS_AUTODISARM) == AsmCore.SS_DISABLE) = true then
             ({} : LinuxOsState).setSigAltStack { sp := 0#64, size := 0#64, ssFlags := m₂.read32 (0x10000#64 + 8#64) }
           else ({} : LinuxOsState).setSigAltStack { sp := m₂.read64 0x10000#64, size := m₂.read64 (0x10000#64 + 16#64), ssFlags := m₂.read32 (0x10000#64 + 8#64) }) 0#64
      else _) = _
    rw [hallr₂, hcr₂, hsp, hfl, hsz]; rfl
  have hs1' : execSigaltstack s₁ =
      applySyscallResult s₁ (AsmCore.SyscallResult.retVal m₁ (({} : LinuxOsState).setSigAltStack { sp := 0#64, size := 0#64, ssFlags := 2#32 }) 0#64) := by
    dsimp only [execSigaltstack]; rw [hr1]
  have hs2' : execSigaltstack s₂ =
      applySyscallResult s₂ (AsmCore.SyscallResult.retVal m₂ (({} : LinuxOsState).setSigAltStack { sp := 0#64, size := 0#64, ssFlags := 2#32 }) 0#64) := by
    dsimp only [execSigaltstack]; rw [hr2]
  have heff1 : linuxSvcEffects s₁ (execSigaltstack s₁) =
      [.svcObs SYS_SIGALTSTACK [0x10000#64, 0#64, 0#64, 0#64, 0#64, 2#64, 0#64],
       .memRead 0x10000#64 24] := by
    rw [hs1']; unfold linuxSvcEffects
    change (if (0x10000#64 == 0#64) = true then _ else if m₁.canRead 0x10000#64 24 = true then _ else _) = _
    rw [hcr₁]
    have hsp : m₁.read64 0x10000#64 = 0#64 := by decide
    have hfl : (m₁.read32 (0x10000#64 + 8#64)).zeroExtend 64 = 2#64 := by decide
    have hsz : m₁.read64 (0x10000#64 + 16#64) = 0#64 := by decide
    change ([Effect.svcObs SYS_SIGALTSTACK [0x10000#64, 0#64, 0#64, 0#64, m₁.read64 0x10000#64,
      (m₁.read32 (0x10000#64 + 8#64)).zeroExtend 64, m₁.read64 (0x10000#64 + 16#64)],
      Effect.memRead 0x10000#64 24] : List Effect) = _
    rw [hsp, hfl, hsz]
  have heff2 : linuxSvcEffects s₂ (execSigaltstack s₂) =
      [.svcObs SYS_SIGALTSTACK [0x10000#64, 0#64, 0#64, 0#64, 0#64, 2#64, 0#64],
       .memRead 0x10000#64 24] := by
    rw [hs2']; unfold linuxSvcEffects
    change (if (0x10000#64 == 0#64) = true then _ else if m₂.canRead 0x10000#64 24 = true then _ else _) = _
    rw [hcr₂]
    have hsp : m₂.read64 0x10000#64 = 0#64 := by decide
    have hfl : (m₂.read32 (0x10000#64 + 8#64)).zeroExtend 64 = 2#64 := by decide
    have hsz : m₂.read64 (0x10000#64 + 16#64) = 0#64 := by decide
    change ([Effect.svcObs SYS_SIGALTSTACK [0x10000#64, 0#64, 0#64, 0#64, m₂.read64 0x10000#64,
      (m₂.read32 (0x10000#64 + 8#64)).zeroExtend 64, m₂.read64 (0x10000#64 + 16#64)],
      Effect.memRead 0x10000#64 24] : List Effect) = _
    rw [hsp, hfl, hsz]
  refine ⟨s₁, s₂, rfl, rfl, rfl, rfl, rfl, rfl,
    standard_of_find? (nr := SYS_SIGALTSTACK) rfl rfl rfl,
    standard_of_find? (nr := SYS_SIGALTSTACK) rfl rfl rfl,
    by rw [hs1', hs2']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨[.svcObs SYS_SIGALTSTACK [0x10000#64, 0#64, 0#64, 0#64, 0#64, 2#64, 0#64], .memRead 0x10000#64 24],
      by rw [heff1]; rfl, by rw [heff2]; rfl⟩⟩

/-- Regression witness (`rt_sigprocmask` `.Signaled 6#7` path): records both the 8-byte read of
    `set` and the 8-byte write of `oldset` in `memAccessBytes` (= 16) and preserves
    `syscallTrace = [.signaled 6#7]`, while staying CT fail-closed (`ctTrace? = none`). -/
theorem rt_sigprocmask_signaled_records_mem_and_fails_closed :
    ∃ s s' : State,
      s.status = .Running ∧
      s.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK ∧
      Syscall.standard s s' ∧
      s'.status = .Signaled 6#7 ∧
      s'.mem.read8 0x10000#64 = 0x20#8 ∧
      ctTrace? (linuxSvcEffects s s') = none ∧
      memAccessBytes (linuxSvcEffects s s') = 16 ∧
      syscallTrace (linuxSvcEffects s s') = [.signaled 6#7] := by
  let m : Memory := pageRwMem 0x10000#64 8
  let os : LinuxOsState := { sigMask := AsmCore.SIGABRT_MASK, sigPending := AsmCore.SIGABRT_MASK }
  let rf : RegFile :=
    ((((RegFile.empty.write 8#5 SYS_RT_SIGPROCMASK).write 0#5 2#64).write 1#5 0x10000#64).write 2#5 0x10000#64).write 3#5 8#64
  let s : State := { regs := rf, mem := m, status := .Running, os := os }
  let s' := execRtSigprocmask s
  have hallr : m.allPerm (·.r) 0x10000#64 8 = true := by
    apply allPerm_of_forall; intro i hi
    rw [pageRwMem_perm, sub_add_ofNat_toNat 0x10000#64 (by omega)]; simp [hi, Perm.rw]
  have hcr : m.canRead 0x10000#64 8 = true := by
    unfold AsmCore.Mem.canRead
    rw [hallr, allMetaReadable_of_forall (fun i _ => pageRwMem_metaReadable _ _ _ _)]; rfl
  have hcw : m.canWrite 0x10000#64 8 = true := by
    unfold AsmCore.Mem.canWrite
    apply allPerm_of_forall; intro i hi
    rw [pageRwMem_perm, sub_add_ofNat_toNat 0x10000#64 (by omega)]; simp [hi, Perm.rw]
  have hr : AsmCore.execRtSigprocmask arm64Abi (arm64Args s) s.mem s.os =
      { mem := m.writeBytes 0x10000#64 (leBytes64 AsmCore.SIGABRT_MASK),
        os := (os.setSigMask 0#64).setSigPending 0#64,
        status := .Signaled 6#7, ret := 0#64, writeRet := true, advancePc := true } := by
    have hread : m.read64 0x10000#64 = 0#64 := by decide
    have h0 : s.readReg64 Reg.x0 = 2#64 := rfl
    have h1 : s.readReg64 Reg.x1 = 0x10000#64 := rfl
    have h2 : s.readReg64 Reg.x2 = 0x10000#64 := rfl
    have h3 : s.readReg64 Reg.x3 = 8#64 := rfl
    have hm : s.mem = m := rfl
    have hos : s.os = os := rfl
    have hmask : ((0#64 : BitVec 64) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) = 0#64 := by decide
    have hpend : (AsmCore.SIGABRT_MASK &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 := by decide
    unfold AsmCore.execRtSigprocmask
    dsimp only [arm64Args]
    simp only [h0, h1, h2, h3, hm, hos, hallr, hcr, hcw, hread]
    rw [ite_of_neg (by decide), ite_of_neg (by decide), ite_of_neg (by decide),
        ite_of_neg (by decide), ite_of_neg (by decide)]
    simp only [ite_of_neg (by decide : ¬ (0x10000#64 == 0#64) = true),
               ite_of_neg (by decide : ¬ ((2#64 : BitVec 64).truncate 32 == 0#32) = true),
               ite_of_neg (by decide : ¬ ((2#64 : BitVec 64).truncate 32 == 1#32) = true),
               ite_of_neg (by decide : ¬ (!decide ((0x10000#64 : BitVec 64).toNat + 8 ≤ 2 ^ 64) || !true) = true),
               hmask]
    have hdel0 : ¬ ((os.setSigMask 0#64).sigPending &&& ~~~(os.setSigMask 0#64).sigMask == 0#64) = true := by decide
    have hdelA : ((os.setSigMask 0#64).sigPending &&& ~~~(os.setSigMask 0#64).sigMask == AsmCore.SIGABRT_MASK) = true := by decide
    have hdfl : ((((os.setSigMask 0#64).setSigPending ((os.setSigMask 0#64).sigPending &&& ~~~AsmCore.SIGABRT_MASK)).getSigAction AsmCore.LINUX_SIGABRT).handler == AsmCore.SIG_DFL) = true := by decide
    rw [ite_of_neg hdel0, ite_of_pos hdelA, ite_of_pos hdfl]
    change ({ mem := m.writeBytes 0x10000#64 (leBytes64 AsmCore.SIGABRT_MASK),
              os := (os.setSigMask 0#64).setSigPending (AsmCore.SIGABRT_MASK &&& ~~~AsmCore.SIGABRT_MASK),
              status := .Signaled 6#7, ret := 0#64, writeRet := true, advancePc := true } : SyscallResult) = _
    rw [hpend]
  have hs' : s' = applySyscallResult s
      { mem := m.writeBytes 0x10000#64 (leBytes64 AsmCore.SIGABRT_MASK),
        os := (os.setSigMask 0#64).setSigPending 0#64,
        status := .Signaled 6#7, ret := 0#64, writeRet := true, advancePc := true } := by
    dsimp only [s', execRtSigprocmask]; rw [hr]
  have hst' : s'.status = .Signaled 6#7 := by rw [hs']
  have hret' : s'.readReg64 Reg.x0 = 0#64 := by rw [hs']; exact applySyscallResult_readReg64_x0 rfl
  have hrd' : s'.mem.read8 0x10000#64 = 0x20#8 := by
    rw [hs']; dsimp only [applySyscallResult]
    have h0 := writeBytes_read8 m 0x10000#64 (leBytes64 AsmCore.SIGABRT_MASK) 0 (by decide) (by decide)
    simp only [BitVec.add_zero] at h0
    exact h0.trans (by decide)
  have heff : linuxSvcEffects s s' = [.varTime, .memRead 0x10000#64 8, .memWrite 0x10000#64 8, .syscall (.signaled 6#7)] := by
    unfold linuxSvcEffects
    rw [hst', hret']
    change (Effect.varTime ::
      (if (0x10000#64 != 0#64 && m.canRead 0x10000#64 8) then [Effect.memRead 0x10000#64 8] else []) ++
      (if (0x10000#64 != 0#64 && 0#64 == 0#64) then [Effect.memWrite 0x10000#64 8] else []) ++
      [Effect.syscall (.signaled 6#7)] : List Effect) = _
    rw [hcr]; rfl
  exact ⟨s, s', rfl, rfl,
    standard_of_find? (nr := SYS_RT_SIGPROCMASK) rfl rfl rfl,
    hst', hrd',
    by rw [heff]; rfl, by rw [heff]; rfl, by rw [heff]; rfl⟩

end ProofLib.Testing.Effects.SyscallEffectsSoundness

end